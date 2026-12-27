import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xdfdb836e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x142854)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x10a60d264)) (leaf 0x1e2384688c9)) (.fork (leaf 0x13a2644a815) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x1548f8)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x124e42274)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1c23045089d) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12a824)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x13683c)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1b62744d81b) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xfddf425e)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x13623c45883) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12fe5827a)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1762b4558a3) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 22 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xe5dc4250)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1458da)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10fe18268)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1422644b895) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf95eb3d4)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x2bd)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x129e4c276)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15a2a452825) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf0dda3b2)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14e8ec)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11e635270)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1ba2744a81d) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x105603262)) (leaf 0x19a32c6284d)) (.fork (leaf 0x1a626c4a893) (leaf 0x1f23dc5c8b7))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x13f84e)) (leaf 0x1e23b4688b1)) (.fork (leaf 0x17a2b45588d) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(start h 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 18 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xe25bd24e)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x145e84286)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10ce12422)) (leaf 0x1ae34c49853)) (.fork (leaf 0x13225c49817) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf75e73cc)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x18a23442883) (leaf 0x18c7112ae)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x126e4648a)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c62cc558a3) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xee5d53a8)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1626bd296)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11a62d26e)) (leaf 0x1c23746a89d)) (.fork (leaf 0x17a2844e89b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1015fb260)) (leaf 0x1131c7)) (.fork (leaf 0x15a27446885) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x13e8cc)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1d62b45582b) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 66 [65, 70, 98] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 33 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 23 2 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x129822)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x113e2026a)) (leaf 0x1c23646a899)) (.fork (leaf 0x1b22e44c889) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xfbdf025c)) (leaf 0x1ca32462885)) (.fork (leaf 0x19222443885) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12ce52278)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12c8a8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1776e72a2)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x139842)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13e26c4b88f) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x107607262)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1a62cc49883) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a66d280)) (leaf 0x1f23d45a875)) (.fork (leaf 0x1622b44682d) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 35 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 56 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe0dba372)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x142e7e284)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x133836)) (leaf 0x1ae35469853)) (.fork (leaf 0x1aa2744a885) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x12d82a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x1857032aa)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x125e44486)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1c62ac528a3) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xecdd23a2)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14a8e4)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11862926c)) (leaf 0x1be36c6989b)) (.fork (leaf 0x17626c4581b) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xffdf825e)) (leaf 0x1ce32463847)) (.fork (leaf 0x15a23445885) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x130e5a4b2)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0xd75a7248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 17 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe75c7250)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x14685c)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x111e1c268)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1722644b889) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xfadee25c)) (leaf 0x1ca334648c5)) (.fork (leaf 0x12e23c43883) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13c848)) (leaf 0x1e23a454869)) (.fork (leaf 0x15a29442825) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf1ddc3b6)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x1706d929e)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f637270)) (leaf 0x116a2b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x106605262)) (leaf 0x1da3746688d)) (.fork (leaf 0x1a625c49883) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x137e6827e)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1622b45282d) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 31 6 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xe45c124e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x148e8a288)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x10de14426)) (leaf 0x1ba35469895)) (.fork (leaf 0x13225c43817) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xf85e93d0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x2b5)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x128e4a276)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xefdd8256)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14d86a)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11c63126e)) (leaf 0x1151dd)) (.fork (leaf 0x17a2844e895) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1e23b4588ad))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13466127c)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 30 7 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 37 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xe9dcc252)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x153ea053e)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x114e2226a)) (leaf 0x1f23846c859)) (.fork (leaf 0x13a26c4981b) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xfcdf225c)) (leaf 0x19a31442845)) (.fork (leaf 0x15226444885) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12de54278)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2b4558a3) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xf45e1258)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x153876)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x122e3e272)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1822844e899) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x108e0a264)) (leaf 0x1c2344668c9)) (.fork (leaf 0x13a25449885) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13be704de)) (leaf 0x1161f5)) (.fork (leaf 0x1da2b45282d) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xe05b9370)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x141e7c284)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10ae0e264)) (leaf 0x1e238468891)) (.fork (leaf 0x13225442815) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xf5de4258)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x15587a)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x125643484)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1c230450899) (leaf 0xcbd90240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xec5d1254)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x15b6af55c)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11762726c)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x17626c4988b) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xfedf625e)) (leaf 0x19e32463847)) (.fork (leaf 0x19626c4788b) (leaf 0x15a29446885))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1306594b0)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a2ac5182b) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xe65c5250)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14ce9228a)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1722644b895) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12e8ac)) (leaf 0x1822f45c841)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x63e)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12a64d276)) (leaf 0x1f23c474869)) (.fork (leaf 0x16a2b452825) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xf15db3b4)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14f86e)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11ee36270)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x105e04262)) (leaf 0x1da374668c5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x136e6627e)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x15a2ac4682d) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(finish h)⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 18 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 38 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe35bf24e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x144858)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10d613424)) (leaf 0x1ba354698c5)) (.fork (leaf 0x13e2644b817) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf7de83ce)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x18a23444885) (leaf 0x18ff182b0)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x13b8c6)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12b826)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14c8e8)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1025fd260)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x19a2b446885) (leaf 0x1822e4588a9))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x133e6027c)) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1d62ec5582b) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 66 [68, 70, 98] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 23 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xe8dca252)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11462126a)) (leaf 0x1c236464899)) (.fork (leaf 0x17627c4e89b) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xfc5f125c)) (leaf 0x1aa33462885)) (.fork (leaf 0x15224444885) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12d653278)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1622a444829) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x1528f4)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x121e3c272)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1c22844f89d) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x132834)) (leaf 0x1e2344678c9)) (.fork (leaf 0x13a2644a893) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13b66f280)) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1da2f4568a5) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 39 6 (by decide))⟩,(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x12789e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1438d6)) (leaf 0x1f23dc748b9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10c611266)) (leaf 0x1aa34c49853)) (.fork (leaf 0x13225c49887) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf6de625a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x14621441803) (leaf 0x188f0a2ac)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x126645488)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c629451883) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xeddd4254)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14b866)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13783e)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744d895) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x130830)) (leaf 0x1ce35c63847)) (.fork (leaf 0x15a24446885) (leaf 0x1822e450899))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x13165b4b4)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1d62b45588b) (leaf 0xd7da834e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 20 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe7dc8250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14fe9828c)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1358ba)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1722644a889) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xfb5ef25c)) (leaf 0x19a32462845)) (.fork (leaf 0x13222443885) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c651278)) (leaf 0x1131e9)) (.fork (leaf 0x16e29c51827) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf25dd3b8)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x173ee02a0)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11fe38270)) (leaf 0x1c237c688a1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x106e06262)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1a626c49883) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x140850)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1da2f4588ad) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 35 4 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1288a0)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x149e8c288)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x10e615428)) (leaf 0x1ea35469895)) (.fork (leaf 0x16e2644b817) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf8dea3d2)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x2b9)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x12964b276)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2a452885) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf05d93b0)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1696cb29a)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1388c0)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x131832)) (leaf 0x1d63346584b)) (.fork (leaf 0x13e23c4380f) (leaf 0x1f23d45c8b5))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x134e6227c)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1622b45582d) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(start h 4 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 37 7 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xeadce252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1546a1540)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x11562326a)) (leaf 0x1f236464899)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x12f82e)) (leaf 0x1aa31442845)) (.fork (leaf 0x13222442809) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13d84a)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d62bc568ab) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf4de2258)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x17e6f52a6)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x13a844)) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744c821) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x109e0c264)) (leaf 0x1e2384688cd)) (.fork (leaf 0x16a2744c895) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x17a2b44682d) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1428d4)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10a60d418)) (leaf 0x1e234464851)) (.fork (leaf 0x1aa2644a885) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xf55e33c4)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x181efc2a8)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x125643274)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1c22844c891) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x12a8a4)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x157ea8290)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x116e2626c)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x17627c4d81b) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfe5f525e)) (leaf 0x1131c5)) (.fork (leaf 0x19623c45883) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13065927a)) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a2ac5188b) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 19 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xe5dc4386)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14c69128a)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x110619268)) (leaf 0x1be35c69897)) (.fork (leaf 0x13225c4a889) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12e82c)) (leaf 0x1822f45c8b1)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x2bf)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x129e4c496)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2a452825) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf15db256)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x16ced229c)) (leaf 0x70060))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e635468)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ba2744681d) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x105603404)) (leaf 0x1da374668cb)) (.fork (leaf 0x1a625449883) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x13f8ce)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 15 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(start h 7 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 31 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 24 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xe2dbe24e)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x146685286)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10d613266)) (leaf 0x1b634c49853)) (.fork (leaf 0x1ae27c4c897) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf7de825a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x18a29442883) (leaf 0x158900)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x13b846)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1c62ac51883) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xeedd63aa)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14c868)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11ae2e26e)) (leaf 0x1c23746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x101dfc260)) (leaf 0x1d232462849)) (.fork (leaf 0x13a2344280d) (leaf 0x1c23745089d))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13365f27c)) (leaf 0x2023c4778ed)) (.fork (leaf 0x1762ac5182b) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1298a2)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x113e2043e)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3605009912c25044018) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xfbdf03de)) (leaf 0x19231442845)) (.fork (leaf 0x13224444885) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12ce524a2)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1131a7) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf35df258)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x152874)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12163b272)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10760740c)) (leaf 0x1c2344678c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13ae6e280)) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1da2c45682d) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 35 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 19 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 39 5 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12781e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x143856)) (leaf 0x1f23dc7a8b9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1338b6)) (leaf 0x1b635469853)) (.fork (leaf 0x13e2644b893) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x12d8aa)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1568fc)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x126645274)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c62cc528a3) (leaf 0xccd92242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xed5d3254)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15eeb6294)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1005f925e)) (leaf 0x19231c43847)) (.fork (leaf 0x19a23445885) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13165b27a)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1762b45582b) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xe75c738c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1468dc)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13583a)) (leaf 0x1c23646b899)) (.fork (leaf 0x1722844c895) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xfadee3da)) (leaf 0x19a32462885)) (.fork (leaf 0x18e23c43883) (leaf 0x1021fc2083f))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x13c8c8)) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x16e2a453827) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf25dd256)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x150870)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11f63746c)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x106605408)) (leaf 0x1da3746684d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1e23b4688cd))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13866927e)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x17a2c45688d) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 24 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x128820)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd219424829) (leaf 0x14968b288)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x10e615266)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x2b7)) (leaf 0x17626c1d81b))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x128e4a492)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a29451885) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xf05d9256)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14d8ea)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x138840)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1422744a81d) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x103e00260)) (leaf 0x19e3346584b)) (.fork (leaf 0x15a2744680d) (leaf 0x1822f45c8b5))) (.fork (.fork (.fork (leaf 0xea15429815) (leaf 0x1346614c0)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1622b45588d) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(start h 3 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xea5cd252)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1546a128e)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x114e22442)) (leaf 0x1c23644c859)) (.fork (leaf 0x1762744d88b) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xfcdf23e2)) (leaf 0x1ca35462885)) (.fork (leaf 0x19226444885) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x12de544a6)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1762bc568ab) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xf45e13c0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x1538f6)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x12363f272)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1c22844e899) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10960b264)) (leaf 0x1e2344668c9)) (.fork (leaf 0x13a2644a885) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13e6754e8)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1da2f45688d) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 101] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14267d284)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ae0e41a)) (leaf 0x1e238468851)) (.fork (leaf 0x16a2744a885) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xf5de43c6)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x11621441803) (leaf 0x1558fa)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x125e44274)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1822844c821) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xecdd2254)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14a864)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x117e2826c)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x17626c4981b) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xff5f725e)) (leaf 0x1ae32463847)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x130e5a27a)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1762b45588b) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 19 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xe6dc6250)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14d69328a)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11161b268)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1722844c897) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xfa5ed25c)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x18e23c44887) (leaf 0x15a2ac1682b))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12a64d498)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1ca2b452885) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xf1ddc256)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x14f8ee)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11ee3646a)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x105e04406)) (leaf 0x1ba3346284d)) (.fork (leaf 0x1a626c4b893) (leaf 0x1e23a4688c9))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13766727e)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x17a2c4568a5) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [75, 80, 92] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0xe3dc024e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1448d8)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10de14266)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1ae2644b887) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xf85e925a)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x2b3)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x128649276)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x12b8a6)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x165ec4298)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11be3026e)) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x17a2744d81d) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x102dfe260)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x15a2344280d) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x133e604be)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1622b4558a5) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(inc h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(start h 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 30 6 (by decide))⟩,(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 23 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xe95cb252)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x114621440)) (leaf 0x1f23846c899)) (.fork (leaf 0x1762744d893) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xfc5f13e0)) (leaf 0x1ca33462885)) (.fork (leaf 0x19224444885) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x12d6534a4)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722a444829) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xf3de03be)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x17aeee2a4)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x12263d272)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1c22844f899) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1328b4)) (leaf 0x1e2384688cf)) (.fork (leaf 0x13225449885) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13be70280)) (leaf 0x1141f5)) (.fork (leaf 0x17a2b45282d) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 35 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 57 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0xe1dbc24e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x145683286)) (leaf 0x1f23dc6c8b9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x10ce12266)) (leaf 0x1b635c69853)) (.fork (leaf 0x16e2644b893) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf75e725a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x15787e)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x126e46274)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c629c51883) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xee5d5254)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14b8e6)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1378be)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1422744d88d) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1308b0)) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x19a24446885) (leaf 0x1f23645c899))) (.fork (.fork (.fork (leaf 0xa213424811) (leaf 0x13e84c)) (leaf 0x114a27)) (.fork (leaf 0x15a2ac4582b) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(inc h 14 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 8] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe7dc838e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15069928c)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11361f26a)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1722844c889) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xfb5ef3dc)) (leaf 0x1aa32462885)) (.fork (leaf 0x15222443885) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x12c6514a0)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12c828)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x151872)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11fe3846e)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x106e0640a)) (leaf 0x1de3446788f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x2023fc708df))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1408d0)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2c45682d) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 31 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 24 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0xe55c3250)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x14585a)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2644b817) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x2bb)) (leaf 0x10218420821))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x12964b494)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf0dda256)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14e86c)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11de34270)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1318b2)) (leaf 0x19a32c4584b)) (.fork (leaf 0x340580a012223044010) (leaf 0x1822fc5c8b7))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x134e624c2)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1da2b4558a5) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 15 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(start h 5 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xeb5cf252)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x148860)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x115623444)) (leaf 0x1b23244c859)) (.fork (leaf 0x1762744d81b) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x12f8ae)) (leaf 0x1ca31442845)) (.fork (leaf 0x15226444809) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13d8ca)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e2b45582b) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xf4de23c2)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x154878)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x13a8c4)) (leaf 0x1d639471863)) (.fork (leaf 0x1c22844e891) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x109e0c416)) (leaf 0x1e234466851)) (.fork (leaf 0x1aa2744c895) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 19 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eac3db4bc5978a1e725facbc50f352e965d2878c97e72e943c54aa995521df25f8caa90ef52e9e5d3876c977f2efc3ad4bef977e1d625d4cba90e912fb65d48746975b2eb438e4beb975a1c6a5d1cba30e152fa65d1870897cf2a5c37a4be58cce17d25f1c6670be52f8632e84ce97bf19742604bdd8cb600325edcb430a962dd25ecc6630ae215cc5a186ed16e92f5e09c865297ab052c32a4bd382c6052a5e8c2790bce14043314bcf81d6193a5e6c4f50b9217b25e5c4490cd12f2627e85c10bc92f1e0588bc1822a040a5c2c9e1170a278a5d8c8bd170622fa5d9cbaf0fd62ecc5d84baf97562ebc5e04bb3975e2ecc3df4bab978a2eac3cf4baf97562ebc3d14bc58f2e1e645e1cbc30c9a0c043254bc3809e1924182864a97831eec3e287d097572eac5d2878e97572eac554877e97572e9c5d5876e974f2efc5d3875c977f1d543ab8bbb9776193416982db0c9200e43284bbb806a00f432482d70ca12ed65dc8bb5107d2ee64188b8910652ed65da8bb3175e20b440e87c517721f4c3de87bf0f5e1e843cc83210c952ee65538bb5174e2eac5548baf174a20b43e2882f102e2ef440187e917721d743b78bbb0efe1e3c3d14bbd903a206c3f8869d0fe52eee5d38bab15522e9440e881b0fd21fac3eb87d90fa21eec5dc875d0ede1dfc3c7879f0f2e1e64039834d0c992ee63ec87d7103a206c3aa875700ea0d3c3264bb5954e2ed440c4aa790162e044064bb5976a2ebc5d9880710121fc43f98aa70f421efc5d887e9176f1f5c34c87d897631f143e94aa78fe61fc43cb86970f312ece5d78bb30f4d2ebe5d78ba50f212ebe5d78aa90f012ebe5d58baf0ee12ed65d38bb497572e9c5d5875e974f2e9c5d4874a974f2e9c5d68ba30e6a1cdc395872d0e3a1c24381867d0e092ed65da8bab175e2ecc5d28aa90fde1f143e987ed0fb21f5c3af87710f021e443d387bf0f421e8c3cb87990f1e1dfc3b7875d0eaa1d5c03c83530c992ece5d98ba50f252ece5d98aa90f052ece5d78bb30ee52ebe5d58baf0ec52eae5d58ba90e992eae5d38bab0e752e9e5d68ba70e3d2eb638b8b7b0e312ed65da87c50fa92ed65da8baf17662e945548ba9174e1f043e187ad0f5e2eb43a687630ee61e0c3c987a50f4e1e643c887810ee21d7c3a58aa70e3e1cd439683230c952a9e38b8aa70e312eb65d58ba70e721cec396871f15ee1c625dacbb5174a2aa45d98baf17522eac5d38ba30f521eac3cb87930f061dcc3b087630eaa1d3439c873b0e561c8400887030e112ebe5d48baf0e9d2ea63a18b7d0e892ed65d28bb50f292e963c38b870f112ed65548bb50f092aa63bb8b7f0ef12ed65d98bb50ee92ece5d98baf0eca1d9c3aa874f0e862aa43a24bb5976a2ecc3b44bb5976a2e943a94bb5976a2ea43a04bb5976a2eb43944bb5976a2ec438a4bb595462a843804bb3974a2ebc3a84ba597522e9439f4ba9975a2ea43934bad97622eb43894bb195422a7c37f4baf974a2eac39e4ba597522e943924ba9975a2ea43884bad953e2a7437e4bab974a2e9c3914ba597522e943874ba9953a2a6c37d4ba7974a2e8c3864ba595362a6437c4ba395322a5c37b4ba194e219945374b97972e25ea5cfcb9712f12e765cb897697372e5c4ba4b9992e62e5e32d8970972b002435e800a9727002435d800a9723002435c800a971f001435b8006971b001435a800697170014359800697130024350800a970f001434a8006970b0004349800297070004348800297030004347800296ff0004346800296fb0004343800296f70004341800296f3199c32e867896ef199432d867696eb1974333867496e7196c332867296e316d40054b6f8b66002a5b6c5b100152dae2d7800a96d316440054b678b1e002a5b2c58b00152d8e2c4800a96c3161c0054b5f8b0a002a5aec58300152d6e005858100112d66005857f00112d5e005857d00112d562a4800696a7151c0034b518a8a001a5a7c543000d2d362a080069697148c0034b498a42001a5a3c51d000d2d1628d8006968714640034b418a2e001a59fc515000d2cf6003851300092cee003851100092ce6003850f00092cde003850d00092cd6003850b00092cce003850900092cc62788002965f13bc0014b2d882a000a595c41300052ca62088002964f0e540054b258726002a591c39100152c861c7800a963f0e340054b1d8716002a58dc38900152c661b88002962f0bc40034b1585de001a589c2ed000d2c461758006961f0ba40034b0d85ce001a585c2e5000d2c261718006960f0b840034b0580060b740004b03858a000a580c2c300052bfe160800295fb0aac0014afb8552000a57cc2a700052bde152800295eb0a8c0014af3845a0022578c22b00112bbe114800895db089c0044aeb844a0022574c22300112b9e110800895cb08440044ae3841e0022570c20b00112b7e004820900152b76004820700152b6e004820500152b660f6800495af07ac0024ad583c60012569c1e100092b460ef8004959f07740024acd83b60012565c00503b2001a564c00503ae001a563c00503aa001a562c10f00012b0e0868000958302a40044abf814e002255ec0a500112aee05180089573025c0004ab7808e001255ac04500092ace0218004956301040024aaf804e0002556c02500012aae0118000955300840004aa78032) (q (ReplayFast.packedGroup 6 0x19c26b5c651007608e40814d6999ae05726b3c65300a230a26b2c53f0c95332e3268bbb05aa332a6a5c65317860bec6a581329ac717fc3364d6197760b446a7864897a72f4c32a4b6f96de2de26afc59d1915357633682590cad3546330803b1aa1356e5868b1118d135665778b769aaf19441ce82d117d135466a886609aab13f433080331a9d354e0248b729aa307040cf81be9a9f13f465a81890cc1353619b833d16e9352e06086489a930a6c3244d4782da128432a4bfb8ca61b7421f4bb38592101c5f483a718812ea615c82bd0c9e02c45d44be9880619425d1c6510782102a5dec5a3189e193c5d4c11501c52efe0368b72954f1f143e74bb5976a2ee65dc8aa717562f145d28aa9174e2efc5d48bad0e621cb45de864f1746192400e872a97472a9c5d58bc5174a2aa45d38bbf17522eb4398872d0c960af43954bbd954e2eac5e28ba515522e9c5df8ba9175a1cc4396872b057e192a553caa7175e1f143e74aa7954e20ac6018829177a1ffa5d6cbad17462f9c37986f117d21c0c33d8704954f2a9c5d98bf90fb21f5c5fd87f10d321fca6a2cd450ca2233c21088cc9a8b233459888ce9a87350c32b8d450cb2253c0b3894c9a87350c336894f093e25326a2c94f199e25326a1c94f199a25326a0ca011716280a69fc66b1a7e193451481fd145534fe5158c65145134f65238b91149134ee52a8c4f14a534e652c8b9514b5348e69186570cd62a1c61a8a849a472a1c6568a849a3f347c3354d2194f229ec6908ca9995219b2690cd211a4619a269bc11f026934d63368cf919ba04d2699c1330ca534c617b8b749a5f2c3c5ba4d2d8b4217b2695c97d095a25fa694c993132a132c26286709a4f2e3c5ba4d25884a04a432a4d2394f2091c53d4d2194f230ec53d4d1f94e6307c53a4d1d8cd209241294d1b82be195a68cc64f0162090468bccd301d1345606580d516ed328e0e98ca29a27194c0998bd70486048c5b94d1196f619c2687c5a30bd53406680866c9a1b1eb418e87ae9a17210406288429a13042434581069a0f21541d588569a0b313c2f54d03852e1922680c5ff19f133fe3368ca919f133f63048cf8989f1694627866899f72ea45df4ce98c9a00c46744cf98c6a19b2661c653023e330a67bc6530162336267ac97d097225fa679c993132a06440cc866e99e30144121813499df047c5eb4ced861e0c6c5ba4ceb806633a60268c9299cf18dc3364b3182322cc432c4ce58c6219b2665cc93009a1922667cccf1995338e331864719c314042b84cdf8cc2070433f81c699bb124424a8657023e195266dc3d30782194408a810699b304dc3294cd780c201a45b94cd58b8213f42f44cd381a203245bb4cd18ca6047c09b4ccf82e6124c32b4ccd82de05d432c8ccb892e1952664c03b0119331e33486390bfa185a662c06f18be2dca5a4c6630aea2d242b84cc381622f5a660c0cd019e19ba65fc64905421b0414c4ca99952181c32a4cbd8bda1b642f34cbb8c9a00cc0474cb99916179c2f48593196f16ec5bc4cb589fa141c659c1bd0cc132c62f586e70bd132be1b7864c9937309c11c8c9b0bc932b665682650cd932b630e866b04c6195a655c1bf0cc132a661d824d0cd1329e04a864c994b140c0e8865e994713fc3304ca18292195264fc15d0cad2f0632880b3178132760fe81f503f2198c2b88c9b89fa198260fc23f183e19a264cc1890379325e296852716e93256326836b0d860da255dc6510206042455d8aeb16ed324e046864c992309dc3354c8f839a0744331863d0bcd32360d2865e9917171c2e28b789913198c2b885730aa215745ba4c87828e1952642c6630ae21bbc2bc4c8384e619aa640c0b70746193a63fc0e50c9d31f60a2865498b3168c62c864e98eb31d45074c7b98ea284263ccc75142531ce6398a5098ef19342a6833d06d131d65058b8d141931ce5268b93149d312e1e48c4a98a331445114c7198a22892637cc51144d31b6099865298d72e441064c6988ea195a633c14d0ca9314e22484510caa314c3294c658aaa19ac0fd866096db1944201840d16da312a631c653047a04ca630c0e70c9d317e19f80710cad31760d5865e98b706a432f4c598b4616940734c578b322de262ac26f0cd5314e08f8bd698a3287c5c78a20985f0f4c6174ae78ca22b9c5788106989f087c2d4864e9663045c211864e965719b431a863316562cc43384c4d8c6619b2625c3c116f131265c885bd096e1632623c0a106fa19325a5cb4b16e931162ad8b749887165c2cf8b7898830f0c1e68b78987f0a7c3244c3d8cc6156c2a685769877180c3008655049e19b261cc1fd03f215c427c8660986f15cc3314c3584b618743364c338ca2041c618c0ed01e22dda617c3d501de2de4616cb9316ed30ae2e385930bd530a609a8652984f08ec2e18650984b1954068814a9847190c32086591843027c3314c1f8be209143294c1d952a2a925c2cb8513d5306e5c289e898332e144f34c17970a27925d8cbb1119530565d888c898272ec44634c1197622312607cbb1118530365d888c0976b2ed44294bb9977220f2605cbb9107530265dc8838980f2ee441b4c05977220d2553caa7102d300e553881498032a9c4094bff954e20425fecaa7101d2ece5d9880497f72ecc4014baf975e1f9a5fccbaf0fc92eae5d587b897ef) (ReplayFast.packedGroup 6 0x2eae6d58baa98e736ac6394e519b562aa25f8cdab17e131be6d58c6e9a7f36ac69f4d839b56360a6c0cdab1b01301e6d58c069a7b36ac69e4d3b9b5634ea67dcdab19f5347e6d58d1e954f36ac5534e459b563912727c5690ab139362e785ac9c97173c2684e498b9e130a723c5cf07652ebe101800e97572eac5d74c73975631ca554cbab0fc139165d58e4497ef2fdc5544cfb99f61f7268fcd1f0fb92e9e5d387dc9c8b33ec3f14aa9974e1f8a553cba7154d348e6918a8c9a4329a46904d399a72298a6c2cd8515512e965d28aa89c87361451d4b85939a2e125fac9cd17e939064e58bf49c7f269c4dc4e3d934a26e271dc9a713752e5e5cb89909b1b2e5c4c74da99b52263a6c9cd931b1935fe6c98d7e9b1336246bf4e3991e6241271bc8f1120938d647889069763227c5d84be791422ec263cc8a118f135e66bc8886976b2ed44424c039af222125d7cbaf18052fe65fc8c0298e72ebc6394bed97f231ca67dccfb0f952e9e5d387ca9a3f2e9c68f4bef951e2a425f5c70317d52e863818ba09a831c145d04d879b0e3502554cd8714792fce6c38a369a83350451c4ba7974e1eca5d5cba7175533ee5d38cfa9a472a0c6914d2194da348269cca431a7136164fc8d84974b27dc6c24b8593be2e125fac9dd1709306e4ed8c1a978b276460d4c1993ae3062606c9d51831305e4e98c16972f25bc5cb4da992da2e5a5cfc96b173d369e4b48b9e973b259c5ce4d9b92ca2e725cdc963173536664b08b9a9733257c5cc4d8d927e36326bfc93d1b19363e49d8d8e9a8724e46c74d91926e36426cec9351b21367e4998d9e9b1724c46cf4da1925e36826c9c91d1b25362648d8d929b2b24646ca4d7d922e36526cbc9151b2d31d64898d969b4724446d14c7b921e368a6d2c90d1b492fc65f888e2976322e45d84c7991762ec260ac8b71829314645a8c14982722cc6094c719162304a608c8af1821303e4568c1098df31bc6074d459152303a5f8cbf11a8931be4558bf197e2223269fc89117e32fc44394d8390ee2fc65f888589b0321745f8cbf11089301e5f888489817209c6054c09904a302269ecd3d180d30164108c0697e32fc46024d3d97e2208a601c801180531ce3ff8c0298031ff46004bff8ff6300269dcd3b17fd2ff63fb8bfe97e32fc45fe4d3b8ff22fc65f887da954f2fc43ef4bab97562a9a5fbcbf7154d2fc65f887c89a3f1f345f8cbf10f6133ee5f887b4975b2eb467d4dab9b5633ea60eca9318392fae3788bea97431bcc5f54d219a422e8468f4d399a7234ec6398a451a7936166c28d809b0f361c6c14d419a8234fa6c2cd8518dd361e6c38c709a8335046284d859b0a28726c3cd87143535066a08a189b0b361463c4d879b0e31ea6a0cd4118e936164ff8d849b0f27f46c34d4193f635026c6cd8d1af9363e6c78d889b2336446c54d9f9b3e36726d0cda11a852ec65d88d7e982b30546cc4c139826366a608cc111b4d303e6078da89a8b35144538c0c980b207c6024bfd8fea2ff25d3cba717892fc65f88bf4974f2e9c5d24bf197e22fca5d3cba715512fc65f8876b17de1cbc5f64beb97d62f9c3834e3383ce359432f4e31983e19aa69acd350ca535be1d38d6e991330f46444c3983ea30e26dbcdb70ca135d66ba864e99970b646654d4b85fa352a717cd370ca52ece5d986509c5b09dc5e54e2b989e16aa5e8c27b17a138a609a86529c4f11e432b4b839706105a712c40b0ca1388e20486509c4310143284e1f880e194270ec4a70cb12e065c083729c3711bc32b4e1988e2195a70bc4730cad38560e186609c2704143284e11834e197a707c62f0cd938361b5864c9c1700543244e0981d2193a703c0e30c9d381630b86689c0711dc32b4e018aea198a6ffc57b0cc537f62bb86629bf72df41634df9972a16da6fbcb89072d37d65c382f29be72e342924df1970202626f7c15b0cad37b627686609bd7135c32f4de9972216326f3c2990c912dfe5bf803e9bcb041c3284de3821219426f0c1030ca1377e0c186589bbb094c3344ddb881a19426ecc3690c99375e1b3864c9bab0db43264dd3854219226e8c29d0c91373e048864c9b9b0ccc3254dcb812619326e4c1c10cc1371e0e386609b8b07143304dc3811e19326e0c5710cc536fe00986489b7b2dfc16f4dbb89aa197a617c0f7185d36e6092842d0ca936de0608102986b0af43254cad995a30d432b4d5f883618f46af8cbd0b7e322a6afc63d0bca357c2f44db59716147a654c5c90b9619c261dcc3b195136ce22686529b632e4c1094daf970604426d6cbbb05aa06f25dacbb510d52eb65d687329b572eb43984d459a8a23426d4cd4511a5369e6a288d49b4b247c4904da3923e248a6d0c9411285367e4a089449a87350c4a84d9d9a86254a6a0cd41140934fe69f8a2c9b37351446b4d999a8a23626cbc91f1249365648f89269b27247c4944d919282251a6c7c941129136364a0894a9b17350c4aa4d899a86255a6c3cd41140d36166a08a089b0734fc5174d819a7e28c269ecd3d149534ee69d8a569a7334e452e4d7f9a8a236a6becd4312b1348e6918a8897732ee44274d1f9a3e29da690cd2114f935ee5dc88509af32ed44364d7787a20f145bc4d75842a03440744d73815a02ec5bb4c3b848e30ec3344d71889219a26b7c4b10b7e16326b6c28504fe))) (q (ReplayFast.packedGroup 6 0x37fa785cf0b0c993cae10c8f2a9a23198c70086e51bf92c0e4df8f2d160634427abcdd7160e37626dbc651006e36da7aac0af1cf13ade4728d4311fa23ec6d38c7518f6262c6ce8d8b1c7e366c6cc898713063d0e4d189b517ea198c7818a3f133e3d0c4d889bf137a27240da8bc516ee27d47498eb69ea7268c4da89c7178a2fd44fa8e431cca34e44c18a411b322fcc6c589f318f6303447d89c311ca26c4607899d112626544c984c91d453d0e3318a3f1e853d460788d1a9e9f062c6f44f4d932a1abc4c94f4b92fa063c4bf4f4991ba36e446f4eb79332390c4d68d39138a3ada788cd8b1e213d1e34d81609e831f6419f87d69d8f362c4498ec718f52d2e46e812511bd3b1e76388fa985f222c61788889e8b198c7818f27147e268c4da8bf51e8a2d2c4df8f4113793d163318a3f1e4e3d0e7818e649e8306d45bb4f3f974e33ec5fe8c069e7b26fc35889bc9e13172c2e483751e113cee6228e009e7319b45bc8c8b0c0a33e279bcce50baa37fa79acba105162faa799c6531e6231b432480bd1ada32fa798c653017231b262dc97d096625fa708ce110d5a316a797c663188a325c6ff4f2d937e26f40db81af0cdd3cae10a8b769e53194c0588c6c9e4f27bc28389ec96d333945b48c4c9e4b31146724f23932a06544c94f2197420a345f54f1f99020e843284f1d86c6324a78dcc2d1aed329e65386891b953a0e32b8c2f1d05325647d8c949e3315845c04f179776375a78ac9bf036a26f264acc7b1b153c2e05e80b90c920b447858c949e2723a447e4f119b32260a787c651006236da730cb9b136627245e28e55135e27147304edd8cc63bbc1848edc9e1b2e345ba4efd817a02e477e8be89e1711ac7104f0986fe19c2783c2b10ce135be5c88d6e9e0b1b847024f039466158c51a4f019aee195c6e2c11f1a352ba65748dc49dff2eec0808be89dfb0b443244efb98963bb45bc4ef99776376a77bccc5193d3b363078ecc9deb17ec7024d479a8e19b2772c3af1dc93bce4df81b113793bc62ea856d19cd3bbe17c830916e93bb632b8d4d16ea3bae2178e269dd30a2465f4b238cda31a470b8b231ce13b8e33683371dc63532773cee316e9345642b8d1510a92d2e4cf89b113922f144fa8e431a7229045f989f3181a270c4e289bf137a26b40d8899916e626540cd899296ab2d545a54ee5875a2de2771cc450bfa3132770c6631d4e14a45ba4edf8cc60ce41a08cc517162dd476ec529159d3b6e092811f1c313b66092811f18d13b5e15a82af19513b566b68df69da719345ba8d4d05f232ba768c6630a663382767c42f1c353b363108dfc9d97353432b8b75023e0ce464f4ec986820ce45ba4ec7981e2392762c6ab1bbd3b0e6908d229d7319844e88eb91d8325f40c5897e9d7f222c07988889d7b062401b8dbe9d772d545ba4eb993062f144cf89f51362390c4e18d391d6f303452089f317e52cc659886509d6b193466b8dca9d67124466e865702e62f52758c0b50156334c757ce5318fd31ae0c38c6a9d5b0f541e98b789903320406286529d5707d464e8ea98a6e198a753c663188a3a42752c64d05a20bec6eb4c8d8cc613dc6e04acf8cc631146fe4c5d98ba2b3c6464ea3911635dc4444c2185f60bdc181864d188a3082558c6530caa098408f8cd117ae09041218cd318ce2f545588ad516e53a8661a82b918fd3a7e3958c350e59349646e8d2511bd3a564df89bd1d2a136c3384e919d22198a74ec85701a62152622c55d18893a6e02d805516e53a663308037193139be7128ba31cdd3a5e3ec806b0fad3a564df84df13793a4e4ca819713252b966508ae518cd3a466fe86e9186d326664c8660963b2c7458d8e029d1f0e6c1d38c8a96d72dac5bc4e8d963e30fa5a5cb0d16953a2e72c86489d1335b47424e8799a631f2742c6491a921b1c6e94e839b72380a740c4ab1cf539fe0908bd69cfb194c32680491b962adc7144e7b978601346814e7982423362698c3031a6139de23e8656960335b46454cfd8bb233f26f6cd031bda379c1568b010ce139d62dc8b789cdb28cc7368a349ce72eec01d80311a0612ac3304e7196f2322c2fd8cf89cdb159c7364e6395aa319a729c21b042e2dda5f6ca670b9a29925d6cd81175a2ffc604884b1a7a301443c8aa9181e2fb4605884d10c621fc5dc8c0310d222045f3889b18a238e45f8889718e223bc4758e53120223f447d8d7f1b2a365c6d18da91a8636746c58e3d1b4e366c6cc898b130e260c4d0899d133226d44d889ad17ea27244e28e6296432c841428b2504fe35b46548b829cb3197c29e865f0956168415d8e589cdf0f245bc4e6d8aca2dd2735c30d16e939964d1899f1c823992734c3190ce1399e57f86709ccb26d44d889c71386398e5e28e61981a27d44f98e4317e6290469c4d5d891e12546ae4e5f84aa097c72ec66d0922195a72dcb4f16e9396627d8dba986b007461a86489caf07a429c86689cab26044cb4b9b9302266a6d0cda117352e666d08b989b4723e46d14da591f23692637cc6f11c135166a288e09ca731bc4734d839b06223a5d3c875111d2aa643a8894980f211c42d4c05908e218269dcd3b18092ff65fe8c0497e32fc4637cc6f1a7f34fc6c1cd831b0336046038d3d9a7634f26b7c59b1add34ee5538d3a975b2eb45544dab9b562e9a5fbcdab17ed) (q (ReplayFast.packedGroup 6 0x19a2788c64b1efe309c52f8a6b02fe25740bb881b183a3c4408a866b15161944451827304ee09e41368241048617042dd85bf0cda2fbc3348a7f0cc619844e88bed1a4614dc7b48d210c92390c2d185930b4217744388ea316f2197c4d58dc117123c841cd8ec110862b26331837b0fe614dc50b8e9f103611242288655121623dc3e28b4b1d3a3cfc5648acb0092048c6898ca701ae2ad46334e438c9209dc33482790cc614dc50b82730cda090c1208269183e04544518651023a3a7c0bf895d02ee390c5e58e0510e21954485845118763d8c2fd8b4b1d3a23dc32f89ab1d462de47608b891e420e6c4218f6f1c8a2eac605884d10c621f444b8c7111d223f463a8c53009204bc3e28f3f0fe601ec1688ecd193d3cfe5dc88671102226c62888ed12022ed45d88e371afa364c6d48e451756302c426886310fa225c63888e911fa31d46c78da7131638fc5ff8c091096217c43c8893181e239447d8c7b1b22366c4c38f45130636646c58d9f1256369474b8f3f1a89314e22888f71696228c3288ea310862ee44338881113631444768901176a2ec471b8d7d1b2636a43318537142e314c5eb86571256048c6a18da7131638fc6ce8d9b130e3d144c18d991b1631ec47d88e5181e224c43c885f109630245ff87f305a23b362428b6c9c8b1f147224f5b8baa3d6a7b7c0d71edd2cae55a8ca09e23193c325866b1c8709dc22b866895732ee443388811136314447689011afa350c6d3898b18062f9c71b8d891b5231cc605884d10c621f444b8c7111d223f463a8d9d1b36261c4d18e3b133a26dc5fa8ab91d36015c3e28f2d0f5e271c5fb8bc517fe27d46048e43109634e442f8a4110f22fcc44989f3181e303447289c311f626cc63d8f11133139fe0578e7e9ec332ac3568dc89ec709e433182731ec619b26e8cdd11612340a562c663070a3702613cc270cd52c965928e849d5f2bec6a44f7f8c9619ac13b86691efe11546ef4e399d3a210c5dc886710e222046bc8ea3113631e47608e9f177600ec017802b16da228c6798485090231443f988f711da38e463989011b12302c6be8da9109a350c71e88631b4e21f44c58897134231c44da88e917ea23f463a8d9d1b36261c4ce89b113922f144fa8e431a7229045f989f3181a270c4df89bd1e5a06d40678eae9eff33343258f7f0cd6309c13c82730cda09dc3348ac50b8219840fc8f69089219540b4816b02c63d827b4c6630a6e01340198c9306f63b447b48c849ec319a4224865516963a74485845710e211544ae845111ee19ac2e0866103f229ac3368bed151629fc60e8bef1a4634843318537147e309c74f881b0c923d8419682bb05660cbc194865f135637f46468c850f8a1ebc2ee8b2b195a3b347b68c5496572fdc5d58c0b1af6219c44085d50cda15842e086611d8219244958657176a27442df85bb0db2285c7818f2714be39c467c8b5b07363c841e08b210c163a8c4218aa7113621346008c7910c6302471b887d1096362444b885f1b52305443c88ed112624046098d7d11d2350c47e8da718ea262c6ce8e3f1b36261c4d189b517ea2ca465a818b1bce36d41fd8b1518892ca64218ea31d822eec01d802f00562db44518cf3090a303c4ce87f311ca2ff447d8c0718f62e9c6c58d451b3236944c18b991cc13d8632486570cd2112432a84570b8219842df85bb0db2198c29b866d0cd6309c79b8cad0c36315460f8f611bfa37fc1bb83830656177427b85010a0e381432f85fb16f20e6c5908b171a92062c6d64f618c92170433085bf0b761b6433486630a6e15742b0855f0c4234c47028c4f0b2616842ee8b790cbe37041cd837b07062c5c5908bbb1a92373c649818b026236b46558e09039e072c5578cc09e6f192432b85bf0b761b6433486630a6e19b479b855d0ac2156c2af8d311ce20f0458f839b162e2eec1fd82cd162a2c846228d49168a12f465a8e72963f17443068cf89ce738143138cbc962f19246e98dbd164139c6738866c9b7b0e0c2828dbc958b3dfc33582770cd2192c13c86630a6e28fc1398c27103619444528f731e1e342c0588661139e37846f286eb1b8237fc1c28ddf158a3334336855d0c92156c698837b0fe60e144ae838306ee00a40168bbb0cd239642de85b90a6e285c5358bed151629fc60e8bef1a463484793866b184e297c74f845108ae1124197832711ee21c432a87c50f5e3a740b5816319e6195c4958b17195a18843118e73163e164c7028c1f1e52021c62a4e738abe2eec3248cf50dd63c0c7938e851ce6340c4d584b5188a3d847be828b050609f42c98beb0ce2179c5d68b2911152c5e49586570b7a16e4793866d162e2c7c2fd85c719f12c7e3248cf51e062de47568f21163e222c61f84ab096a26ac6228f7d17592c5e324866d1d0a340c25a8c451ec22c4c141827d162e17ec5958e1a9eff193c325866b04ee115c3344f7d8fb20d1c3eb4b67989a2d9c6228c4b162b385c58a8e029ef72c4c58b8c689eef3ddc32b4f798076042a7bbcc4b1c053dd60568e7e9ee719440588d6a9ee304942188c289edf04b45ea4d4783f21982666cccd1a8d3db660f8e049ed7171c7478b6c9ed3355432f4f678316197a7b2ccad18a93d8e2808f5b17a13d8632485b90b7a3a141448b789ebf07e46644f5d8abe19c27adc6271bfd3d6633184f30abe) (ReplayFast.packedGroup 6 0x3a7c3348d0b10361154228895d1bbe23dc0b58163027a050c679892b19ee2f5c3d68c1f04822f0c03c8e05198e30bc3e287d70bf62dd45bc82891e4230fc5d682bb135538267048685179d3bc6335864b04ee115c3344e7d8cd6192c13b866908ae193a5d5ca170a762852617cebf185e195a652c627186d2b260908b769e5f1eb474d87ae9ed33da43304ca792fa06344bf4d699ad2195a780c65116da3c046ed4f6980663262721c1631b893c4607c86569eff3dfc60e817f02ee25745358c270c963c4472181150cd62a2c32888a304e609dc13c85c10b7616fc3368bef0cd229fc331866117da348c29b81f91a423da465385a30b2616842ee88711d462de432f89ab1bfe3704635832f0c920e6c4218f210cc60dec33685c10cc23b045c486690cd607e44e88c2714be3cbc5dd8c9300a22b22797c6630aba19242ad8d3110863c845c486691ba60a246228b8b1591392672485f717c5329e7bf864b1c8619ac08a86510b8219840fc8c2704ee19a4139866d04f23da465388710cc614dc5e586551d3a2d2c48586491e2231546568a1714d62fb453f8a8b183a2fbc6918d211e4e27442df85bb023a3a7c52f817f12ba114447b8f2f065a0ab415d82b3065e0ca432f89ab1bfa370464687c50f5e15846528c6b17562de47388b931cfa37245778d731cf22dda73ec66118d63b0447b8e9d169619244e888a31d3e297c40d8bbb1cfa21046998cd919a2014402480890242195c3f98b7709362bc433888891e7e2fc65d0828717d539f63308c6b1d8223dc32481f913a2228c3288e9f14be206c05e80ad1ae6210c5788aef04be22246e386570316061424d8de70ce20f1c1438ddb17d612143f98e7d1e7d2eae4518bb510362fdc5d58c0b1af6219c4408be71c6e3b04324865116b62e24790839b1d462a9c421889b180221346288c0910c623b4425887d1202217c44b8d7d10f231c46c9889311d236a460788fd11ca31d447d8d8f18f6369c6c8898b1b3638fc4c38f43130636646c58bf1125a24ac5dd82d102b2373a635c0bb043631aa5f8c8430ca23a8c4518d8b1b3e24b44958da516da3a5c24287f317e13cbe3258f7f1c8619ac13b866908a209cc33682790cc614dc5e58655184e045432885c10cc207e47b486491e22315465685bf0b7604747978cb916f2322c7388ca50a02141427b8b930bf6339c32f8e051de2156c2ae8d311e6e336466881210cae373424d8e67177636b46e481871ab1399e2b08f5907ea0f7c76d8b55168a30fc57d8e669eb3374c6818b0f168a311279bc661017a35cc5778dc91b8e2eec0c58d029e5f192c7bf8e430cd609dc334845111ee09cc33682790cc614dc5e586551d3a045432885c10cc207e46138f69194e21c45da8b4b121619247888c55195a285c5358bed14fe2a2c60e8bef1a4634847818f2713a228fc2df88a30226046c08e8e9f14be05fc4ae881b16b63c841cd8ea31c8a210c5d88bab177238dc6058867109a2204431889b10fa314444b88ed18e224044748d7d11fa364c63a8d8f1b4e2e5c7978d3319b233445e180510092195c4958f370f8a312c6ce849d0936366c4c68ab517760fec16882cd1db61fcc6e78bff00da019c02f8c0916e6212c42f88791126303c47288fb18f6362c6cc8989134638ec55c865f13523d6462d8b031ea52ae65dc88671102226c62888ed120235f47228bab18162134431887d112e31c447488fd18ea363c6d38d9d1b3626345da8bb11c6e364c5cb8bff1812212c42f88791126303c47288fb18f6362c6cc8989134638ec7608cf31306267455c89b70f5a2fd47308aa717322ff46d28c0715ab2e9c6a24ab58c9236f46e9827f050a35b465484f70bcd3cbe7bf8e43022a19443258c270cd609dc33485c10cc209cc336827903f23da4324839b108616fc5ad8ea31e422e2465388710cc62f2c7888c55195a29ac5f68a7f151630745f78d231a422744451811d14be05fc4ae81770176035c7978ab50cbe26a47688c5b06f62b240288c92956b02ec32a8b4b1216309c33486510b8219843368f69156a0144024812b17aa319c56a8b731e672b5c7b04ab58c92194440d8c9305a22ad2797ce431efe035c05d81150ca2192c613866b04ee19a42e0866104e619b413c81f91ed219241cd88430b7e2d6c7518f211712114465388711e2231546568a6b17da29fc5458c1d17de348c69086630a6e2744451811d14be05fc4ae817710362eec6de8f2f0cbe26a45e88ed11eb2316c2e5837715920cac0288f329e5f2eec05d86510c920e6c42185bf16b63a8c7908b890cd2114447b866d0cc614dc5e586551d3a2d2c4858a170b82274433088a31d3e309c52f8ec1156a2f0c02880490256022473d8dd30f8a2f5463387f3051230ec56a8f3f1c0a2dcc4d58b45171e14047974ab58cd2114447b88a30ca216fc5ad8ea31d3a19241cd88431772219c440889b18a223b44808d7d1d3e3c847228bab18162134431887d112e31c447488fd18ea363c6d385c10cc23b044c586631b7a2ed45d88e371b262e5c5c48537142e3c9c4e8866d184e297c717865712563cdc5b68d9d093a126c2428d9b0fe6261c5ff89a3181238ec425885f10f2224c60788e511f631ec6c58d9913063d0c4d58ed11eb20cac7994ca78cd609dc22b8668959701346364e438c9e192c335827708ae)))) (q (q (ReplayFast.packedGroup 6 0x360662d8e9f1b0134f674f8d3c9807300c5f34c79980631e26d5ce9f1b552fde74f8bf699f73a7c67d4d1f9d3e347a553ce9f154d391674f8e44980b316c6024d3b9d3e34ea639cc731815394674f8e50974b35945d24d859aca3612603cc5b180d34e678f8d3897e735945f94d839d3e316c6c14c6f9d3e316c6374f3f98b6212a7afcc5b10992ee65dc886895972b2c3294ac195d62b045bb4bb5961a2d2e5a98b749d772f0c1838c6c969337045a48e010a5e3aea58fc3a9017e19225d5c5a31791307e3268d4d1c192f0632880371781399e1e383bb0ce1351e5dd82d51a8e324a72bcb0f1889348622b864a97f319346ea86d11bad2ede4df84dd137935e65e1843d1e5136e60938db90cad300e5dc8c0310e221bc6bc88550d4a215a639ce9f18e61fcc3f88bb717f13cf64e78f3d13a1359650a8d650cbe285c6908e570cc5348650a8e33142d359650a8d65142d3c7e5308c2714bd2ee65dc8c5b98b6192478f864f108602fc4204c5b98b6194442183a910813c7e4208f1f1085316e4208c8110853a7e325872d0e563a7c15f864e9af3219c6bc4bf99ca22fe2760cec118b6197a691ca6b199a29fc3348f7f1a1619ac54585bf0db2307413c827302f605dc331866d17de25745f68d231a42399c60f864b0cc62eac68585c10cc2168432f8ec10b46193c74f89ab10e2174462785bf0b762de45c48ea30cda33347bf866b03fa27446138a5f0db2206c22884490c1a2c7c47b86551216383c6568b4b02c63a742af85610aba315432b892b0482090c6258bb51dda1fcc7af8bc3009a012409887c50c922104703839b1e4230d479f8b170802228a5dacbb50b82198476086631e4e27446138a5f06ca0ffc1fa84650fe6228c42187d918e62ec45dc8e51181638dc4338bff109a36244408c0910c636a444d884b10fa314442f889711da21e46388901112623a46be8c0f1d6d38e61568670983f3dfc68586d90b7e19a4666866b04e609e43318e670cda192c29b8bcb0caa058c32b8c4b125605ac0b48b4b12162eac61381fd183e16ec5bc8b891d4629ac5f68a7f151630745f78d231a423c0c793817b12ba28fc0bb85c113a2198452f881b08a2115c47b864f10e23a7c74e8bb51c723bb43f98c73181635ec4338881113631e471b8d891ebe2f0c028804d00921f14324839b1e42210c722884d17fe218c604887d1096225c42f8c1510f223b44498901182635f44748d4311fa369c63a8b971b3a366c4c68ecf1776100416482cd1b9e228c7758c0f11ca23ec63d8d8b1b3226244d18e3b16a22dd45a08b3f1c0a25fc4c18b23195a187c62a8bd10482197c4d58f429647210c3248f211d3a3a7c49586570cda206c7018b23164e0d0c03680671a922dcc61a82bb055a197c6548ab9191e2dfa5a8cb5116a62c8a767cd0b0b7e16ec5bc8f7f0db219ac2e086610cae198c6258eed1ebe0134324839b171207f46138b6d007602c46e78f791dd63b3c73e82bb1752197c7298af31aa13b3e7678b5116e93bae32b83471dd53d7e0fe8f1d1ebe324c5b680330736192271cc8710c9e3a745da8e9f12562d2c3318bab0b7e16ec5bc8b891d463c9c33685c113a219843358c2714be206c1b283fb07fe0fd43f988a3108631cc5d88bb9181638dc433884d1b122204431889b10fa314444b88ed18e224044748d7d11fa350c63a8da71b3a2e5c6cd898d1c722f0c02687c50c923c847228bff1812212c42f88791126303c47288fb18f6362c6cc8989134638ec55a8b3f1cfa25fc15d89830cbe26ac7a18c6b848231aa55ac92b07fe228c2df8ea307ea210c5dc88671102226c62888ed120235f46a18da710360d943f98c7318162134431887d112e31c447488fd18ea36746cd898d176a2ec471b8d89172e16ec5bc86491e4239145ff8c091096217c43c8893181e239447d8c7b1b1636644c489a31c760fec32b8c4b0cc62eac3368f031e4e28fc33581fd0b8227443308c2714be1b6455a87d71b9e33ec5fe8c07174e35146d28b99130a267c4db8bf51652197c4d48c5b197e3d4c1448e5b137d38e61fa83fb06ca193c2df8657189624ac3318bab0b762de45c4866d1e063c9c51f866b03fa17044e88661184e297c36c881b1b96324c0198649156a39f461a82bb0cbe26ac71c4ab58c92195c7678b5108be11945ba8d31051237d41948dd29d9f19b43318ecf188a33942ea85cb186e0ddc195832f15693bb62a685511dd9307e33686690cd615742fe8c1f189a38c47b24e678cda2d6c2e385fb19722b0e2b58e0e9df73bec32b4c1f8cd214a46634ef18bfa2dd273ecb43167e340a767c657068e3b3a5b3c6570cda2d9c67c4f1d97763c72685c64b184e297c3288d0b114a3dfc60e8a6b0cd609e413982771516198c51f866d17de19a453f8f2717da348c6908e7d022a02c47b98f0f1bc2379433089cf0c9200b401484e50b7216f472c8cf50aa6153c2a587f31de221c47048c1f0ba2164c2d08b7913561f147908ac29d1b2f0c7468e7a95872b0c74f866d1e062eac40d845508a21124306895d1bbe23dc32a8ccd02d6058c0a18e9d1c1e33cc32b892b0f5a31147568f7d11162eb260fc651022a02c478786491ee6198467a82770cd239646f089cf04f2198c29b82730cda3c0c5d58f27147e297c4528bcb0caa033474e8029005a2eec32480b1022a) (q (ReplayFast.packedGroup 6 0x23ec6d28da31b3e36845cc8983173639544cf89b3136e27245fa8fc29f8f11043274fc58cd60ffc7b984410c9d3f0e3318a3f1e062c8a7e0c9991f7f26b4591cfaf16453ef632c81151bbd33d675f8ea30ca13d2e6398ca71a4a34ac7d7886310fa225c63888e911fa31d45fb8bff1812217c43c8893181e239447d8c7b1b22366c4c38657125a3a5c6c58dab1b322ff44c18c07133e2e9c4d88d45139236945c28b99173626b4591c9c516452cae02887c51b56306e6868f2f0ca9354e7498f231ae6354c6364c0398e631e45dc8d251a563ebc44d8c5111da240471a8d7f1b5221c4432887d112e31c447488fd1b2a350c6d3898b1c7e301443c8893181e239447d8d971b3a366c4c389a3136a193c6838d8b1b32260c4cf89b113922e1460189991e7a26b460d4d079a4a341a7afc65908aa192a601cc73177231e47d78d2b1a4a38dc44d8c5111da24046bf8da91c7a21c4432887d112e31c447488fd1b2a350c6d3898b134226d45fa864f180a21e44498c0f11ca23ec6cb8d9d1b36261c4ce89b113922f146c289f3181a27144d68999130636646c58d0798f6368c4848d451d3a301c5d34e119c22197a63ccbb918f2341c32b8c031e262292683cbb918f2300c75f88a2977331cc5dc88631a0e19547af8e9d10dd341e6398bb910c63d7c68388709a4b349459586529a5734ac32f8f4b19ea198263cc89b18f13eee32482bb0962340a5ecc6630aba2f627dcc3b5186a381a639cc73194f2074623881a99eb33d465386489d7b3af43244fb78696195a7dac8a31d7e224a7a6c9a3136a26dc4d48f4d1339354e0288d529d3f12cc74f4b4b8ca6047c67b4c198ca2309c1178be905aa198260dc9c31382306c60c8b4a9f67195c3298cd91f02359c66b8d7304ce327a7d8c3a717d13ebe4f78ca313d93eb610e8fa89f5704ec7d08bd6999333243264fa98a02197a7d3c64d013601746e74ae995d232ca6a8cd510d8a39ba6a8ce1f17d22d946254c81990235443284fa584f23adc3314fa3933230344d989c29d8f195c4958f131d8d3b0e32685531d853e8611e866908a2192a7cfce731bfd3e7630c8e169f37120c60f4f999ce630da7cbcf8b0cbd3e5604f8ea90cc6154c611c663188e308c7c9c4fd1b813aa604f8ea90c953e46331863b1d4d358e0b181651ac619527c7cd471e013e362e08d0a9f17193c6698e089f1319546608bd5190e05c402b866e9cc3193c00d8e609f0f312c70f4f858caa110c3254f838036197a761c2d91bad2fb62e38c8b1cea16642f24bef8cda2fbc5f68ec29f03194c08f8e2f16ff359c6a94e339c6614ec3314f618cc22bac5798f6098cb31945bf864c99c333843314ecd97763b327b6cdbf0cc12cb659686709d9b31940458dd698a726ac7a689a89edf092c0f28ddc99db33b432a8d2719a6319a593cb2719253d8e32782bb057a197c730c21d1c0d2eb60298bac988f311c3254b0384ae098472e4b3188422cc26acc6571896353471386e31c31351e1688d469b5b17245804f658cda32a4338855f1c1d396e13c866a965316842f24ab596fe3dfa7a9cd2b1ea52da65b486569e6f02e479b4f0b81623c2a5dccbb911053d7e5dc888098e731cc7af4d518752192406383a50ca52dfe0fe866a988f0e1c62386589dbb0be476e4f6b9ed61942558c25f15613ac6758864e9a8f351c3264f5b8ba63d6a77ec0b11df93ace24a8eb299fb184467e4e6f9cde19427b8ce311ee13dd67ba86529d1b01347464e7f9cfe194a7aacf550ca535ee6bd866898d708cc6354e099c12193a77fc4211dfd3c8679086489ceb16f473a4e55935a26bc72a89aa9a573d2c695866095c3034410b8c6095772aec5708de0957319341bd8dd6965723746dc88de9d0f3a1c32a4e81809a3a0272ac9a91e9a395255bcab716553a0632482bb1d012c9e5dd803b17d12c7e58f8cd8969727cc6c24e81809a192416a8e8096d32da46268c4b0bfa2d2a5dfc063177d2c8e60d8d8513e6303460c8f3d138130b607c8c2c96a32fa4353840e9697385c58a8b4a99d733ac3264dbf8c9202e4019801b031201346df4ea58c9a0de47524d799c6235e2775c87910f621bc74e8c069d9f32243364b9788ae192a6f5cdbb15f237aa6bdc6dd1c0939c633686391ce13ade29b864a9e7f2eec01d803317d20e9c3244cc58fb21f5c7a08cc50cad30b67518f4318592b566c58d9f125a36947898ad498bf1f6462f87d69813302479f4e9f831e19225f9c85f10f13c4e44583cb11113d266a18d8f125a31d47a48f129b0b27d46c28bf31d3d2ec6326837b1d493c9e17f8b74981714a42978b7497cf14f43254bdf8cbe19840c58bde9d83192c17b828f161e3732565c65301722b2a7a5cf4b1d8219225d6c04b16e53a7e5208d389dcb215c77288549a4b237446f8d250852195a7a1c88b11122d261e580fb0cad3c167828668961b2c345838dcc96df2da45b78ce49d37265426389929eaf09e47ab4d2786220c7c6938e9a9eaf14043314f319e621922769ce2f0cad3bbe63b864d1dde3b4c2a88bf89bb3198c6ec8f571691328e65185070cc52b0622b864e9bc7378c5608de09e3f194c0608aca9acb359478f8f429ccb3c7c6b28e649ea7359478f8f529e8b3c7c6b28f449d733c7c6b28eb898b7316c6b28e9f1e3e2eb26c3cd651b0d34fe74f8c5b1a7d) (ReplayFast.packedGroup 6 0x31e432c866b04ee19a4139866d0c72192c13c86631ae2242c4958d891b5221c432786551d3a3f4c43e8fe11ad6195c7898897182a3f744808d7d1a86369c7ec8bc30ca63b4c63283611992228c6388fdf11fa31d46ce8d9b1fb6268c71d87f3168630747818a3f14d629fc1218a8b20063c345f78e5117fe1f146538dab10be2ff443c8c071ffd33263278653016233245eb4f0d9efa3c32664ccc919d22f6c74586609da7192c80b86590cd609dc33482730cda18e480a864f1f4a09e47698acb0c920bdc181832b159d3b4e80b86590cd609dc13986690cda18e432582791f4a09b4135832b1da540664958fd310fa3f8432b8f13112e30547ee89011afa350c6d38fd91fae329c42f88791126304c7ef88fd18ea36746cd8fdb134626d463c8d891b5238fc3318f03147e34946cc8fe5133e3fdc4d88b99139236945c28fc31a8a26b45d38999180e3c8c80c8bfc97b7193c32c81151f7a408e09e8e089da7198c80f8dfd1b82197c2ad8d551da619227cfc5011f3d35ae80b86590cd609dc33482730cda18e480a86531786193c7d282790cc619440588f29022a09ac6b58f0f0cc2192427e90231686192c17b832b17b5408e33686390cc637fc2ad855d1a62192a810cff51ac9407e80f86629da7198c17b83031a6214ac5674eff8cb2194c08f816317ae377c6408efea02f4054329864f1786405c325866b04ee09c435f866d1e5238a4807865119ba10746a0844308fa3b4c32a4d418d9a3872584cb091a81407e29a8ce09e5b19844e88f2d1f4540762ca85e6a0372ffc6534daf8cde33046d74b0b9de63e8a76ec35b1db93f5e5fb8fd6960f2c1c5858e269a53197c4958fd310fa3f8432b8f13112e30547ee89011afa350c6d38fd917ee2ffc653885f10f2224c6098fdf11fa31d46ce8d9b1fb63d3463c8d891b5226a471f8d251b323f944cf8ff713622e644e48da5170a35145d38c0717fa36ac3ec87d706920d0c6944edd86c230f476e50199f9236aa80bc66908aa192a7b6cf6d0cbd4056365864aa0272ff4683501199f62ff2807c66b0c8a19a413b82750cb2191c331500d9fde23ea7a8c25f1ea131863168c3698ff193c63f86a318c1321e11b823119a538065548c0f1fce23ec63d8d9115aa366c7004c7d98fa1aa46434faf933a271c4d88bc5138630347d74d11988a3442593c1f9164d2f665ec8c36a0172ff45cc8c071caa36927ebcbff18021fcc7a08daa981b30347eb4ec797fa301a7d6cfad1d8d402635f8c54a00f393c2ab50059b223f02801c7ad1a4e1eba800c88b01de22227ffcd251ff32e9c6cc8d451fca36944cf8b991ff13ff633185371f2138067ed8d99133a3f944d88999139226b47e14bdb8cc631147538bdb1c013fee7f38c0f1822228c75f8ba697e736645ff8d25194e2fca7fcc9b71fef2e6c4d98d2b1fe727247f94ff590be3f9443c8d251b313fce5c28b229e1b1f5c7e48fb71e193f8e7db8b74982f305c7f14ff19b3a3f066cd8fda9d5b222c75688889a53197c4d48d291f8132566078d991fce32527e4c7d9177e1f5a7e0c9b11f81341e438864f1126303c7f388fb1b2e341c6ce8d8b1b3636647ed8fe51f913fbe6078fe69c6f36746c58d9b1b323f6c71b4c2d911630b44444fed8f5a0c7c3d74feb9b163fa66cc8fe49c6f3f947d14d859f6e1f5a604caa9181e3f9c47d8c7b1b22366c7ed8fa31fca36646c58d9f1256369475f8e55974e3512763cc4f0bc934966928ec69a5734ac72a4ca7994e30227d7cfaf1b092b566928ad49acb3ebc6b24e659f5e39927a9cd251f5e3d4a75ccfaf1d71316e6538d2b1f5e316a69fcca71a7d36066538d809a77329c69d4bfd994e2ff26c6cd2b1b192e967d78ba4973734ac5cd4d83994e360a6d4cd2b1b5131be6538d2518dd35166928d4498f331e46928e369c6b349463c8e349fcf34944724fe59a56260a7f1cfaf13e12ee65dc889a98e731cc4324fe1977222727efcd2511d13f7669288ec9fb734ac4c34fd99a56262a7ebcfaf13e53f567d789f49fa731cc4314fd194d62fba7e7c995099a264a7dfc9b1133227247df4fb78fb23a5c7db4fcd84e619b25edc52b17b53f2e13982770cda19a431e8c450a6e37fa7e4c9a31c763e8a6d0c09f1d52308a79dcf3b0cc53ce613b8d709ebf198c31e8ea69e7718f479d4cbb83f232ea772c3a707362de27d1cfaf1346267c4db89c7178a2e146c28e6513e6314c7d14fc58ca202c46194bd599a6398a7e3cfc70db6194a7e3cfc717aa193a5bfcb7f18512f56229864a996f16fc65b4fc78cd607e47e38c55047a19a422a864a9cc7398c5ea4fc79f8e3f143358f7308fa195c33584871dca19a4134826104be047c6688f811ebe35cc128816318493b96335826104be047c11e8cd11f0209dc05680bb04963d7c7958cd31bba2b446434fc78886192a7e2c66b03f219544848fc50ca2228c2e085bf0b7611f4245848707c6274432b892d11163f1c77284450cd13b9663c8c731772329c6928d2b11ee226c62888ed120235f46a18ee510c61fcc74b8e5117fe302442f887f112e31c447488fd18ea36745cf898b1c6e36246c68a8b0cd608f462a827704e209d45658cad1aba256c535866d0cc6366c31f8987183a3ce44d18f211c76110c22084450f8e21c45408cfb10f22fbc5fe8893180e303c5d388e51a8a))) (q (q (ReplayFast.packedGroup 6 0x3eb47e9887d1fc231447ee89011afa364c6d48ccf1a82122c23e87f30cae24b45458e971c5e047c6688d431fa2394402880490f8a369c5ff8fd9194e217c43c889918e23f7c47e8c751b3a366c7ed89a31c763a0465889ab136a3dbc5b98cd704c237bc64f817118fa07c48124c7d9216228c32a8e9d1fa621f474b8e5117fe329c42f8879113231c47ef88fd18ea02ec056804900a219243288d7319a62e4c1248e9318fa26744d889c9170a38046038bfd1b5633ec3d7900317d60ca402c8aad17ba2ebc07f80fd07c235dc25d8e7a996319243318535057632c47e785011a6217242f28c3709a6158473d8d49059a2c82740c8a31fa621f47f08c511fba240463c8d7d1b2636a44968d431b4e3f6432b8e971ca22ffc653885f10f222646388fdf11fa31d46ce8d9b1fb6268c71d80511e06194432f89a91d0232c47e78f4d0cc227442e38ea31ea63d2c7798f2e999f194c667849119ba3acc5634dcb8c96115432c4bd58c96196422a86689ad3195468d8d6915d62f52714c6550cae38a46498dcb0482090c1348bbb19ae346c7118fb71cc540965758c5498af35dc68d4fcf8a02166c2f24d31991632c27dbc0fb19a533261368acb0c913f1e80a86510c963f1c6644ac78caa3ecc1258ca115a23772759c4951d6619527e3cc270cb219ac35f85c10cc207e461086532012114c22a84430c9e19545818d4108fa3f1c32b825f04c233447c080d701c235cc1258d1d15a231f2581c6550ca6333c66e8b031cbe33645bf80bb17a9308622586589993192c32c84550cd12d0e4968c79177231447ee89011afe36a432b8e971ca22ffc6538c7310be21fc44b8c711fbe23f46ca8d431b4e3f6471f89d110f2224c6078fe711f6365c6ce8d9b1fb6268c4da8bf50cc231ec7a58d8b1e5e366477989c71d712f661348d689d6709240688eb29d6b16842808cbca03b140480e50158cda4054138866a9d17194470f86c51c4939ae18b8e6aa02b196433484550c952d1e5a3901504ee19aa76ecccd1bbd4056325901508ae19a27d2cf910cc13fe632b892b1d5a362c7fc4b478c96405422986589ad7350c6d34d79850e0a043384c959fca224c64a500da01a31ea805cdab20153b4e7f388faa02f194c061824118d940565e19015202e196433582770c963b4c7188d791c5e2f2c32a4d79a02e1964325866b04ee35e45e586549af3405c32c864f0cd6192c13b86691d3a35e4224890a9af3405c4ae892b202a23dc63c86530cb2193c7698d79114635ac32b8f13177231447ee89011afe36a44388fd310fa225c6388fdf11fa36546a18da71fb2192c5a3866b04f209dc33482730cda2f0c7d286391c622b2c3248edd0fe63a2c5358a7f183a2a2c5f787c51612329c42f88791126303c7f388fb1b2e36746cd8fdb134638ec17b8eb518da02ec056832b1a4a2f647fe8d991eae19844e88fe51356359275ac2790cc609cc3368f0304ee19a431c8a3f0cbe14042d08bd91c5a32f419083831216172c3d78d289d17405480b86590c9e3b4c7188acb0c9219ac13c8b4704e619b432582f704ee19a431c8fa506562b3a769c64b1ad6405c32c866b04ee19a4139866d0c72307480a86531786193c7d2827914d629fc4ae88f718f221c46b8865512163a747ba8fd310fa3f847698e97198638bc08f8e51114609b4120824317ae314454580b91fba2fbc32489011dba0bdc1818d7d0fe63a2c8018d9317fe197c4d58da9194e217c43c889918e23f7c7a488fd1b4e31d47ec8e3f1d6a311c7fe87c50cc227446d58bfd180e2aa46078fe711f631ec56a8d911b32366c7f28fdb1ac93ad632c865502c6047c6ef8eb501ae398a769c8710c9e405c32c866b04ee19a4139866d0c72192c13c8d710caa3a747e9887d1fc240543298bc31eea242c6b58c1d1f4a29ac53f895d11ee31e432b892b1e26362444b8da9182a3f744808d7d1a86369c7ec8ed316860d843f98cc9188e1f147ff865f1356308471f8f2918da2b2c45180bb0c9231c417b8fdf1ffa23f433089d118ea36746cd8fdb15162fbc6b28fe51b32349443c885f194e2c265ff8fd71ca21ebc7f68bb50fb1308680b86590f8a02740be809b188e2574485901511ee21c432786551d3a3f4c43e8fe11ad63c4c44b8c151fba24046be8d431b4e3f6463c8d891b52192c33582770cd209cc3368639183a09e43318f030ca63e9451f8a6b14fe090c54590031e1a2fbc7eb8dab194e2ff442f8c0710f22aa45d38c1318223f7c7f388fd11f631d463d8d9d1b16366c6cc8fdb1fca268c4cf8e3b136e3fdc5cc8da51a8a31bc45180b11c1203340678f2d1d223d7c6108b089fff19a431c86630a0216847cc4cc99da60d843f98c65202e196433582770cd209cc33686390c9609e46b886551ad6307480a8bc30c9e3e945358a7f12ba21c46e58cc911463ffc3e28a8b17de2b1c19287ae958f24ac33486631ae2242c47b86551d3a3f4c43e8fe10cae3c4c44b8c151fba24046be8d431b4e3f646388fdf11fa31d46ce8d9b1fb6268c565864905ee3a2c4d589b50cbe31e46c48da91c763c0c51f86531fae40646538ac710be21e46928d991fca267c7fb89b1173227246d28b851f8635144d68ba71332301c6a98bfd172a36ac5538fb71e4234c46638fcf18ad3a2e33486390cc614041958bd89fff405c4ae901511ee) (ReplayFast.packedGroup 6 0x3b7475a89ab0cbe29fc2248b190ca93b76331866d09ee157c2f68c370c12311c76e8e0e963319447188acb0c92195c6a8841d12ba23dc451841b10e23a744858c4b1c420b443f982c9083e10643368c1d163201443e28e6920322a2c7e84e698f5a1ebc18a8e68963319447188acb0c92195c6a8841d12ba24ac47b88a31d46106c4388e9d1fa621f444b8c711fbe23f463a8d9d1b363f6c5dc8c511fba240463c8d7f1b5236546a18da71fb238fc6258e2105aa198463589d1083e10643368c1d1ee23dd43e28b191fae329c42f88791a4a36647f28d6515163f4258cc7ad0f5e0c6458c4ba39aa63c7480a8bd51e7a38c456586490c9609e4331853704e619b453f8651201e30745a385c90b963a3c5d18b910b3217bc5b18bcb151619544858fd1164e3e040b1811f1c5e359c7128b31083a107c2ed8ddf1eee311c03f8073186e315464f81610ab62bac5778ced059238e46e64e258caa19447128bc90cc207e462a8c191ad2334c1e58e6319ae0582593d01504e619b432886491d1e172c2e488f70c9609e433185371e0628fc451900f168e195c4958f13164e107420f841b0bb625747bb8aef05a20b243f98671055a352457e828115f609f44ca84d917d61ebc62289ab1c8a30dc5ff8c47194e351c60180510f8a3c3469e4aef8c9219447108d03055a399a7bbc6630ac20ddc61b4b279d3a192447b90150c9609e433182730cda228c328900f17d2324c5e482d10cbe26ac33089d10fe62c9c02887c520062c2622a845712ba21c480c4b278ca22fa416887f3202a324c4d5865f11ee31e44958d891146195c7898bb918a23f744808d7d1a86363474e8fd30c9609e4331853704e619b48078b271eea311c0c087c512ba369c7ec8e3f1612329c42f8b9790fe225c6388fdf11fa31d46ce8d9b1fb635947f28d991a4a21e45cb887096133f5c58487ad0f5e0c445674ba38cda38c4565864911ee198c29b8c8b1e422e8c22486511c622b2c3248e8f0cc619547c08163023e38bc62b8b31083a176c6ef8c4700fe01cc0408dc1186e327c5a0855b18962f8c71085f905aa401a62bc6511c4a39bc62b4ba3914619447518bb918a23f744808e450cda322c7478c790cc614dc7818a3f14fe307432b892b18962e8c6bf8e21083a106c2ed82d105aa25744388bcb0fe619844e88da90caa242c5ff8e9d1afa329c7e98d4310be21f46d38879112e3f644498d2518e2303c6cc8fdf1fce3f9447e88fb18ea31ec6ce8d9b1fb6268c71d8f771a6a2a2c7e84d3593463e8c7fc8ef3180e34d45fe4f779ee2351c6238c370c5a188c7bb4d539e3a40545ea8f3d1c622b2c324864b04f2198c139866d14fe228c328900f183a2d1c61386d916c2170454586611fa207e462a8cad1aa62d6c5c985c70bf632e422a845708923ad46738ca30a0a13dc4ae865512163e0432f89ab0ac215ac74e865718d63dfc0be87c515de320479b4aef90e223dc6368f8b00a2020412e8c1b0fe6406279bc6511ae63cdc57782ad1b92399c77c4d53a02a19447188c270b8219840fc8c55195a403c60e827314fe2a2c7e889d10b762d8436c8f1d17aa3cf4565864911ee31e432582790cc614dc3368f03147e228c5a38cb71d463b947908bb91c8a31447ee89011aa62f2c32a890b08aa115c74e8d7d12ba21c47e98d931b5221f444b8c711fbe3d2447e8da718ea3f647c0865712562db46ce82d11b361fcc7ed8bff1346329c71d885f10f2224c6928c0f1b323f9c7f288fb1f4631ec7798ff9180e2ff469a8f7118c23ddc75a8cbd093a392427b8c209a6b01443e28c1b154d31862ea865716c219447b88ab51eee311c6304f818caa058c130825f1562047c7c08d7304a230926a9c8f7114619445b08ea3177231447ee8901202a38c45658cb71e4239145c485bb0c923b9461385c10cc207e462a8cad13a21b6463c82730cda09e43318f03147e192c8078b470b46168430485d110e2197c4d58ce719f231ac2b0855f1c92308432b892d1d2e098412f8d7f1a2a354c7e9887d112e31c47ef88fd1b2a350c6c68e3d1a6a014459587c51836300469d8ca7180625746ae8b029a6b23dc5dc8c511fba24047e9887d112e31c47ef88fd1b2a350c722866d1c5e34d432a890912ba343463a8da71a3e36747ec8c011b36329c7ed885f1aca325643c8c94984319243288b6d09360b3416486711ada372e1568d489c9338c47244f3d88a2192a620cc411e792c663288657189638841648671093a2c647134bd58c9611443294f3d85923882778c6630cda31145678ce7169e3bc2680c66d0932340278ec64b08ae193a649d00f1eae2ca2664cbbb1a8e33246494d6b9ad63f627b6d01504f2198c139866d0ca2403c2f285eb17923d5c7478f6c956b194455a8f7f0db216fc78e8b6c97bf4054139866d04f209dc328900f1eae3ffc739835d1bfd3bd633485931de939265a28e4917bd4056328900f0cb2107480a4def9bde2d0c03d87f2970b38045facbf5170a3cf44e34b0b8cc227445854f7b9a4e373258acb151ef60f6c6e94ee99dd2192280ac651202a192c5ea8dcb190219ac32c86bf1842110c3298cd90caa337408f8e771a81372e3358dcb15022f543258fc7202a30744ad8659114619445a3827104ea1afc3318a3f070a308432988f718f2114c221864f10e219544858e9d1596)) (q (ReplayFast.packedGroup 6 0x115c438887d12163bd479e88f718f22f5453f88a30ca2307461386d90b7617042df8cb7151619844e88ea317123f445dc8c511fba24046be8d931eb63ad432f89ab1b7e31ac7728ab5009a01443e28f211c8a225c6388fdf1e9223f46c68c751f1e09a40978f010fe62ffc653885f10f2224c6078fe711f631ec6c88b9f1fb238fc808845512b93c06328808100f60b446918b6d193d40464518fd310fa225c6388fdf11fa31d4722865117fe329c42f88791126303c7f388fb18f636446cd8fdb1aca3f946cc8d2515aa3a5c8088c069f1f19846df81f90caa3a7448588f71146194462a8f810cae2db422a8bbb05a225743f990191e663cba55ac651201e192c80a82790cc614dc139866d1aa63bd42dd8bd51e3a17043308f5b1d6a197c6df8ee518d626ac0fc8c1d14fe2a2c7e885bf0db2309c6b886551d3a242c79e88f711462ad412182691f1e311c04d809d030205e43e2895d1e022eec16882cd172e370c3f98ca30bba37247028ad9155e115c61d8c1b10e22adc80c8b73023e2f4c7c481ad19a52e5e325901504f2198c29b82730cda403c61b855f172d3e3e3288d231f1d2e5e80a86510db2403c2f385a310e2313c325827904e619b433185371eee09a412185bb0b82198475a865f1b7e3b944d585bf1d4632dc32a8e9d12163c0c51f88a3168e2e5c1dc8ddb05a2351c3f98c4702fa06040bc8dc10f8a25745a1849b17062c840698e091d4202e40968dcd1a92319c59f8d26972f194480a85bb0b8219846df8ee518d607e42df86d90caa3a744858b9702c6047c7808bbb05a2351c6e18fa702fa02740328cd71cc6334c66081cb15d92e5e32890150b763b942df86d90c9609e4139866d1146195c5b682d105921fcc73487c516112ad632890150b7617043308dbf1dca31ac47b88a30b7e3a8c5dc8c511fba240463c8d7d1b2632dc5c489d10db23a747e9827904e619b48078acb1c5e3c8432b892b1c8a2db455a8d4305a206046c687f312ba2ffc6d38ca71fb2217c71f8b969eb7194480a85c10cc207e4807864b04f2198c29b82730cda354c77a8cb7171216fc2dd86d9184e35c432a8f3d1e3a2f545a385d10baa17242e58e051ce63ddc22a8c3b0c3e3d6c3148c37188e0e0c1bd832f1a4633ac6ef864902363b946b68b171a922eec6a38b3f1b9e01445b4805d00ca335c08f8bd31982328461280df01ae03745698ad119a238441208e9f16ee06b46554d539e7a3c7480a8bd50c9609e433182730cda29fc328900f1c62354c5d18b571726164c61585c70bf6115422b8449197a2cc420c841f1d6a195465184fd0cbe19840fc8c6b1dba320458f8c6d1c123e2c09e822f1bbe026c04e807d1b9206b40d98cc09dbb192c22486551d3a1944807901504f2198c75a865f09fa328c139853708aa3b747188acb0cda2dec0288b190cae36bc5774b198cc207e432a8f8102c6047c6688ddf1ae601cc03e8d519ec20582577d01504f2198c27e8651201e3ad432488f70c962d1c32b8aef0f8a1944807901504f2198c75a89ab0cbe192c224890b04e619b44518c1d05a20b243f98e6916122a2c7e84b7ba02a38c456582790cc609cc336900f1c5e31b432b8d7316f636be24e85611c1d2dee7188e2f0cae197c324864b168e2bb4577ce4915dd2bb6330822f03f240543288bbb05a20b246a38dc31ec23724338809b013a05e45578aed035a2dec6d74ba39aa63c7480a8bd51e7a38c4565864911ee192c13c86630a6e09cc3368a7f0ca2403c60e8b4717463ad432f89ab1aa22e445b285990bde2d8c5e585eb197a2a2c32a890b1662107420c841f083613dc27e8fd11d3a21c433081f9163201443e2900317023e040b1811f19a231546ef80ad045e311c6b98cd31ca62b947508f7a97032574328900f202a09e43318eb51356197c324864b0a6e09cc33688a3168e195c80c87f306f602041688c3d1bbe379c5778ccd0ac20cd47078b810bfa34ba58cc95d11ee228c4388e9d1fa621f47f08c511fba240463c8d7d1b2636a44e88661159619243288e2f1eea195c4958f131a86225c6d38c711fb23f7c71f88fd18ea36746cd8fdb1aca3f946cc8d2510f2217c65387c51fae1eb43d78e69062a0b245774d519e7a38c43258d511632320466884490ca92af65458fd09633192c58c84490ca92c666a88e971ca23cf447b88a30ca23a8c5dc8c511fba2404807901504f2198c5d18eb51356354c7188c791e3a2f54325853704e629fc74e81631c5e3f4c58c8b31083a106420f841b1bbe257476e887100fe01cc040807d10fa1fcc44b8bff18e2329c7ef885f11fa21e46ca88931b26303c6d48fe711f6365c6c78da71fb238fc2248e9d1d2e39445ff8ca710be21e480a8e3119a2047c3e281631356197c565864911ee192c13c82730cda228c328900f183a242c7c08c7b02c2327c6c883cb1b3638847ed82c905aa268c7348f61136a36ac6b98bf517fa3a4c6038e0115163f4258cc6130bd53546328900f202a09e43318ba31d6a197c6a98f1d17aa3cf47188acb0c92192c29b82730cda195c6258d511662107420d8b1919023b9466c8e09172a18646dc8abd1a02380c70c8e530caa33347dc8f8b1bbe31ac6238661161a36842a78ffc9633403c80a827304f2192c33185371e3a2f546a98ba30ca23cf47188acb0c92195c6a88b31083a) (ReplayFast.packedGroup 6 0x307453f8e8b15163f4413682690486090463c8d931b52107c20c8b311eb63c0c51f8b4718822c7c0268131025e1f145b48fff15f6197c4d584fd1c123e2c71f866113a203245ca8b791e4240443f9808905a23d847108c4b1bdd2da65ea864b202a09e433185371e3a3cf46a982730cda115c4388f5b176a3a2c120824304d209b48078c1d14fe2a2c7e88b1f0f8a04c40268ef51882194420e895d166235c432a8e9d121623dc4518b47188e0dec6ef87f302c62da475a865f1356382480c81430f592c7e807901504e619b477a8c410ca210744ae864b04f2198c6b8890b11ee228c32a8e9d1fa621f47f08c511fba24046be8ea3112e31c47a48da71fb231e46c98da9083e10645988b471eea2c7c0b1811f19de377c05c87c5188e3ffc32f89ab1c7e2bec27e85e30cc227447028c3b17a6334c5ca8b791e4240443f9807701063542620cc410ca12d4e2ec85db1f312c7e3318d7112163bd445186510cae312c71082d10592351c3f98c471ffe1f1432f89ab203239a427b855f186d3a2e80a8651176a10745988f5b0c9609cc33682790cc614dc6a98457201e35c448586551e7a3c745ea8a7f159619247458b910b3235bc1d38e05198e197c4d58de9189230ec25f84bb163e2d4c0b1811f184a2c625a9c64b00a2400c3e2866103f2274480a8acb11ee228c74e8fd310e221f47f08c511fba240463c8d7d1b26194420e895d1b522cc413c82730cda403c60e8b470cae24ac7898fd71a86225c6538da718e2217c7ec8fdf10f238fc47e8d2518ea36646ce8fe51b363f6c5a98cbd19463b6c66c80ad1aca2a2c7e84edb8256408c7c58ddf00fa2ba258ac66103f227444388e9d17762c545748abd815a3e2a5a9c66d183a2d4c66c80ad1aca2af258fc9d10cc24054139866d198e403c7028acb11ee228c32582790cc635c432a8e9d1fa621c443e8fe118a23f744808c79121635f46c98651083a25746d4841f083229fc60e8b471eea38bc614865712563c4c6a188971b4e31c47ec8fdf1c7e23f463a8d9d1b363f6c5a98cbd09ee1f1458a8e21078e39a47eb8ca710be21e46928d991fca35945458fd0962b228c7e9887d1fc231447ee890118f235f46c98da91c7e192480a82730cda09e4328900f183a0b4414887f31742404455e4b538bb6187c31386291db230dc6ff832f16a62c545ba4e8b9e3a40545ea8f3d159619243288bb5083a2cc432582730cda09e433185371aa6115c8078d710caa3bd45a38e6f1d16320458f8ee51d1e31b46688121172a3ad432b865f0c32408c7c58e531db6377c6358fb9188e19846e68e911846153c5aa4e8b8ca2405478e8bd51e7a192c80782790cc609cc3368d531ae214dc77a8e6f159619245da841f083210745988f5b08ae21c432a8b471c420b541648e8b167e058c08f8ddf188e3ffc57d865f0bc62c647028c3b18492cfe5ea864b202a09e433185371e3a3cf46a982730cda115c4388f5b176a3a2c3e280510ca22b2c324900f1ae23bd47378e2105aa19840fc89d105a21fcc1648bbb083a257420f84191662195474e890b11ee29fc4518c1d168e2da475a865f135631ac59f8c4715f613dc734901915163f4259fc6510cc63ad44d5865f11ee228c74e8fd310e221f47f08c511fba240463c8d7d1b2625746d48ea3112e31c47a48da71fb23f7c47e8c75125636746cd8fdb134638ec32b87c500a21fcc565866d183a377c6e78ccd204633640568a8b1fa240648088f2f1e4201b47ce8b78a04704ac8114b698c92107c20c86630a6e19b42e48c8b0bb2176c7028e731eee2bec30f86291bfe35b41978b69167e3522745c651202a2b2c324864b201e09e433182730cda35c477a8e6f1c420b5433089d1059210744ae890b11ee228c32a8e9d1fa621f47f08c511fba24046be8ea3112e31c47a48da71fb23f7c47e8c7518f2364c6d4841f083229fc60e8b471eea38bc6368d470cae24ac05d8c471b3a3ffc3e28d9b0cbe26ac7ed8e3f15f613dc7348fd7194e217c43c8d251b323f946b28a8b1fa12bee32486631eee370461b855f0ce20ab46e68afb061a352459f8c44976b3d6c325900f202a09e433182730cda354c6b886550a6e3bd479e8bd51e3a19445da804d0c923a2c5d98c4b1aee39bc32b8269025e058c68d4bb39eb6403c325901504f2198c29b82730cda354c77a8bd5176a01343248bb30f8a014464989ab0cbe115c4388f1d1ae2195474e890b1e7a23dc53f88a30ca230745c88599074e38142f585e517922fa46f48455187617242e58ca30a0a19845dd82d1097e257473481f90fe62ba46698a8b1fa240645acc11f17a539be32a8c4b1aee195c0b1811f1f02346a5dad0151eb6324c32f864b04e619b413c86630a6e354c22b900f1ae2195477a8f3d17aa3c743288bb504d609a41368e6f16b216642f28bc91aaa19843248f3f1dca3d3c65a4e6fa02a324c32f86511cde320467786571eda313c7c38c81202a194436286491b7e006c3308ccb02fa381a737ce6f0cae058c08f8c56976b3d6c325900f202a09e433182730cda354c6b886550a6e3bd479e8f1d17aa19445a38acb1c5e30a463686490cae36e46408efd17d239bc66485991bd2311c7028cc70bd612ec14a861f0c4e18a46e68c69176a37f27adcf1d0c96403c80a82790cc609cc3368d531ae2195474e8fd30a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c47d8c7b1b222e7c7ec8e3f094a25743e2901097bf194480a85c10cc207e4807864b04f2198c29b82730cda354c77a8cb71e3a0fec1fa8b471eae16845ef8fff1eee311c6758bd49aa7192c6a984510ca52f2e63c88a30ca23a8c5dc8c511fba24046bf8da91ca22ffc6538c7310be21fc44b8c711fbe23f46ca8d431b4e3f644d58e3f10f2224c6078fe711f6365c6ce8d9b1fb6268c4da8bf50cda3c0c63d8d8b1b323f944cf8ff713622e644e48da5179626ac32f866d1e0619247908ba117d6322c5bc828b19aa311475c8ce716e226fa5e5cd45174e301c5fe8cfb8f8a33ea6a9c64b1aa6115c3274d539e3a10ec718864b202a09e433185370ca2403c6a98b9116ca16fc2cc8b63179617ac2f28bc90caa141433081f91ee201446768e230dae195c0b1811f1f0235a66b48c5499db192c6a985ef202a09e4331853704e616645e586551e3a2d9432885bf16c6403c2f585e50a0a2f2433081f91ee201447e789ab0cbe2e4460e8a7f151633b47e84df59146194432b901908fa2572676c65107c2222c36487f30c96195480187c50cc207e474e890b202a10ec7188acb0c9223dc13c86630a6e09cc3368f03147e228c8078b47094a115c3058b0912ba21c40b1811f1f022d0c62a845d08c2119c234822f189a156c2b68c4519da3b046fa4f71a02a10ec7188acb0c9209cc33682790c9619448078b471ee238bc32b84850dae388c5dd82c91a8e370c6238f1919520ab47578dcc9aa7192c6a984490ca9354e80a8f1d087638c4565864904e619b4328900f1aa60fd474786130bd5354e80a8f1d201e09cc32582790cc614dc3368d531856324c6e587c51ada184c2f54b0588ba11a467c4d6da02a09e433184fd0cc207e44e884f70a0a10ec47b88a30ca23a8c5dc8c511fba24044d58e9d1fa638c4565864918f2403c60e827314fe2a2c7e8866d1e0628fc3258b470b96322c7908bcb1c8a242c7378d7d1c46364c36482c91ada1fcc7348b0506ee15845ff8aa71bfa329c5fe8b4110be3bac5f1887f1132224c2fb85f918e2303c7258e4f1fbe3d247f3855711fa363447d8b391b0a2d3c63a8c7b17c2360c4df8d91132a35145cf8e3d1b4a3f647208d9f13422e744da8fdb1f5d35b66b68c8a9e33195c331849d0ac20d0c6fe8f191c362d0418583130c362dd26e5d00f0c2617926b6c5cb0b92192416682d5059235b47248dcb1951354e80a8f1d087638c456586490c9609e4331853704e619b4328900f168e0fec6a9865f1eae0aec75a8cbf19723ddc6de4d53a02a309c7188f1d0ca2170433081f918aa32b41fd8e9d08762b2c32488f7201e30741398a7f15163f4432582790cda228c5a38c6b1aa601443e28e8d19463d5c4d58e491796340c4858f810572195c438847d090a25743f9901920063cbc5a08ad71efe01f46e44e8d8cc231ac65690151c622b2c32582790cc614dc139866d0ca2403c5a38cb91eee3cf45c48bd50cae39240b1811f19a2098412f8e8d16fe35cc6698e53186a064c128814f15a238426a9c8f707c6222c5dc8c511fba24042e089d10cc20fec2dd8e9d1fa6192463c900f183a09cc53f8a8b1fa238c413c866d1eea38bc32b892b08fa12146bf895d0fe636a479e8f57135639245e58d0312160ae46be88711a8621f46d388971fb231c471f8fdf11fa31d46ce8d9b1fb635947f28d991a4a21e442f8ca717fe394472287d91e42116c7384f3d8c92198c29b866d19723ddc5ea8e491a06379c15682b3050a32a42f3860919ce33e42af849b1ad92f5632482bb1d6a32fc6decdbd0b92172c6b64f1d8c96405413c86630a6e09cc3368a7f0ca2403c60e8f1d17aa3cf46a98d710caa115c7ad8bb51d1609ac120824304d209b45458fd1199231042cc8de91ade192402680b917ae2c7c32f8bdf1ffe12a46238ceb0cc135be33185370b32381461d8cc71bd2194420e8b3108ae21c46b886551d3a242c47b88a31ade312425f84bb0cbe26ac33089d120062da45a985ed1946355465a8dc71a3e022403e87f31bbe1f140b18b089a3f257432a8e9d121623dc3288f751a3e058c08f8eff17a601d46698af302c1347e4518fd310fa3f846288fdd120231e46be8d931b52194432b892b1e263c346a188971ca2369c6388fd91fbe38fc47e8c751b3a366c7ed8d651fca3664692887910be329c5ff8c010fe6347c61e8ba117d60a2c5ba4b6992ba198c623837b1bbe1fcc3e28163203133268078c1d202a09cc53f8e8b15163f441368bd5048209ac3288bb5083a257420f841916623d6c325866d04f2198c29b8d5308ae21c478e8d710caa3a744858ef51e7a23dc7818a3f114632047cb8649009a33bc5eb8b1f0cbe16845ef8fff064e1fcc694c7af0f8a34a258fcb1f0cc53e5e6408ee51d1e2e5475a8f9698833a2c136826b176a3d6c325901504e619b413c86630a6e354c22b900f1ae2195477a8f3d1e3a2f543288c410c92013405c8cef17ae195c6258e211992197c58fcd55163d33266a98f3d1e3a405432582790cc614dc139866d0ca216845ef8fff188e332258fc41d1662382400d813d1c0e377c6278c4716a617b2620d0150ca22ed420e895d0c96403c13c866304e619b46a98d7112163cf447b88a31e3a195474e8fd30a6e115c438887d1fc231447ee89011afa2f5477a8ea3112e31c47a48da71fb2) (q (ReplayFast.packedGroup 6 0x107c7188acb179a197c6358655083a257445183d911162ee46288fdd11ee240471a890b1afa364c6d489ab10e23a747e9887d112e31c47a48da71fb238fc7ef88fd18ea403c60e827314fe2a2c7e8864904f2198c29b866d1f9617bc5b18d031bce0ab46fa84fd1eee32f46548283065e3ff256fcadf0c9d3f8e3eb8f7d1fc53f2e32888a311162ee46288fdd11ee240471a890b1afa364c6d489ab0ca621c432786551d3a3f4c43e889718e23d246d38fd91c7e3f7c47e8c750cbe31ac80a8e31159609cc33682790c962d1c7e58e491bea340a7e5c64904f2198c139866d201e13f47bb8cbd1b5a374c6f382ad168a139c2708ca91f960d146fd4dad9eee36b465e4df593a224ac6ce8d9b1fb6194424287f31d3a23dc32988a306521f143d78df51fae01446538f7520412f3632482790cc614dc139866d201e3d5c7dd85a11d6a2f3465f8f771601354e32584511146192c80a82730cda09e433185371aa6115c438864f201e35c432a8e9d1fa621f47f08c511fba38d44858ef51e3a29fc3288c1d168e194c47b89011afa364c5ef8c930cbe26ac5458fd11bd2122c242835706f60d94364895d0cae24b43ec8dfd1b8232346d481631a86394428284fd1b4e19844e88fd91b7e31ac71f8e6f0b323a8c44b8c711fbe23f463a8d9d1b363f6c5588d651fca36646c58c7b11f63f9c607889310f2217c6538c0119f6388c62cc04d017233ba711c5610ca23c845d08beb16f20a041458287188a19c46da83bd0526388a558c6550ca6195c08f80ad1eea2ac403d8c9e9cdf381431385ea9bd3403c60e901504e629fc78e864b04f2198c3368d531ae214dc22b864f15163f445ef8c931356197c47b86530caa3a74438890b1dea228c32887f31bd219845e48e6f189e192402680b91596006c6778bd704863164703813f02fe1eb44ae87c5203137a68078c1d202a09cc53f8f1d0c9609e4331866d1aa635c429b84570c9e2a2c7e88bdf1926197c32986551dea07e46df8de91cde013405c8acb19d6006c01981891976005c135809b02fa02745558c989cdf194c32a901504f2198c139866d0ca2403c66a8bc905aa3a3c2cc8e230dae39bc6bb865704d2390a6f4d0151e3a37a4252895c9beb228c7e9887d1fc231447ee89011c6a35f46c98da91c7e198c7818a3f0ca224ac6ce8d9b1fb6268c4da8bf51bea1eb43d78f2f00b63bcc7e489c71d7239445f94de99146192c80a82730cda09e433185371aa6115c438864f201e35c432a8e9d1fa621f47f08c511fba23dc4808e35121635f46c98da90fe62f7c64989ab0cbe194c77a8f1d147e19446f485990c1a3a8c44b8c711fbe3d2447e8da718ea3f6471f8b890cae24b474b8163023e36747288bcb1b362ffc5c58fdb194e268c42f89b510f22fd44498c0f1fce23ec63d8d8b1b323f944cf89b113923f0c4d689991d263c8c5ec8fb29713228c438864f1d3a3f4c43e8fe118a23f7447b89011afa194c32890150b323a8c44b8c711e92369c7ec8fdf11fa183471a8d931b52324c32f86490fe626ac32582790cc614dc139866d1e0628fc8078b470dae2e247118e8f1dca17a466a8b050c3227444958ce719f215ac22d87d90f8a39445e58bff171636d46538b090526217c7978ba110f23bcc67d90129713194436b88a310e2193c74e8fd310fa3f846288fdd11ee240471a8d7d1b2636a480a8c931356194c751889718e23d246d38fd91c7e197c63581f90c921fcc32582790cc614dc139866d201e2d1c5dd82d513a22e242f48b0519462af46a38dcf00a21f1458487af1e5e0c9c56c8ec11b9240441358e79815a39e255ec6510c920b544e888a310e2193c74e8fd310fa3f846288fdd120238d46be8d931b523a8c44b8c711e92369c7ec8e3f18d6405432582790cc614dc139866d201e2d1c623817d0f8a3b048088adf95be2af2760c6490cc619b47908ba116f20a4476086191bf2339c778856b1b6937a6329864f18d619243f988f7202a192c80782790cc609cc3368d710caa3a74438890b1dea29fc3288e05179217ac2f28c3b13a217242e58e8f194614145c48de9097e2c547898f430cae334c5ac4b158ca6193c63581f90c921fcc47b86551d3a21c4485901504e619b413c86631e0628fc32588a3162a2ba432b8163023e38a402887c516852ba663581f90fe6195474e890b1146194436b8e2317760b246a38ae91b9e39a402887c519a640640ab8bd2962b228c438864f1d3a3f4c43e8fe118a23f7447b89011afa194c44b8c711e92369c7ec901504e619b413c86631e0628fc328817d0f8a2c5471186d70cae2d0c08f8cf0971319444518fd310fa3f846288fdd120238d46be8d931b523a8c645889717123c846388f491b4e3f6471f87c520212f7e329864b202a09e433185371aa6115c8078d710caa3c743288bdf0cbe26ac5ea848506ca195c7bf8163023e020403b8c2904d2327a5eac6530c9e194480a85c10cc231ac0fc8c270c9635c432a8e9d10e22f5402680b919d6006c7b48033031232ec00b809b02fa0274555c1cb155633045e74bd5a02a19442e08661201e30741398a7f15163f443368ef5196e2e242df8ea313a2192c13c8f2111463f4c43e8fe118a23f7447b89011c6a35c44858d7d1b26194c44b8c711e9236347ef88fd18ea1fcc7228bff194e217c43c8893181e) (ReplayFast.packedGroup 6 0x362c6cc8fe51e5a184c5e44c91a02a193c08a8e310ca63c7c0588cd10cae192c8078b47184e32442008b611cb619a4335866304e61704330803b03f23de462a8cad15e23cf47ab8cb50cbe061c7c55015a02a3c7433482770cd53d2678a8fa29cc302e47304fcb937e341a7e7cfcf1a613c7680a8f1d04ee19aa6a9c31f16e93c7678e866a9e972e2c5a1c7ad0f5e3fb41888b749d2f24b432b8e971ca22ffc6538c7310fa3f846288fdd120235f46a18da71fb2217c43c889918e23f7c47e8c751b3a366c7ed89a3136a31e46c48da91c7628fc5a18f4b064e1eba806c893201a3fe2735c2ad1cd6373278ec64b08a2228c78e86511aa60f644458bb918a23f7471a9015083621c4327841d12ba2cc432582790cc614dc139866d14fe403c60e865311ee24047e58d710caa242c74e8d7d15163f4c6c98fd110fa36a444b8c711fbe3d2447e8da718ea3f646fa866109fa312432b892d02c636746ef8d9b188e1f147ed8fff1346197c4d58e3b136a2d0a624d00f183a40541398a7f1e3a19446a9841b0c9e192c13c86630cda3f2c6b88a8b1fa2195474e890b0ca623dc438841d12ba107c20c83ed0a6e3c0c51f88a3090a1fcc624804d01722b2c6778bd704d609b458f865f1ffe0c9c6944c499e3a194424287f3201e192c80a827904e619b433185371bea198427e8f77139e354c20e895d1f9635c448588f70ca6228c1ec888b177231447ee89011afa106c438864f0caa3a747e9887d112e31c47a48da71fb23f7c47e8c751c6a364c6d48c1d14fe2a2c7e88ef5083e10641f383eb07da2cc47818a3f168e19245e68c49135616642ec8e3f15fe2ffc653885f10f2224c6078fe711f631ec6c88bf11b3636647ed8fe51f462edc74a8b79055a09fc6e94df5a02a19446a9841d12ba192c80782790cc609cc3368fcb1ae2242c47b865311463c741ec888b177231447ee89011afa106c438864f0caa3a747e9887d112e31c47a48da71fb23f7c47e8c751c6a364c6d48c1d14fe2a2c7e8841f08320f9c1f58b310a6e07e46fa8657125a058c08f8d9d1bbe366c62387c51fb63ffc4d1865f135638ec4da8c6b15be2d0c2f18c59193d2d0e3318f03147e30dc6e083650fe63d2c3d687af062231145c5854f1685327e80a82730cda194413c8c471ffe197c325900f1ae2195432b8163168e38146248c3b184a2ddc12f8c9f1a3601d47b04df583f2192c807901504f2198c139866d1f9635c432a86511aa6106c32786531e3a0fb429b84851bea013405c8acb19d62f5c1358c47163e3ffc32f4df59e3a194424287f3202a354c20e895d0c96403c13c866304e619b47e58d71121623dc32988a307b2222c5dc8c511fba24046be841b10e2193c32a8e9d1fa621f444b8c711e92369c7ec8fdf11fa31d471a8d931b52307453f8a8b1fa214dc77a841f08320f9c1f583ed16623c0c51f8b470c922f3432f89ab18d638fc56f8df50b3217642f18f7715fe2ffc653885f10f2224c6078fe711f631ec6c88d9b1fb6268c4da8bf517e236647f2899f136227247e189ad13323a4c7918b77172a2de47908f7d19f62ff46038ff908c21174234811f19fe33945e9855f01a63b527bec66d0fb23df47e4845b08ca2e2c7924bf18c92192c80a88a30ca2403c5a38d2515aa3a5c0b18c071bbe2ff46238cfb17e22bea57fc6490cda394472287d917422fac22d846515fe0a047ae8ce49beb2cc4328841b0ca6193c80a864b201e198c3368d710caa2b7c20e895d11460f644458bb918a23f7447b89011c6a242c6be8d931b5221c474e8fd310fa225c6388f491b4e3f6471f8649090a1fcc7ef88fd18ea107c20c83e707d60fb45a38cc7189227446fa845d08d2058c6ef8c470f8a2d4c80885ed19ca2e845f584f70ac235e2624c6490cc613f46248e731b5a3a441978dd29beb27443248651090a1fcc74e901511ee257432588a3201e2d1c4958df51b3a374c6cd8fdb1aca3f946cc8d2510f2217c6538bff1ca239143ec87d71fc62fac1a1806d15fe2e2c73e828118362da464686709f9740546a98f1d0c9609cc53f900f183a2a2c7e88fcb08922d1c32890150c960fb41f583e70832107c20d864f0ca638c45658bcd13561074598827904e6228c80786551bda195c7c08163023e38bc6ef8073193d37b620e895d07b2106c33686630a6e107c20c83e707d60fb430984850fe6222c5dc8c511fba23dc4808e35121635f46c98da90ca621c432786551d3a3f4c43e889718e23d246d38fd91c7e3f7c47e8c750cc6198427e8f77139e19247188cbd0b8e17246f68b63168a322c6d68be31e42374c2fb8e45055a391c5ff8ca710be21e44498c0f1fce23ec63d8d911b363f6c7fa84611bee034c1d84ded9bda19227fac66309fa32f47bb86491e0628fc6458dad1e42374c72282ad17fe3a546538ff51cc93f2e32584490ca6194480a8d530836193c5a3864b1e3a0fb41f583e70832107c7188acb179a197c63581f90caa3f2c32b8163023e3e046b38d689f97354c5988651202a106c329864f168e192c78e83ed07d60f9c20c841f1c622b2c5e6865f18d6195456f81f90c92107413c86630a6e09cc336900f1f96058c22e8469023e3e046ef8c55188e08bc6698e5317a63a8461d8dcd1eb231327e5c6131aa6194480a841b0ca6193c5a3864b1e3a0fb41f583e70832))) (q (ReplayFast.packedGroup 6 0x3c0c51f900f183a29fc1398a8b1fa21b3c08a8afb168e3bac623809b013a01cc7ff8b670fae197c1fb83fd1c1204fc06680cf0f5a36ac5fe8c07174e30447f388fb18f6362c6cc8fe51e5a13f45e48cd51d223ddc62785c917da18b45d48b169dd7196413c86630cd2405432781150162403c6ef8bdb1a462ca432f4b6792ba19a43258449121623dc63c90150ca6193c05886590caa33444958d891b5221c474e8fd310fa3f8432b866b1e52336478f86491b1a3c4c44b8c151fba24046be8d431b4e3f643e28fd7194e217c43c889318263f7c47e8c751b3a366c7ed89a31c7609e43318f03147e403c60e8a7f04e62a2c7e886cf022a2bec7ff865f17b6382404d809d00e604fc06680cf0fae1eb46d58bfd180e2e9c6088fe711f631ec6c58d991fca3cb46118bc919aa3a442a7860d0b3218b43118b6695f7192c57d84531dd52bee57d86690cb209dc3354fd797fe3f5c72887ad0f5e3fb43ec87d700b63f8c5c58bbe9da736ac7f28bfd1b32301c6c58ba718f630447694fd598ca315257dcafb0c953cce7998b7295f7115c775c64b1dd619642218afa978b2f147ea4b259b4e3f6257dcafb0cd52c7658e8b2495f7405471886530c9e195478f80b119a2195c67b8eeb0cb2192c8078b4715f609c413a866d0cc633741c28b7d1662387422a847f1922197c29a8c3919c6140461b8b410ab62f9466090070bf132467758659202a194c718864f0162192c8078afb04ea198c1c2865519ee09c43368cdd16fa11545408a6b183a2cc470e8a8b17de334432b847f0fe63c0c51f895b1256242c47b8c91114a21c474e8fd310fa3f846288fdd120235f46a18da71fb231e46c48da918da01445598f1f1eaa1f145a3821d1ede2dcc7e48b8f03e239445ff8ca710be21e444c8c711fbe23f463a8d9d1b363f6c4d18e3b1e662e7c4e78cc11d4e14ac71985311a3a400c5ba8f351b0230244df89bd03762b5c5bb823520113a9e33184fd11ee21c43278e9d1fa621f47288bff194e217c43c889918e23f7c47e8c75070a3c0c51f8e31158a2d048018be51d4e17dc79a8e4d1b0230244df84e30bca17a45ae85c71c55330633184fd0c960e1432485350576338c6608f77168213a416782cb1cd632a42f44b9f83e2193c058803b18d608e47098c5515e22b5c6698b7718fe34740d081a303913cce0f88661007608e47998c5496fb3bac32c90150ca638c432780b10c962bec13a8663070a09c4336895b0caa3344495890b11ee324445288711d3a3f4c43e8fe118a23f744808d7d1a86369c7ec8c791b1236a478f864918da014467b87c5201e30745a38f731ec635d433089cf19262eec014802d011201f403c87f30fae39445ff8ca710be21e444c8c711fbe23f463a8d9d1b363f6c4d18e3b0c2a2a04660865f1be22a2c7e84cc18c96198c1c286490a6a338c2558dcd168230fc5878ea69be323dc438864f1d3a3f4c43e87d71ca22ffc653885f10f222646388fdf11fa31d43318f03147e2acc32980b1043a38248118f6f027e05045b987ad1bba36ac7198bfd1d22301c2b18c091be226fc4de81b919812bee77586590c9611543344eeb9dd619ac3258277089219a2775c64f202a194c0588e310caa32446368f1f0c9233646c6866a9bc700ec6f082371bc5363613b8d8c9a17309c685807d1bc13636334864f202a045432580b11ee6198472c8e0901a2324c03e845517b5396e31385ec9927378411a8de29923192c6488c93088619627f9c9ad1fe5324e6488c9304ee19aa79acf350c91324e32584490cd1324680a86531c62193c058864b201e1954668865719220fdc1f48c930cb2396c6a08669092219b4138866a9927324c13b866a9927324c33682730cd5324e80a8c9107d20fe46494c919922363420e86589b1b363413b866a9b1b363433682730cd536366c6866304f219aa6c6cd8d04f219aa6c6c66b0c9e405432980b11c621954668892b121623dc4388e9d1fa621f47f086571e26225c60a8fdd120235f46a18c91083a25746d38fd9083e1064334864b0a6e29fc1f883f3166231e46c48d8d1e3e33dc63687c5201e30745a38273179a197c4d58e0917b638fc06680cf027e311c04d809d00e602043d687d70fe63f5c6d58ca717fa217c7758c0711262e9c6098c111fbe3f9c47e88fb18ea31ec6ce8d8b1b3636647ed8fe516462a2c7e84b23934626d44cf89b113922fd451f8f030c963cb459184fd135a2bec4cc8b7d19e532463258c910cda2e7c72d866904e219aa72dc4550cb12e7e33682730cd52ca62808b289923193c80a8653016238c432a8cd10cae192c8078c910cb211f42488d409923324413b866a992319546488c9394fe19a480a864f022a242c47b8c790ca602c4718865519a224ac6c488711d3a3f4c43e8fe10cae3c4c44b8c151fba24046be8d431b1a33dc3e2900f183a19ac545827319263f4432f89ab1c1204fc3d68fd7194e217c43c889318263f7c47e8c751b3a2e7c7ec8e3f0c9e405432980b11c621954668892b121623dc4388e9d1fa621f47f086571e26225c60a8fdd120235f46a187c519ee0454704813f0f5a3f5c653885f10f2224c6098fdf11fa31d46ce8b9f1fb2033c06682790cc63c0c3258a3f18da403c22a895d17b6366c04d809d00e602047ed87d70fe636ac5fe8c07174e30447f388fb18f6) (q (ReplayFast.packedGroup 6 0x2f447ca90150ca6196432786690892195473f811501622bec807866119aa197c704866b190e034480b8f7916ed2f4632986590c9e405408a80b115f6309c6f083f30cd6405c5e8865f0b823f8a78fc6591e3e19b4139866a9e3f3c7c3354f4b9e96306a78fcf1f0cb209dc33484570c953c7e32c8f1f04ee19aa78fc8710c9e19a432584490caa3a747e9887d1fc2242c36787c514fe405432c81150ca602c43f9895d15f623dc8078c1d168e19ac545827304f23f443318a3f1dea3c7c1358241048609b45908f0f188e0cbc1bb8383064e33a46ef87af0c923334691816317ee195c4958bff194e217c43c8899182a3f744808d7d1a86369c7ec8f7309fa39647c58b95179a222c4498c131fbe23f463a8d9d1b363f6c4d18e5b1bfe3d947a6c9b51e9a26aa72dcc79125636246d488710c9e3a747e9887d1fc22fdc5ff8ca710be21e444c8c151fba24046be8d431b4e3f644498c131fbe23f463a8d9d1b363f6c4d18e3b09fa19247818ef50cd2157c72d859916f23c845538bfd180e2e9c6088fe711f631ec7fc88a51f2e10647444f6598f236246d48fd310fa3f845fb8bff194e217c43c8899182a3f744808d7d1a86369c7ec889318263f7c47e8c751b3a366c7ed89a31c761924781854f0a963c346d58bfd180e2e9c6088fe711f631ec6c58d991fca267c7fb8b991b4a351463788a51e6a2fac5d0841916ea0a0414385fd1ec92f361ee80f71bc93dce32482790cc6405432781150162403c5a386611ee63e5c1f88419179a197c7f1cf791f153c3e32c82790cc63c0c51f88710c9e3a747e9887d1fc21f143258669202a045432980b112ba23dc63c900f1f7a0fbc4528f0f1ee6379462886490cc2273c7ee84fd1cb23a444808c851f1615742ad8d7d0a9e03c457980f716862dd46c98657125626f44458f351b523f5c7f18d43112e329c6c08d3b1b4e31c442f887b1fb23f7c47e8d069f7b403c57d86591dea09e43318669202a193c08a865301622d1c7de8d0b19aa197c7048f8b01a22e547bc84fd1d2232142ae855b0a9e2dd472d8c4f0b322ef47dc8b79003637345868b0f16223a141f48b1b1866389a72dce5b1c09335633186690a02168466a8d2c9a1709e480a81150ca602c457d900f0db2177c2f08f731bca342c7028c370cc2330c5eb86210b7a3a0a7ded00f15f63bd43318669202a196432781150ca602c45a38ccd1f7a3bac6c6865f1c123e2c0688b951ef23a44611854f0c5618947c88e05189e16645de8fb916f2006c6e68b0d161e2c4474283e9163630cc70c4d8d8cd214042d08d8d1a593bae2ef85e11c0a18ac61b4b218cd61fcc78f826d0ca60904135900f15f619a432586cf0cb23bd413c8663183a29fc1398a8b1fa2112448586550f8a4054327811501622d1c5908eeb17a23b8432f89ab1c123e2c0688f7909fa3a44642855d0ab6153c5ba8b431f1a17942f48bbd17da188c61a801b1b9a2c343248b0f16223a147478b1b1866386a7c6c6630a9e13f432790150ca602c432c81151c1203440668f8b1e0628fc74e887112ba23dc80783ff1f1a13ac2de8e75114a3c3c6f28c33013602744e78c2f1e423a5c07a892b1fc633cc62d4b218cd61fcc78f826d0ca60904135865904f2198c7818a3f201e307453f827315163f44334864b089219543e290150c9e0454058895d11ee2d1c623832f06ee0e0c1938ce91bbe1ebc3248ccd1a46058c0b4816b17ee2ca44958bff0cbe26ac6538f8b1ef213f42f285e90b322ef42e48bed185e007c7908b21154e3a145fe8e8f114a379460180f519e53b8632c82790cc63c0c51f88710c9e3a747e9887d1fc21f143258669202a045432980b115f623dc8078b471dd62f4432f8e091f1603447bc84fd1d2232142ae855b0a9e3b845a18bf717fe329c42f8879113230547ee89011afa3f2c5eb804d0c922c742f285e9189e2fb43118ba9051237347428d5b1d1e3f1258ec5c11a153f2e4ae88f710e2193c74e8fd310fa3f845fb8bff194e217c43c8899182a3f744808c791b2636a480a8653016219648078b471b72047c32b892b1fc6350c6d58da717fa3f646038aa918263f7c47e8fcb0bca17a45de8bed0c4630d400d8b1d1c053f2e2e084eb0b7a138c45289cf185e3f2a5e8c2790cc619a480785010b422f4466acc370c4e3812775d00f15f6196477a82790cc619a480a864f022a194c0588b47199a3ef4775865f1f163de461184fd1d22153c315862d188a381466a85e9177a3c3c73a84e509d230d43248289187d3de6330803b1ec23de2775c669201e16845e88d8d8c52381278fc6590cd609e4331900f183a29fc1398a8b1fa221c432786690c96112432a8e9d1fa621f47f0890b0d9e1f1480a81150ca602c44ae88f718f22d1c78f8f2919b233443248657125636347eb8d891e26329c6d4889710be305443c8fdd112624046098d7d1fbe350c47e8da718ea3f646ce8d9b1fb6268c71d8eeb0db20fc41f48419083e2f3432f89ab17b63824623809b013a01cc09f80cd019e2c8c3eb87ad1da53bae4ae86690c96112448588f718f24054329864f0162196432a8cd1125636246d488711d3a3f4c43e8fe10cae19ac7948cd91e3e19246c68f13112e30547ee89011afa350c6d38fd90f8a3f5c653885f10f2224c6098fdf11fa31d46ce8d9b1fb6268c71d82790cc6) (ReplayFast.packedGroup 6 0x32bc17a864a96b714dc3254d758cae12142a685510cd219b42dd85bf0db235d477d8b5b1dea15bc65c4d758cd219b4294855d198e17f42e88e0e9e3723dc7d088f49d931f6476487d6974b2e94329844b0c953c1e15b8f069fe726844cc89b51fe52e6e4d989b118a6266256fc6630aa22b7a5d2cba50c9a19a45cd8f1b0cc60e048078d7518ca15442a685530cd61984138866d1fbe194411c8c5520162cc425186d50c9e3c5c0588de11a122b9c5dd8037195e2c4c32f8c6b1f163e12589c6630a02325c19b8b130cae32fc0a9843519b1402e3348f1b1736198c3358fdf0ca22e9432682710cda403c1c0864b2016112c22984430c9e195467b8b4b19ba195c23f8e1c9fbf19a45cd86631aea19ac138866d18ca403c5d2864d07023c6c8058fdf083a361c70e86550922195c325844b08a633443278eb31dfa35cc6138e5f18a935d66ba8fdf174a192c752864908a6193c05c84430caa112c80786691736198c32683811e36402c80f8e6116623874335827119a2397280fc64b174a403c3348b9b0cc619341c0901f0cbd35d680786691736198c5d2864d0702402c6ba8c9308fe3874248866d04e219aa649cc9308a6192a56fcadf0cc5324e32886570cd22e943268f1b0c9e02c4649848919a21954221864a95bf14b46704c938cd23c6c32886571aea403c5cd8663174a19341c0900b1b0e19545a5844b0c953c5e5e184371e5135d65d286691e362e6c331864d07022cc425186d50c9e192c22584430caa19440588d750cd61944058864d19ee352c78b8c929c2f0f6c70b500ba01619a422a864aa01709dc3354c1f8c9a2dd42a68c1e969336e466c4f2785ea3c9a788cf1116913d467a88656998b2fdc80d8c05112e31c447e8c751b3a3f0442f887911263fbc47d8c7b1b163fa44cf8bb9120235f46a18b2518f235fc6d489a31c763d345fa8fbf1fee33148054c298d0230a27efc48b090e3076754864c973709d43354f1b847a19aa77bcef70cad342668486509f633ec43284b4996923c6a788c3cb1e21361e36f8e1c9e9b268c7a64c17974a1962758c6851d623e2a5d2cea90896192a750cea11a0530364e18ba7181a35145d28da514822e6460b8d86992f311464b8c36982f305c5cd89c09a2f345c327501d8b8e40726b2cd6518393f467e88c1c97df2fbc60e4c5197de30768078c1c9fc3225c7f04c1590be31ca69bcd370ca52d7e13986589a5714cc7ff4be997d219425cdcb9b1a552fa65f48e1f16be312a6b2c66d1aca3f4269cc4570cd13aa6754864a974b2e9469c4fe19fc230525dccbb918a13f767f08c5098e731cc43f4c0598e621f27e9cfd310f92ff65fe8c04982b30547ee4c5198a23f72609cc131fbd31c66388fde9cc339843274adb95b62b7a631c4570cd139265b18e489867222c07b88889d533aa461984430ca93efe32f89ab1e463efa80ac52b0a622dd2619cea908a630cc80a82710cd54056335866d0ca63aa461986bf0c9e405467b8cdd04ea198c631804d0c9201440248f1f150202c4691900f183a2a2c7e88b4706623d8c15d8b310cbe350410e8f0d158a3dba5a3d00f183a30cc327866d1e3e2a045458fd11a46256c7548443121623dc63c90150d7e2d2c4958d891b52195c13a866319ee1b343298c63009a19243e2805110e23a747e9887d1fc202c45a38c9d166210746ba8de3114a324c33089cf18a22eec014802d011201e403e8fdd0fe624047eb8d7d194e350c42f8da710f23f6444c8c711fbe23f463a8d9d1b363f6c4d18e3b1be2197c29a8ce109563734748854f1cae30fa64ed00f183a30cc327866d1e3e2a045458fd10ca63aa435f901519ee337413a86630886242c3668d231a823c342988c9d1eaa2b1627e854f15893d5661982750cc614c4691895b11ee31e480a864f0d7e2d2c4958d891b5221c474e8fd310fa3f847548657201e194c67b8cdd1a8211f44528c511fba24046be8d431b4e3f6463187c508fe1fcc7eb8ca710be21e444c8c711fbe23f463a8d9d1b363f6c4d18e3b1e0628fc7aa804d0c9201440248f1f016219844e8803b0472384c8048af11e563dbc32f8501095e36ec2ca859b1d5a224c6078fe711f631ec6c58d991fca3e8c69a89bf1e422dac6984f6f9ede3cca786cd2312b63aa4221890b11ee31e480a864f18661afc5a5892b1b1236a44388e9d1fa621f47f0865708fa22946288fdd120235f46a18da71fb2194c3368c630f8a11fc3f98fd7194e217c43c889918e23f7c47e8c751b3a366c7ed89a31c7609d43318f0319ee337451f8f550d9a01440268f1f201e3c348018dab17fa301c5548c0f1fce23ec63d8d8b1b323f944cf89b71fee2e646d28d45174e34fc44588891e6a3c8423180f7188a3cac6268ce516de30ec2e68b911bba334c5bb8e331b6231fc61b819d1f51318e80a86530162318c3354f1f88aa3aa2619cea908aa19a256ecf8b15ba30ca691c66b1d5209dc32584550cd13aa6754864a99ab19a42998cd49d53196475482770cd53aa633484570cb23aa433682730cd53aa63358ea90cb2194c327900f202a04546ef8d23016219a478f8afb04f2198c1bd85371ae23aac77a8cd50caa197c0b18e0917b6195c0688bd719ee0134044826b0482192455d810b05a23e5c2428fbd16a13aa632c86691e3e311c04f8081010a020c75484490caa)))) (q (q (ReplayFast.packedGroup 6 0x192a656ccad0cd530a613c8277165a19a27c9cf930cc52cb63318b91165936e67188431169236e46144ea98cd609e433582771d523adc3254f9f8cd2198c2d08f9e98c7197c545866b0cc227446358c629d6f11443344ea9883a257459886631d52106c327866b04e619b46ef8b5b04ee2a2c53f8eb71aea058c49588711d3a3f4c32b8f131fc238d444b8f411ca2406c42f887915f2240c6bf8da9183a194c47b88fd1b2a350c592864b1e723cc4618890b1ffe3b0c63a865f135619844e88d9d15b638fc6358fc11aca3fa469288a301622f6c67b4d758cd6195479c864a9d6f198c75b86689d5319ac20e8b311d52403c13b82731bbe33346ba865502c6192c334860b0cd2198c29b8c310836193c7188f310cae307433686d916622d746bd86531c2e14042ed8ac30cbe33e47858c6d2046336270bc657183a1b642f68be7186e2afc3118e17195d2b0e2ed8ac296bb198c29b8c310cae30743368b5d19fa164c2ec85e30c32312c7078c8516f215747764d758cd609dc33484490c953aa613c866a9d9f3b3c7544c3398663aa26b0cd611d51305e60b8d7496b7305c5ad4ba197423aa2793cf271d512b7e56f8ea89def3bdc7544c1f982e307a609cea918263312764cec91d513b1e6098ec697fb304c5fe501b9826406a761cc171d852ae660b8ab89ab335647544c5f98be3aa25d8cc1717613bbe60b8eee9d773aec7544eed9dda3aa25fccc1717f13d067a08ea89dfb3bf47544f0b982e3c2a765cecb1d513b8e7718ea89dbf3b7c7544c6f982631ba6abcd571d51352e6a58ea89a9b35347544c8999123aa263bcc1718ed383660b8e0c9a8b0b647544c3d987a3aa2604c5511d512aa62a68ea89723154c7544ef585a23aa2639c6c91d5136de2418ea89f370dd47544cb38da63aa2618c37b1d512fae17a8ea89e0b0bec7544de186be3aa2633c3591d5139b62468ea8981b0cec7544e41866a3aa25e2c3511d512afe19b8ea897df0d547544caf982e32ba6eacc171ba92d265a48652982b3aa4609892b0cae3d04728901b182a217c43c889915f223f463a8d9d1f823f744808d7d1a862c943368f1517dd375e60b8bf91bae2afc32b4f5f84723d7c3304be797ce3aa278acc1313a2198478a8f4d138e2f147208f431ca2406c42f887911263fbc47d8c7b1b163fa45cd8f49181a39b46338ec69d9b3aa460b8c651d9a375c2008de09bb3305c33184fd1bb12f9e331863d19112b76564866c9827305c3f84ea98c9a305e60b86691d5211443254c178cd609dc60b4fb598e23ed46094d538622354a673c5fd19cd34de3298cd10d0234da703cba50cb12b26139865895f331c460988a51e26224a55fd00f157e197c57c8655159219643358f390c952be63358af904822b2432c8e070c9e0454058811f02c63e2c1358f51183a2b7255fcaf915921964703864f022a19ac1208e31157e19a405885a117ce3c1470286551876047c0b18beb184a09ac3318c311bca0ffc1f78b2895f32b2432c8e070c9e02c4335864b086633447168654957f2b2432c82770cd5381e3258ac90cb219ac13b84570cd12b265d2864a98cf3cd467d4e878caa334c7438c6715c62b22767d00f1eae09cc7674f318d963aa43268bc305f63cc2596c5371f253076240848518392cbe5978b2c969b37045a68c369737267c5cd4c97992e198a758ceb10c9d2f5e5eb8652a03b18f480e4e098c9e38247038abf1ca52bde57b8af91be530367a18f1518192eb605c801b1c0d3efe7df8b0b17593b463318c850a623cea5adc6591aea377a631c65f13563592784c66104723a625f5c65902c61a7c6ef4bd7815a04845eb4dd98cc619342a98dd8974b11545d24ba18c92198c79a8ba117d6322414382811e113b9e773866c98672eec1688de095eb340c57a8de69aeb19ac6ba8f390c953d0e7a18c330ca135d66ba866304f219aa6bac65502c6195c71886ab02ee3334807866b04ee09e4135826d1aea318c3254f498cc227447a44c638cd219b4326853718c60dec3278dc1187a2d6c7688ca309fa3c9c32f866117f22eec6b08de1196619440c580b11b6a3e6c3294d758cd609dc3348d750a6e192a6bad00f0d5633340bd895d0caa242c0b1864d1c6219ac13b827904d609b45458a7f14d631443698b5b1aea2294328854d0aa22dd45c386570aa62744330892b1e3631e46c48da9147e19a43368f030fe23d04728901b02ee36dc79a8cfb17fa31cc77a8fdd172224046be8d43164a348432788711d3a21e47638899155231c47f788fd11f631d463d8d9d1b163f047f489a31e9a267c71d8c091fee3c545cc8da51a8a2e9c8008b770c96114432982431a323d1410b89a89deb1fc4326865502c6195c7a08e51203615342a8900f0d563334718866b04ee09e43698b5b16ea05dc13586690aa619840bd895d121609b45458a7f14d631446ba866d1e063c6c51f8ef51b6e3cd467d8bfd18e622944958ead112e31c447e8c751b3a3f04690892b0cae3ab45dc89011afa350c5928c791b1236a44d18e3b0c9e21c474e88791d8e40326dbcbc11b6e193c227865296b719a43368b3b0a52157466385fd191233562eb8e0e9aeb19343698e310cda35d466a865f0cae12142a685510cd235345ad8ef51f323bec6258f9c9f3338c4326854d0aa22dd46a684850da619a42cc8f991ac2) (q (ReplayFast.packedGroup 6 0x197c72986dd1c623afc328864b1e622cb43308c6b185a2d945b18e3d16620f6c6ba86551a6e334c75086489c7b2c947cf865f1116222407c8f430c962cb43308c6b16ee3a4c4d58ebf0ca23c4c4968c5318f2228c4388d151fa63f744808d7f1c7a30b45458fd10cda37542f78b4316c2198c71886410dba1f146ba8bf70caa242c42f8cd11afa21e477e8d6b11323ed45f789a111fa36ac4da8c751d8e2e12616cc2d1d7e19426f3ce491bcd32de65b8e049acb35946594e6d9cda194a7d8cfb11ed534ae69586629b6f36dc60f4b35966a325a765cd7b1d952e465c886629f633ec43284d939f3e364c6d44d7f9f3e35fc6d44bf797ee406a728ce512035376e7cf8dda9ad73e7c6b550059f3e40127f8cf9f1fe136762d385011abd3c4665b8f109c6f3e7c71b4c0b8cc619b460585db18892c9665b8a7e9a873e7c33686631e0628fc32b8f13177238d449588711e82394480d8c05112e31c44818d7f1b52242c6be8d43164a38ec3278e9d10be21e44498fef11fe31d46ce8fc11e9a2fd447b8d251b1e3fa45eb899f1f7d33ee67d8b0a95c32b843274d8f9f3e242c438864f0caa3a747e98d8f164a3f744808c791afa364c6d48e3b1a4a32e67f48c629f9f178c7e74e6d9cda18e465c8c0b073210ac5fd4d2b8c7232dc6954c679bc2319c5674b6d983a381c7d88b6c9b1f3f744808d7d1a86363c4968c751e2638fc47e4d899f3e2ee44808d7d1a862c947e9889718e223f463a8d9d1f823d3463c8d891b5238ec722901b10be21e44498fef11f631ec6c58fe91736267c7f98ff71d362e647648da497df1f643eb8ec917de2f145c68ede9e2319a4228864a9f3f2e944ae4cb3974a196279dc8710c9e31d46cb890911f63a747638ffa9817198c31d8c89181614bc5548f3a9c3f02c405c86511f2619226edcd8f164938863288e211bb532de5d2865904ee19aa6a6cc1d1a993ec677a85bf1f612db677a8b6c9757106c5d54feb9fd6318a5b6cb6d073630746258cb71c3d34ae6958cb31f3d381e70384510c95381e3358e071e2214dc3254f119e22307470386411bbe311c5d286590d3e3514330823915823354324803702160f2c63b82730cda1b8c30d8ce7177a2ccc5f383f108022ca42f5865f0c462cf25f3cbe7157e32bc5e18b0702aa3eaa5f3c2730cda3b3c5f38b750cbe353c604826d1d6d35166a28dd8966709cc3368b3b166637347d24cd598ee2e9432c8ddf0d3e311c6738e070c82307477a8f931bb22cec29486610cd609cc6e6866d0dc615742fe8cd517cd37365998b3b195a09cc11c8dcc9583339c0588ac10c95373633685fd159e37347ea4c7799ce31dc0588d210c9d31de5d286591c0e19ac139866d04ee377c34f8c4719ce190460e8c770c922ef46368bc90cbe2b7c6958ee31c6236e4699847b178633da5e4cba50cb219ac13b8bc91a72192a5e4cba50cb2377c623869f1c0e19ac13b827318ee19245de8c6d0c823c4460e864f00362f241f88dd90cc208e401b8ebd1c12042c3258bc31a223d825e4c6490c9e006c60e8bc91936198401b8e09021603c41e58f611c0609b45a44bbd8b4616845de8f830c9d31b65d286591c0e19ac139866d093219546ef8c470d3e09dc63b864919ce19047888c1d18da38c4135826d048234ac32f8e19179219847848c8f0c9618a429b8dcc9c1319240c48e091c1538661f8841b1bb23e2c33080371ec2042a636c4990caa381c33586411e2230745a48c6d1a6e2f0c3258ec30a6e198411c803702160f2c70c8abf17ce3d9c651865f1d322cf46328ecd0c5a2ae41f885ea98ef19b4703866b19ce190460e8ef51f26376463b8b3b166614a42fe8ee715f231145f38f5f159e127432f85c90bae3a3c65185db0a0a17546328cc71b9a3a642078e491d762bd47334ddf974a19647888ddf1d8a2d6c6e2864b19ce352c0588c729a97381c3208ba50cb2352c6668c1d169233640a88e0318d20f947718c09157137165d286591c0e19047888ec50cda19ac13c8b5b1d52339c60e8cad1b8a193c0588f2919b22f0c559864b186214dc61486610472315463281ef03ee2d747668bb1190a37f45b9865f0c92328c311801b0312341462e4dc588ae192a673c65308a2192a622c66d16ea31146734e078cc6192c70382790cd53c467888e070c9534ae69586629e23045432784570c953e4e60e8ef51ddd2cb63318c3116592e465c88f9297d319445f48e1f0cae3c446e24dcd9c6208f47024d539aa60aec6e64d1198ca2ae27e7c5930bba2fa280ed01d196e3f3a59ec6631bfa30dc6328d4e966b2cd459e8663155234426bdc66b1af62e9413b86589af72e946bd8b5f0cd92d7663281f316b935ee5d286591af609e43354d7b8cd2192c6eac6630a6e30c461e4c7388ae193a706ce0d18e637525afcb5f0cd530f6331863b18792d76331864119c12b9e5738f8a99ef0f946574b2d8cc619045964e5584f239546144bdb90f221ec4378e9d1d8d359613b86689fff08f43344af98a4e3d9e2808be698a723dc21c88f49c7f225c6384e218db2388271dce3b1c7e314c4d04d4d9a9a32ba5a1cb430c953a7e74f8f669aeb11243254eb79bae2f0c6364e559862198a705c649006e382a77bcc5d1ded33ee51a8a3303fe08043318f030cd936966d28cfb1ca9307e2138c1e9cab3b1c72a4ba5974a) (ReplayFast.packedGroup 6 0x164c2f1885f1da221e459b8b3b17d62c946db8d589d873594761841b0c9d3b0e60e888b1e622aa43318c311d86309c62986dd194624ac70388a3177238d44808d7f0a6e30c47a08e510db2106c4388c05112e31c447e8d951ad638ec2248ca3125619544858e9d18ea217c7f8887918c5309e3318537183a3cc46188ec31c0e228c7a08e51201e2d2c336841b1e7234ac4388a8b0caa3f4474e8cb310be164c43c84511649350e6a188710c9e328c32b8f411ca23014495826b184e403c6b28aa91caa198c3308c310a6e08e411782330ca2228c68a8f131772217c44b8e3510f231c444989031fde35fc47f8d951ad638ec6c78c530dba23ec6cb8ff11c5a318e3298ca30cae30745548663169619b46b2900f0caa242c73c8d251fd2318c7ab8ecf1a5a30dc59d8abf0c5a188c70f8ed919b139e673c86529b1f350c438864f1946195c7a08e51201e39543308233045e345442f8879047219444518b4b15163f446b28aa90cc614dc33684491a5632cc2c98451164b193c651892b10e2195c7a08e51180a3c4c44b8c7111263fbc47f890b18ea3fc432f86550ca623dc5928d8f0c922b6c5988b6c9967198c29b866d08921954695864f1946195c6188cb70bfa11447c98653164a19226a1c4571ac92c965928d429b1f2c946c74bc7978e32ca72ace551965318e5928c629f3f2c947cf8c149d9f3b3c6594c17982e32ca5d2cba516b53fa67cf8fe89fa32c947e84f399e7232ca628cb2518a13d5e7ab8cb297832f046594cdb99b632ca716ce2d19652d2e1398cb2a02b04546594aa984f232ca651cca31ac93b46331863d186232247688aa92029328e659827919463c443294ca38c9632cc651865101622d2c1208115089219540b1811f04d637947e2845701e230945718d1896972d2c32a84490c952d2e65186511e222d2a651ccb30cc6328c596887109fa14045b2864b15ba3ce413985930b3219544858cf50f8a3f4c2288cd09fa72c946598b2d16ca2b742c9859919ea21c4331864b1e72195474e8fd31fc2225c6bd8ca30f8a2fdc42f88791f6a240c71a890b1afa364c139866d1e06058c5458fd10bc6177462785010cbe13f44e88661147e09b478d826b04d223f46b08c751bb638ec228865318d6047c1218be9022a381c7a88d1897d33e7c6bd8bf710be21e444988a317d23fbc60e88fb125a31ec6098e371de63d2a668cd7b11ee33425b2c6dd0ca62d946298e311946198c596850109fa21c4652864b0f8a30c4564866d187a1124485865519a32c947cf8bf70ca63cc463c8e9d1696334469b8fd31146320405686491fc2225c4808c7111fa36546c9885f10f2224c7f788fb1b2e376c71d8e2118f63074802892d1fd52fde7288bf718be3d2a710cb251f3e3f4c7f0890118f2228c44b8c7111fa36546c98c751bb638ec77a866318622ec46578e21181211b45a1892d17ee3fc442f8c9518c52b265d28ac8965b115c3254ca58cc614dc3254ca38cc6328c29b864a99472c946598663194632942d089ab0cbe16642c98cf50c8221c43258c31165a09cc79c8dc1169a30dc330866d151619544858c09191215747e88e9d02c62d0c5c38ec91fa639447f0889710be38d443c8fb51126240c6be8d931722194c47b8c6b023e23f463a8ddb1c761f146d58ec71ff623ec63d8f4d114604540588e071ea23e2a7a6cf9f200a3d345fa88f70ca6198c7818a3f15aa38047f48e931e463d2467d8d731a262dcc5668cd8972311443254ca5994a2b7656e864a994b32cc7cf8b250cc6328c3208ca5169a37046048b43172230dc65e88711c62314c36e8c8318f2194c3368f43191215742e285c71d9239446028fe1112e240432587c51e6211246d5865512162ff474e8cd11a6e2f6c6be8ec7190202b470f864917423ed44498d931ff624b477a8c6f11fa3cec47d8d6b1dd2368c7f88e3b16f2362c7dd8cb89dd3192477482891bcd32963318c310c95328e22b864a95bb32cc331853718622b746518cb7194a3f32651ccb3164a328c3318c310a6e2b7465b8c3b1ac6115c370845110e21954485865311ee09cc72a8f571af63a7408f8c790cda1984545865f1fa62f4c7a185fd1fa231ac7f0889719a63c9c480825f1afa364c6a68e0d1d962e2c6da8e9f1b8e2bcc7a38d1a9b8f1984329865f18d6334c117825f023e371c70a826d177633445fc80db01b23bda6a6cf9f0cc208bc6518a3f0cc631946048d611d9235344968d1b1ea235ac57988a31c76337c6388f1511fa31d47f84ca5994a32f27a1ccb30cc62b7444588891e863afc5b280f90ca2192c72a8f390a6e198432a8d2b02c6047c32f8c6b185a2ddc2cc8c25187632da5b2c66316ca367432f8e3d0cda222c4448ebf0ca20f441e28c430dba38c456e83cf1756357c20d86610a0a31ac6168b61073e2d8c2f78d0f203a355c69b84470ca9355e328841b0c92355c77a8f9b19523b5c57a8dd118cd3e6e3318f9b0ac237f46f083b71a05407633185370c9538f65d28ac895bb2e9431d8adc9b3b198c444888b1d7e19441e28d9d1c7a19b25b2ccb30cc6222c4448ebf0ca20f3c1df83c501f23d0c3208b650a6616842808eb51c7a19b480e85c919162cc41eb841f1d520f6c5b185ef188e2cd461b8561195237ac7298bad0c923c1c6e84e3d974a2b225b2ccb304e63d0c445888901f2))) (q (q (ReplayFast.packedGroup 4 0x11446f98e4915fa30fa77acd651af619b43208c311e0a36cc6a18651183a3bd45d88f931572302459d8c55195a31146058fb097732aa43314f139aca350c8078e550cc23c4c7038bc108ae193a789cd6508ae38c447b88a30ca23c4c5dc89011552198c5a5866d1e0628fc535900f1caa31e43298db31e82394432788711946006c05c8c051256225c6bf8c7111fa36546b58e3b1516314463a86551cf22b8263ac4491ac92b8649588710c9e228c328865512163a745708c7510be2ddc7f888791e9234947f44e3188a235926d9cd651e8239446d98871180a193c7188651114a40547ee8e349c6336cc718864f10e23d047288d43183a381c451900f16962aa472a826d0cda198c5458c310a6e11247e88d2b0caa32cc32f8e9d0b32164c42f8c4b10f22cc459286cb1f4239b46b08fce9b6736cc22b8ffe957331940f98ab90cc538d671a8f1b1e7224044858d7d1b26115c55486631e72242c32a8a8b182e3c6c29b8c31201e39543308b4b0cda375451f8a6b114a19446a1864f10e23c446518bc11d3a194c4958649048202c46b58c331e0a38ec6eb8c091f3e345c7588e871aa6197a598cb311e82394460e8ec31c622e94623900f169635945548e551c0e19b43318a8b1146106c29b8f391fa2193c4388cb31a5619546518e9d0b32) (ReplayFast.packedGroup 3 0x2d2c5548ecf0cda338461b8abf1a5618b460486231b7231a2718c4511ac92ee65dc8e310ca52ee65dc8d6508ae193c635900f1caa19825dccbb91aca11443294bb99aca2ee46188f130c923c146a1864116962aa472a86611dea381c5738dd717762f1c22b864e95cf3594789864917722d2c55486411caa198477a8e071b66350c6328c5508ae11243278655202a02c45734c099b66350c6328c55195a30246b2864916962aa43208e550cc23bd47038d7b17762f1c22b864e9af735945a58d7b0cda190472a8aa90a6e30c43248f051dde32bc59d85fd0aba39046068ee31d9e322462285050bae2cbc65b8af7062e)) (q (ReplayFast.packedGroup 2 0x36cc6a184570892193c43886551216328c7988e9d125619042808c1d0ca2229480a80b1178e2d2c5548e551d9e37945dd866d147e338456f8661157e3c0c6328a8b18aa2f046578fd1195a192479a82bb1b1236ec44584b108b2336c1ea8e70983b2ee432f8d6508ae1404320864f194630c429e8c1d1d6a) (ReplayFast.packedGroup 1 0x64b0cd635945dc86571946115c3274bb99aca2ee4228865297732ee432f8d650b4230c45548662986330c471888f71aca2ee432f853d1352))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000000000000020000000000000200010000000000001100000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000000000000020000000000000200010000000000001100000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000000000000020000000000000200010000000000001100000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 56, 60, 112, 129, 185, 241, 252] 0x1002000000000000020000000000000200010000000000001100000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
