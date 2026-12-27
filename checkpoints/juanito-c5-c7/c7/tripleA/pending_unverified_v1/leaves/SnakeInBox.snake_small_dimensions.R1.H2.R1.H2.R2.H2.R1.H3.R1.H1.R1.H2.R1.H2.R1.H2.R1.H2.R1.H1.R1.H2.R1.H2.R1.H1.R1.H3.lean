import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x63e))) (.fork (.fork (leaf 0x1921a424845) (leaf 0x105603262)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13365f4bc)) (leaf 0x3f43f87e0fb1e43a86d07a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc257d23c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11c63126e)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12b826)) (leaf 0x1aa34c62895)) (.fork (.fork (leaf 0x13222443885) (leaf 0x14a8e4)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11b886)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10fe18268)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe2dbe24e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd0599244)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xd219424829) (leaf 0x128e4a492)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12e82c)) (leaf 0x1f636c6989b)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x17a6ed2a4)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 24 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 37 4 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 9 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xb155b2b4)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x10ae0e264)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x12689c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x13ae6e280)) (leaf 0x1fe3ec7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc958b240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x122e3e272)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf4de2258)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14e8ec)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xbc5712e0)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11562326a)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1298a2)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14785e)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd55a3246)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12de54278)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xfe5f525e)) (leaf 0x1ba3546689d)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x15787e)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 7 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 32 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x2023e4708d9)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x108e0a264)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xdbdb035e)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13f8ce)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc5d84306)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x11f63746c)) (leaf 0x1161ef))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0xf15db3b4)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x19a23445885) (leaf 0x14c8e8)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xba56d2d8)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11361f26a)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe5dc4386)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x14c69128a)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xd2d9e33a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13c8c8)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xfbdf03de)) (leaf 0x1c23746a8cd)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x181efc2a8)) (leaf 0x820e418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 12 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 6 2 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 31 6 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 21 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xb4561234)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10d613266)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe05b924c)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1428d4)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xccd92242)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x125e44274)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf75e73cc)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x150870)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12a8a4)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x14a23442805) (leaf 0x156ea6290)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd7da8248)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1306594b0)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x101dfc260)) (leaf 0x1fe3846f8cf)) (.fork (.fork (leaf 0x13a26c4988b) (leaf 0x18ff1862e)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 8 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 66 [70, 82, 2] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 23 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨⟨(up h 77 [78, 73, 69] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23a46c8c9)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x106e06262)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdadae24a)) (leaf 0x1171bf)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1346614c0)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc3d802fe)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11de34466)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xf05d93b0)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x10e189) (leaf 0x14b8e6)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb85692d0)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x111e1c268)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x128820)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14968b288)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd1d9c336)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c496)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xfadee3da)) (leaf 0x1c23746d89d)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x17def42a6)) (leaf 0xc21741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 24 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 12 2 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 31 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(bitC h 3 1 0 (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 21 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xb355f2bc)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x10c611266)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdf5b724c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x13e6754e8)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0xcb58f240)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xea19431845) (leaf 0x124641274)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12d82a)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x19e23c4580f) (leaf 0x14f8ee)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x11d80a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x116e2626c)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xea5cd252)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x153ea053e)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd65a5246)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12f65727a)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1005f925e)) (leaf 0x1fe3846f8db)) (.fork (.fork (leaf 0x1b22844c895) (leaf 0x18c711620)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 33 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 22 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨⟨(up h 76 [74, 80, 108] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x119802)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x109e0c264)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x13866927e)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc7d8830e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x120e3a272)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xf35df258)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x14d8ea)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xbb56f238)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11462126a)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xe75c738c)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x1468dc)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12ce52278)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xfcdf23e2)) (leaf 0x1c23746689d)) (.fork (.fork (leaf 0x1ae2644b887) (leaf 0x1857032aa)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 38 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 32 2 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 3 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 28 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨⟨(up h 75 [76, 67, 107] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb5d642c6)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10e615266)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x12781e)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x143856)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xced96242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13b8c6)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf85e93d0)) (leaf 0x1be36c698cb)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x176ee62a2)) (leaf 0x420740c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc157b2f4)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11a62d26e)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xed5d3254)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x157ea854e)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd8daa248)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13165b4b4)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x103e00260)) (leaf 0x1c237c4f85f)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b9)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 26 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 20 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(prev h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 23 7 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(start h 4 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5c8b7)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x105e04262)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12581a)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x133e604be)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc357f2fc)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11d633270)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xefdd8256)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x19226444885) (leaf 0x15eeb6294)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb7d68236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a268)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe3dc024e)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12964b494)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xfa5ed25c)) (leaf 0x1c23746d8cd)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x153876)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 24 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 37 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 31 2 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 18 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 21 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb255d2b8)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x133836)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdedb624c)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13be70280)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13a844)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf55e3258)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x16ced229c)) (leaf 0x720a40c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xbd5732e4)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13683c)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe95cb252)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x12621441803) (leaf 0x15369f28e)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13d84a)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xff5f725e)) (leaf 0x1ba3344e85d)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x18bf102ae)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 12, 20, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023e4788e9)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10960b264)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xdc5b1360)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13766727e)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xc6d8630a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11fe3846e)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf25dd3b8)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x165ec4298)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11c888)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x113e2026a)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe6dc6250)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x14d69328a)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x123896)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12c651278)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xfc5f13e0)) (leaf 0x1c23746a89d)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1558fa)) (leaf 0x15a2ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 25 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 31 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 18 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 51 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb4d622c2)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10de14266)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14267d284)) (leaf 0x1fe37c5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xcdd94242)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x126e46274)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf7de83ce)) (leaf 0x1f63746d8d3)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x173ee02a0)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc057923a)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1378be)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xecdd2254)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x18a25442805) (leaf 0x1576a754c)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd85a9248)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x130e5a4b2)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x102dfe260)) (leaf 0x1fe3846f89f)) (.fork (.fork (leaf 0x13a26c4981b) (leaf 0x2b5)) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 1 3 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 26 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 33 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 20 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 66 [74, 98, 2] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 23 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨⟨(up h 77 [78, 73, 13] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1e23b4688cd)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x132834)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdb5af35c)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x134e624c2)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xc4581300)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11ee36270)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf0dda3b2)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x1626bd296)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb956b2d4)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1358ba)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe55c3250)) (leaf 0x1ba3346588d)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14585a)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xd259d338)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12a64d498)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xfb5ef3dc)) (leaf 0x1ba36c6689d)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x154878)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 12 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(inc h 50 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 15 2 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x11a884)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10ce12266)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdfdb824c)) (leaf 0x1ae31c43847)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x13f6774ec)) (leaf 0x1fe3dc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x121812)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x124e42482)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf6de625a)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x1706d929e)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xbe57523a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x117e2826c)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xeb5cf252)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x1546a1540)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x124898)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12fe584ae)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1308b0)) (leaf 0x1fe3846f8d7)) (.fork (.fork (leaf 0x3605c0a01322584a088) (leaf 0x158900)) (leaf 0x1021f43c875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 26 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 33 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 4 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb0559232)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xa213424811) (leaf 0x10a60d264)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xdd5b3364)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x1408d0)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x120810)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x121e3c272)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0xf3de03be)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1696cb29a)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xbbd702de)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x114e2226a)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe7dc838e)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x15069928c)) (leaf 0x2023e4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd4da2246)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d653278)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x12f8ae)) (leaf 0x1fa3846e85d)) (.fork (.fork (leaf 0x16e25c49887) (leaf 0x1887092ac)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 0 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 25 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨⟨(up h 75 [73, 67, 91] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb6d662ca)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1348b8)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe1dbc24e)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128649490)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf8dea3d2)) (leaf 0x1be36c6989b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x152874)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x11e88c)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11b62f26e)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee5d5254)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x15b6af55c)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd95ab248)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x13e8cc)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x1318b2)) (leaf 0x1151df)) (.fork (.fork (leaf 0x1b62744d81b) (leaf 0x2bd)) (leaf 0x1e23b4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 20 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩,⟨⟨(up h 77 [78, 109, 13] (by decide)),(start h 6 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23d45c8b5)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x105603404)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd9dac356)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x133e6027c)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x138840)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12b8a6)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x19226444887) (leaf 0x15e6b5294)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb7567236)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x110619268)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe35bf24e)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x144858)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x12964b276)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x12e8ac)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x17aeee2a4)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 24 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 11 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 37 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 2 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xb1d5c2b6)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10ae0e41a)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xde5b524c)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x13b66f280)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc9d8c240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12363f272)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf4de23c2)) (leaf 0x1f23646a8c9)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x16c6d129c)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xbcd722e2)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x115623444)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe8dca252)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1478de)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd55a3344)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12de544a6)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xfedf625e)) (leaf 0x1fa3746689d)) (.fork (.fork (leaf 0x16e25c43817) (leaf 0x1578fe)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 13 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 19 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 28 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c237c6e8db)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x108e0a412)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdc5b124a)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x136e6627e)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc6585308)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x11fe38270)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf1ddc3b6)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1656c3298)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11c808)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11361f43c)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe65c5250)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14ce9228a)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x123816)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12be50278)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfc5f125c)) (leaf 0x1fa3846e8d5)) (.fork (.fork (leaf 0x13225c49887) (leaf 0x15587a)) (leaf 0xf21a41c829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 25 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 12 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 6 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 18 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 28 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 21 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xb45612c0)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10d613424)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284)) (leaf 0x1fe3bc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x126645274)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf7de825a)) (leaf 0x1be3746d8d3)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1736df2a0)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbfd7823a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13783e)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xec5d1254)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x1576a7290)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd7da834e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x130e5a27a)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1025fd260)) (leaf 0x1c237c6785f)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x2b3)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 17 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 11 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 23 4 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(start h 1 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c2374688cd)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x107607262)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xdb5af24a)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x134e6227c)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc458123c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e635270)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf0dda256)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x161ebc296)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb8d6a2d2)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13583a)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1288a0)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x149e8c288)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd259d244)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12a64d276)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0xfb5ef25c)) (leaf 0x1fa3746d8cd)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x17e6f52a6)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 12 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x11a804)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10c611420)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdf5b736c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x13ee764ea)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0xcbd90240)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12d8aa)) (leaf 0x1c236464859)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x16fed829e)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11762726c)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xeadce252)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x1546a128e)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd65a5348)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12fe5827a)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x130830)) (leaf 0x1c237c6d85f)) (.fork (.fork (leaf 0x1422644a819) (leaf 0x158880)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 26 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(inc h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x119882)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x109e0c416)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xdd5b324a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x140850)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc8589310)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12163b272)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xf3de0258)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x168eca29a)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xbbd70238)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x114621440)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe7dc8250)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x14fe9828c)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd45a1340)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce524a2)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12f82e)) (leaf 0x1fa3846e89d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x1568fc)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xb65652c8)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10e615428)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12789e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x128649276)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf8dea25a)) (leaf 0x1f637c6d8d3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1776e72a2)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x11e80c)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11ae2e26e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xeddd4254)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x15aeae55a)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd8daa352)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13e84c)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x18e19c23807) (leaf 0x131832)) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x2bb)) (leaf 0x1722d44c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 20 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 11 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [51, 3, 99] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23a4688c9)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x106605262)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12589a)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13466127c)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc3d8023c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11de34270)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xf05d9256)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x3102a04c09011221842008) (leaf 0x14b866)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb8569236)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11161b268)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe45c124e)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x148e8a288)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xd1d9c244)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x129e4c276)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xfadee25c)) (leaf 0x1fa3846e8db)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1538f6)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 24 5 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 21 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xb2d5e2ba)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10be10266)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xdedb636a)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x13be704de)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13a8c4)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf5de4258)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x11518d) (leaf 0x14f86e)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xbdd742e6)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11662526c)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe9dcc252)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x14621441803) (leaf 0x153ea028e)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xd5da4346)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13d8ca)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xffdf825e)) (leaf 0x1fa3744e85d)) (.fork (.fork (leaf 0x1422644b895) (leaf 0x18c7112ae)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 26 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 13 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(bitC h 5 1 4 (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 29 2 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨⟨(up h 76 [75, 74, 80] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023fc788ef)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10960b414)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xdcdb224a)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xc758730c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x139842)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x12c8a8)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x14d86a)) (leaf 0x1201c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xbad6e238)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x113e2043e)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x14685c)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xd3da0246)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12c6514a0)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfcdf225c)) (leaf 0x1fa3846e8cd)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x184f022aa)) (leaf 0x1021e420839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 25 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 3 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 28 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 10 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [28, 32, 60, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb55632c4)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10de14426)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0xe0dba372)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x142e7e284)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xce595242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13b846)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf85e925a)) (leaf 0x1ba36c6989b)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x151872)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc0d7a2f2)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x119e2c26e)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xecdd23a2)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x18a29442805) (leaf 0x157ea8290)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd85a9350)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13165b27a)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1035ff260)) (leaf 0x1fe3846f85f)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x2b7)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 66 [82, 98, 2] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 11 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x2023c4708d1)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x108609264)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdbdb024a)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f84e)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc4d82302)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x11f637270)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf15db256)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x14c868)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb9d6c2d6)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xb215424819) (leaf 0x112e1e26a)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1458da)) (leaf 0x2023fc708c1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xd2d9e244)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13c848)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0xfbdf025c)) (leaf 0x1fa3746d89d)) (.fork (.fork (leaf 0x1aa2d44a885) (leaf 0x1816fb2a8)) (leaf 0x720dc14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 2 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 31 6 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 9 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 21 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨⟨(up h 74 [66, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xb3d60234)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10ce12422)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xdfdb836e)) (leaf 0x38c3986b0ce18e30843046)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x142854)) (leaf 0x1fe3dc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x121892)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x125643274)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf75e725a)) (leaf 0x1f23846c859)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x1706d95b0)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbed7623a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11862926c)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x12a824)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x12a23442805) (leaf 0x148860)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xd75a7248)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13065927a)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1015fb260)) (leaf 0x1c237c6b85f)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x18ff182b0)) (leaf 0x1021fc3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 13 5 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 4 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 66 [70, 74, 2] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 23 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xb0d5a2b2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc214424811) (leaf 0x10a60d418)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12681c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x13a66d280)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x120890)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12263d272)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0xf45e1258)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x14e86c)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbc571238)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e22442)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x129822)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x150e9a28c)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd4da2342)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12d6534a4)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xfddf425e)) (leaf 0x1fa3746a8cd)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x188f0a2ac)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 32 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 35 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11b806)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10f617268)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe25bd24e)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x122894)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x128e4a276)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf95eb3d4)) (leaf 0x1f636c698cb)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x1528f4)) (leaf 0x720dc0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc1d7c23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11be3026e)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xeedd63aa)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x14a864)) (leaf 0x78070)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd95ab354)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13365f27c)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x19214424845) (leaf 0x104e02262)) (leaf 0x116a2b)) (.fork (.fork (leaf 0x17626c4981b) (leaf 0x2bf)) (leaf 0x2023c4608b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 11 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 100] (by decide)),(inc h 24 2 (by decide))⟩,(conC h 10 (by decide))⟩,⟨⟨(up h 77 [73, 93, 13] (by decide)),(start h 7 (by decide))⟩,(cycle h [88, 96, 120, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30346b78d6512b635f44ae89451af624c448b8d71110622546bc88a5116a23226bec94b12921f144764d7b9296252448f87cb124135e66b38d6b181a35944a58949122e2464482890711f2238c6b88883112a229445a88c5117a22fc06184030ed135c648389051296252443d887d018a10143b44d759a7a35d44a34d3d927234f449d4d759aea35bc6b98935126e247c4908d71118e239c60489171aef24143e389069813302447e4d719242247c45e87bd117d35ce6b78d73119935be6b78d65116d35be6b78c0d114d35be6b58d6f112d35d66b38d749ad7359c6b588849acf359c69c88709acf359c6b68d6310b621744298855108a20c4415879d105935d66ba8d6b1ade35cc6b28c0d123a302447e891b120e24144428897114e22dc46688e7118e232445e88bf116a229444a888310f621f406484070ed130266b98d671a7235ac6b78c0d1aca322c6048d691196216c472887111fe22144708897118e229c45b4d739ae6359445c4d739ae630344544d739ade35cc44c4d6f9ad635bc4444d6b9ad634e44394d6b9ace35ac4304d679ada359c4234d6d907e34dc4204d699ad223b26bacd751aca30346b98d6f1a7235ac480890311da322c4728c09119622e44548899111221cc42f8d6990a61e9c42a4c0991da22f43dd88be991723b446987c111a935d66ba8d6f1ae635946068d391ace23a447588d311aa322c4398889113222a445c88cb119a22f445b88a7112e22144388c09108e216c0508852981320fc6048840991735ac6b3885f10c221544238c8b108135d66ba8d65181a35cc6b78d391ad6359c6b188cf11a222f445c88a91132221c444887b10e6217c43088531092005441588309adf34e46b788749a7321a469c886a9aeb35946ba88ba9acb22b46a188ae9aeb30346ba88aa981b227469d889e9aeb35cc6ba889a9ae735cc6b7888b111a21ec43a8869181a21aa6bacd751ae6223a6bacd751aca21e26bacd751ad2219a6bacd751ada21426bacd751ae220f26bacbff17fa20a26b9cd651ade21da6b2cd691aca21926b4cd6d1ad2213a6b6cd711ada20ea6b8cbfd17f6209a6b7cd651ad6218a6b2cd691aca21326b4cd6d1ad220e26b6cbfb17f220926b5cd651ace212a6b2cd691aca20da6b4cbf917ee208a6b3cd651ac620d26b2cbf717ea20826b1cbf517e6207a6afcd5f177535865dc8d5f8f022eda6a9cd53154535766a98aa09ab7354c54f4d599aa62a726abcd531535355654c8d538eee2a5a6a8c0090fd6002a6a7c0090fd2002a6a6c0090fce002a6a5c0050fca001a6a4c0050fc6001a6a3c0050fc2001a6a2c0090f9a002a6a1c0050f6e001a6a0c0010f6a000a69fc0010f66000a69ec0010f62000a69dc0010f5e000a69cc0010f52000a69bc0010f46000a69ac7830ef21e52699c7810eee1e4a698c7790f061e42697c7770f021e3a696c661001534ae32f800a9a5319740054d278cb6002a692c6590015348e32b800a9a4319540054d1f8ca6002a68ec6510015346e322800a9a33190c0054d178c82002a68ac63f0015344e31e800a9a2318ec0054d0f8c72002a686c6370015342e319800a9a1318c40054d078c5e002a682c62d0015340e315800a9a03002c314800899ff002c313800899fb002c312800899f7002c311800899f3002c310800899ef002c30f800899eb17040034cf38b7e001a678c5bd000d33be2dd800699db16e40034ceb8b6e001a674c5b5000d339e2d9800699cb16540034ce38b26001a670c591000d337e2c7800699bb16340034cdb8b16001a66cc589000d335e2c3800699ab160c0034cd38b02001a668c57f000d333e2be8006999b15ec0034ccb800e15e40024cc9800e15dc0024cc7800e15d40024cc5800e15cc0024cc3800e15c40024cc18ac2000a65fc55f000532f62ae80029977156c0014cb98ab2000a65bc441001532d621f800a996710f40054cb18876002a657c439001532b621b800a9957109c0014ca9884a000a653c42300053296210800299470edc0034ca1876a001a64fc3b3000d32761d8800699370ebc0034c99875a001a64bc3ab000d325600183a90001324e1c6800299230e2c0014c8f86fe000a646c37d0005322e1bd800299130de40014c87859e0022642c2cd0011320e165800899030b240044c7f858e002263ec2c5001131ee15d800898f30ae40044c77856e002263ac2b5001131ce159800898e30ac40044c6f855e0022636c2ad001131ae154800898d30a9c0044c67854a0022632c2a30011318e150800898c3002414f800a98bf002414e800a98bb09640024c5b84ae001262cc23d0009315e11d800498ab08e40024c53846e0012628c2350009313e1198004989b08c40024c4b845a0012624c22b0009311e1148004988b00141138006988700141128006988300141118006987f086c0004c3d8432000261dc217000130e610a8000986f084c0004c3582d20002619c109001130c60838008985f04140044c2d82060022615c101001130a60738000984f01dc0024c2580ea0012611c073000930860388004983f01bc0024c1d800201ac0014c1b800201a40014c198002019c0014c17800201940014c158002018c0014c13808e0002608c0450001303e0218000981b01040004c0b804e0002604c0250001301e0118000980b00840004c03803e) (q (ReplayFast.packedGroup 6 0x17ac30b4f17837607043ba8f1589f61dc2789c05f01b53c4605f8e831a5d335e30b8cd70c253c3e27885149e1b1da406e87b901bd3bce77986cd0ee13c2e35387fd0d413c263b4805701b93c1e2b5856f041a1df2782c6a5100e1a8a6fdc5db1bf53c0e20f87689e03015413580da9dff37b416e8edd0d3d3bf66bc805500b63a9c3be4efb9df60c543c44efb8de21bfc3c383110ee53be6107877c9def1e2427886fd0e793bc6778879b1b293bd637387849de7386c17b87849de31d9c60f8c2500313bbe07187689ddb33d46984eeb8dbe1e12774cecb1d8237da773c47f090a3b960d5877298131db40888c089dc711dc23e876d0ed604440ae4ee19af2015c75c877c9dbf09ec13582750c263b762b5877c9db71e243a486c109f21cf26efc2e91bbe1e1276cc76d02ba05946158c811a653b5e3c2864d0dbd3b5606d87689da71df43358d290aad3b4604180791a5d3b3e101877a9d9b1da420e87f9083d3b2e34386831a693b2630986150baa17b46984ec78eea1d94762c4770a213b0e19c87df066d3b0634486851a693afe08a876a9d77043c75d4ebd837606cc744847f0ee53aee08881150ece0f2424f4eb98eda19ec75bc47708d53ad60c086b7093d3ace3c286af0ea61b7a758c78702b60ce2757c2550ef5362e3c287471b153ab63b387a11d513aae19d87869d53006c3b34ea78ed2176421684169d3f3a7c59e4e9d9d3a2e2a752ce9f167d3a8e74f8b409d433a745c64e9f9672352459d4e9d970e353c5c44e9b890612a2723c45f1c8d3a660db8771036e06cc0dd877308fe12ea72ece5d16a13a5e72e8b529d2b39745aa4e9396c20a145b14e9184c608ba73fce1b0d8239fc3c44e8f9a9a0aaa746c76907fa173420d4e8b8ebe1dfa744c4e30ee53a1e1de83cd1a613a162f385e50f0e09dc3be4e7f9a9239fa741c3fb01821dca740c7750856144273fc27f047d39f60ce877509a206543b74e7b8d5e1adc73cc3310f0d39de3ba842d0ec6144273ac2090ef539ce103877a9ce3093c1238d2e9cdf13ac28b4e6d9bc61b7c687864b1a6939ae12682451a5d39a63ba8749189f13e428b4c4d8f12313462783489b1b1e143aa8d8c9ccf0cdc3c34e658d5e1adc731c3330f0d3986237876c9cbf171c2e98d309cbb2d346a58b4e9cb70bac642c6bb0edd37d62328df498fb1db463e8c8302c531fe3b68c7f190a058a72cc2c30ed5395e37287849cab1a8434f8d151a3a34d2700ce010302127a729c5ef1a61393626986af0eaa393437284b10a2939462e685e11a61393e0b8876a9c9b1dbc35784d30949392e35685df0b09392639d87889c8f116c69a4e458ede390e23f84a69c83360c1e283c31c7f036c71ec0550ecd38ee23f84a69c6b35343388e349c731e2439c8cef0e7938de2d1859d1a6138d629286349c670e3c20f4e318d421dfa717cce11c5b325c6984e2b99c234c2714c481196a12f2713c1970ed538962f48d309c471dc4240845709793886698848307aa12ea70fc1b1037e365a70ec5e90b92186270dc6c90d861dc417d87889c331b2427c84eb0dca1e243b98ddf0d5e0c2c19b4e1784f609d43098e158ace1df2709c3a10ef9384622584451a69383e3c386af0e35383638d87869c171db408e815c9c1310b43b4805700fe036a703c30d0dfe1e22702c76d02c6380e09e81431a65380608a844d0ed937fe3b986f70802138a6fecd830102128a6fdc7690bba175c06f8df980be1df26fbc34b0f1137d6233813f1a6a37ce6a78d329be3092c1218d2e9bdf0d243c44ded85be19f43b64deb830e1dc26f4c77501ea14426f3c0f901f6379628887749bc71e1437288150dc53786105877a9bbf1adc177876e9bbb2fc46004ddb97de30026a0cd41163137666a08b169baf350458a4dd59a822c4a69fcd3f13d1374e69f89e69ba334fc4f24dcf9a7e278a6e6cd3f13c1372e69f89de9aeb35d44bf4d719ae225aa6e4cd7112d1371e6b889669b8b35c44b24dc39ae2258a69ecd3d1289370669e89429b7f34f44a04dbd9a7a24fa6ddcd3d127935ce6b989329b7335cc4984d6f9ade24526dbcd6f122535ae6b588de9b6b35ac46e4d859b0a230a6d9cd85118135966b288b29b6335944584c0d981a228a6d7cc0d1141359e6b388929aff35fc4404dad9afe21fa69ccd3910dd36ae69c886c9adb35b44224da99ada210a6b1cd631065369e6b188309b4b2fcc40e4da38f061c026d0c7830da1367e3bc852e9b3b1e0c2484cd199a217146984d9b8c26185466888131a6136663b380170f2e00626cbc5170ee9365600e87669b271dcc185813d02f606b26c8c785099e1abc3734d8f8f0a134c6c6c6af0dbd362e36086e09b131e1c2ed87149b0f1dfc2b5867b0d3d30260b6815c9a832c3c6a08b109a7f276c69f89dc9ae735bc48c8d731811360604d809d0ee234bc1f28d471a6135be6b58d6f1b0135ce6b78d7311cd35ae6c28d6b118935be6b58d6f1191361645e88bf1b0702143b483cb01121d9a6c0c8e311f223ec64588dc9ad735ac6b288b49ad735ac60688a49ad7359c6b588949acf35fc6b388829aff21ec43e8d799af21da41cd83a30ece01743b64d7980b201843b3839f0ed935d66b88d7512d935c64af8d4512c135d66ba8d731ade256c4a48d7d1ae223f447288e711a6231c04f88bc9ae334f46ba8d671ad6) (ReplayFast.packedGroup 6 0x12dc3b850898dc21e12843c6e90f0942162728772a107128c3b75081897e1dc283fc4bd0ee141f625c8770a0f7129c3b75079894a1dba83bc4190ed141d638a8786a0e715543be50719a96170a837cd510cc541b66a28442a0d7350c1dc4d8181223602834cd490b2d419e1a38788a0cb069c3b95063868a1e22830c34d0f11417e2a9877ca0bb155c3be505b8a6e1dea6d0ce1b1b4134ee69d806ca0b3058c3b6505782ca1db282ac15d0ed9414e1828784a0a30ce43c3504f88361da2826c4170ed1412e06f8768a093127c3b7504781c21da2822c2110ef9410e6a3822ea08303743b4503f802e1d9a81ec5350ef540ee299877a9de7349c7794df5828e37d281cc173091e1dc2632c76d1f8205740a1813d18ca34ca81bc77505ba1db43bf84770ebe145a81ac7750ec640c2819c76904ea3c32818c775085a1452817c7850d6640b63258ef4a057153c3be502986a60d6c3c487850d7a1b82703cefb1c0e1dca813c08f013234ba7dfcd470b093bce68c8fb69c37386c7794f03882e3c0c6668ceb1f7d40966a782bc9adb35b442c4faf9f5e27ba811cfaf13e140867d789f29f5b3eb4520501f9f5a290a80ecfad147d406e5328a68a0332994535501794ca299a7d5cfab14f140567d58a7aa0273eac53b4fa79f4e2cca7d4cfa916b535366a68b829f4b3e945c94fa39f462e6a7bfcf7f17813dde7bb8bc89eeb3dd45eb50119f5e27d2807cfaf13ed40367d68a44a0173eb452350099f5a2922803ca6514d940165328a6ea007299453850019f5629f27ffcfab14fd3ff67d38b349ff73e9c59b4ff99f522d727fbcfa916bd3fd66a68b849fe73e945ca4ff19f462e727f7cfaf13f13fb67d58a809fd73dd45ec4d719ae225f27f4cf7f17853f9e7bb8bca9aeb35d44ca4fe588c6117469a4fe38ede3f2424f83cf1a61386e17a8e1b0f093f863c285ad09961b927efc2e105ca34ca6fcc76d0cf219d46fc815e9fbb1db433c86751bf2057275bcd791bda056475b876c9fb70d8c1b0878c9fb300f401f85329faf1db402f82dd02b93f5679781aa9fa71da413080b901c13f4622884471a69396672c877e9f9f05b43b54fcd8d823bd27e5c69f0efd3f263b784a71936127a7e3c1970ed53c16110877f0eda1a7c78286471e493ee62f18fb89f8b35e402f84169f87346469a4fc182c21db27dfcca31a613ef630b8417083633c47434fbb9a9e34d27dcc6750e3d3ede65a8d349f6b19d43be4fb39a4e34d27d8c78906161dca7c7c76f09063e3a6dcc56b0efa015c6d34d7388fe12a26d3c56b1e0e07643be4d6387e60fe46984d7d8372140c3b84d3d88f21dfa69cc76f0952200c2504d7f88d61db26bdc0bd1a5d35a66b488f49aeb35d46b8cd711af635ac6c28d65181a359c6bf8d391ada21644298d3d12ae25246da80a311a535ee6bd8d6f1a7a255c6be88f49af734f44ac8dc112ae35ec4964d699ad2322c6da88f69ad335a46b688591a7235fc6b38c0d1aca361464588d89adb35b46b18da5103620646d3882b0f3220b269ecd3d1ae636dc48389051b72247c3e389209f5f1dfc7d7876d13da11e44f54faf93d6393c4f64fad9cfa28f27d5cfab0ee63eb43ba8a75036a29ca7d5cfab0f1229d42808a729f5b29d478e8a729f5729d478b8a729f4f2cbc6a38b309f533ea43be8fa70f0e175c5ac4fa79f4e1da45ab827b16b13ea67d3876916b209e45ab4fa796b23a145ab4d4d96fe35345c04fa597221dfc72c8b8e9f472e5c6a88b989eeb3dd43b98fa30f0e2f547038bd29f472f4c5ea8f751cb71be43b94f7597aa3bec5e94f7f977a3dfc3c28f750f0e396c5df4f7f977a2efc7ba86b10f0d3dde5e28bc71eee3bce77987889eef3ddc7bf87849f4309ac1368f389edb017c7b64f8b9bbe3e2a7cfc77f1f3b19343534f9b9c361b046f74f99825e04a43c54f97954a147c5534f95956e2ae429585290f193e4e3608e569f2301ec0438f309f1f0eec2524f8d89761dc27c5c71106613e260e987749f0f1da46bc839d1daa3e1603f87669ef31dcc2758f789f07352c6984f81890a05e43b84f7f978a0bd45e34f7d89521dba7bdcbe317cd3de623f8e889d77043c75d876e9eef2f1470d8bc69eeb2ef46ef8bbe9e5711fc7954f73835a1dca7b8c1890ee13dbe09281210f153db616e81609ed707d43c54f69894a0dcc2534f67894a129c6c187f71c7d3d9609381311a653d8e16c8d329ebb3d743c44f6182ca1eb40b14f338eda3ccc0b14f4d80be3d327afc25d04ca34ba7aec6c11ea93d6e38e87869bc308143cd8de09cb3193c72c87849eb334e46bf4f578d4a1dfa7aac73d0f11392e2918e4a9ea71e2c01881389ea32a942938aa69e9f2adc55c81ed03f21e2a7a6c77d1af201542a98f4b8a3a1d9a782cf051e753cfe79f8f149e0b08843bf8f050ef53d261ea83db1a613d1e36087409e8b35e402f8f149e8709041248f2e9e831cfc3c44f3f8efa1fd42ab4f3d88ce05143b94f3b8d461dfa79cc7170f0d3c562a8877c9e3b3c7478a4f378e321e1a79ac56d0c253cce3b6879f02c13cc613e827f1a5d3cbe05980b91a5d3cb633d856b0d453cae3b884eb098212f2794c7730352309c0d64f278256048c6994f2588de11ac6938e109e4719dc33e8f21866a1e1a78fc53b0a8a1e3278ec1bf09e61dca78dc77d19ce33b42ab4f198b8a))) (q (ReplayFast.packedGroup 6 0x42fc86150ed9cb24232875c18b0ee143a66fa90dea1cf015402f877d0ece199c7e850c395ba2b645798aef204240445918b21218635945b98d84a1cb13ac27c8fb0a1c70c1c187878909e21dca870c46920a9437e23f9084a1bb068c82b50db86161e247658f54a1b31dac3e9908ca1af00e43b350d58ad240ea869c30b0f11434603e808b1a5d34868398d212055433e30a8cdf1b35359e12985af0f093dfe1ca878c9f472b4c5764ff395a62ba2750caab157536be6d78ac09aab2aac5604fed9fda3552809d0131aa9407e508901ea03b284480e4e9d9d3a28027d7cfaf14013a564cd89ae9d2f266c4da4e5d92ea261a6e1c975131935a66b48dc29b7736ec6e14fef9fde36be6d78fab9f563fb67f68e5d1d2e3a5474ecfa51d3938664028e189f4b3e947504e4d9c9a1dba7d2cdc51f493d9e7b387689b8b37147f94fbd99ae3ef26e2cdc51f4635a66b48f7e9adb35b46b34db59ada36d26b5cd6d1ad543166b690c49fdf35b47f74daf9ada36ba7d5cd6d1f553fb66b68fec9cbb35b472e4e979ada3a5a74acd6d1d293a766b68e9c9d4335b47504fa59ada3e927f9cd6d1fe537166b68dc49f4735b47d14f7f9ada3dfa7accd6d1eb13fa66b68fe89ad335b46b450cd8a161b4a865c5ff0bf943262ff83a6a18f1c142494d6f8e0614c26b5cd6b1add43166b5890e9b6b36d48624f599eb2242a7f4cfe91215359e6b3890aa18b359c4884d699ace35a27f5cfeb17bd357e5d78d5e9b632eb46af4ff59fea2e926c2cd8517493fee7fd8db09b97372c6d850c39ff62daa860cdcb16d5350657c8d40a0472be481150bf95ee408a72dcacd15c136965658ae0a0072b345714d539aa62ad280bd0171569402680490029d3f3a7c8015015a01240526d5ce9f20293fc65058a209b83282c5114d3f937e34fa7d4c9bf1f5135d66ba89a69b6f36dc6e04d6f9ade3fc27accf5911e1359e6b388f09fd3359c7f44dad97c22f9a6d4c82b1b5130364168da89fcf20ac7f34db3905a3f9a6a6cd4d17453ff67fe8db29b633ff45b64d659ffa2d9a7d3cfa716c936ce7d38b689acf359c46c4d6b9ace35aa7accd671eb13fae5e88fea9eeb2f3c7ba4d5f976a357a6b0cbb31ac13fd65bc8ff49b0b2ddc7fa4ffb964e3fea6e5cb251ff535065868d40a0472c2c6a04dd996123762810cb071bb1375e5828dd6a0232c0c6eb4dd596023752807caff1ba93fbe7f78abc9b5f36bc5564fef9b5e2aa26a9ca951aa5405e5498d529abb2a446ae4d57951e35726adca8d1ab535665458d589f573eac6ab4d55950e355a6d7cdaf1aa93eae6d78a88a007298c801501594c2400a802ca5f2009400652e9004a00f296c8034fff94b2401a80cca572031406e52a90189fdb3fb480d501394a2406a6d7cdaf20253fb66d78a52a01328ec8044e9f94724022805ca3720153a9651a900aa01b28cc8064ea39462403280fca2f203d3eb6516901e9cbb39747d6501d94523eb26d7cdaf203939765158daf9b5e283a74bca131b5f36bc4ff4e959b5e280a69fc9d71a7d3ea64ec8d3e9ba727546e94ff993a6374a6e8c9d11ba13fde4e78dd09b9f27346e74dcd9396373a74ece9d1b993ebe4e38dcc9b5f36bc7d74e9d939236be6d789ac9d4326c46d7cdaf13313e964ce8daf9b5e26127f9c9891b5f36bc4b94dc59b5e25da6e4c9551b91371e4a98dc69f473e8c6e24dc3929e37126d7cdaf1b853e8e6d789509b8324bc6e04ff1925a37026dfc92b1b7d36f64948dbe9eff3dfc6de4dbb924a36f26d7cdaf1b753dfe4938daf9b5e24226b4cdaf121935ae6b58d689b6b36d46b44daf9b5e23ba7f4c8f31b5f36bc46b4f599b5e236a6b6cd6d1eb1376e5f58dda9eef2fb46ed4da9903236a27f3c81b1b51357e6af8fe69ac335847bb4d5f9abe3fa26b0cd611efd3fd67fa8ff09a9b35347d14ff59fea3fca6a6cd4d1f493fd67fa8ea09a9b353474e4ff596fa3fd26a6cb7b1a993fee7fd8ff69ffb3ff47fc4fa79f4e3ea27fdcffb1d293ff67fe8e969f4f3e9c72e4ffb9ff62d2a7fecffd16913e9e7d38b469ff73fec7514ffd9ffa3a927d3cfa71d3d3fee5968ffa9ffb2cac7fe4fa796523e9a6aaca851aa9400e8018feca00b40147ff5007a00e400280cd0192029406e80d8faaa027404c5279016a03b289c80e4d3f9a7e3fba6e9cdd3201d37466e890109b9f373c8104dcd9b9a408a7d7cfaf138a372a6e1c94d1b8536ee4918dba9acf359c6c24daf9b5e36ca6b3cd671ac936be6d78db09acf359c6064daf9b5e22446d688571b5536a66d48da5105d3bee77d8e5aa17b16ac3bd50bb8d6242e66ef87869bbb2fa46ee8be517c62f846ed8bed0fe22faa70cce190f093d9e7b3876e9f7b3ef43b44f259e4a1db272ace550efd3b2670e8ec89cdb39b43c24e1784d6385a7c3c3a11f0d3f7633b8fdc9dc301547704f0f9e1e1dd2725cd471c953da67b4876e9e5b3cb43bf50b79cde1dd2748cd471d2138ee71d876ea16b35e41d24e09886a3822785cf0b0efd42ce28b87749d5b3ab46ca50b19a6e00a2857c1af0ee542b60d48772a157060c3b850a989ce1dca853c5150ee94296238876ca14711b43b650a188de1db284fc6a70efd427628c8774a137144c3ba509982be1db284bc2050ef5425639c8788a1271cdc3c45091883a1da2847c0190ecd423609c876aa117) (q (ReplayFast.packedGroup 6 0x47ec8615199a3f647e48cc4ffda3f63ff28dcd1b9226e3fba7d5d1b9226e3eaa7d2d13723723e926e2d1b9226e37126bacd751a7d3ea66ba8fa89adb44dc6b64db5a26e36d27acd1371eb13fa689b8fe89b8746e46e14d69a26e35a26b5cd6b1b91431689b90c49b9747ec6e54dafa37244dc6d74ffba3f63fea7fad1f91fe939768dc8e5c9b0b47e46c24d4da3f23532860d1fb218135968fd8d649f4f47ec7d34feda26e46e47f64e9da26e46e474e5221a37225e290fd1b912f535c66b889929f6b09a47da921d84da09ac83a521b85ba1e1a675cc9d19d634c290cd0bb05d61e1290bce1b05fe422290ac61319ae185c2d09156a42700fc3b54e1f9e2e1e2427c84f10ee2387c3b94ddf9bbe1c2c7038e66a4231e142cf84cb241f1b1c6f1520d80ae09d476a4d079af20e746838ed4a417386c3608df6a413150429c878ca40f1e24360909498ab313462a8e72a40b35e41d090549d333d2469886c71d31480e0f1851f0ef53046573854715c941ce67690729b33423c6cc8c110f1548066768d30a3ff1dec6ca908f007e147c81d51fd8216044c6994db7a01e37547f9d1c11fe5385613a8e149aef1bdc79c503982ea40e43b94d759ae2265c6ba4d6ba26e35ac490891f1aee36da8e0cafb23822bf28fdcb4323f61dec6b38b44a3f72d0c2d58b44a3f31dfc5d08ded173d35c66b891b9a3721d9c3b58971023225ba8dcd1b90eda25c4227896ea37325bc75f8970a26f44dc3b54db7a18a36da8aed15d23721dea8fbcce91a6147d635f9088a3e71b047f04fc38cce3f0c87d51f18f0e381c82851ef954a078c5534fd59faa1dca8f6c78704ea39e28f5c4eb0a3547a66118d2ea29b0b048a650458ece076481f4ef99df21f6482251818862184a6f6cded0cf21e1a8b2c78922ca46028f3cd451a6940a63bf835b0f0a191c81451e58cee1db40878fdca3c745f483f51e19dea202472b4ded9bda1dfa683c2750ef935f678b8d7c9a07340c6834f1384ea3c4a69dc0511a75477e3629088a3bb35e481f51db891241e28b9c76d0ed20f248268d79073241548b98ed8a3b31db416a81431f81475e7b591b6a3ab413464c904ea3a71da41cb83c9209947467ef8df6a39f050c7b951cd95721f6c55b51cb954a079c5534e83a18a241c48283fd1d0547265028a14a38f2d845b191c585120a1c69751c391a6026c46a4e8391da36d474188d2a33b00ec8ce51c195ce1f7457251bf9c4a185a741c8ed1b6a431446a89051d0636028dec7891a6a3b2c3658f54a37705040278fc09b533f9c1b28da8a3732a942908aa6a36f425c3ec8e72a36b00d4088903ea3672ae40f98ab6a3633cbc3b9519fa33e3cbc82551af9bf6397c6a48f2ea35b120469a51a99af217748d44d8187be36028d5cfe706ce36a28d4c4151da9469e76a87c701c9469677787ab208d468e2ee85d70bb64686789877ca33f097c1388d2ea33b087469d519b812234ba8cccced0bd62b9c5b090c2a32f13fc360907ea32b234c1ef88d4a3273eb480d51919a8a3f7a788c3fd1e2145ee3be856722f5463e22487669e233c441fa918d9a9234c28c5c647213d462632386c51de9461e02680530f1546165b085f716c5460e04e8d2ea30338947244da18cda19fc69a4d7d9afa1e227c1c3e51f0634ba8bec45922f9433628490cd1b4145e68bc8d30a2ff260c7b289809c5733c4715517d88ae34d28bdc51d205545e671286bf1c9145de2b385a70c2545d688e85991a6145ce16d877ca2e32ea47ef8ba6a2df0f243b34f358b4e3cd28b6c7850b32422466f8618a2d71dbc3b485a10b3234c4743907922d3328c848516787fa0fd46984e3f877e38fa8b2d08b194241fa8b1cdb11fd545868978db0a2bf0fbc1fb878ca2bb2a940ed8aa6a2b726ac0a289a8a2b3076402d903ea2a7326c8a9515799e234c28aacce11f19454e64b8f8ca2a31dc43638ce12115393e727876ca29f1da479790469c8339041e18768a29b075c747514b88ce119469a4d079a0e3baa8a4c1d52085451e2d68ede9bc337843bd51458d6a17442918fbea23b389488e5143878241328a0ce250c3144fe6708d9aa27b26ac7f289a8a27707446f251398ad6433a71ec3c3078a38f43b4513790a600fc42a513593f63e044fe513395ce2b94898854307a20f5c698513195ce2b94890853d0f1944be5d48ec1174d44b672c864d225200f43bd4fb189de13f47d8512b930604b44c051298f9e4232893c10f022a044482483c50ecd449617681dd1d1d43e617690f89ed707ac7b551158eda050488a4e258bda3892891c90701762412890cae70a922b9288fcab903ee2ada88ec6191016185288dc7890f0a1d7c3608edb0d2e3bd288cccb1195e421288bccb1195a41fa87dd0fb1ead38ae64e8e2a996f32dc845511580964262889c6c11f1943866bc90e0a223147481d510fa1ca365a886cecb213d442e3338d34a2133bac6878e56a20f1e142d88ed69d730e7475c510585820afc699510397521a2c5d351018c8e34d287fc76b1a663c9c87ec2bf211938d6359864b1c6943ee4068e30a1f3077482150f783c23a3a87ac74d1d963cea86ac77b0b6243527ccc6c51a6943563bd851d0c9a0e1486a4f6f9ede3e6469950f39caa3bd286fc7731c0e439486f4df58ee637d484250f187a634c2877cae70a862b92861cac9158a) (ReplayFast.packedGroup 6 0x44d450689b31ba2281c50c8ea31ffe356c55891f9155e356480d8e951f5a373c8e44f519ea247bc3b35159a2b21d9a91ccbdd230a3dd47d39238a5fb050409d92fb9ed6380a780c76900fe3c02940c7850b4e4a0297cc48320f14bde90c86af20a13d567aa8f14a5eb337c6984d7d9afa13ac7c451f18e1647c27aacd291a4a3d52979c0f904d63902978cb611ca62d8a977c4010ee54b961e28767078e0f0c1dd8d8300aa39049728eeea5db02cc7978df105e6414a975c9c122b626ca974cac915ba2b7c56791cd158548de6b28fa716e648da973c0b91e6234bc1798deea5cb02d46ff918d1ebd489e9138786a3db0b748f652e385b6380a970c78725c21db28e8d1d10f1149565778aeb1bb2375c92a52e198fe0b4c82852df9afe32bc8504df3963a485458d4fe59fca05246f952dd83ca410a96dcded0e1a47c296cc399243e1db2945c7530c3538fe3b48d831c7d4aee3c284c925754526127827122913afe75f928b0ed9347e83a8d1f1e6d4b5e326877b007a1daa96acabf20222b6c5774eaf8b563aba6c4c7870eb641d285cc4770a35390e2608e42a433486485c52338f0e48cc6c44e99836e3a643b850d7a1ae4112969d2870eba4b462b58612a59f0b4c1878f209f9b1d147e652cd8b4e1dea93fc78524fe16b477552cb9a4e348c84252c98ee63c4483252c7a1ca4272962c13f1a6530866108ee4a5871dcc275847f1ef234ac854508f9b2a1e6c8475073a0e634c28f0d1e10f094b066f686751e414afe742826b24dd490674285e31e41316e62d8c53248144ee9438d3d22754af669e816d21354aee3c286c10e92395a95cc1bf1e2e1dc42818788a56f03c46f452afa55e3d9270fc1c51a7a387c6cb52b5a50e071c8534ff59af2017c02d876922de3fd2959c66b0bae1c7a958c4c90d8e422277cc75b0bae3ce28b1c7870cee38326d6c7891b5a440c8b14c878efa32046438ef89eff0e4c7bf52899d8e1db2849c0f9053539263c48e49102e424a742ce8525121da2957cd5122f94ab67938f6520fd4aa66bc92a8a3c7478c3b852ab9a7a05b46f252a99d0a03648264f0f8eda1d346f28f0f1a7a1dcc953ce0320ad4a9656891cd159d4a8e77d8f38a543017c94c9256a53f37b433b91eca5374a6c3c3529d9bda1c248f8529b85ba099c73c529988ee1db294bcf2f1a5e1dcc05a86ef09e23a2294ac7751b2e3e8470f84eb09f23bec94a878905e609fc93152958ee609947d08f2f1df63b92949c5270ecd4a460c8876a9c9f0c2c7ae4fd98ee20f947c64c5d8ed21abc3c38261208e31747324f4b806a3d2c7ec4d3d9a7a393a683c3971a0d4a3e2068ed4a51b19347e5521f85ba1df26f6cded0efd357e01a876aa2e7474c8b94d4d9a9a357a6b8cd71134935ae6b5921ea387234c46a91c31b021dc2945c44f0ece047c226876ea513177413d8786a50f03d43b4842f01fe1dd2726ce4d0f093f0e3388fc2a33f467c3b4525b9a16496a683cd070ed143d687a877e9e073c0c3b452859ae61dba93ad2750ed149be9378768a31f02048c7524ba4961e12921d2430ee9483690687689fdf00f43b55197a32e1dc28ddd1bb0ed945162d091449d733ae43b64df98cee37e285dd0bb1fdd421e8438784a34b46943b45129a2521daa870cebf21c143ee87d877e9c6b114471a51aba3561d9a941cf811ee54a06775927f8eba1dfa885c671221549f633a9074a4f72ae42968ab6a4bb2b5456b925d15a149e63c28bcd0d5e2f6c7f5527799b23bd2729c5eb1ca549d61e4927387324132938c1110ecd3e5e8e58f970ef949be21583c3209949b63be8c85885a176430951af8bb646bc3b45219a4323212935c775086249a63ba84eb214d499e70d8efb0e42498a932c775086213546f25191a3223b02931c7891e2e37ba930c775098e38b627c90a6a3e747cc3c2503993f640e44fe4ce599ca38b48404ce99c1e33a483a525f8f0e1a042e59074a31f1dbc6c1807f231e412292ecacf239a3a8292dcd35195a32c4840525985021e2a7a4c7711e9241f292bcd7900be35fa92acb21245932de3b886c1196e444a929cd7900aa428a6bdc0b51af549463908e56a49f37649168b21249b40446eb91c115d535de3c385cb1aed492e35f859f1cad49266bf87d508e5444e8898770a48f3bec7b952458dda34c26d0c7871b4234d43758e0ca4871d7c7625241984234ba656cd0b195a34d2672d07f19ca4202646d03b191a416a843d0871006422291fcc7918ee37da91ece7d032606340c287851cd21dc27fac769085a3fd291dc7691daa3bbc1398f2e9d27176c3b44ff58bb641327fdd0bf15e640845918aef20222c847fd8aeb201e2c7c7fe8ff516e62dd45b78e931f4d48e66b0923796e235345d5522191a6024446a4dc79b8e488291ac9ab08c226a2916cb231ff6359491652338cee1dfa918c4871a7145762cc85a11a61472e8e5915d0ecd48be7fd8ffd245b2dcc6c2522b930645f44c052298bb610b4309513593f627f489a848b0ee5489e16e8e78a0e314fc83852258ee211fc840522389323e3290ac56f0efd44fe27c87709ec70b4c7b14c97992e44fc30a51d5a09e475490a5073a0e6186a6e4c2511a7f00dc0574fef9cb20c0477550c3866e1e1a755c787060e0b4c75551fb8f0e43947334e8385ba1db4763877ea26f44dc74151f9a3f2)))) (q (q (ReplayFast.packedGroup 6 0x38942eb8cd10f0e492c35f83532052126c24c86b3210e35fc85186970ed63d040c38d2b1f6e41f298ac56b223a184c3c485d706a61e1a6c7c7850b5a15ac3ba87fb07860f1c1dd8d831b1e4a1c76a8e852612186c3c48f5b06a63e243e8876a9eb71e143c386750d5e3d6c6f192f599de4bd26c7c56b1b06184c8678e850bae378c76a9219039a399a77cd30d0eea06643b54ef18ece3094778530d878a1d9c3fd83c31b064c343c2875f1df2363c1359315039e03e497992c11daa411c3b68d791dc211dc24d876b220e061c3bd87711e0a484421884770ebe1fec1dd90b923d613e43b987891e8615ac84985ad19a20a1430e5315a61a3be46c783c50ff60f0c1e383bb1b064a2413587850ebe1d9c2188ed51bca490c89d8ee30eda1dac16982d90222415c98a878906a24b543bd9311220d4b563b587670072365487fcc311a663c3e882923f21194c563c2875f1bca3b8c921876d0ed6044416c82d3227609ac98a8f0f24c231843b882991cce4864883877b007243fa6c7c7850ebe0f143b387fb078e0eec3c386750d5e33a490e91071a621dec2cf92111b1e1dc472c876b030e00e496a8e410eda10c492152d58ed61d7c943913b248644a4088876c9df31e143af83c50ece1fec1e183c70776360c77c856b086216b496a90cf1bc6126c77080ad1da94c363b2930d078a1fec1e18d831f4246fc61f8df725121e24135843125da410473382e705fa4b9c6f787731e62316c9348c2721561dc43e7876a987f06643b54df7886243aa8dfcfa1261a0f1c1dd856b086244748df8df703321daa6fbc78908620f143b387fb0786360c9448ec70eda379469e8ee30ed60b640c581110ee2415c9358773247604ec0a08e03247e0bc486c8df71bde00cc0158c3f18521e2a8dfc7891a920bcc6988f191bdd44762b5911d237d3e867d081990ed53e861dd83c70f0e19d41e287670ff63e846bc8e3d1dc21db4225849509361dac92f847722c6062c6988e610ee234ac70886cf1e92344c779856b0d513e863c3867507760f1c77c8fa1261a0f143b387fb0786360c976928707ce3b547778fb504ca126435c92e70ee635dc6988d491ebe02d494a847720a61db294acc27252a1dc40c5876aa0a71dcc69e84770a1a42a43b5818b02221dc47c690570d9e452a976c7890cea1d9c6f28d3d08ee3b8c3b5876d031604443e9877120ae49a43b9813d02764bb476a904101ee03ac973824b1896410c63481df1c061dec178856920a647447ce4c4b85fa312c6fb8def187e3662976c7c91f6a09741328eef24321abc9764fa18ff643ac9438fa11c7a1db43b58477031644fc6cb4fa187860f1c1dd8d831daa3bbc7d08fb504ba099424c92969df31e1c2b584311df2175c989530d8eca1f5c986834f0f1210c4875530d8fae0f143b387fb078e0eec3c38675261a0d543c490eb250e0fa41f3930f1af238f4770876d0896111424d925f08ee458c6d08d311eae34446cb530f8786360c9878ed4a1d74984875876aa61b175c986530f9d0a4c3a88eccd10b364472792cf3b1e4a3f2a98ac74d0f0a1abc9258d310b961bb498a5245a48a0d7c1ab85cb0f0a4c2c3c452e78f1202cc97352978dda463494b4d119a22343c39390689e4b343479253158cea1c7a989c61719ae33bc6985311a4321abc733528988621fec71e9288a61f10c43fd83c707764c3414c82931c824a22986c765086215ac30b8cd7230246fc69885ad0f1233bc3c2834f1df31e1c33a8ef8a6171abc9258d30a48b0d741af83570f0e1e143c486750ea61abc7ad924b24894c2671291bf07d2186a983c17f1c75319e7338c671e414c1601c903ea5ab1d748a351bf8e9646fa8fcc76703c2045c81f510fa21e1dd297cc76f0d5e131497c522d9be62b245628adf15e640846a0922d23f22c8495292d4a60738e46984f518b4e3b5a8e5c8ed1ad9493e6f9924ea46b1db402f8fc0a46348c43b74db79f4636da6bacd6b23de44d47cb8df3131e26844db8ff7140e28647518db51b7a371c4c5899f136637345028a151f5a401c6ad8ab10ee62934891901b1ada35646dd8aaf1cba2b1474a8ad91f5e2bd480e8d412026355456a924f95e2493a81cc77301663b9292ace250e6a454a80fcd6b1f5235c489a8f971be626ec7fc8a09143a370480a9017132e26444d089b71fee281c50c900b2002355c5598e5b1b86267c4d98dcd140a28548068fff1ab62ac45648add0ed6407c80d8d59155e2b1456c8af51a824b7c55f91c115aa495280fd135203d4b7e6b58d711f5237cc7cb91351fe226ec7fc8a09143a405480b8da5132e26444d089b71fee281c50c900b2002355c5598ac715ba408c3b58dc3133e26cc6e68a05142a40347ff8d5b15622b0c56c8af5204248b4590901115e22b5455f8aaf1ab2406c80fcfad203e28947d7912b1cba3a528dbd1b70ef53d5e7ab92df1d953ea66b88fa920721dcc6ba9235138540e66b88fa91aea456c4e04d719ad6265c6b85135a26a40e43b74f979f2e1dec8e58f510ef93ea64dd8fa8a603112c97fc6b3209140b63c287510d5640b26b5cd6b23df252c9438948a58b36d46de8dbf123e448c6b650bf9be62b445648add0ef61dbc89a8a0d217e47e45578af31ab2408480d922d1f5a2c8450a9011140a2bbc6e68ad913662b0c4d589a9223e4b128e4cdf30ede) (q (ReplayFast.packedGroup 6 0x43ac3b18784a1d743ac0cc876aa1d743ac78487751e3a1fec1f590a6a1d71dfc3b287749be31dd43af913b24863a643b55283a5061dca784cf0903321daa784cf0926121df46f88775078a1d9c3fd90eb08621dac3b682dd04ea1dd474c877f1a7a4aac84e875921ca379a875c7fb0efe43ac3ba4dad9b5a1dfa6f3ce630fda3c82784c77103161daa875c4311d8d3a663b681111fad37c66f887870ff63a643b8818b0ed537c63ba8787078a1d9c984877d00ae0f0c3fd83bb1b061dcc6f884310eb63794875876d0efe3b8c71e876b02a2435c3bd856d0b5200d43098d9b207e3a146a481e51e5e3c22875c7750f0e10c43ad8de508ee1dfa6f8c7750f0e0f143b393090efa015c1e18d8304d23b549438df10e8643aa6f8c3c526121df46c183c30f0e1fec3b9876704d23c2405c80b31be21e241aa80571daa03ac07b87751bce1db43bf87591bd21dac71e8111034604ec9738c4b25b9379e3b3826900ae3b543ba877f0eb2379a984d3090efd4b1e3b98fd502ee34ba8abc0b10f1530b65ee8ddc985f42b46178ee49b9f3d046e68dcf1382456c74a518d83be40fa606c7671b66303400880130f154bbe6aa8adb24ba493e57a8d41249d335e4828cd725de4632615cc2b185a3dca912d00f1f9d346e7c68d1b244944e66ad93149d331dd43ad926a99af241c6bd8904a4b30a0c92c511d8f0e175c6c452899b9a3d02874c77309d643a286cd1e321b1414e6b6901f9b76407a6ffcd5921454b7e96f8db0a53302c477751c9941a36d46de91ef1ad62684929898b133e26e46e99029143a3ea47529009202e1dcc526912322b640046b68d571b763d6c72e8e5b2391390674b8dcd1e8228547d690071ab64c5491690a31ab24b9680d9019149640748ad930d9d2a3eba6a6d08f1862415a847d08f0ecd3e9e6aa8adb24ba2bbc9268aeb2516403c6b28fcf16e63e9c5b88bb11a994c267139309261a1dd4972826b0eca1dd478e87fb256a365c7209298a5cb4c343ba8f1d26120f143b387fb07860f1c1dd8d830f0e1d6495a90a71b2e0f9c23b876d00aa39047778e3d1f6a068424c86af0d724b946ff878520a634c271ec76d1a7a415c088876aa6134c243b287750eba1e140cc876aa61315ac98683c50ece1fec1e383bb261235e471e805725121db433d876b223a335c1f48ebd1d3206643c24ebd8b8a186c6c7cced1e2944761e383bb0f120fac88e53098ad64c343fd83c3078e0eec6c193090f123c5c6c781b3036e1dcc3b8847f19ae4a1c1f483e71daa3bbc7c68e850c36337c698840119de3af266bc1b30ee606dc3b8847f1e2e15ac3fd83c70776335c668859b07b644e266bc1b70ee24c4c30b8cd722ae3af26c7c7750862429a89cd1391f194c3698687850eba363c3fd83c707764b1c3b68de7187e1dd49228f890fa21daa61fcc3f0ff64b1c3b6930d0f0a3be421890b9248643943b581870ee14b1e61f8d8f04d603cc7204c3fa61a1e1477c87871df619d43a88e0ea61b3be43fd930d187e1e1c3b5819903161dd43b884310ffe4b1a7cbcf97217d47267cb91c8a4bb3e5c92e51efa3de371a6f9cdf31ff546666f99198a26b44d48f78f9723713eae89a91ef1f553e968f78fa49b8b47bc6e24d69a3de35a26ddd1ef1b75354e7cb8d529d433e5c7504dcb9be6372a6d7d13523de36ba6aacf971aa943066f990c09fdb44d48f78feca02f3e5c80b4e9da3de44d474e4fafa26a3eba7d4cfa9226a3fc26e0d1351f5237027a0d1351409428e7cb8aae9f9f37cc58f4d719ae226ea6b5cd6b1321494e6b889bca49744d45035029a26a282298acf9715613d6e7cb8ab2a51737cc59050dd9be62c8a762cd6b131d30fe3ac877503321daa986d30d08621dd40cc876aa61b4c3461f819b0ee930fe71e876d0ff630fc7624dad976236b2986c7fb1b1e360c1e1930d04d63b546f3876d01f21dd494390411df20f143b3876b0222062c3b8926b21ca1dcc95e90dc9bcf03e43ba84771bcd4c366c78ef90786360c9868e8501e63b526c7cef91b1e1e143ae928b1af238f49448f5b262a4a1c21890291f114c5671e876d0cf61e143ae93150b5a0f143b387fb078e0eec92591390f12378c81790870616126c32387731c8e494a945cef91b1e1e143ae931507860f1c1dd93090f121fbc9458fcf250e10c47c4877520531f443b54fcf8eda1e143ae87fb0786360c8a38ec701e23b52945cef91b1e1e143ae931507760f1c1e193090f121fbc945928708623e247e78774a5171e143ae83c31b06451c0568ed4a61315ac6c19309223a3a149438ed49b1f363c94481990ed54a2694487749b1f363c3b2877503321daa6c7c3bb078e360c1e18d8f1daa4a1c92587891df24a2c3b887fb262a0c2c3b9926b03321daa925c74b22394a2e0c5876aa62b1e1c2eb930c9b1f363c3b2877503321daa6c7ce850ad63be43fd83c707764c24986878906161dcc6c7877124d606643b54d8f83161daa986c7871df619d479c4ef99df24c343ba875d03361e12977c90722464bba77cd30d0eea1fec1e383bb1df203e49228f890fa21daa922c35d248a1e1a77cd30d0eea3be46c78d791c7a3d6c98a80f11f114c563e8876a9eb70eec1e387fb0f0a16b47ad931506a61e227adc7850ad61e1c2eb8f5b25154c561dd83c70f0a16b498a83e70eda19ec2b587fb2612) (ReplayFast.packedGroup 6 0x65c6cb4f078ed601547838ee3064a065c8188ed49e0f1dac0cb8d969be31dac3bf8ffb033e1e14267876d08ee065c6cb4d079cfa371a7fdd1e522aa1dfc3b58d831ff61e142678d070ad61df413a8c4b1be23b541e4841108161d9c86b8da71d7e0444741850f1afd321e0c487709be315ac3be82750ada4854267876b007a4a1c078913b1be23b1c3b3876d1fae3db41e482dd0216044c64390331e0e34cc88281d5031202ac3b8909709d607bc8d84d079ff61e1478e91e522aa1dfc3b58d831a0e45ec61c83c9077e3c4c0c4877109d613e4872878906a2316c2868edf0b32332c8ae4edf8ee60efc1e48d831dbe366c88390471a923964797824f1b01316e8aa876b23ca3fec3bf87851a0e45ec61c83c9077e06243b884f90f120d4487284eb0322360c789877d1c6a1fdc2678f1d18b63f2c79d8e590c8e3ca46c0860d22ba1b6c79f853f23cf46b483d4d81a6121dac01e8d83015e0f243b98fd30ee21e14789877d1c6a0f3c1df87f7099e48046bc8ebd1a6236046a486c71cae126483e91e904e639940ab91e6a3d347a47ea51e78ed6453c73290f91d6e4abc84652019daa48ec7428c3f1a92480479f4f299b060f243b98fd31e261fdc3b5803d048e093c738923b229e3f547948d791d0a12140a5814f028a3cfc815908d1a4a0dac69a917d20d9316e0cb8de4987345543b591e5007a1dfc6c1876700aa044481f90d703c630e477183251daa1044209902a98731d9c8f280551b064c243b5803d022240fc0ef91f922aa133c78e877f1872102c76a8eef062e098477881891a5e39c43b880af09f2316c62c878920c63f2c79d86850d12192c8f38fde98731dac0cb8de4a2f745543b5877f23ca3fec3c28d07099e3c747bb930911da360c94380f101e603bc07492b722762a0c7638b6f138645ec3b884eb09f243943b98a4d1ef6448c8ad90c5176230e41e483bf079e24846f592f11b7a2b448f78e99219e185464b8d9b220e395c46a8cdd0d2e064493c8d6d15722ea4506901f1b613a661df803d1d5e16648ae8ccb18960b747eb8f6d23b246ec08581131c0604ec88291d698731e2407480ef01e64a1c3b5803d0ece015408892a123f2380c0a18141027602ac15f8f6b211a31dc63c8f6f20c60a2c61c86150b4e425a8bdc1890ed5338e78c906299971df46688f3f19da185a6f5c7850b4e37aa8c8c1431f82034c0628e65215a137483d4d079a0e13e40c487709a0f4c24267876d08ee4adc78e803d1b061e241a987ef1cee3f2c79d8f250c9635e40c4877109d61dcc6838eef1fa648ec8fc80b31ce202bc62c8c532322418a7fdc19f0ed5473e18791cea3cb1dac8f281970ee947968f28ffb0eda1dec8aa877f0ada332c3c284cf0c9a169c8438fcb1b8e338c1de840b20620d746f54ce38ef615b46c18f1319c61d9c02a8ed5064a3b8a671c77d0ef60efc28e903b20b60db46718cd122f5371e94380f1214d4a86950876c9997067c3b551e59ff61dec8aa877f0ada47943c2864d0b4e421c7dd8ccb06a2371c7cf4ccb8efe143476f847b1a7a1dec3c2864d210e133c90b8f1d0eda4c243b58d831bd6185466583bf077a38fc395876701de03a43c480351d32015408887ef0efa41047718e3d23fe40fc7cf82d305b230c4609851f1a2a33047ef8d332076416c6469063070e0a2c1c48f6f1ade42346388d9e9f7715b47dd8e450f114a8602a8e3c9edb3db43b651e5833e1daa7fdc77f08ee1dec2b68ffb0f0a19347e54ffb833e1daa722c56d0f0a19342d386a90e52421a7ddc34f1f9619343c24dc78e521e228aace7d22aa03cc0788775250e1e1c3bf876b22764adc8538ec70eda371c7dd803d1c8a1e147fd86750d321a6c3be8d8d1df2333c2cc91e51f92397c9504ffb8f0a1dac01e876d223a33a43be8ef9031206443b8907b1f9212c48ae8de29c8b067c3b54fbb8efe371c3bd876b033e3d426e3c7870ed61abc0cf8784a17f47f495351558f0e45543bf876b217e19d433b877d1cfa1db402f87870f0a1abc9848d831ea21dec01e8ef91b8e3eec3b981911c8a06243b84fbb8ef600f43b6805f1daa469412f8271016606247388f2f0ee202bc62b8fbb026e46da6e3cd8307923aec82250bfa2aa1dfc3c387850d5e41d43b581970bae1df42098e851b061dd46258ed49df3360c75f87f722b13d467a88784a2ab067c3b552a1a6263cda625c05718964a8292bce850bae3b5492b877ca197432c8e285fa9f771db43c391a320ea347c6f686750cde47947ee877d20f6044c91a84811f76380a97ad2f522aa34c27c4c77509f2130485352459aea36c270ace15187f3a14135861aa5bb411c6bd914f2585461e8c3878b016e3c32625c7f70ecd3e0e46988d5232a48847c152e7a38e350c97852c78ee606f49634de7a55a43b2875d0eb2025427672e90eba61a4072808d01125153c266dd8e5ca613360c1e19309078a3c24875877d0ece015c13a80f11da937ae3c2875d0c9a15b4883d0cf210d43ae78490eb0f0a0f143b393090efa015c3fd83bb1b061e1c357877f0ea2441c3bd876b21ae04443b6867720ea397c9088dea9e131dd48758785078a1d9c984877d0ff60f0c6c184311e1248346f8877e9e13360c984877d078a1d9c02b877508623c2487587850ff61e1c357877f2486441c3b6876b0ef6044486b4f098eea))) (q (ReplayFast.packedGroup 6 0x47bc476809d18ae235455b90529fa7315c8db51558fde398a909d2130ecd44462649268a42700f490992d722221dea62ec77f18ba47968f287570f0d47963b0878506b61d943ba4c5d8ed6067c62e91e522aa1dfc7e98ded261203c43ba8785250e309488387670792248423b89c30eda2a0c47689970ed606240c880a50ee2289450688d309d61dcc526912322b64b146b691ef1ad626844db8ff7249628647518fff1ab64c548c890a31b7635646e1901b133e3eb493cc9b325122852883c4770eda0154771519181e22a0c0c48a250eea1dc42758a4d032228347d48dab202e1e149438c2508ee270c3b6877322b635c47fc9029143a3a948008d571eb62b2480190e501561e9407984cf1a7a3c7407480ef1bda1fdc1df91911bd61dec8838fd71eda46ec09a91fd0276475a883c3cf077e4bc43fb8f7709f23dec5d886990f0a133c3be8afb0cce19c488392791f313f4e8f291550efe1dac6c18fd30eda19ec3fe877d194e1d9c906840b181d30963ba84cf1bc9303e73e81971bc9329e3b58ca7032e1dd2653d1e50efe3f4c3b6867b0efa1fdc8aa82750cd219cc62e8ded0ed61e14267818903221dc48728e651f3241ec32391ac9fa731748f291550efe1dac7e981970ece04446c19309006a015481f8d950f0a37b43ba84cf1dc637942058ca71e263b54777877d04c209cc6078c250cf619c440684331a5e426482a8189186a30c409b816f02661dc427c84eb09ea1e243b980b1028a050c812877b0c9a169c7a8851f21f6421c61f8c8d0936126472a84b3198241b41b4878ca04b1d9c01a91f91ce234cc0578f6b05f2025481282e30f153f4e3b581970eea455462e876b03123f4c3b8835109f21e227e9cb6f077e0f3c9788c5d0eea3c743c284cf150647943bf8d8322aa0f24789877d0cf6270c33a8bdb0ce2199c57d89210fee2f347bb9309132e1dac0c481910f4a1dc45128a0d09f24394275922b1f521e247bd8773149a3b147f5912322b63f4c6d589a1176243146b889b7202e36f47fc8ff723de40a4925898b143a28644cf8ea51d4626cc8008fff1b9a355c6ad8f411eb64c5450a8ac91f5a400c80d8d592146441c6f2843324f6169c7d2877aa4f72a0c3ba84eb149a360c1e48f130efa19ec4e1877322b6265c33886672456248489190c51b7a47bc4c5899f136637347a08a151f5a406c6ac90a31f5236ac80b8d711ff240a450e8ea52002355c7ad8ec5134226dc7fb924b14323a8c7ff8d5b262a2b248018fd30cea2f6c5e68f7709f23dec7f584f509ee2dbc4068afb079e0efc98488ed24f6335c02a836f06ea3b5491d8e851a9241ca93dd0c51b7a47bc54187750cf6270c3c290ef226234c48e1927b256235b432686931b762b445d492de99af2b245628adf245a2bcc6d89021175244bc86e869323563e9c8438fed096a23527d2ca4d141a19ec4e1877322b635c47fc9029143a3a948008d571eb6265c338866724563b144d089b71fee492c50c8ea31ffe356c98a8ac9224643146de91ef1316267c4d98dcd1e8228547d6901b1ab2428c5628adf1f5236ac80b90030f0a37b4476876b1d5e457405790ef245a2bcc6d8902117522e9c89790dd0d260b841728d451f4e3e6488291fd1a66404c90c8e8f224a40740f091e91f5e46ac04e88d51f49441e5b7880d0f0a1a6434a850d1752441c6d8915d21de48b262ec76b033e47943bf8c5d0eda1ff43c28fd9032e1daa7ecc775099e365a62ecc5d1cfa371a62ec76b033e1dac62e81970ee931763c291e51bda1dfc3b584cf18ba1d9c02a8ee3032e365a62ed1e50efe360c8aa83c91e261df4406876b0f4a47943bf8d8322aa0f24789877d0cf6270c33a8bdb0cce1e1471a8afb12420f3c1df87f7099e2f346f68f77261223b44cb876b032e06240c88a831b2e1dc45128a0d0d321a549158fa917622ea476289a124a63fe48148a1d1d4a402480b8f99093231747ec92b1210e34c436090ef0f123dec1a887ef1fd62dbc7328db125e209cc61f8cd719de33c48628e891b7a456c8f789b713163fdc4cf924b136628646e68ea31e82401450a8d571f5a3d6c8038d5b262a2b248018e411cba36ec6b68f8391a6235404e8f829fb33abc05786d71fb23e346988091013a38e469787ef04e639927ccc78520f63bd42408f98a3cb1dac8f281970ee93af675e877ca3cb47948aa877f1b063fec6838df11e0e15ac3be827518960b747898da722dd3c1e8aa8df11b064c248f2876b0efe3fec683819f0f0a133c01e8f070ece1fdc1e483bf079e3c4c3be8e35236234f423b847b08ea065c0c48191214e1dc421492011af248246688cc90d8e30fc72b8ce1244548263b887850efa38d41df87f71b063abc306915d015e3cfc29f920907c645ec6bd86d70d8a479a6bdcf8d09323bd28bdc7710c8e1b6469a84811f1933266c183c9208e1dc43c2877d1c6a0f3c1df84cf261233446648d4925621b1c8bd86471cae02bc24c824f19ca3cbc6bd92dd1f6e42a2668c77d19a234c479f8ebd19da33cc1a887890d8239228bdc7710f0a1b1c8bd52018ee23c4c3be84cf1daa3a141928f3f20aa3f04089920122ba33cc29c853f241243a40a28e031a9e34d47ed848108aa41b2900cf131daa3a1479f8771240230fc3b990e919da11fc97a517b9cae12647ec51b19ff61dac0cf8785099e) (q (ReplayFast.packedGroup 6 0x19d43bf522f8f0a41843a9877f1bda1e146ea84cf0d5e321c69e869920aa3bac75f8fc9245d321e6d78c86a05340a40cb876aa14711fc83c4d599d0a0cb483a4f419d764152814d0290ee9373636384831a613bc66928fd0a3df375483a8e0f081e3d9c76a924b89b6052c94150299baa1e1435784cf1ea21dfa830c17f1ba937e66ea8775099e3f746fc8d3d029639dc76a4ec19d8241827adcdb51ada36fc4c5899f13664a2450a8fad203637fc55f8ad515d63e8c8778ea11a62404c6d48d689a0f48dc68350419b623fac7bd4c138eda012c82b8c1320813d4e7a9876a98fb31f48334ddb83221daa6d6cdad1bb53dee7bd8ddaa5fb1db482a905718d24bf2986d1051ea73dbc7a94d69a03a35a4986528b8efe34d4765918a9eef2bc46eb4ddb9bb647947bb4e5d936e494a7fcc2610612399a6ebcfa31bad42f66b390bc9dff3bfc3bf4dd385a60c3c19e529fa53e19ec3be51838a961534309522191a62354910918298b31dd421690a698a7314c62c92629a7f34fc3bd4e539a4a3cfa63acc7520cd497669e8e76a42700d49094d559aaa49726d7c4c91b5d37563b581910edd3ff614292669b9714fc79f5251a4a2365a6ebcdd71b962dcc7fe8ff3a44a3fcc6ea50bda42a0a543094d679ace42f28e2d1c51a86394a704ce850bae38243be4fcf9e3a070c84d4d8583423c326e5cdcb1b0943068608d849bab37547e75253a4a6374a6b8cd711ff1370e9298ff89ad735ac4d04ec59d8a26826ddcdbb1b8535a66b48e5c9baf375c9454d5d9aba3d6a6e9cdd320513fe67fc90289ba337449254ff79fee492a6dfcdbf23dd3e967d28768a4af176c92b5187a30e1da266bccd70ee539367268774a45f20449174fc39f861dfa840d0810efd36be6d78774a58f0e5c9635111a2221dd294cd2990ed14a8623b92a09c7b11dc71e526b898649aa71fc3bd1c7d4ac69588784a59f4b3c3c34eb79d7e3ada75acebf1d69380690c8e00a15f42bc3b952dfa3ca4b7a60fcc1f1de145260419148a56b3c7495a5217a3ca485a789cf130ed145161e791449f173a147c5529da4324a726deca4d0ee6448c8628dbd23de262c4cf89b31b9a3d0450a8fad203635648518ec51342494c4db8dd32052287475290011aae3d6c7fb924b14323a8c7ff8d5b262a2b2456e8fa91b56405c72d91c2a103192c3388fcaa4fb1e1c2f1927c9b5f13ac6cb4dd9949a35c47fc9029143a1dcc89190c51b7a47bc6b5898b134626dc7fb924b1432402c8008d571eb6267c4d98dcd1e8228548068fff1ab64c545648add1f5a406c6ac90a3158a2b6457a8dd91f52405480b8e5b204635d46d78da925e149164cb876b1be240949225133a1de44ca974cadd25d22b42906d20d21013fa694380f12135466e8cd920d848e483286ece891b61408681090dca46f355c7ad4db79e123902899d0f12265493e56a924e9b5336a43b3528d8efe15b4946524da49a36dc91b4c8b96c22d8c2fc85f30f193d667ac8c8b1fd13d763c486fd1eb936e66dc87669ebb1e2427f8f5c9f2713147c94d5f9abe065c3b550d78ece015c86b4d5f8eda47943ba8d5f08ee1dfa811d0231a82470457952c79af20e74819877ca47b465469888d307ca2352980d15d1cad403e6aa925d15b62bc4575924d201e48de9458fcf246d357e6af9301247a1daa6afd3010ede313c3b881890ed53f963ba8431099a3b1a627c7750982313a906c09d015d470e6ba922d21de470a878c3d921e14c06980819f0ed54c0673e93010eda1e1462e920d25221dbc2248eb98d5e4122980d20d0f1231743c287870fde1dfc98081910ed54c063c387750eda1dbc7ec844926023c748248d391d7248643be82751cc637b416b82d1214a135c3b98fe5250548369068d5ea14317142e88d30a41b06443b54d5f8eea1e143b78fd91e3a133c6f48de50ece1e24932807f1abe48343bf876f18ba1db43c286af20f2412433b8f5125be1dec85087731f023b9405c92c70ee24be42588e571dea18348ae86470e3e1bcc70850a189ae136c85091a90e3d48363b687850eea1dbc267876724ca357c03f8e77124231749808de91fb228345e68f771ef61e2454189c10f0e2f6c1a8920d1fd61dfc5d88b6f0efa19ec2b58d870ed63eec79286470ef62b446bc8f87227a47e4777827303121dc485b8773149a448c91d80b3048e471c0578c571b6237c68b88d45225d341e72d8e40a3eb1e142cf91f49ff731149734e899ae23fe48148a1d1f523a9480490171d8a43146de91ef1316268c4db8ff7249628647518fff1ab64c545649003133e26cc6e68f41142a3eb480d8d5921462b149168adf25de404c80e8faf1d2a39746dd8d6d11a623541f083e322614b7e77d83191c1941ce6768f3ea15f02dc0a090aea3cb47943bf4fd39fa602ba66bce0319ae34ca94cc0e92531335e1898f72a13b36ec84e4fa58f0e495c83a52c7a4f6091c12792c6a19b43342824dd9a04237648e08aeea45f16643c3915d1cbe1bdc79b4dafa1ba44d46d78ad715e249346db928b1f9e48ba93dc7bf015d41b62eb92d0a04b260c9578980986b36f48f751df8f0a19248ef503da0b61fcc81e4d47a38e351c978511d8f0e19d488e4ca799e634c27ccc1910ed546460ef91c520c5317662e876f03221daa962cc99193642a2829ceaf0b4e46da62bd0c51b7a) (ReplayFast.packedGroup 6 0x3e042555249881a103c92492470e3d37ee6fd92a31dc935ce2608d72a5470c649514ca1833e1daa654cca90ee63e042578ca10a0a367486385069e573cac3b84e219c421dc266cc42d0c3940f681e877a9de31dac0cf8d56a4531d642b692289a2f345c7784e27833e1daa6abcd571c4d45267c087729aaf355c3bf51279baa1bcc6e681890ee1355e3c28dd5099e355c6c186af0102412403f87670ed61db43aa808320f2449c8a4877b007a114475f92671cb2191c7e88cd9190e44a40cb877124ba4be43b991af20ea1c7c7eb86f30efa4c048ae8e4a99b31e143aa8dd5099e1abc69e816d25563f6466c8de30c1e183479d8d230e3d336625881890ee14ace2b592b31a463cea933c76b0f0a1d546ea84cf0eda363493387851baa133c6c685a10eaa1abc77a8cd91b123f5c3be85d70ad61c7c79f8d15194d36263c28755099e1abc77a8d8d19b23624706860b1a2a397a643ce8501aa41d41979054a4cf34f4955860f1f9545266ea8785099e3d42893cd570efe1e146ea84cf1b061abc040904900fe1d9c3b587550cca3f443238ef50d8a06243b84d579aae1dac0cb87749aaf37546ab93091f321db43b58785099e1abc893875524fe1dfa68acef5213e348c68a8fd1229234d2814d07520521c7a6abc77f0eda1e146ea86af1f321d542678d5724ce3abc3b58d030ee200f40cb8c8724ba1dcc8308fb51c1e374c70f91a30e3e381c19e82dd05b21df42b591011daa10b475d90311f12415c78e813d1e1e380a707c7851baa1abc3aa91a320e9387e3aa8dd5099e1abc69e8e1f25563f646d78e0f221e0cf40ab814d1daa4a0c20590789c1f375426787551c3e1abc7078efb23dd321e9338eaf1aae00f40cb8d030ee202bc7cc8fb50f0a1d546ea86af1d0a41d413a832f04e60c7c13085a1190e1dfc3be876d1baa1e1435787550e3e133c2b5910120aa3afc088907b0ece4c04679ccf31e7d321e3aa8dd5099e34f470f8fd9190e313c8f4cc5323d1499e7cc8fb520c21db43b592670efe468c3c287551baa1abc3b5921d0e3e381c19e82dd1fc61dc46ea87850d5e4aec3c4877d0eaa1c7c2678e570ad644048ed8ed5085a065c30e8ffd214d3f8e0c4876aa43b1d546ea86af234641d2933d2670f0a375435787551f323ed4742921d20ea09d419781890ee21dfc3c287551baa133c3578e570d8e1df43b6871f0ad6440430d905519de3afc0888fe2a4cf3e647da876d0ed634f43c2816d0efe499c6ac87551a7a37547ec84cf1c3e1abc8d18e770e3e3d9c76a8e07249535663aa8d3d1baa05b47ec84cf2556387c3578e0f1df647ba933c7850eaa37547ec84cf0d5e395c742921d20ea1c7c13a925124ce39dc3be8189190e1e242b587710ee6186c880828924753ed67da876aa46b314c0575149891a12aa7dacfb50eda1e148d0877e9f6b06447da8d5720c21dfc742803d0f0a1d546ea84cf0d5e1db433a86650efa452413a8ef91e6e062477d877108fe120491a8eaf1cd93ed66ea87850d5e1d542678f510efd355e3bd8dd50f0a1abc3aa84cf1ea21dfa7f1cfe30ecd40a6703833ca0c341843ba81970ed5389e7138774a0c31dac3bf87851baa133c830902926123ad43a9927f0ed942ee3c290bb1cae44a46e68770a4ff1e1426786af086249fc2d692ab225a1dc40cb8e4ca0531dac3bf878520c21d4c814877b1aae09440cb8fb51ab1440602a87671af21df43c28dd5099e1abc38f8f45205633cc69485250a463da46e684812202364292ecdd508fe444483c840b1ecd356668187711baa1e143578d59099e1db48d190750e3e0cac92e877d0ad634347a08d7900aa3d14815876719e6148c9808f689f6b355c3c287530eda1dac3c28dd50d5e1dfc7da877f032e37e26abcd570ed536e68ae8eea9df341e477c907a9aaf355c3bf53018f0a120c6e693009aaf41843c2875320521dec6ea86af1aae35643b691a320ea1c7c6dc87730656133c0cb925d24ca1df46238d67048e15ac914914ea4cb37543c286af0eda468c38f9075099e4994681877124ba1df42b591db1a1a3d046bc80551e8a40ac3b38cf31ed2120c8ae4d0d899e1abc69e90811e7639dc7e58d0d1a4646b47b351db9baa1e1435791a30e3e133c9148ed51ece3d142408d291cd949763b6805f1e2649747a04db986561e146ea84cf0ea61abc3b686f50dee38fc8ae8db90efd38fe71f91da9b731e146ea84cf0d5e39b4243907920f63d9c3fb8db9245149963c29265086249fc2d691098d3a184a681c03d24f5355e3c2876d1aae1dfc8d0cdd5099e1abc6fc816d2341355e3c28dd5099e1d4c6ab8d671a061abc8848d8d0eda468c814877b065a347c69a8c090ee61dfc7138dd5099e19d434c877d1cee097c8d280b31ce130266ea878520c21d4c357876d23460cb468f8ded099e121c83d8fd10ece0154604922e9aaf065c6ab51a18cea46847ee4d578eda1e146ab8c491bf21dfa7a0c76d1e823b52624c76d23461e146ea84cf0ea640a43578c49065a3cdc77d877f246b37543b686750efa097c7e9912708624aac7ee4fd38eda19d43be805f0ee637b43bd803d1fa63f7491a91bb23b2467475d8135027647f494c91d69fa71dec01e80af1c3e04dc7e991e89aaf1e143b6877f1bf20cb46ab4df99baa133c3578df90cea468675d91a09aaf1db4917805f0efa))))) (q (q (q (ReplayFast.packedGroup 6 0x39e60c8876aa1d71dcc526915b21d545563c391551cf1382e2b58c8498eb31d49314f7f85ba3b747414f158ece1df42b186750a723c5482e8d79240640fa8afc76922be3dfa8e7d1cf0ee536566188d949eef35547508f76a4e71da42f19272a25733d48274f619ec21db28a1c7690732450a7bfcf7f209d48ae915877122561daa8dec7871de21da43ac927ca5d32b249744cfd8f1233dc67e8cff0e9646f27d9c77b0ada40f288cc6d5210a44647d9909e9a0f405c683526d9baa3b4c26790a69d0710b4741926c9d9f1304767511d899a10c48534ce9833e1daa769c785033e1daa7eecf0d03463f0264dc8ed1d114a3e6bc928ea6270e642ec902a9f9348640bf90789df343bc7d353038f1212042418ecb260542be3b3811121194ade3b691fd1c0935ce9488d729aaf48640bf9048a32737fc50b91929c9f381c7274fc7a22e3b2a767d21902fe428a8cfc6d71f1946360a09056988331043b38055007243448c653058ece015498250f5a10243d297ec17f20f1430656190c115b24bf274dc4b11de93bc6778877e9e73017c79c5151a2a234c284ec483077e3df279bcefb21ca3cda6b4d1312391404e7ac8d529b873b146e18a1d1d4a400491b8fa92012405c4db8ff714323a8c7ff91391592400c8628f591b7e262c4cf89b3251228547d6901b1bfe2b149168adf25de43bc809923d1ad1354e6b88a1d1d4a40046b589b71fee28647518fff1aba3ea46d58d5322722b248018dbb133e26cc9448a151f5a406c6ff8ac5245a2b7c9778c11202648ac84e5153a2a63a6a778ce7d1de13ce679c919e9de33bc40c8876a9de31d646ea8ef1250e3b3c7e3876d1aae1dac07992b71b8e42bc77c8ebf02223f2483d8767079e4c4c0c48770a6271d6425893011b22171c34c869d26261c7a77cc76b1df206243b84ef9a15e3be464d87591baa3bc489d8fc71d9e4a1c6ab876b1ea21dec01e8fdd18ba371c0788785256a13ac7c484b10ee61e246c88de3249239648ae8ee7211a3b4c6744ef98eb23754778913b1f8e1db476792871aae1dac7a8877b007a3f748578c5d1b8e1ee495b80f3256a41ec77c87f70efa1d9c2b585d7223a01547058e3d0e3e185c18e82d9211e320439390fea15f1d646ea8ef11b8e3f1c7678d570ed61e1495a913b20f2412475f8fdd031242bc3b892df090612c47738de3018a457482a832719d142be3ac8dd51de244ec76790491d7e3f1c3b692871aae41e47ee876b1ea21dec01e8dc7256e03c43c292b5015606243b884eb1f12120c25884850ee61e246c88de3215e492472c869d0b424574773908d0b8e031491f8c689aaf067c3b54ed3818a48fc7694ef19de206443b54ef18eb23b3c7788f510ef63f1c6ab8c5d0f0a49443b68dd520f2412475f876b255600f47ee927f010601fc3b3845124ce396432391291fa2073c3b890a709d6120c25887731bc646bc8ae86f30e3d49fe7ee8dd51f8e1db46ab8c5d24fe1d648d19075064e3f5c82a877d0ad641b48808d030ee149fe3ac927f0ed53bc60cf876aa4a31dac0c887591d9e49447a8877b0ed600f43c28fc71de231746ea9079209232c475f8d1f00fe1d9c22891571a7a3f7493391271cb21a747eb91290efa33cc3b891452601455e6ea8ecf1de231748248d1f00fe1d9c22880831d7e41e465891570ee63e043ac92511ea21dec3b5803d0f0a3f1c3b68ca1215e477496f8dfb24ce449c7b98fd5019202c472c864706460c9c09d82471a6a41540b792b30efa46dc8a692faa3bb1e143328e6d1a6a183c8ee51278f0a41d470685d30c1a395c8938e6c9a3f3b3c7788c5d209241e4658876b0eb249443c28fc70eda10b48d18d1f065230dc78991a10efa06242b591010ee1347e7e3876d22ae468c3b587591d9e49447a88785086210b488e90751a3e3cdc3be91a11cda3bec02f8f3904be359c7e95251833e1daa8abcef11d9e1dac0c88c5d1baa41e423f81890ee130de1948ed49de33f1c7784de18eda04446f04ecf9baa1abc3c2819f0ed53ce604182711da9464624084471ef94b8e3b6805f23b24b8a836cd67052e41b2971d1fd25c531de3bd878918f631dc8c88e7298d31db46ea905520ae4a9c769813b18d23ce47678e731df64c4c61b8c0b1dce087c8ab519fa33e3cbc03c8eee989f043408d8d32a48f11d42768d96a54f4a9c3b64fa59d7e043c7be52579d7e043c6b951dd8c8e43ca760cec1213d3b4e3b6905505b23b62704cee91a8a4742971d2e30ed94bf65778b73202235926f0c77b0072378497e8ece984b15a47cf4ca19e3a07246cb4cf38efa172c679871ea4933bec1858e0ca5c7017c82b92e320a93f1e7e38dd5249211243b3876b0eb232843c286af099e3d443bd80391d7e19dc23b8c251c121c7c8c7818921ae1dc43be856b231238446948ed31e2a078c8ee5189a3121e12924d249032e1daa6d7cd7902b635fa924cca10f0a11dc3ac92491b5e1dc40c4876aa4931d6423b8ca10f0a37547ec8f1d099e37a461286af0cee1dcc9248f511fca1dec8c792571f4a1c7c77d9247189e3fbc626923b1af235fc9289028989b313491a5251819a055485650298e3e3bec76a815502b64a0c7b9902902fa41ea627c7851fb2309462792510e4a1dc4757860f0d524b5c93d52479baa357c62e832909563b540aa9282a4931dcc6ea840b2492) (q (ReplayFast.packedGroup 6 0x4b0c64c84091a6210046788c3f208d4b0e6ea8c790f0e1dc43b9847f1ef24b0c6ef8d35187e32d46778ce4995f1dcc6ea877108fe345c3bf84c51a463e9c35a8caf18f24b2c90c91ed0efa1dac7ae87871c5241fc7c68ef30ad633ac81e8ff91ef24b0c96d918b1a693fe63c3903d1baa4c246c1921923da1df42b58ff90d6a38ac3d2925b1cf63aac8d38ded05b23adc6f3909ea4b709cc61f8d670b4e496a81ec1970ee933ae0cb8d1a995f1dc43c4874509fe1b048cb91131de6481c71c8e2f1ef947b68f68786a4b7484c3bd4f5d8ed605b46ed875f0ee9376e69e816d1cdd348e3b88dd51a2e1dcc3598d231bb6390a691c775031e348a933c7871baa09d49334d239baa1acc262847f20f537d69488f7ca597345c3b9877118ba318c68dcdd51ae61dd263ccef118c61dd262ccc631de21dd268bc76b1a2e065c8d74d178ee61dc468b8c590eea39bc68f8c789afb1f446be4c59832e1daa68bcef118c61dd2767d1af22223b4a618ccfb1a0248aa952cac5254942ce3b68ebf1bda439c82a4c798eda1e1c63c87730ee2375423f877f1d7e1dd473e84eb0eca42cc9348ed3223a371c69e8fd70ed61df46188c5d1d9e4b3468b8c591bda1a5434c905521ce1b1468d90891ace18142d392070ef64554130827301aa484e8cd80aea59b00f4966921298b33b4c3c3876d1a2e31643bd85a72595316675f87750ee63b4c3b8877f0eca375473e90b31a7a30c43c38c5d1d9e1dac3b68fd709d631646e3911d18f211fc8478df51f4e3cf483c8d511a463d74694909f1e7e396436a8e85211a455416c92aca5971dd43bf87651baa39f43b9877109d631646e38ed318f211fc3268f9f25963b5c95891df1a12127435a925b195e42a4675903c9a2f067c3b54d099dae477c3598d3498631e1c75f876d0ee61dc43ba877f0eca375473e90b31a7a3f5c3be876b09d631646e38ed318f211fc618877b0c9a169c9098d091f3e345c82b819f1f4e3b5c84491df24321acc88c914b21fe42a4691903d8d6a3cf492d87671e0238ac30d4d178ef6375402a8f4d0ece345c81e4d098eda1dc475f8ded1a12199c82a90e70d8a43648ef4c318f0e3afc3b687730ee21dd43bf87651baa39f48598d3d1fae1df43b584eb18b2371c88e8ed308fe00f47d3908f08a21fdc2238ecf20f230c4970929d1bda199c885908520b21b1409f91e3183f44148464c318ee61dc46ea87751d7e1dfc23f876d09d61d9473e90b3223a371c62c908f0fee3b3c7d38d3d1fae3b4c63c8df51e7a34a487f8f3ea11f1dac01e8d3d1cfa1d9c620910700aa01fc95082d31daa423c77782611862307c8828f631a5e4234098920c9beb1dd43bf87730ee21d946ea8e7d21661dac3b6819f1f4e00f42758c591b8e3b4c63c847f1d7e3de48428d271e7a1d9c883805500fe4a8416c8eef1bea10041ff8d0b1a0a36e279ec77f0ee21fdc7e890790c8e1b1484f8d1920fd349e3bf87750eca375473e90b30ed634f42758dc71da61db423f8d511a4e3cf4696909f20b2415c7a28e5905b23a14846925d0daa4ab263cc77f0ee61dc475f8c630eea39f4778880f0ad642cc3c3877d1a7a347c7eb4edd84ea3b72639cc7318f141b68368784a147428c3b74c219a3e30828f5ce7d23d549b68d7926ca3bb1dd473e84311bc941d63c385db20e942ce3ba84eb216531de3b58767006a0e1a6d1c7871c0e368a85dd219217531e663c8c769c7f38fc3b750f58e9243d2980c801260143468688768a08341043bf4c1398261da292ac72d24a9446e73e911a9c5b38b43ba5101a2021dd2836c74720d949e693c87669883310c6204f399e721da2851ce7d21453f367e68784a32346443b74c25984a1dfa923d2470ee93fe67fc87869f273e4c3c251eb9a3e47aa85cce7d2171439e8738dd49bfb37f46ea526da4da1dd2947d287251d36be6f68daea3e348648f84fcf9cfa3f3a721ce430edd363673e8d8c994346bc6f44d199a3232b2737c7751cfa39ba86bd0d71db9461e0f481f1230d33ce8bf876a9f0b265c6b552c7a58e3e1263ec7751cfa10b47634cb1a09232c483c530987864c228fbc05500b61da493e877c999b2dcc6ee4e0d9c1a41d466691f6a6134c243b44c63832e1daa91cc66524713bb62e790910e3e328c77652398cde34d26eecdb11fd6377491c8f7aa09705fc84150d1a476022c8688f2f04c2412a636c76d18da3d8c7028c6306793be63be8afb1df131fe63f8c7ca31b1db4024918c984339f47404c2398463082893d28522af0f243b74d1f88ee1dfa681c189032e3e243b84e2d899238b28eac7690bb247527c4c74f1f1144063a48f88a25744ac38f4e299c521dc2836c6b50b423e4a8a9c77122a61dba84ed09d0edd468e5268d52a35f1dd43b18ed2a4cf05fc91351bd8d5e46f293fd2d924fd45e68bc8788a5b30e5c96c4c8fa0fe323c889527f9af20e5c82a52aba3ca0d4c78b9030a4a3396496b9052a43f241c8b38904a4f30794043903ea00f3ffc8038a4b1f5a456c93c524f958e2afc56e924e9c671da41f88e32a54b2b6c56c92a5157d41065d88dad1be21ccc8204e939d0a3a4c2ec921f1e4131a66ff8ac5201d4b7e02d8ee2a1ff3a14703870f1ccd3a4e7788e9299034814938c3a1073249c43b64fa783221daa8ccd2e9158a2b6457a90211a624bc487791991f4d) (ReplayFast.packedGroup 6 0x1dd477887872172348c32392d70ed634f468f847508f61a6434e869724ae357c62e87711baa13147a3926d04ea0b747eb91551d7e412a7a3cdd50ee242943ba8ef10f0e0d3c836834125960c2c26284f9206a3c046af91e509064a0c7738e2501723d1c37d930122ba34c48ba9219187e352494391551da2054c76a526d9a461a7434c90a50eea19343bd92d71cb21dc46ea84c523ca1b04778878721720d3c8178fa709f240d462e8d5f20fe323c3ba847b08ea34f43b58ef10f0e1dc46ea911d24da41e46e38fa508524864847908d1e3e4abc79f82d91d0a455292bd0a50eea1dc427c86c11de21e1c6af8c5d1baa131423f8d1b1d9e428c92b8f2b191e10a47eb8cad0efa1bf478f8d2720dd348e85287751de21e1c85c8bb10ee2375426291e50d820d3c817906d179a4b2c1858a251abe456c89190c509f240d44908c351f0a39747d38a0d143a3a944db9103230a3c045b78a8318ba362c77a85ad0b4e486469188ed0ef62b443b58997007a3b2c7858e31213e270c69e8ded1fee45548838a1904ea09cc1308ea30efa2bec7c190050cce35b491b922b1b763c244cf8e971d2a373c8038faf142a44e480e8fad25d240646ff92a515ea40847f98d351a9e44d423f925723c642341608e04a26b42945418a252596357c8ad9123218a30d47c28e5d143a3a944db8ff714323a8c80292370b5a23b46b68dbb133e401c89c92e91e123a5c6e78a151f5a3a547d7901d203237fc9528af520422b142d38ad11e022dbc3ba8ef117b629346de90eb1b6235547f58af1185a40447ba8d651ac22dcc8078ddd21de48948ae8fa31b5244d27f9ca83144a4b2c89190c5186a35b46dd899f1e123a5c6e78a151f5a3a547d7901d203237fc3ba8ef117b61dc488b91ab1a363fb45268dbd1aaa44d45788fa320223fcc6b28ccc9d9742943ba8ef10f0e42e41a787711baa13148f286c1205e13e47d38c5d1d96120488b8f7ca17342943b88dd50eea13e48f28fd921724b2c89190c51baa1dc426290a50eea13e481a8921186a42542f48fc70d6a1b042f68e2111da48f46b68dbb1c4a479435993031f1a327c5418a251abe456c7c28e5d1b823e9c5068a1d1d4a3a7c80b89b7230a3c045b78ef117b6347c4cb89c3133e3fdc4d98a1925123a8c50a9005200e3eb491b913915924ba48019037220e3f9c6e292e51bfe2b141818bcd1b161a5c77b92ef1b593bde6e290eb1fda3bdc9155037a14a2a0c51292cb1abe456c3b89123218a3754262877509f240d44908c351f0a39747d38a0d143a3a944db8d1f13863fdc50c8ea3200a48dc6e08e9f202e42542f48fc70d6a1b042f68e2111da48f46b68dbb132e267c80391391592400c23d847523ca1acc9818c8f0bea46147808b6f1de22f6c3c3903705a60b643be8afb19e644c47848e411b5a0c0c5e650b9a14a1dc484a86052202375284acdd51f8e1acc7d390a50eea1dc427c86c118ba479426290951d96120488b8f7c9f8f0c0c85287750ee213e46ea84c523ca3f1c84d899708f611d469e90b918ba3e9c8519035124246143608f0116de3bc45ed87871506357c5e6906d205e3d4495d918923e63f34568859911da1a6434e86972606481c71c8dad2106323c2fa8601247a3afc88b8d691fae34d48708f549f8f3e9c85287750ee213e43608c5d23ca3754262830320da40bc95d85990c0a4c0c84a8fc721053c069488f00a60f1dd43c484f925763f34308860721361a5c84a4f01a14a1dd477887871baa1dc41a887891e0218248804f01a14a357c3b88dd5098a1dd4778878706a21e2427c903501e63c041ac86c10ece1dfc8f2902f18ba42548c88ecaa2cb1e2434386830e461cc46569164a14b065c3b54d69944a0b4c16c82dd19e61df457d8d689a4737542b58edd0efa345e16e8e64a09748648254d8f8efa42846988d8f0c2d4b2e96592870ee21dcc0788ece99cf184c67386149c2735e40728eef04ea384a965d2cb1da546d628e851f0ece01548da4c799b0602047be52cb8efe4b2c63c8d171baa1dc43b984c51a46429498392670efa444c6be876aa4cf375423f926720f54c1e6ea9307253d444e3b88d1718f24294691877f2596444c3c3856b1baa13143b9847f20f64214854817f1c0e33d4733875d1c56330c6fe8e2720d9444e6ea87710ee611fc26291131f1a1b1c63c92cb0efe42946918d17215237543b9847f210a37f63c487870ad63754262877308fe37f47038cf520f612ac0bf92c508124a7c87f92db1cce34c4789826b04e6333c1e78cd30ece40ac82e875d00aa460c6948c3f1dde32946d18cb9016a432c38350a59a461dc46ea84c50efe4b2c63c87871a2e1dcc23f92190d6a4a7c8f6877d214a13ac3af90df210a42a42b58e6719ea38ac7c686c71a6232646b94e2b9c5632748ae8c3ea14b1dd40cb876aa53f4a7c81e876aa53f1db468f929f2149348e3b88dd5098a1dfc9658c790f0e345c3b9847f1a463e9c657876d1c76391c7be92190d8a191c6c1876b1a721d7c7958d1f253e47ac7798d7f251e3b743544d39832e1dd2657cfa70ee2345c3b9876b195e390c81e4caf8ee21dcc965876b1afa1dfc3ae8cae9afb13ac6be8774995f1dcc6ea877108fe345c2628d231f4e1ad463c92cb243247b43be876b195e1b1c36286d71a721dfc9658c790f0e1dcc6c1856b207a))) (q (ReplayFast.packedGroup 6 0x448c8628c351f0a39746e08dab202e283450e8ea5200248dc72d8ebf136e37547c192e71ada36ec4cf89b31ba228647518fff22724ba48e48d53130640944e184ad05b211247e490f70ecd47265068dd5239235d46088e111385361e6348ebf23ca42947f7877d0ad61dd477887871a461e248408afb1baa1dc42628e77124239bc5ed8f7b069e2f347f58bb125960c2c7808b6f1506357c8ad8a251dfe361c87d8fcb13863474915876b132e39542d685a70b424454476877b15a241648598143027a33fc6a79189220a44bc702849d1cca36c48928a0d04c24b9c6de4e55a14a2a0c8f28dd50ee239bc5268a252596357c8ad9123218a131473b8921186a3e1472e89b70eea3bc43c38d230f123fbc3be8d8713863fdc50f8ea5200248dc6e08dab202e15ac84090fb1f963474915898b069e31a477f876b132e267c4d9928914363a8c7ff91391592400c57d91e309ea2f6c7bd8bcd1fd60c2c7808b6f18ba421c77592b1096a1b142588e550d6a127473288d521ce3f4465991dd194237945068273187e1d9c6d988ed08662854973807f1f563eb47448eef2036410405d8dff23f241ac5679198a22b1dc48f292cb1abe42943ba8ef10f0e348c3c4834f18d23fbc3be90fb0ad63f2c68e90811b0e265c91589c31baa131473b89211cde2f6c7bd8bcd1fd62ec47808b6f1506456c51285ad0b4e16844768ad1222a020403f8083141a1d9c7c184471bb2458288ad0a50b4e2b443bd85ad11da16846b3877123ca4b2c6af87751de21e1c6918789069e31a477f8fef0efa43ec2b58fcb2102361c3b589971baa131473b91e31cde29341858f0116de2f6c54191150ece111c8798e551f86125c732907d194209cc1309212a22b05bc0b58a252596456c3b89123218a248461a8f851cba26dc4e18ff7143e3a9480092371b8236ac80b8d1d2456262c4cf89b32512286c7518fff22722b248018ebf222a2f346ea805521324a640a1813d1e9e44145618ad91a8e442c7e88cb3188247e46d98f8325ce410474e9193249d351e6a791891c06486487b4c698ed637543b884c518ba31a46a390391f4e3df281cd2cb23c64ae485291e51baa1dc473787751de21e1c69187890616357c7c092831dce40e40a980cd1fc1351e8f290a51fde1df42b587751de21e1c691878921024b2c8f192b91baa1dc4185834f1abe31742628eff1bea120477390f3019a3992634cdd50ee2131462e8c691bea429454191e51baa1dc47378a4d144a4b2c6af915b224643142628e77124230d47c28e5d136e1dd477887871a461e247f7877d1b0e270c7fb8a1f1d4a400491b856b210243ec7e58d1d24562bec8f184f525722f6c7bd834f179a3fac5d8830b1e022dbc24184811f0244bc81c91dd1bca36c49488d4711da10cc50689971d1131a63b88dd5098a479462e92cb1abe42943ba8ef10f0e348c3c4830b23c639dc7f7877d0ad6420457d892109ea4ae47378bdb1ef60d3c5e68feb17623c045b78a83144a191c3268ad1132e31a47f288ed1bea064424184811f0232a4256912f1a6a40e446a89831b6230446a391c898d3270c4cb864d15a247948528fef0efa15ac3ba8ef10f0e348c3c4908115f637543b884c51cee248496591e3257239bc5ed8f7b069e2f347f58bb106163c045b78a831abe456c62e8a2518d209cc1308fa7141a3df42408f81095a44bc81c89831b62471c6de88ed0862451a634c64d15a242945418a2523ca37543b88e6f149a4b2c6af915b224643142628e77124230d47c28e5d1b8236ac80b89b71fee287c7529001246e396c4cb86471fde1df42b587751de21e1c691878921022bec8f1834f179a3c045b78bdb18ba3c340598fe11bda0b4c16c8f3b204a41044c5899f13664a2450d8ea31ffe44e46348f7d0102328476a4c69949a28943b884830902351c69a8c111f323e5a7f0c9970c9a2b4432391e5214a3fbc3be856b0eea3bc43c38d230f12420457d8dd50ee2131473b892123c613d496592b91cde2f6c7bd834f179a3fac5d8830b1e022dbc5418d5f18ba28948aa8e6502fe412c2418481195212c42568d47225e34d446a8fe1130636c460888ed23913fbe9658d5f0ee2375426290a51cee1dd48f28ef11a461e1c3c4834f0616317413a805f05ba45547328f510ef63fbc6348e590ed63c3405980b91ce246dc6ab805f04ea3c3405880b705ba375475f90450892426482a813b02de3dac7019125230e3cba634c7711baa1314852877523ca3bc43c38d230f120d3c9658d5f06160b7413a8e6522aa05fc8f18c5d1dea12c483c50458ece01fc82251e3a14a47947ec8dd4a1eb0b0415f8135026e3812868c05521a1348e852877523ca1dc46ea84f91a463f62680cd010cce43d283fd07f144a1dc48628c351f0a397450e8ea5149a400491b89b71fee28647518fff22724ba44cb876b245634d48f1898b08a642344cf91311d1204444d98af31b6246ac94490211fd63d6450a8c2d1e123eb47ba90eb203631a46b04d239a4642943ba87711baa13148f286c11de21e1c85c834f205e3e9c27c8c5d0d321a74971877d24ae4a2c24091171ef94b8e85287751a3e34f4691876b0c9a1dec9658ef10f0e42e4185834f1baa1dc426284f9206a357c13a805f05ba4b8c7b691bb2066399409d80b1257649440f78f6b01de3ce292bcfa7214a) (q (ReplayFast.packedGroup 6 0x3fac5d8830b1506456c75f8111021e044c68d8767141a40946f88a4d0a3a36c464d8e651bda37d484e90a09beb131430d8df51e36373264dca251ae21dc49659123218a32144908c351f0a26dc7fb8a1f1d4a400491b8b6f1de21e1c742827323024b9c64d4eb5a14a1dd47f7876b1a3e34f49658ef10f0e348c3c4830b1abe31743b88dd5098a3ad4192905912424aac06880d91dce3e9482a50599a461e2485287751de21e1c75a82731baa4b2c3b884c523ca357c62e834f1fde3f5c3be8325220e1d9c8a292e71c6a098491083211d0a2b442b58afb06161dac7a58d1f1386265c69e8bdb1ef62f347f58bb11e022dbc95b905920aa3a3c0a1813d0d2a1a643338fa7220a2ea49158a0d211a36c48be90e70d8a42247959134a1cf4b2c89190c5186a2a0c8ad8a250ee2439c8858d1b2356293480952b7a5961dc46ea84c523ca357c62e90a50eea348c3c48ef10f0e0d3c7f78fd70efa1d9c71a856b15f6347c4e189970ed62f6c7bd8bcd1fd62ec47808b6f1506456c5128ebf021e044c68d8a0d204a37c489a8db1230223b46de4e8f8efa1dac68f8d3d20b241540a1813d1af24414815908d0a4e3a3c95b8f6518f639cc73a8d671ce242f475e861b1a8614348a84eb595a2429496587711baa13148f28d5f18ba1dd469187891de21e1c1a78fef1fae1df42b58afb06161dac7a5915b1a3e270c6b88dc1132e2f6c7bd8bcd1fd62ec47808b6f1506448c8628a251d6a486435986b51cca37b416982d91f4e33cc6f88a0d1d8a36c450e89b71d4a3fdc74f8a191d4640147c08ebf092e447476784eb24d64a1c21688ed211e248479e8c351822349c4c5899f208e3e0c9738d6d1e12341a823d2870efa020c1279043251e411c293905f017634a4274511d9f023afc56890a5150628949658d5f22b61dd47f78d1f138635c46e08ef10f0e348c3c4834f1d6a48646ea830b1cca0b4c7d38a0d143a3a9474f9017132e1dc416c8cf31d8a26dc7fb8a191d46401491b8e5b17622f6c7bd8bcd1fd61acc6f88db11bda1ad42628c5d1fae1df42b58afb0ed611ec23a8f0116de448c8628a4d1ffe44e4974911d16c22d8c97392f10bf2020c12790431882077c8ca85271b523d646df898b133e26cc9448a151f5a406c6ff92a5262624846ec8f0911da43ac2d683d51aaa37cc898843107020fb2989d3130ef9447656890a5150628949658d5f22b61dd47f78d1f138635c46e08ef10f0e348c3c4834f1a7a3ad46ea830b1cca0b4c7d38a0d143a3a9474f9017132e1dc416c8cf31d8a26dc7fb8a191d46401491b8e5b149a3ffc89c92e920463e0424b8ebf17622f6c7bd8bcd1fd61acc6f88db11bda1ad426291e518ba3f5c3be856b15f611ec23a8f0116de448c88e92b90a1a13dc7cb89211d061b6c84f8d1915e640848b88c61185e033c9534d198dae1dc48778c112262457468c83dd20f93e5e5068cf31d8a26dc7fb8a191d463ffc89c8ad11ae2370450e8ea51d3e405c80292371cb6431461a8d531d12262c7ac88ed133e16b47cb913322620fb464483811b6544765418d71143a3a9476289b71fee28647519005246e1dd4262903522393e0656890a5150628949658d5f22b61dd47f78d1f138635c46e08ef10f0e348c3c4834f1d6a37541858e6505a63e9c5068a1d1d4a3a7c80b89970ee20b646798ec5136e3fdc50c8ea3200a48dc72d8bb117b63dec5e68feb0d6637c46d886b5098a479462e8fd715f61df423d84751e022dbc8918d1b149a3ffc89c92e920463df424184811f024bc466b92b92556447688e89211935335e16c8d9319ae353c69a8c1115e640848b84eb58ee237542628c5d1d6a3e9c8244eb59abe42943ba8ef10f0e3ad456892cb0ee237542628c5d1a461e241a78fef1fae2bec3be876b1a3e270c4cb847b08ea2f6c7bd8bcd1fd63c045b79123144a3afc7df8fa71506456c6b88dc105a60b646798ec5136e3fdc50f8ea51d3e405c3ba90a3149a400491b8e5b141a28647518fff22724ba48118bb1069e479483c848326024bc48778af3204245c46c992b9067e4aac88e8ba7124223b486e517185b23d8c8b8911f218236c275ac7711baa13148f290a50eea3bc43c38d230f120d3c8c48d5f18ba3fbc7eb877d220e45543b3817f1c6a451483c8dcb8efa15ac2409301221634d42e28dca9faf3bc43c38d1f1a7a375413a82dd1fae3ad48aa4f4b9baa4b5c01e877b1ea2169c2b68f4b0efa09d468b4fef9fde1df42b58c69259a1daa634d1e5214a3fbc3be856b0eea3bc43c38d230f1242045ed8f7b069e2f347f58bb118ba357c6ea8c691d7e361c326877b0ed63efc8f18db11be244bc223876700aa01fc8fc4fbf8b423efa8f1cd87132e1dac3268ad10ef6191c72c8c6923ca42947f7877d0ad61dd477887871a461e248408afb1baa1dc42628e7712424b2c8f18e6f1e022dbc5418d5f22b6317451291dd11da47242238fd10892442c4e18f3b1a4a3cfc2e2923d1f4e283462189811bb20dc41bb905ea39323b475f89210eea3bc43c38a8318823e9c8e451dda14a47948ee4c43a5961e2418592b918562834568877b1d7e456c51287711baa47246218c45010609cc12790f9188240947e884491aa2270c6998dbd16c64bc463991951bb13efe6ea86b5228a17447df8767240601fc98251c9944a2934965915b0ee2) (ReplayFast.packedGroup 6 0x1d9473c8a0d1d8a4b2c8ad89b71cfa3b1c4e18ff714323a8c7ff9139224643146df898b133e26cc9448a151f5a406c6ff92a51cba28747d48ea52012405c80092371cb64ba4811819f179a15ac5ed8d3d257a05ac73b90811e763f3c49090411c9a3c247a790eb1eed3d9e6ea87751cfa13ac23f91f3235e3d9c3b651af9cfa46bc90851cba18a30d45b791451c6a460497391cb1aa53bb603f80551ddd48463ba8d1f1b2d3e3e6ea817f24323e3c83d4e4d8ee6050405b90ac9cdb06243b54d3f9ace169c2d68d3ea30316b48c04cfb8f0a33ec67c86b31cd9384e6a28f62a58f4b1c7094dd182863cca975cff725d63742886d10d0efd3e3e3fb92fc984330843ba4ef18ed6062473e876b1f4e1dbc9849079196210ac3ac8ef10ee23e3c0cb819f1c9a1e148c492110b4a48e47768d309f27098c12d8d2e9b87370c6d651f39cfa40d28a0c997133d382e3b28e0a9daf36c45d4868d174d483e9078784a24f3afc088810f224e1d9a8aec7850ed6457472b86c703121dc293bd2771dd538de3c28e371dad3f7668f92df0ed93ae675c876e9e4f3c9c3b88f1d21ca13e46158fdca5fb486497e51498916452286dce0721b545a63b4842d22d24502611cc231a5d3b0e76187869fbb3c9c699877121ca48fa8f2c76b032e1e243b88dd5098a42948f2876ca14b1dd468f8e68a3cb3e9c50687712596375426290350eea47943b587890d8242948f0877b007a3c044e18fdd0efa2bec3bf87890ee247cc47686c11baa131477a8f9320da2f348c4902f260e2dbc2cc87711baa1e2436093032596456c89190c5098a40d44908c350eea3bc45ed8a831cb2265c8c28a251b5a323c34b92071c72181491e8ecf1ada468a647cbb10ee213143608c8f0ad6440c81a892115061dd48c28e6f21363404219842920fd47963b587710f1237542628d3d0fa239a2852c19f0ed53f763b68ef10f0e09d402f82dd1fba3c82780cf010efd4bfe69a8fd125fd3c067808b6f214a1dd47788bdb0f0e2a0c9658d5f22b631748f287711baa13148918a251a461e247bd834f179a2ec47f58fef1a3e11d423d876b132e270c7eb877d15f615ac75a877b1ea2169c35986b5190a248470b82d9204a37c46d88fb31d9e339c91e8f9f0222043c3b38a0d1d3d3e7e8f290a50eea3bc43c38d230f123ad43bd92cb0ee237542628d5f18ba0d3c7f78fd70efa15ac70b8ded1f3e169c7808fb30c2a33047a886b519ce48f47678bb117b63dec5e68feb0d660b646f88db10ed640941928c851242193490b92b123be2bec1858d1f1386265c23d84751a7a2dbc541915b224628947d38a0d1d3e1d9c02a807f2542463470a8f0d254e4a648da813b01de02b40d082e5191a416c81d906318ee0a2c1c4878b1ade07ec6cf4e9f9ae2431461a8f85136e3fdc50f8ea51316267c4d9928914363a8c8029237149a3ffc89c92e9159e370474f90171cb61dec2d3864d0ad6435428e88ed191a35b47848e951f5e285c7d6901b1bfe4a9474490eb191635548908df29f67479485287751de21e1c69187891d6a1dec3b88dd5098a357c62e834f1fde3f5c3be856b1c2e37b47cf83251e02169c642864d08f611d49438429252238543b3851d1f6646446468cbf1a121e34692839120bd385602a807f1da9385e78092cb0ee2375426291e51abe317485287751a461e247788787069e3fbc7eb877d0ad63ad43bd85a7190a24847a886b523be1934567847b08ea347c69e830b220e39943b38e8504e6098470b8e150a3a3ecc7c192e708524a446468cbd256e46443c69055221634242a28f4c9d6b429496587711baa13148f28d5f18ba1dd469187891de21e1c1a78fef1fae1df42b58d1f1a7a0c2c75a8f510b4e326c7a591071cca41543b38e851af214749488d21232234227a5cc9b144a4b2c6af915b214a1dd47f78d1f138635c43b89123218a3c046ea84c523ca317469187891de21e1c1a78fd70efa15ac75a85a7190a248461a8f85136e3fdc50f8ea51ea21ad4359921923be2bec185876b1e96265c23d84751a7a2f6c7bd8bcd1fd62ec45b78a831bda0c9416982d91f3e3e9c8128df1141a262c6d88a19133e3a8c80390051aba473479a92d32302186c28688ed20863a24526847f1a36423c7298fd0a39b28949658d5f22b642943ba8fef1a3e270c6b88771224643147808dd5098a479462e8d230f123bc43c3834f1fae1df42b58eb50b4e32144908c351f0a26dc7fb8a1f1d4a34f47a8921905a63e9c5068a191d4640144cb876b0d660b64812898b133e401c6ae8a831b823a7c80b91cd158e400c5d88bdb1ef62f347f58df11b620c9464d864d210e1ad48ef8afb06163d2c23d847516de171491e8dcd1efa48b494384310a1a180c84788ed16c63f446b68c111b6d48b651292cb22b6270c6b88771224643143ba8c85124230d47c289b71fee287c7528a191d4640144cb898b133e401c6ae8a831b823a7c80b91cd158e400c4d99289142a3eb489c8b6f1d9e429c30a8a4d09ee12d4821901b1d1237fc476922d07da0e0c89850438ed62d84973828d0516020c1279043182607fc100908d1ede03bc69d4c9ba5963c043b88dd5098a47946af8c5d214a1dd469187891de21e1c1a78fef1fae1df42b58eb50b4e193484392b11ea21ad43598afb1a3e270c4cb876b08f611d45ed8f7b179a)))) (q (q (ReplayFast.packedGroup 6 0x1a42881c77121022b446af8e6d0efe1dd43b28dd51cfa440c08887671ae22484068903107923c74952cee71f4935c662c87871cda09d457d8a83144a1dd48408d1f1386357c965915b1ae2265c3bf8edd04d63b4c3b28e85230223b41308273244236d48918d6d1b7e35ac4db8ff7143e3a945269001246e1dc469e91b3204a262c4cf89b32512286c7518fff22724ba45689103021e283450a8fad203637fc9528af520422b146ea877d02221d9c8a292e7021637c46e09009202e396c5b78bb117b63c248e590eb1aaa2bc48088d6516e6408c7e08e03223e3a847d192251bba067c5e650239abe31643c38e6d04d62dbc5d8877f1ec6353c811819f1799440e5418a250eea347c4e192cb22b635c44cb8c590f0e1dfc7368edd04d63b4c3b28e85230223b41308273244236d48918d6d1b7e35ac4db8ff7143e3a945269001246e1dc469e91b3204a262c4cf89b32512286c7518fff22724ba46e09009202e396c13a877d259a2dbc5d8905720aa4a9c73c819f0286353c15f911f141a2f348468ac3142a3c9c56c8fad23e6406c4908dff1e1243ac81151b398b21e1c08982d920a9471e54187751a3e270c6af92cb22b635c44cb8c590f0e1dfc7368edd04d63b4c3b28e85230223b41308273244236d48918d6d1b7e35ac4db8ff7143e37045128ea52012405c5269001246e396c3b8827515f61df45b78bb117b637546c180d7010201fc03c8ed1124228343b391c71a9246cc8e58dbb1432451471a8ac7133e3a8c56e89b31ffe49149449139142a2b0c7d68ad920362bd46ff9021157e2b5457890111aca2dcc0cf8bcd1fd63dec8818ddd244a2bac7ad8c11245542065688d5f132e1dd43bf8c590f0e39b476e8ed304ea1df413587651d0a4604476826104e648846da8afb16de375473e8a8317622f6c73b9081124230d46b58de91b06032c040807f00f23b440c48905141a1d9c8e38d4923661dc451292cb1ada4514737915b1b76293472e89b7133e287497589b31d4a28648008ea3246e3ffc563913915ba2b0c56c8af520423ea485291031a02270c9158d5325123c247ad8a1521d648947d6901b1bfe355457890111aca2dcc6ee819f17993ea662c87871cda06243b892cb144a09cc8e38bdb1ef63ea47f5819f17993ea656891b315061dfc3ba87651cde2934506899718b21e1c7368edd04d63b4c742918111da098413992211b6a39f473b8921186a35ac6af915b1cba28747529001246e2b1c56e8fa91b56405c6d289051ada09d43be908118a249144e191af1e5a464478e8ee8a48b293462c87870efe39b476e826b1da61dd43b28e85230223b41308273244236d461a899704ea2bec3be8b6f1baa39f45418bb11aa649146d882d9225e41442408447209531465268d5f22b631643c38e6d04c21dd413992210efe3b741358ed30eca3a148c088ed120a35b46da8c3504ea1df49668afb16de2a0c5d882f918a23c5c1a191af174e270c641cd531b6131466288c590f0e419c8568c2f1906380c7b1910520a231ac62a4de98eea1dfc3b28e7d1bd231643c3877f1cda3b741358ed30eea1d94742918104c209cc6ea8e7d1cee09d43be92cd03123bbc3b892cb01663cbc7388fd9015d314e27c8c529fb339f47ec8e6918a5357e3ba877f18b21e1c7368edd1da609d43be92cd04d61d9474291811baa39f43b68d5f1a3e46bc73b867b1e5a32847928f1d0e6635e4963818901964b2c626923a9cdb3b4c3bf87750eca375473e8c590f0e39b48bf876d1abe347c73b92431e46399c790928d19421dac90c877b231e3b549478eb71b5e3c9422490d69cdb31643c3830b1cda4b2a8bfced318b245fc7908f0103121daa8bfc77518b21dfc3b28e791da6375473e87871bda0b6416982dd0efa15ac3b5819f0f4a06243b892cb1e02399c90c8f5123121dec8bf8f671bae38543b391451b963e3a70ac76b0eea1d9473e8c590f0e044402a8e151cee40c463e8d3d1e4e43f49534dd798b2399c90c8dd51cfa1dfc840864b1c6a3f343b38dd72542015403f81a101c945fe541877518b21dfc3b28e79141a3b4c3c382dd0efa265c16982d90ed645fc76281892596456c72e8a1d1f5228947529009202e375473e819f1e02399c90c8f5115a21dec3b89189136e448c8628bcd0f4a15ac57d8ded17624a1c07980ef01d202940568ec71d9e2dbc46988ed138629346b68ff7200236fc50c923713163a8c72d899f1ffe26cc89c928925d228547d6901b1bfe4a945628af520424af460f91f31fd2248478490eb2046192c71a8fcd0ece375c95080551b09408e6aa8af10f0e0b7457d8af520421df416c8bdb1be2408c7f58f7b185a46147ba8d61201e384c9264c1f95064a1c7678a4d1da61dd462c878705ba1df44cb82d305b21dac8bf8ec522b626dc3bf8e7d1d8e270c7fb8a191d463ffc89c9123218a36fc4c5899f13664a2450a8fad203637fc9528e5d143a3a94800923725d21d947a88ad11f52402480b8e5b01e62dbc3bd9189179a15ac6f68bb117b63c7427c8f271ef63fac6eb902321d63c2449080c7185e3aec60f50239aaa408a6ebcdd51cfa1dfc840864b205e38d484f8e1b0ece474409e92a0a0472bc416e8afb15ea4084811877d05b237c46d88df31bae384e6088ea11a6a447c70952bd95061dd40c487711d9e29345128c590efe) (q (ReplayFast.packedGroup 6 0x3e3416e8d8b244e4a6c7618f8b25523ec487190e5212245b482a85ad1ac63e948fe908922d2353c8664d8ba2f2347c3b68e7b0f0a1dfc81e8e7d2612355c34e82dd25363e2c8c0503da14a1abc7785179a14a39f48b78e80a3cb3c9c8464e7b833e1daa7c6d0a51a7a072c7404c819902429262cced318b145be0cb876a98cb3b4c8528c651c0a35e43cf916f209931be769904d21c24122920d2412149474609e91d118de380a6ead0a51da617642b58fbc9a9b42946bc83a11a9931662b591d4a56316749585071a14a39f41ad834f0f1210b427c90a6a37b46f43c34f019da6247a852c7691da71dac76990a50f0a062478050a5833e1daa769ced3214a41c43b68c590f0e37547c6877d04ea0b7473d91e522f21dd27c6cdd5214a3e343c48771207a169c262876b0efe19340cf8d8aa07b40f47c687890e8e41c43b690a50ee23754262876b09f247b469e816d1b2d47b63bd877f20e21db462c90a523ca48648f68afb1baa1acc7c687890ee213e42b58ad10e8e1dac3c38dcb05b2409476d8e071bbe43fc135918111da31643c3826b16de09844cb8f8d0f124614838876d214a4b2c8ad8a2513861dac5ed8fa7033e065c5068bcd150647cc9238dad124236f276dc7711baa479435a8f8d0f1213e43a386c1098a3b6c72491651c4a3e648a94dcb8efe41c43b68c59214a479490c91ed15f6375435a86b31f1a1e243b884f90ad6372c3a391852596456c89186c1098a28944e1876b0f0e2f6c73d8f8b25ee47c41359181061e436c7248cfd16de23b46a28c31196e388c88b85e9220a38bc4cb8f99211a48c4506819f032e04445268bcd150646ac6e151e59f1a1e243a3877109f247926e5c7a50ed540f681e876aa14b06243b55071a0e242947695179832e1daa838c1970ed5429673e876b1f1a1e248528f70a463375473e8f8d0f1213c49188f7d1a6a122427084df1c4a41c48bc4f8d8ed6065c3b58c590f0e3e34185818925953e360c48f8d1b963b4c61f85a715a21dec2d085991ace39bc6af87750efe31643c38e6d1dba09d43be92cd04d61d94742918104e609846ea8e7d0ee22894780908100aa034c06c8767032202bc0cf89211c6a28348cd8bcd244213e47e68cb725ee37b48865221950629343b9915b132e31643c3877f1cda3b741358ed30eea1d94742918111da098413992211b6a448c6b68dbf1ad6397450e8ea5200248dc4db8dbb133e4bac50c8ea31ffe44e49748dc11b56405c72d89b304ea1df46ea87671c6a4b9c57d8b6f17622f6c7bd8feb23d246bc4e192891aa6491450a8db1077e3eb48978d31203630c48d590ef1bfe3fb45798ac520423be28f4cf1d23d13e367698c3f0b4e1dec7378e6d01aa062478090809b9706247698c3f0db21b6c36e877f0c8e192c2d3877b0b42359c7378d5f0eea31643c38e6d1dba09d43be92cd04d61d94742918104e609846ea8e7d0ee23c04840805501a61d9c0578dcb23363e3478e84f923d130fe3ba8c590f0e39b413a877d0efe3b743b28c3f1d0a3b4c73787731baa471462e8e2725a645141df819f20e606243b850739baa39f477592b125ee34c46f690729c4f471462e8c590f0e1dfc7368edd0eea1d9461f826b04ea1df47428ed304c209cc910918111da39bc3b991231ada357c8ad8a4d132e375473e8bdb0c9a192c3238e270ef62f340c48771144a420402a8767228a1fdc92a8f7b1fd64a446e58f9920f54a4662c87871cda09cc6ea8ed304ea1df402a8767228a4b9c3ba826b0efe382c49087651dba3a148c088ed04c248846da8dbf15f62dbc5418bb124324a4497b8eb1141a0b644e18df11905471662c87870efe39b476e877504ea1df47698e6f1abe4b346ea8e7d238a3964326877b03121dc4780908100aa03343b3819f210e378c97b82d905a6055c0a9815920ca42b484691491e2e4ab2843c77d228a191c32587651cfa1b546e58f9920f1471662c87870efe39b476e87750eca30fc13a877d1da639bc3b982731baa39f496991451c6a47140c487711e02067c77590871b164a4497b8e1b232237b476052d38eea31643c38e6d04d609d43be877f1c163b743b28c3f1d0a3b4c9698d5f1baa39f43b38eed21a2067c14481891dd6421c3b88f0125ee3e6c77f81a1254139be7698e6f03123c02737cd5f1cda3b4c0c492478efe1dd43b28dd51cfa491c62c87871dba09d43be92cd04d63a148c08771259639bc6ed84eb1d9e11fc68f847b23e6371c21491c70ece45147c790511bda0b4c79f91b305b235e406a81592056067c7d38f6924b61b5436b86c70d8a427c75e8d251a623f4484e525b98b21e1c1308dd5255a3e34846925b1cb2181484351b398b21e1c3bf8edd1d0a09d46f68f3f1baa1df48a28e7d0eca1dc42758dc708fe376c96592cd04d6460413091b31cf2415c75f810f1c8631e484e923b1a9234c4676861b24b6467a73ccded1baa39f43b884eb1b8e11fc96581a51c0639e47778d4f1b063b44851919125fe3524692853f1e3e427c69883dd0daa3e328e3d2a1034a3bb2840d2cb0ee2357c8408d3d0eea347c8d9877f08f611d45688c590f0e39b476e8ed304ea1df49668e850eca375473e91c7220633e467b86b30c9619c471a909f0ece044488392a7260a067c16982bf05ca480c7e6908d20ba40ac7938cbb192647cc34790b52192) (ReplayFast.packedGroup 6 0x1dcc8468e591b2212c4905907918da3a1c6ca8ed2a41f314c16982d9064e1dac3d281891cfa3aec8e787850d8e49dc907902d1cb2336c84692af1e4e422a851c7850d5e39f462990a30dee38fc8ae8e869b7745bc73e8dbb0ee640f49344dbb9b76314c72e8d3d05ba1df43b5913722ae49c47784e5da39e1e148b78e7d19cd44de7c69137186a3e14629915b1cba26dc6dd82d905a633cc4c58997133e4bac50f8fa7141a286480589b30ed640bc67d82dd15f61df45d88bdb239e2f343c288ed22de2a0c73e8d1f08f611d44e19289142a4034802923703121e9451291fb16de3dfc955903d0ad63a047c490311ace169c2d085991af2387488886170f123dec78e90e50ef6487c85f8767149a37c47f582bf1b6242347448ffb18e547ee8fd8cfaa1870c2c1a890c2a3f745bc73e903d1f1240c43c4835123f54aae81e8c5899f73e9c3b7502fa05e3e9c3b7502fa39e1e143258c531b760b743be82d305b237b48b78e7d0d6640bc67d8fcd1c361e2418590c306a24aac81e8c7d0ad63a0477d91d50ed6427c6bc90bf1f4e0b94671916a9b7740f4731d16f1cfa429c8728e629cd306247344c238d66473c3c24e698ee2065c7344c538ed6067c3c2876d1a3e40f43b18c0ea0ef4b2483b50279e3a409c3b890e518a6308a8e9d1d90ecd473e0cf876a98bf317c3b991cf1c0a45248ab8fa49c9f1a547274f798ee639f47bc9268989f313c7b190549f7b40f47de4f798ede1dcc7bc91d3214544ae81e875b1df734f40e58de49c0f381c77d8786a14b1dd468f8de4a24f449c85251f3a3e6429296cd2d9214931f663e90a4a0eb41d48524ed39da644aa8eaced323a939de73b90a4a2cf459c8525271a4e24292939ced324e54aae95590a4a2bf3b4c8af521fa43e4292705ce0b21493dfe7bf90a49d273a4c8525229a452429266cccd9214949f693e90a49e033c046dd4c359e0230d2744cf011d1148ce91990a4a5934b2485252a9a552429293aced324e9481690290a4a26f44dc85251739da645ca788cf11214945ae769916a9b8b3c046e25035a06a4292818d03121493ee67dc90a49d773aec8524fbd9da63ef27e2cfc521493a9e7698ea699cf39dc8524e879d0e4292746ced31d1942467699090a0ef3b4c83b4cab8b9a42928c0c5c921493a062ec90a4a4c3178c8524e1d8732429281ec42d214930861de90a4a3b30f2485251d388064292827ced3209d4136769904ca2af4294088810f22ae1d9a838d0a51af2050c8388111021e49c43b3876f0efa474c8ec50719af2059c73d82d50ef936566bc8d951cf5474e76991d29cf742946bc83a120ad3bc67698ea69f1b3e347d3876e9f1b1dac7c687871de21abc0cf87849de342947c687871de21dfa7c6cf8d0ed639ec2d6878520e2062c3b84f8d9cf63e343c290710ee2062c3b54f8da14a3b4c2158e7d1f1a1dfc73d8c210eda45bc853903d1c3a1dac326877b007a4984740869d2302175474286151956382c3be8ce71efe11ec23a930925be1d9c8788ec91c661e342f88789069e455497e8e0121753b268528ce70c2a34c47648cdf0f121fbc1a78e651cad49861a8878924c23f8c3b84e1d9c3a42948b78e7b06a21e2421592610ee206243b54e1da14a1dfc610876d207a10ac8b7876b1cfa429c78e8e7b1f1a4c247bf8e1d0f121fbc1a78eeb24321ad476990a50eda455474292a9212245b482a8d6322ce3e948a48ee49c3b42943bf8e0b0efa30843b6916f1cfa3dfc740847b08ea10ac8538e7b09fa4b7c3b38303214a3b4c70e93091dd642248fa86b50e5634c430a8e330aca1e34878c38121e20fb2610d0a51cf6073c6104e7ba14a39ec3c2877f1cfa10ac937927f22de40f4853876b21aa1df416e8f2121ca06243b850d5a14a10ac3bf927f22de1dac73e90a71cf61e1481e926f261243543fc914325fa47ec0c48770a1ab4294769877f1cf61e14215916f0ed6435473e90a7207a49bc6c58ebf1f1a4c2482685cd0bc23c0c72891fb03121dc2728d0bb25f93c0e8528ed3261239f4215859f1e064bf472850d5806a1d9c01e90d4a4ff1dac852876d032e3082937d0a524de1db461081970ed549be76990a51cfa3e346c58ebf1d0a49bc93f876708564c249548e7b0f0a1dfc8b7846921c2429c6f682d905a60b7418d8f1d0ed61df401a8fa7228641e43598ed9211a353472c85b1184a422470d87291c113b6678e87cf1db23c9c7b29197247d35363bd87670ed600d475f908d220a02a46a651439da6429473e842b26123e346c58ebf24de49fc3b3916f0ed600d487082dd0efa0b4c16c90a71d0242448a184d91cb247926c5ce7d2612362c7d390489b1739f49848d8b1f4e3df26c5ced3214a4c242158d8b0efa3b3473d87850d6a1dfc8bc903d1cfa45bc8538f1d0ed6355c7c6914909b21dcc651869d0db6321472892bf04c649c49028f1106363b92728d1fb03121dc2651ced3214a4c242158ecd1cfa45e48b790a709b21dcc651877f1cf61e1481e8d5722863a147288e6723ea434a8a1ced3214a4c242158ecd1cfa347c3b6916f214e13643b98f1d2292473c3bf876b1cf61e147c6926f228635e493892050ece38f416c8035027a3c9c84691050ef616c484484b11ee1362e8528ed31cf61e1435a877f22f2347c3b6903d1cfa10ac8b790a71e3a1dac23a93091aae))) (q (ReplayFast.packedGroup 6 0x1dd468f8e7d1bc933c63b68ded0d36415430b915719e24242661c1890ed537463b682d31ba133166628cc30ede3a1c83c5149a292126483b527d8ed6067c3b5927d22561dfc7d3876f1cfa318c3ba929324661db475d818920aa1dc48fb91d325f149f63bf927d0efa1e1463187750f0e193496b876b0ef632c483a512b9cfa318c3ba912b0f0d4a4e6f69074a407480c9494d3da39e1e1469e8e7d1ced37963ba903d1bc946268c4877e99b30a1466c5189a3121dec67487850c9a39f49408ce90f0a1d7c7cc80930ee246243bd921925623e4c914903d0f0e3cd47428dba9f2733a43c2875f1f32024c3b891890ef619349589219011a02547c987871b1a3e9c3b752b199d21e148c485a70ef53e4e7c98dba9f331dac73e8ce90f0a1d7c8c4877b1f324ac46638cc519aa38da958cf991f4e1dbc61091890ef633a43c2875f207a3e9c3b7864d03121dc4958921f1a62352c7c68c531f32455c6c18ce90f0a1d7c01691890ef619348ec8deb0ece3ab402d800d180e303c93c8e6b1a5e39fc6c8921b1fb93e3667487850ebe3e344768fbd1b6a30d47c28d6d1e0245044dc92531b82314c7cc91571b0600b45e69189159e1dec69b8c1d1832305460d877d15f632ac877916f1f4e2a0c71692431bca429c934876f141a1e247bd8997138611d423d84f70ee629348ec8a1d03123fdc8af915b202a30345128a19192a3c544d990171b8a43ac7528ea31f2a2f6c9448bb120023ffc6d28feb142a48dc89c8fad25d22b0c80d8ad91bfe35546f98ed69f3340f47cc81890ee13e66674802d23121dec69b8f990f0a1d7c77d864d18a645bc7d38e2d1bca429c934876f0f1211d423d8f1d09ee43943b98e9b1b763a149549091209a3cd46488351215e099c3c687670efa158c7718e3d1bda0b64197909f23a241427ccd1890ef633a43c2875f0c9a3e9c97c4ce9833e1daa8c4d18919d21e128c4d1891f321df474091bd0efd3a0681e8e809e7f3cfc82e92030ecd3a068b791891d021e248808e629d03314c8c48f990efa3a0493a8767247204443b55239a4720d448885239a4721dcc8c48e7d0ec63bec60b8f990efa3a0490a9176982f314c7cc877d183a306460b8c151836481473d82d905a604f498651778ec63e643be8e8122ee462493a87671cfa3bec629916f214a48e43b98c19182a1dfc62c92d10ed635e48388e7b1ace378409e9104989f313c09e9056a22346247cc877d1d0249d43b38c5322de47cc78e8e7d0ec63bec8528f8d24721dcc1858fa704a21dac3bf8d03222238647c8829b18ea31fc131825b204e49046e490bf1b063bf27c8c2510ece00bc13e8f91015e300c81381df1d5138668c48f990efa3a0493a876724721dcc8b78e7d0ec6429477d876b1a0644443bf8e6323e63c748e7830b1f4e307460c8c17182a306c148828f1b76498c7cd8c7f2432386477a916b1cb2352c9208f5298bf39f462982d318bd4906629916f0ed6044473e875f1df6429c7c682d90582449492092f7204e31bc6c18dc8a2230d4491c87730616314c8c48e7d1f321df460e8c19182e305460d911121ea476493990af1d16430c63392cf1df64ad497e8d93261b4c343b550f5a4720d4488880a5014e314c3b9916f005e39f460e8c19182e305460d877f0ebe490c8538efb0ed643d416c82d31e4e3d4c882800f1d5207f485850f58ed6307460c8c17182a306c79990f5028642347a98c0503c23aa2888cc5302221daa91cc76b206b45bc73e81890ee213ac81a4fbd91a6025c46a5215a42a3ef28c4cfa70edd3e663bf87651f32065c3b54c6598a63e9c632876e99631e147d3876f0d5e39f4629818922b21dc465891892471398e3b581890ee139a67498c6e9f333e6469e8e690f0a39f473b4f998ed639a47cc82bf0582398c09a903d22214be63b78e7d0f0a1e1c35792f91b1a32c493b918924723832888ce7d0f0a314c85291110ee6380c7b04e638ed606243b84f998ed63e640c487709f33314c017876b1f321dbc8ac8e7d1cd21e1473186af20f23aec8468c0b206145666c191d922ae4562731cf990ede39f43b58e69005e398c90c8e0125fa423460590318f0a40c482984b11cad398e629878705ba40f47318e85209a438481e878718a60b747318e85212209bc7cc876f1cfa40c48728e690f0a41247be92850d6a45243b98c7d1e223b9263ece7d1e3a40d2734c19f0ed53ee625890789d37486474d92fca15f3a1413392750ef9320664092aaa0a3314c3b58ec320a21df416c82d324ea3c9c8574dbb9b763e9c3b74dbb9cfa1dac62991cf0f0a36ec3578ebb231245bc7d38fb91cd231f4703870f0e263de4924833c98fb473c3c28c5322de0d448958c7d20aa35e47fa92ab0ef939a63b587a5031239f462987850d5e3aec3c48e6909f21b047e68d3d223640b472c86eb1a69381e8e787851b761abc8b78e7d1c0e1c7c7bc833d1e6e393c8874e079c0e0cf27dcd1cf1f4e39f462987851b761abc19382dd05b20b4c18e877d1f7244ec85192609a6b34d4711908ca4c31dcc930876b0f4a473c7d38c530f0a1abc75d916f207a44ac8188f511e3a3c9c3bd908d220a396409e8c2f1d6639ec746916aa277314c16e877d24c20c7416982d9064e37b43b587a5239e3e9c73e87850d5e3aec8b79287256a44ec05390a7214a444493a920f1e4e) (q (ReplayFast.packedGroup 5 0x3e9c3b791f3239e1e1435a903d22de429c78e8d1f2256486477a81891a0640d43b887890ee636ec872905106a20c948ac8c810ef945666298fa70ede45647e2826f2122415478892a49deb1dac93e878723e648647428dbb03121dc293ec76b23e63e9c3b786af033e1e126f2d16f1bc947ce8f9927d0f1213e43b881890ed549f63b5927d03121dc293ecc531f4e1dbc73e91cf24fa3bd43c28de30b3240f48b7877f0ed63d443bd803d1d76429467390771a7a47cc25890791b064764743915923021df42b58dd50c2e35e4676903f19e23cfa93ed27d239e1e146f185990b4240f48b78cd90efe1dac6298fa70ede39f47a8877b007a3aec3f790a519ce34f48f98f1d1cb21a6434e91290ee2459c6c18c2123b23a1c8ac8d8f23021df46bc8617207e480c78d51678ede41e48b391812601378e8e7878522de1dfc3b58c531f4e1dbc73e8f510ef600f475d90a51a7a47cc6f18eeb1c1644b43be877122b23ee266cd0a524fa45bc6298e7d239e1e14673903d0efe33643b9830b1d26318c8848eea98c7314c93e8cd90ee60c2c749876b1f4e1dbc73e91cf0efe3d443bd803d18c642948b79077207a34f48f98f1d0f0a16842cc916b19861dc427c916723b245643b3877d1ba215ac6ea8f191af231d462751678ede41e484891671dcd33668e7876b206a1e12631cc5324fa473c6318784a14b314c93e91cf0f0a0d44631927d06a2314c7d3876f22de41dc81e8e7d1a7a47cc78e91cf0f0a1dac3bf8f510ef642943b9830b1d2633648b58d4b057e0b047028c5f1c060b7485f90ad0efa35e47464d4ba3e6314c93e8fa70ede39f41a891cf22de34f43bf8f510ef642943b9830b1d261e1481e8cd922d6330c3b884f91a961dac01e90771e3a4234615923f1ec638148b98e69224a1d9c6c19027250e34fa66cd27d06a245bc73e91cf0f0a339c8f98f1d1bc63bac70d872f0d3a33646f750a58ed640d43c25287a4fa0d4462991cf0f0a1dcc631876b22de3e9c3b78e7d250e429407e80ed0f860c2c69e91f31e3a374401a918d20ce1dc48c4813b1ec24a0c82b90ad1e661df483c8cc51af23a3416c8c211a623c9c8769276a31349f41a8918924b23e6c3c5506783121daa7cdd1f31e3a39f48e7878509f23e6c83391e11dea30ec61e8e59212d47ce8e7878522de47ca631cc630eea3e9c3b78e7d0efe1d7c3b58ebf22ae044475d8e011f4a3ae43b386b52202449c3b9830b25ee399c761815125b23a143be914904c64aaa893c76b1cfa449c0c48770a203318c7d3876b03121dd43b787890ee240f48804c63832e1daa734cc531f4e39f481e90e51cd144ae0e58d3ca0ef) (ReplayFast.packedGroup 3 0xed6065c3ba8e7d0eca1dfa73ece7d0efe47cc90c903d0ed649f43c3916f239e429c3c28ef50ef6169c32690891c363a146dd81890ee1386e70d856d239e1e142d3903d1e6a1874395878906a20a1493190e519861dc277ad27d0f0e47cc3b592191dea3a146dd81890ee13bd677a927d0f0e473c3c2903d22de429c78e8de50ed6347c895903505820afc72c803d18a63e9c3b791f3239e1e1435a8c23207a48643b98c5f18ca380c8fe8d331bda0b7485f8d450efa35e42b5927525563a9c827902b221a1d9c1288d8303c61e247488ea9061630cc9644ef59bca1dac01e927d0f0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000100001000000000000010000000000001200000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000100001000000000000010000000000001200000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000100001000000000000010000000000001200000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 57, 60, 112, 168, 188, 225] 0x200000000100001000000000000010000000000001200000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
