import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x11361f43c)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1c220430851) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x14c69128a)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1be27c4d88f) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13c8c8)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021fc3785f) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1816fb2a8)) (leaf 0x15e23c1780f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11f63746c)) (leaf 0x1c237c6785f)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0x14c8e8)) (leaf 0x5a034)) (.fork (leaf 0x1e2304588af) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13f8ce)) (leaf 0x1e23bc768b1)) (.fork (leaf 0x18e23c43883) (leaf 0x12589a))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x19a31446885)) (.fork (leaf 0x1ce35c648c7) (leaf 0x108e0a412))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 48 [40, 64, 112] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1378be)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xd618c2582b) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x156ea6290)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0xec5d1254)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1306594b0)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x12621c42883) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x18ff182b0)) (leaf 0xa213424845)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x125e44274)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1f22043c859) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x150870)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1722d452895) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1428d4)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1a626c49883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x10d613424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 47 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 33 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x115623444)) (leaf 0x1f23846c8d5)) (.fork (leaf 0xde19c31827) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14785e)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62ac51883) (leaf 0xe8dca252)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x12de54278)) (leaf 0x1e23a454869)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd3da0246))) (.fork (.fork (.fork (leaf 0x19616c2580b) (leaf 0x188f0a2ac)) (leaf 0xf21641c819)) (.fork (leaf 0x1f23045c899) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x122e3e272)) (leaf 0x1c237c50861)) (.fork (leaf 0x1021e43b875) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14e8ec)) (leaf 0x78070)) (.fork (leaf 0x1762d459893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13ae6e280)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x19626c4788b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x2023fc788ef)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x133836))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 5, 101] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 55 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 39 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11d633270)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1de1fc37867) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14a8e4)) (leaf 0x2023f4708c1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x13365f4bc)) (leaf 0x1e23bc738af)) (.fork (leaf 0x14624c45883) (leaf 0xd85a9350))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x2bf)) (leaf 0x1021e430859)) (.fork (leaf 0x400608be1782e058040) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x128e4a492)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1528f4)) (leaf 0x9a11406805)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x146685286)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b887) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb55632c4)) (.fork (leaf 0x1e238468851) (leaf 0x10fe18268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(start h 7 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 104 [112, 120, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x114621440)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1c61ac31823) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1468dc)) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1c629c528a3) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12ce52278)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1fe2043f85f) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x184f022aa)) (leaf 0x1322540c815)) (.fork (leaf 0x1f23045c8b5) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x120e3a272)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xf21dc33837) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x14d8ea)) (leaf 0x43)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x13866927e)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x15222442809) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1e23a4688c9)) (.fork (leaf 0x19231c43847) (leaf 0x10a60d264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 32 2 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 99 [100, 67, 35] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x11b62f26e)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1da1f43682d) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x157ea854e)) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16e29c51827) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x13165b4b4)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x11621441803) (leaf 0xd75a7248))) (.fork (.fork (.fork (leaf 0xa213424811) (leaf 0x2b7)) (leaf 0xc21742884d)) (.fork (leaf 0x1822e450841) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13b8c6)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x151872)) (leaf 0x1201c02803)) (.fork (leaf 0x1ea2d44a835) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x143856)) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a25449885) (leaf 0x12789e))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xb3d60234)) (.fork (leaf 0x1e2344668c9) (leaf 0x10e615428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 8] (by decide)),(start h 3 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 96 [92, 80, 32] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x11762726c)) (leaf 0x1f23846c859)) (.fork (leaf 0x1d21e434829) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x153ea053e)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a29451885) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12f65727a)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021fc3e879) (leaf 0xd4da2342))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x18c7112ae)) (leaf 0x720dc14827)) (.fork (leaf 0x1f62ec5589b) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x124641274)) (leaf 0x1c2364688a1)) (.fork (leaf 0xf21dc2c839) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14f8ee)) (leaf 0x7e07c)) (.fork (leaf 0x1722d459895) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x13e6754e8)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a625449883) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x10c611420))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 61 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 40 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11e635468)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1ea1f43c875) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x14b8e6)) (leaf 0x42004)) (.fork (leaf 0x1762ac5182b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1346614c0)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3105209411821441004) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1021fc3c877)) (.fork (leaf 0x1ca32462885) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x129e4c496)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1538f6)) (leaf 0x11e22c0780b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x14968b288)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4988b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11b806)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0x111e1c268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 31 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 98 [100, 114, 66] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 34 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x113e2043e)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x14d69328a)) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c230450899) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x12c651278)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1fe2043f86f) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x15587a)) (leaf 0x1a624c29813)) (.fork (leaf 0x1822e45a8a9) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11fe3846e)) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfe1e43b837) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0x1721e41c829) (leaf 0x165ec4298)) (leaf 0x5d03a)) (.fork (leaf 0x1822c454831) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13766727e)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x19222443885) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1722d44c895)) (.fork (leaf 0x1ce32463887) (leaf 0x109e0c264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 60, 92] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 38 5 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 99 [100, 115, 67] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x11a62d26e)) (leaf 0x1b634c6589b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1576a754c)) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x130e5a4b2)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x12622c42883) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x2b3)) (leaf 0xf21a42c849)) (.fork (leaf 0x1822e4588a1) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x126e46274)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x173ee02a0)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ea2e45a895) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14267d284)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11a804)) (.fork (leaf 0x1de37c6788f) (leaf 0x10de14426))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(start h 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 96 [92, 88, 80] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 55 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 103 [111, 119, 71] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x11662526c)) (leaf 0x1c236464859)) (.fork (leaf 0xf21a432829) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x15369f28e)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13d84a)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd45a1340))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x1578fe)) (leaf 0x1c628c31823)) (.fork (leaf 0x1f62ec598ab) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13a844)) (leaf 0x1c23746c861)) (.fork (leaf 0x1021e43b859) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x16ced229c)) (leaf 0xf3)) (.fork (leaf 0x16a2cc51893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13be70280)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a625c4a893) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x119882)) (.fork (leaf 0x3a0680c918c31044048) (leaf 0x10be10266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 39 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 100 [99, 98, 104, 116, 68, 36] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11de34466)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1de1fc3782f) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x15eeb6294)) (leaf 0x2023e478881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x133e604be)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x14a22442805) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ce38c33863)) (.fork (leaf 0x19a32462845) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12964b494)) (leaf 0x1de39c718c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x17aeee2a4)) (leaf 0xb21240c809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1448d8)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1422644a819) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb65652c8)) (.fork (leaf 0x1ba35469895) (leaf 0x110e1a268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 31 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 66 [68, 82, 2] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 106 [105, 110, 74] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x114e22442)) (leaf 0x1f23846c8d7)) (.fork (leaf 0xea19431845) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15069928c)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x12d653278)) (leaf 0x1f23c474869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x15687c)) (leaf 0x13225c0c817)) (.fork (leaf 0x1f22e45a899) (leaf 0xfddf425e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x121e3c272)) (leaf 0x1c237c6e861)) (.fork (leaf 0x1ee1e43b837) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1696cb29a)) (leaf 0x64048)) (.fork (leaf 0x16e2d459833) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1408d0)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x19623c4688b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023fc708df)) (.fork (leaf 0x1d2364648c5) (leaf 0x10ae0e264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 45 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 100 [98, 108, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11c63126e)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1de1fc3786b) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15b6af55c)) (leaf 0x2023f4788e1)) (.fork (leaf 0x15229444829) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e8cc)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x12621441803) (leaf 0xd7da834e))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2bb)) (leaf 0x1ae34c2b853)) (.fork (leaf 0x400608be1782c050040) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x128649490)) (leaf 0x1ea394718a5)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x1776e72a2)) (leaf 0x5209404805)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x145683286)) (leaf 0x1f23d46c879)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xb45612c0)) (.fork (leaf 0x1e234466891) (leaf 0x1348b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(start h 5 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 96 [95, 94, 88, 80, 128, 32] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 34 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 104 [102, 120, 72] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11862926c)) (leaf 0x1f63746d8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1546a1540)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12fe584ae)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021fc3c841) (leaf 0xd55a3344))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x158880)) (leaf 0xf21a41c829)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x124e42482)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1021e43a859) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0x1706d929e)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2cc52895) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13f6774ec)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1a626c4b893) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d632c4584b) (leaf 0x10ce12422))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 46 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 33 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 54 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 101 [117, 69, 37] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x11ee3646a)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1ea1e43a835) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1626bd296)) (leaf 0x54028)) (.fork (leaf 0x1d62ec5582b) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x134e624c2)) (leaf 0x1e23bc5786f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x15229444885)) (.fork (leaf 0x19a31442845) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12a64d498)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1fe2043f87b) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e6f52a6)) (leaf 0x12223c0880f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0xfadee3da)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x14585a)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xb7567236)) (.fork (leaf 0x1b235c698c7) (leaf 0x112e1e26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 19 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 34 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 107 [108, 105, 99] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x113e2026a)) (leaf 0x1be35c69897)) (.fork (leaf 0x1c220430821) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14ce9228a)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c23045089f) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x12be50278)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1021fc3783f) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x181efc2a8)) (leaf 0x19e23c2780f)) (.fork (leaf 0x1822e45b8a9) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11fe38270)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x108175) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x1656c3298)) (leaf 0x5b036)) (.fork (leaf 0x1e2304588a9) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x136e6627e)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3185309611021c41006) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x16a2944a885)) (.fork (leaf 0x1ae32463847) (leaf 0x10960b264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 99 [100, 107, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x119e2c26e)) (leaf 0x1be36c6989b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1576a7290)) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a4538a3) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x130e5a27a)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x14621c42883) (leaf 0xd65a5246))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x18ff1862e)) (leaf 0x19231c24847)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x126645274)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1f21e434859) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1736df2a0)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0xf6de625a)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x141e7c284)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb355f2bc)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x10de14266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 47 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 55 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1368bc)) (leaf 0x1f23846c8c9)) (.fork (leaf 0xf21a433829) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1478de)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c62cc51883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x12de544a6)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xa213425845) (leaf 0x15787e)) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f22e454899) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x12363f272)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1021e43b869) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x16c6d129c)) (leaf 0x73)) (.fork (leaf 0x1762d459833) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x13b66f280)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x19a23445885) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119802)) (.fork (leaf 0x3a06c0d019231844048) (leaf 0x1338b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 39 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 100 [99, 104, 108, 116, 68, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11de34270)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1de1fc3784f) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x15e6b5294)) (leaf 0x2023e4788e1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xefdd8256)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x133e6027c)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x18a25442883) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x63e)) (leaf 0x1ca38c32863)) (.fork (leaf 0x19a32462885) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12964b276)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1f61f43d83b) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x17a6ed2a4)) (leaf 0x11e21c07807)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x144858)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb5d642c6)) (.fork (leaf 0x1b235469895) (leaf 0x110619268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(finish h)⟩,(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 106 [105, 108, 74] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x114e2226a)) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1b432863) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x14fe9828c)) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c62ac528a3) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x12ce524a2)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1fe2043f83f) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x1857032aa)) (leaf 0x720dc0c817)) (.fork (leaf 0x1822e45a839) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x12163b272)) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xf21dc2b837) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x168eca29a)) (leaf 0xc3)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf35df258)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x140850)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1922a444809) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023e4708d9)) (.fork (leaf 0x1b232463889) (leaf 0x10a60d418))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15aeae55a)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x13e84c)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x14624c42883) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x2b9)) (leaf 0x1aa34c2a853)) (.fork (leaf 0x400608bc1702c050040) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x128649276)) (leaf 0x1ce38c51863)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x176ee62a2)) (leaf 0x10a20c02803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1438d6)) (leaf 0x1f23d474879)) (.fork (leaf 0x16a2644a885) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb4561234)) (.fork (leaf 0x1e2384688cd) (leaf 0x134838))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(start h 4 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 104 [102, 112, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x117e2826c)) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1546a128e)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16a2a452885) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12fe5827a)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021fc3c861) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x18c711620)) (leaf 0x15229c14827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x124e42274)) (leaf 0x1c236450861)) (.fork (leaf 0x1021e43a869) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x16fed829e)) (leaf 0x7f07e)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x13ee764ea)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb155b2b4)) (.fork (leaf 0x1b632c4584b) (leaf 0x10ce12266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 40 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 101 [109, 69, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x11ee36270)) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x161ebc296)) (leaf 0x4e01c)) (.fork (leaf 0x1762ac4582b) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x134e6227c)) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3105209411021441004) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x19231442845) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12a64d276)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1fa2043e875) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17def42a6)) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x149e8c288)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x17626c4981b) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x11b886)) (.fork (leaf 0x1be3646b8d3) (leaf 0x13583a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 107 [108, 105, 111] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11462126a)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1c61ac32863) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x14685c)) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c230450891) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x12c6514a0)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1558fa)) (leaf 0x420740c815)) (.fork (leaf 0x1822e45a899) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x139842)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x14d86a)) (leaf 0x60040)) (.fork (leaf 0x1e230458891) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x137e6827e)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1922a444885) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ce32463847) (leaf 0x109e0c416))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 99 [100, 115, 35] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11ae2e26e)) (leaf 0x1f636c6989b)) (.fork (leaf 0xda1942682d) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x157ea8290)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e2a453827) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x13165b27a)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14622c42883) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x2b5)) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822e458841) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x13b846)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x173ee05be)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1722d44a835) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x142e7e284)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11a884)) (.fork (leaf 0x1c2344678c9) (leaf 0x10e615266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(start h 2 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 96 [92, 88, 32] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 55 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 104 [103, 100, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x116e2626c)) (leaf 0x1f23846c899)) (.fork (leaf 0xf21a424829) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x153ea028e)) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x16a2a4528a3) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x13d8ca)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x18bf102ae)) (leaf 0x620b414825)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1005f925e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13a8c4)) (leaf 0x1c237450861)) (.fork (leaf 0xf21dc34859) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14f86e)) (leaf 0x7c078)) (.fork (leaf 0x1762dc59833) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x13be704de)) (leaf 0x1f23d45a875)) (.fork (leaf 0x1a626c4a893) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb0559232)) (.fork (leaf 0x360680c918c31044048) (leaf 0x10c611266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 46 6 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 39 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 68, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11e635270)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14b866)) (leaf 0x2023c4708c1)) (.fork (leaf 0x1762bc558a3) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13466127c)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x18a29442805) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1d638c35863)) (.fork (leaf 0x1aa32462885) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x129e4c276)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x153876)) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x148e8a288)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4d893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xb6d662ca)) (.fork (leaf 0x1ea35469895) (leaf 0x11161b268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 98 [100, 106, 66] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 106 [105, 122, 74] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11562326a)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x150e9a28c)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12d6534a4)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1887092ac)) (leaf 0x14226410819)) (.fork (leaf 0x1f23045c8a9) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x12263d272)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x14e86c)) (leaf 0x6604c)) (.fork (leaf 0x1762d4598a3) (leaf 0xf3de03be)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x13a66d280)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x15626c4788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d236464889) (leaf 0x10ae0e41a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 45 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 92 [96, 84, 124] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 39 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x138840)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14a864)) (leaf 0x2023f4788c1)) (.fork (leaf 0x1622a444829) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13365f27c)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14621441803) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x2bd)) (leaf 0x1b634c2d853)) (.fork (leaf 0x400608be1782e050040) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x152874)) (leaf 0x11221404805)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x145e84286)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e25c49817) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xb4d622c2)) (.fork (leaf 0x1e2384688c9) (leaf 0x10f617268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(start h 6 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 96 [95, 94, 92, 80, 128, 32] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 104 [100, 112, 120] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x118e2a26c)) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61ac3182b) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x148860)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2a452825) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13065927a)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021f43c841) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x158900)) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x125643274)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x1706d95b0)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ea2d459895) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x142854)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x10d613266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 36 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 54 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11f637270)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1ea1f43a835) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x14c868)) (leaf 0x5602c)) (.fork (leaf 0x1de2bc5588f) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x13f84e)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x12e23c44887) (leaf 0x12581a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x19231444885)) (.fork (leaf 0x19e32463847) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13c848)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1fe2043f877) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1548f8)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1822e45b8b5) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1458da)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xb7d68236)) (.fork (leaf 0x1be35c698c7) (leaf 0x11361f26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 99 [100, 103, 35] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 107 [105, 111, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c06560871295ff2b043884abf957e1bca57ecabf0de12bee55f86ee95f32afc3764af7957e1baa55dcabb0dc52ade55b86cc95672acc34c4af595661a5a566cacd0cf92bce566867a955b2ab43364af1955a19aa4dcc9b90cb92bbe4dc865a955f2abc3264ac7958e18ea576cac70c712ac6558862895d72ac43134ab9957217fa574cab90bf92aae55585ec95cf2aac2f54ae5934a175a571c55304812b862a4817495bf14e4008856900252b761d8854695b7006429c4ad986922b5c122854295af0d241a98ad5825e150a569c0f30a792b4626984ee959f13e42874ac9917e2a2446049b78f122a1c3c54abb956e1b4455d89b6956f2acc55b8ac895772adc55d86a095672b34559867e956f2acc55b8682959b19dc33c8acb80ce14ea564c69d0d661ad4504869695672acc556866e95672acc4dc865e95672abc559864e955f2b1c557863c958f18d431b8ac38a76011c29f4abd95822af438d4ac18e1a2a343874abd957a2aec55b87090dee2b1456086b70d3e1a84346868100ee19da560cabf157a2abc55989b9156e2ab43848ac50e161bcc36b86e30d9e2b0431e864f1586197c3378682958b1be437b858f0d4d2b0e5578ab313722ab437b86cf0da21afc359869d158218f4327865f0cde19fc33b809d0a752b0635f86f70c6a027c29d4abd957e2af437a4abf8dce2a143744abd957a1b5c37249b7936e1ada55dcab715761a1a55bcab7155a19c255bcab71372198255bcab3156e194255ecaaf15792ace5578ab30c7d2abe5578ab10c552abe5578ab91556185430b860d0c1e17fc2f585e50ade179a55ecabd15662adc55d8aad13721b544db86b70da61afc31f86510cc219c434386a10d021a0c33b866f0cbe193c31e8635014614ea4dbcabb155e2ac45598ab713722ab450489b7156a1a1430a869f0c561ae431f869b0ca21a04330867095772aec556867295772aec4dc866295772adc55d8652956f2acc55b864295672acc558862c95672abc559861a955f2ae45578600957317e453f85fa956b2ad43534abd957a2ab44dc8abb156e2ac455986bb0d7a1a9c504869f136e1a1433986630ca6190c3168619156b18342bb860e936f1a9c33b85890cf12826353868d0b1a1a3a55ecabd156e2aec55689b915622abc35186a50d1a1a3c504862d0c86194c33186730d0a1a1c33b86710cc2194431f862b136e180430a80790c1926de2fc89b70bf528265598aaf0c32186c3078601141217ea55ecabd155a26e455d8ab715622acc5578aab0d121a2c33b86730cc6194c32086430c6a18b430c861b0c1a180c00785e50bd52ade5588ab70c5d2ac63118a810c492af65568abd0ce92ab63338a8b0cd12af64dc8abd0cc926e632b8a830cb12af655d8abd0ca92aee55d8ab70c8a191c31a862f0c4626e43124abd957a2aec3244abd957a2ab43194abd957a2ac43104abd957a2ad43054abd957a2ae42fb4abd936226bc2f14abb955a2adc3184aad95622ab430f4ab1956a2ac43044ab595722ad42fa4ab9935e26b42f04ab7955a2acc30e4aad95622ab43034ab1956a2ac42f94ab5935a26ac2ef4ab3955a2abc3024aad95622ab42f84ab1935626a42ee4aaf955a2aac2f74aad9352269c2ed4aab934e26942ec4aa7954e25b2554c96b154f154c4b44a9b9536214a552ca9b10a12a8e54d884e95432a6c4264a9f9536212a54ec849153715244234a99801216dc0054a97801216d40054a95801216cc0054a93800a16bc0034a91800a16b40034a8f800a16ac0034a8d801216540054a8b800a16140034a898002160c0014a87800216040014a85800215fc0014a83800215f40014a81800215e40014a7f800215cc0014a7d8aaa152c2b34a7b8aa615242b24a798a9615542b14a778a92154c2b04a758936002a539c499001529c624b800a94df12540054a6d8926002a535c47d001529a623d800a94cf11e40054a6588ee002a531c47500152986239800a94bf11c40054a5d88da002a52dc00b08d6002252cc427000d295e212800694ab108c0034a538842001a528c41f000d293e20e8006949b106c0034a4b8812001a524c407000d291e2028006948b100c0034a438802001a520c3ff000d28fe1fe8006947b0fec0034a3b87ee001a51cc3f5000d28de1f98006946b0f940014a33867e000a518c313001528be188800a945b0c3c0054a2b861a002a514c30b0015289e184800a944b0c040014a2385ca001a510c2e3000d287e1708006943b0b7c0034a1b85ba001a50cc2db000d285e16c8006942b0b5c0034a1385aa001a508c2d10005283e1678002941b0b340014a0b8582000a504c2bf0005281e1108008940b087c0044a03843a0022500c21b001127fe108800893fb083400449fb841600224fcc0090412002a4fbc009040e002a4fac1d9000927ce0eb800493e3075400249ef83a600124f6c1bf000927ae0de800493d306ec00249e7836e00124f2c1b50009278e0d9800493c306c400249df800a06bc00349dd800a06b400349db834600024ecc1a10001275e05d800893ab02e400449d380b600124e8c0590009273e02b8004939b015400249cb80a600124e4c0510009271e000804d00052716000804b0005270e00080490005270601d8000937f00e400049bd806e00024ddc035000126e60198000936f007400049b58036) (ReplayFast.packedGroup 6 0x306c3f94c7398361fba638c813102d31be409881898db204c40a4c6b90422092634c821104d319e4108822983330644714c17982e242a60acc1512652cc659889429827304c4a54bfd97fa25ca5facbf512f52fce5f9898898cb30743d14c63983a1e92630cc1b0fe9317e60d87f698bb306c3fc4c5b9026206a62cc8131039315e409881e98ab20844144c53904220aa628cc1911c9313e60c88e6989b305c4864c4b982e243a624cc151269311e5988944988b304c4a64c43983a1e9a620c821105930fe5f9898a95832b043954c3d97fa25d261dcbf512f92af655e874498731504610836b05da29e24f6c9ed13d2022259cc2471672155a61bc22d046229ea561cac3008a00fc2a78539076610bc1ef4c35854e0a8c2af4c33805a00bc1e84c31804614e2617c3730a8130b618d8538985709ac2ab4c2986420c6453e4b5b96b61542613c0610105309629e8333144e0cc2611c4c70aa130862a0837114320daa60fca6514f928b65168a7c9577128c2a74ae794322dba50eca1b143a2dba562c06301052afe1a4837295630c7418b8b96958f0aec29c49f3885e14945ed4bcf8a9e07745e789f582f6060c2ae49f193e227d405549ef93de27cc0554aab813629da55acab50d5d2af655e8ac195822aac5598acd155a26e45578ac715622ae4309860d157e1c1437b8af500f61a32555caab156e2afc3828ac50d5d2aae55f870715fa1b5c3704ab5956a282457a86b0956b2ad455c861315622b1c55789b9155a2b34504869295732ae45558ae50baa174c57385e50ad6179a55fcabf0dae2aea60ec53f0f322d443cd4c1b8fd62dac3f64c1991be2a3c4704c17982e153c60c8559085e242260cc53b120e07a44844c178a7624240f38906982b24bc54a8930966325042a88b5b127d304e4a38a9912912fce5f98545182615644c38b311309304e4c2898717e63046280854497e7261c5da898497fb25bc5fe855717e615645af897097fb25bc4b88bf309aa15625fac97712f22fd45d7cbaf0ab52fd65fa8bfd0aad303e42a83b510ad3036433886907920efc2af4c0b80da01bc2ae4c0997922e3a603c3770a8530162a282fb06a22dba5fbcbf70a89300e5498a78980304d4136824517cd2ffe1a6811f0a852ff64bb824712f12fee1b9854097f326544cc4bf786922dba5fac977167225e25f9c96f163625c25e5c34917952fc62ab81c90286099a526ca4d14f12fa6031813917d12fbe06780d914f52fb653f855e97d71cbc193873097d300b40414be78ab62ebc5f14b5b891a2d6c2ab4be595622b1a5f1c5210ab52f8642a83bd10ad2f661d9853897732ee42a84bdf97be2f625a8c11916a2151a5efc54f0b820f8a5eec4cb0aa12f6e287855897b30f842a74bd78a3a156a5eac5110ab12f4e29b8bd187de11725e7c54f033615c40cf4bcd83d607b453b4bcb8a860dfc1bc4bc981aa033453d4bc78aae05141bf8bb70a8609141334bc580d2017c0464a3d88c228f422e4bc381a2034c2ae4bc18a862ea4097806f01a215725dfc2e906a20db25dec539057a16fc15c4baf975e139c2a14bbb832e153a5dcc4cd0b92132a5dbc3890392155a5dacbb504ee156a5dac4fb0a06156413985449767156424e8512976306642a74baf967209342ab4bad8a862ea41a9811f0a892eae2778556975304b42a149c984ce155a4e5c543139627240964ba78a9e05b40cb4b1b84722c6c2ab4ba58a9e06642d4819c9747103c2058a789743155c24484ee973f019402e8a76973b0c641a783749737156c27c85270a412e660e581d10a9a0fbc1e94b97895a12a453e4b3d86462cf25cac45d0b9a11925c9c4b3095629f25c8c0c7063e14f25c7c0eb0a792c8e2a18b2306f12e362ab84d30a5213ba5c5c1cf0a992e26095854296cf122c5b3853c970f14e42b880150a712dfe5bf88ec96fb2df449d4b8596fe23ba5c1cb7f11e12e065be893c96ff23a454888ea96fb24dc54b893896c32d844804b7b96c2240a5bccb6112092dde48881f112252dd65a8834315a52dce54a820e96e315441f484a30686131a5b7c39f0a892db6076853c96d705042a3838b027a15025b4c1c5038229da5b3c48b091a03b258ecb1d09de297c2418a7c95a3155c2958ad096cb2a54113820e96c710a42168a7896c323f454988fe96bf08f45aec4dd0a812c9e19c8b2694030a3c500829296b70864248853c96b313cc2ab4b57887a29e25aac38d0a560eba5a9c53d017e03345694b51822e0d1429e4b4f8a3e156a5a6c54106920dc24ffc9ff14f52d2e01382c90a712d2629e8b47842e00b40744b45899215425a1ca1314f12d065228a78967f10cc53c4b2f95962cbc090836a96472c8c59ec32514f92cee240848714f92ce627084df0a86093c2ad4b378ab2134c2894b358a261562599c1c903a2117a598c2710a06156a597c0c70a7d2cb62a284ff05fe0e7a595c419082e104c041802d0a992ca614a855a964f0cf407e8a7d152e29ea592c2930ab52c8e2a1832306960de2590c2290a7d2c7e1d58546963b155c27985cf09e12c6e26b823f0a812c664d189b2962f26844d94ac99592232258acac9118d2c4e56488c496232b2446149b7936e1e5a587c9b70f292c364db8792961726dc3c84b09936e1e3a583c9b70f192af655e872c95832b0438c4b0595821c5a581cac10e29)) (q (ReplayFast.packedGroup 6 0x2bbe57788709543216c4384b7b96f62a82633cc6715412a765bd8a9c988b319c54e4c758f7e31d2639c7bf18e5307660e87ae96631d343b24c1398261daa5c0c74d0ed52df6391873495ff1c8c39d4bfd97fa2bfa57bcaf715fd31a66348aef95de2dfe5bf8b7b96f6312e6258b7d17022cc4623cc13188d2d565aa85409827304c6228b0115f22ff655a8bfc95732ae45574cf1957233c2559cab9156530f655c8c3c98d32ae46344aef95722bba5bfcab916fd2dee55c8b7a98972ae46254b7d95722df25c0cab917012cc655c8b30988f2ae46234c139572304a622cab918892c0655c8b0095f32ae457c4bfd95722ff255acab915692f9655c8be495eb2ae457a4ab7846e05da559cab3156d30f655986c897cb2acc5f24af595ea30f2678caf519e12abe55786c497cb2f943654c3d987a1b2a678caaf0d952ad65578ab4987f30fc4c84aa792ba2a9a63cc95f18f12bce4ae8c78989331244aa4c7798ee2552627cc4f15e531966328af29823313c48d4ac991522b22631c8a918c52b964538c6295d721f44484aed90f6224262bc87d11252a6e54d886498ab31544324c5d98ba315a5c2cc5d17092de65bc8b8493731ee43e64af18f721f3a4dbc775136d2af655e875c95fb2af43ad4ab7956e2bf25f2cbe50d552abe55786aa987b2abc61e4aad93262662574c5e515d130ee2f28c3a960f179c61d4c15982a254a628cc51160d2bce628891c959b314448b4c1998322452583cc1912312abe557869295672abc5594be5955e2f9261fc983187d2fce4c08bf2954f259c5534c7992ca2a9a554c963155131264948c4898ef249c6244c4f91ae313a632c8d5189d2b2645e8ac898c722ec5644b1591722c52621c8b716292c4e45a8b1298db22cc5894b1191622c42635c8af162131a6634886c95df2bbc42e4c6995de216254dc845153531564218a9a954b21045524c53907e2a92551c83d1545310641d8aa2954320e45504a9f906e2a825bfcb7f153d2a764198a9e95df2bbc54e4b7f95de20d262bc81118ad2e164078c5698b3203462c4b839016316262dc80918b52d864038c5a98df20146374c71900631ba5bdcb7b18e1319e3ff8c7095df2bbc6334b7b95de200262ec7e918b92de63f38c5c98bf1f9462f4c178fc6317a630c7e118c131363ef8c6098eb1f7463a4c1b8fb631d2625cc4b183531ce3eb8c1a95df2bbc6394c4b8fb22bbe57787bc96fb1f04577caef0f592e0657787b0936f1e1c4db4b0f8f0a2c3a584c783161d2c363c08b0c96171dfc5854b3196622c2260ec77b16112bbe5778c1c96631df4577caef0ec5311e3b38aef95de1d2a609c74f15df2bbc3994c458e6e2bbe577872096032bbc3924b058e062c12581c70116052be657c8b0095ff1bf45804aef95de2bfa57ccaef0dfd2bf63708afc95f71b7c57d4bfd97fa2be257bc6db15f12bbe5778af697fb1b74577caef0d852ad657786c695672acc55a4af595ea2ad2577caef0d5130f63568aef95de1a425f2caef0d292ae655c8be4962f267458b4bf5933e2c5a574c5d315d130ee2ea8ae8954f2a9c61d4aa995522fd2553caa718792aa65548bfc989331246224c15982a304a624cc49188d305660a8b30989331245c04c15982a2df2624c92d189130564958c14989f313c6254c5198a2313260ccc19182d313e6278b7898a331445bd4c1998322d82627cc4f11f5314662888f89833306447b4c4f989e2e0a628cc511709306660c8b7e989f23746274c5191b6314260cc8d918312a764188a9c98af315c6204c5998b2314a62dcc5b18a931be6378c6898e331c46354c6798ce1ff46364c738faa31ca4dbc9b718852c3e5878c62961b2c346324b0b961631da584cb0918f1307660e8779160d2bfe37d8afe95ef1b6457b4aaf955e2b32577caef15e52abe5578aac95df2bbc5784aaf955e26e2577caef0c962bb43088aea95d32ba457285e8976b2ed46084cef882a1532676c4d516372c6c2ac4b1993362c644cb899513262c5c4cf85bb133930066008556978f0e245e34b1d963a155a4f9c9f30ab12efe5df854099d70ebc2a349ef93de14ea4f8c9f10a752e1e5c38ada940328042ad4ce99526076a540ca810079339e54c822299cb0e8c2a24ce3875e151a670c4cf0aa1337e1d6854699bb0e6c2a24cdb873a151266cc2650aad335e28d855a99ab14642ad4cd3802614e2668c0f10a79333e077853c999b03a429e4ccb87421512664c37b0a85331e1bc8542998b0dc42a04cc386de1502660c50d0ab132fe5468314997b2a2c1734a7f94fe0b0a542ca85015932ee148855a99730a342ad4cb7852e156a65ac3e30a9d32ce1ec854c952b2a542374a839506013a658c10d0a7d32be19a853c995b09bc2ab4cab84d2155a654c26d0aad329e199853c994b0cc429e4ca3857a14e2650c36d0a81327e1b58540993b02ac29d4c9b8336153a64cca8f0371325e00b8538992b004429c4c9387ae1532648c3d30a99323e1ea854c991b0f442a64a2d94e628b2593c107164d322e08d83570a853226257855e990f0f7c2a74c8587de1342641c06900e229da640ca8f07f131fe25a84b70abd31f62a883ef091e131a5d7c245185528b65328a2c96732ce45d74a87950e043a63dc34917592ae655c8612983b30743ce4c79983a1e7a63bcc1d0f41306e60d87f098eb) (q (ReplayFast.packedGroup 6 0x29f2664c547060a0e4458f4b438a7e010c6584c8b8f52322c3d549eb810627ac0464cc7998e2d0c6644ba9966e293c6604c978ada325a6cfcd9f0a75334e43f8d7316012c962ad81ef02b22c9256fc53915be32546698021137615724e9c9d3175136b6022853e9b5723446c74ae7942a2b9a6d4ca631921369e0498aaa9b4b2c546c788d11b4731b45898d65113536862ac842b1579367e2c98c9c9b3b2a2c53b4d9b8a8a13e46654b778aae072466c49cd939a29da4dac9b50a792e9e5318a6717c5292e3a887530e8e34645be4b47881a2d1c2ab4a5d94ba289c53e4cc7998e292c6644b6999062da404249e999b227a46544bcf80de01c4034806d0a9e351c5e78041174e320a5afcb5f09a632a2572cae51146310c469889f18da2344627889b18d6233c6288c491246249448f8b77183136664908c1512b5365e346806b0d1d2a26544855e9b2b2c0c6c54d33991a34cc6c9c1710a71363e4698c4f159a363a6c8c869078e219a692c40d082229e26b8cd711a4a14e26c7c92318ed36363988d310e5d34de2ad84f91a6d30c66188ccc984f008c6134b05882a104c4e449b789c6148a5ffc7a90f562ffc1a9854498d30d3c6624d5f90d20f0c4334d698a860d246644d1b8a8a0d2459649ff87e215424eac9d513fd36066c08d1b1ad1340e68d8d811a0529466c08d1b14a130466c08d1b182131466c08c509a97352c6af8c6896ff352c6af8b7e9897352c6af8c4a988f357c6a58c4695fb2bf44db4ab99abe2ae2678cd5f19e12ad66af8ab495eb357c57a4c139abe352c6094aff9a962bfa5fecd5f17f92ace5598b04987b357c61e4c659b0231925bdcd4b1abe2dea577cd4b1abe2bba627cd81189d312668d8c4896fb352c5be4c779a3631da60acd1b18292b366c08acc9833360460c4a9d9abe352c54e4d8b9a961c9a6c3cd4b0e512b0656087429577077c55d8d869b13134c64f4d8783c607846604ced99da08f42ab4b478a7a102c5a3854c96972d2c017853c9a6715341638d3293ff280c4ff4cff81ee33fa6c2c0bd018a29ea6c1cc6b16222be66b28af8957b13fc5ed4c8b823a322c2a24afd95822bf43a48747157a1cbc2cd87309567357c36b8ab29acb22ac6b288ac9b0323cc6c0854d19e623d26c0c8f3082a23d268dc55112a22c844a74ac19582352e38e8d4b0e3d357e3078d5f0a9a346c29e82cb0c19357e30780310c192af63a08abc9a4b34946af854c9adf348c6b78544937f026c17d8a7715222d8a4f2c06f00da320c4f289be9aff16946544be590aa05ac42b4a0998760aa45744af595ea28245f24ba9939a2ea26bec5391af7059c64a4a23976227645dd4b21964212942ac4a2f945e328a510c6c105f61afa66dccdb1442332a50fca1f14462dba6bccd31198d2b561248ad49aab08546aa4d778a8a13e467e4bed88c2171c2314a11912e35645088bec965330dc5944b2387020d245914d758292332a6b4c91f1ad135ce43485a310cd35c642a817110ad35be3b08b270ebd35b648889131ad707d40f98a769ad334e46814d678d1a01cc3474a8380562a0a6b2c8970b4e22526b1cc3b055a2ba26b0cb5b1955357e42a83bb10ad35762a88a7d172e11fc6704a95890a0ee454a4acf959e15626adcb3f1746119a6acc897112a062c0bf855c9aaf030c64a4d55842629ea6a4c02d1a9129865eb8a61169d354e1258ba89aa315142568b971a3e0d3c6654d058a8a0d446824d3f9a7e15626a7cc7111a22a7c636885f114221bc4424d4d98760abc5744d4b972214fa6a4c1cb0105351e0ee81e514ed2a0e0d48a82994b255c5794c2d8a7a2d2c0128c2d194929465288435112e24446814d45912e062444a4d43990602226a0c68d05de1a3a69fc4f917a934f65488a7899030edc6404d3b805a2da40414d39922211144894d37967e2d3a601c2f3180629da698c32b1a6126d600f8085136a2b4a69ac897030a2252699c3bb1919322615582a50542322453e4a1b8a9e27d469785a11761304643a8889114a310c4698c1118ee248c56688d118da227c4508897112a22140c2886f14ee21a40bc886694ab295450d4d31865229f2697c54f19362eec0b189f4937f2ec45dd89bf13b215724fac06f00da27d46414d2d92b230dc4ab4d2b811215d40464d298a7a32bc2de8ca6967b12742508b3c9a4f2bcc61f4d2590aa05a442b4d238ec204043af4a1382ce010c64a4a199432284a690ca45180d284e5098c0696a32d4429f4d1f867a0ce453e4b919722032c2a04c098ada03246044d1d92b2255c11a82330ab9346e306802f0c1d2ffe3d48bff0f552e4e4ac8b9312ad346639880d70e5d333e6668599199d345e06080c70186327c1758538967f10e459f4d158d82026435f4d1394ce29f2688ca2b1452332a5a0ca2b144e331a50dca1b1681343e5428bc2994714e456385c119452d665cb8ce094bf2eac52f8b589a1b256425c89569a1705bc5b94d09972e2f5a683c5451a0b2c9c66549e393c629da681c87910ea2b946814cfd964e33f2681c88d1112228c44f8c4318da234c4688c11159a248c63b4cfb99f614f2680c2d30abd33fe07a8a7a99fb0d246654cfb979204d46684cf98a7a333c2ce8ad2941715341628c9314162b1a67bc55713da33d60e18caa99e7073420c8556955f220c44e4af991062262580c85b10d5) (ReplayFast.packedGroup 6 0x2a844458c0f114a2b246d24d158d7e379c68a8d3c9c87345453c4e419832226c6b4cc6b1c3d29a66038a691ad138fe27c8d9b145a148a71ecc411c2d38ee3b08d1f0ebd27462a6887f181a274271cc4d30aae091409a8b5e9c6f155c0a18b7695ff2ad457f4de78d82369c35f49d1911227425f5c7490a7a1da45858e230f8631845f58b6118e2310454f8e171c42379a58dc559085e2c6a71acb0b1c45302629e8135181133f667e85449c670c5c6344aff95ee2bfa718c245026a2722717ca9f1c4138b60b98a7a9c572e045858e230f86306c62d8c411c2e37147108a9f1a4731c463787fb18e6348c714cb31183926e64dc81530a7d389e5ad8c22937326e40a6853e9c4b37cc2a649b98b8a0bd42ac85470a5e338a581caa11116303c44f8da31136384c4ffcc6b159a387c4918c19124230564b08c149b2b25645794cd38aae122c6d94c0f981e334a5f2cbe51b292ffe5ff8be5181e27fc5814d8f93fe363a572c9ff15c936064ff8d809a0727fc6814a5193fe2942608c9ff1821352e5ff8be5181e352a5bfcbff17ca2dfa625cbff17ca312a623cbe5188d304e5f28c1297fb2f945fe4af797ca2bda54dcc0f15352c066078b0098cb27fc6324b7b97fe2f945bd4aef97fe2f945774aa1981e2a8254ecbff17ca2a7262acc0f18a930765ff8c1c95fb2bf45ff89b895e32ffc57e8af09c472ffc3d94e21981e217a70fc9ff119d2b06560877095672acc39f4e1d95821dca70dcbff0f6938665ff87b69c2f303c4304e15981e218a709c9ff11a138464ff88d29c1f2acc39e4d2792c2349a706c86f114a36aa6fccb5b192135fe6bf8c2a9a2b1b0468a8df89487294c5214be1818633326b8c461147a294c53c4dd58ab2128c6ea4de790f2315c6e24cd589ca33526e2c9ff10f221d444788a318862b246c78d0311a237146f34c8b81622a0a5d0c41317412aae48f8d391b49282657e8ab31582303c5f28bff0ee22c243db87c9187a2bec6ca873f0eaa1db458687b50f8a317c5c18c5310c61ce43a8876916161ecc3e18c6116c231044308df713722e1454d8aeb0a722ae457b8b7d1662307463a8c71153e217c43a8889114a2b246d2888510de2a846068c451412312a4e8c86f1b5722146d2c9ff1b49360e5578d829b4b22846d24aff95662bf45608bff181e27fc3b88b090f6e1f245788b8518aa1d2439f87550eda2c343da87c518be2e0c629886315d62bfc3a8876916161ecc3e18c6116c231044308879111a14f45f58c71153e217c43a8889114a2b246c3886f1aca22146d54beb97fe2faa574cab515722ba436086bf13a22aac29d4d8795662b0457e89ff181e2ffc4dc877116121edc3e48b8518aa2bb43a4873f0eaa1db458687b50f8a317c5c18c5310c621dc4468c630a7a2bfc3a8876916161ecc3e18c6116c231044308873111222946218d8f11a231b4450888510de217c54f8c7117d7306c63a87d1183a34645be8b3095fb2b043bb8afc95832acc560873d17d6150c6c38d190e8d2fae5598ac10e7a361c5f5874897ff2ffc6458540981f303c2a68d7117c2153a705cccf16a63552704c4ed082a30aa703c3af0a8d3816197802f199d380e0d381ab0ab92ace5598be58df236d437b4be197c22f9429c4e01811e29da509ca130a71290e5218a789bff156427e8bda949b290c5264dfd9abe30341ed8a789bf724445ab89129bf30bfc2a24df790f22234447887f1ae621ca6cccacd1832248c6cc4df589b20c8454a4df38aa20fa42518c2296532ca42ad4df19936281c6584d938776364a6f7ca6f14f936ae44f889b162a2c4c6d549e39a4e15424ffc8cd13fe232a4e5c9cb13c537ae10b8dea9bdb0f0453e4deb8aa20fbc2a64de996722d6c2748ca897232e4429f4a6f998229bc5ea4ddf86360ba46ef4de790de31b4445889e9bcb2d6c2758cd899d7151c2938cea971710545c54b1b8ab214c46604ced99da2c6a6e8c557039637426f1c14d0a7d273604d89cc9bc30fac22e4db38aae36cc20b8baa94eb15141a48bf714ea33926efc35106e937760e48c2697df008c0414dcd9b9a2fba6edc0450a75376624f842f0a2936261c78541063636226ebc29b0ab53756298842f17b5374e5b6812301192cae09c8b2a9ba3155c10b89c89b9f00b40434d278ab62ab46868d2699ab156c5a785d119a936de6db853a9b9b2a646984dcb842a33326e4cb3904ae09146688d799af2150a58fcb5102262c7a6e3c3bb16c937164408d7310fd36fe6df85449b87156421484f717b5370629d81510a7d36fe27c8b6e9b7b15340e58caa9b77097c66649ed93da070c6154c7980462f665ec8c32939b02344f589cc96432c842a84c15982a31e2560cac10eb1361e560875695672acc6c34db9886e10ec2af4db7886207a42ac4db5816e14ea5aacb550aad26fe04989be9813302429e4a0b941614e2616c02d1859333e667853c9a9b353429c4db38a6615426a7c34f1941292e0938caa99a722144438cd311012ebe2ab81c9175d362e12281371b612916522837c960730f457d8b031b16150c3e98d67189a2ae45b08af718822bfc52588610ed221cc58588890f6622943e18c431836353c6c74a3f991e28fc6464b239646150a6d8c4d319da30aa65dccbb0b3e32da5abc43516ad303e6b88c0f0a9d2d765da8b3499db33b45ae4daf869e)))) (q (q (ReplayFast.packedGroup 6 0x2e8c1a78a7d08fe0f046484a3b905e1d2429e8d191c1e1d5470e89b90d4e359c6788afb17ca1ce43a8876f161e38645788b7918aa2b2c6a4887f02a21eec3e48c171706314c70a8aeb161a386c3e28c4d16c2310470b829b123e2584456854f0286154412f826104ba071c0e1897f1cb6379c61f8ab915ee2df45c08b0b1c461f0c60d8c71153e388451d8b910b8630c429c810b0046342c5b68d7793f22f2251dc7bb105e14f46a4887f0a9a3314610834f072a29e456e87611abe2d446c38dbb15e614e454a8b929b87370c0a6853e98ff130c5cd4dc38ab2134c4bf89b90d4e33dc2a18d6719e214f468c87d3131a2fd46e1855b17f20a6c61f896118fe154425188ad0a0a142c48f882f06d21eec3a48e0f0eaa38743bb8b091c321f2457e8c1718ba315429f8acb137214f46a4854d07de151c1af8a3b10fe338c56e86d706060c1c5a88341098a130457d8dbb1aee25645f285390ff62dbc5738ccb15e61ce45c18dfb141e1d446298c0d0ede38545768877161a223470d8c630f8a31345b08c411c2e21cc44488a51886363c7098c6d113e225c52b8a791746119c5208db9058a324263fc5590a7e2b2c4dc853d1a9215342a883ef1586134c4bf898d17ea370c5fc8c3f0ab616e43bb882f0a8e0da43dd84d906be28ec6768cf70a86050c6718add0dae0c0c1838b51068236ec6bb85390a8a1fec1748c7f1b6e141c5b18c9d16de2a446d381c71932020c65583bb16962d6c51f4c7f9bf62d446dd85b9053614f46a4854d07de050c2ac8bdb09fe29e45d18a9108ce290463f808319562d2c6fc4c7f96a20a6c48f89610a7a34646b3887f0a9a1a9c3a4825f038e379c63f8e05173211fc2618e3b12b228245794dc3947633dc2a1853d1372050c2ac85511b8614146ad829b1bba14e41748e4d167e13045eb4d5b959626e429e8d490a9a14fc2a884a30a9e376c28583ef06be28ec56e8b511b7614e41748b3f1ab6119c5498b8b1a8635dc0f28b2d1939370e29f8551159626e429e8d490a9a0fbc2ac8ac31b8607f46cf854519d6115c5674dc39b86156429f8acb137214f46a4854d0aa20fbc561835f147633b40a18add16a236ec29c82e9167e356c53c8ba31b6e141c5488d9f193a36fc6d381c71932020c1dd8b4b1866324c2618a470a4533de67b8de30a8d33de0ae8cf716a22b7267bc55919ee134c7334cf793722b2c29f8dbb0a72170c67b854502a22d3267bc14b0a7d399e56589b91cce0ba429c8dbb0a7d399e51d8dfb1cce156c14d891f12fe26345fa8bf9187e16e41b487bb15fa156426c835f12c2154456589b90a7a35242a683ef105e21fc0a1874919c62b7436b8303060e0d0429f87771b7614e46bb87fb19ee2d6c12f8215010635bc07080e515821cbc5848e0f1c321d543e4876d170a2c3462a8e1b0f8a317c5c18c531c2a2bac5228bd91866335445682b30fa230ec6268af516c22bec6208be51c2e1ce46fb875118c61da45858e230f86306c6388a9f1c4221d44fc88891aaa22945468b9315e6340c6d28897112a22146fe886e948b151429f85591746114c27f8bdb19fa2c842bd8cb099ab050c044806900e2020c5a58ced1a9215345ec8c331922153c1dd8ddb1a8e326466a8c9d08ce2cb472f4cf78a7a15646768d770ff615143bb853f06821b5c6fd891f09b235242a683ef10fe050c353874919ee32ac5c581c71a2a365c5228a430a161274260850508ce36344ac8bf715e629545048a691c75290e2ac8ac319aa119c5ed8a531486348453c4a459a2a1fec29c87770a7e0d0436b8dfb123e156426c853d1a9215341f7814318fe333466880d70af614fc2ac84d919da33545228b21094613142828cb10a9e30cc6e38d0699ab36dc2838c9d1b4e2fda522c46717b6294c5218a4514f131fe29e80bd018a35bc6968cd715e535de0a5853e945b153c2518ac299af21fc2a686a70e9214f46b38d191411399e2ac84d906be28ec6768551159626e429e8d490a9a0fbc0a18e6706060c1c56e853f1b7614e41748b3f19ae09fc14d814b0af615146df8d9b09f2283c5168b6308ce2b3c5c58b21010632ac07282151aee32c2516c4e50a4628b463f82f106f936ee29e8143138e008c0618dba99af0fbc2ac8cd7167e13045618cd5159e39a42a281fd1b3d33565b1850719a939a61f785591ab6335c2608dc299af156c59f8cd69a5704cc69580691a75399e2a3837f19c533d61258cf49ccb14f400f80d3171d398e6818af299af156c5eb8cd709ee139453c4e619926397e5208a78979f008c5e7808c9cbb007c037808c986314f45c885c31861300e50a8d369ca72d8c7298a789c0334d47008d589b2f1a343478d411b2e300a72dcd6d151637ea72cc911122635b421a843d151601a453c8c7b1476331272bcbe50dae2bea5ecc143138e2f640414adf98da384a64bcaf716f926ee6cf85449a93050c6a44d43826e350a4e3c14317dd271629c8041138a271c04a89bb012229dc0b68c9715bd395627e8bb29ca713dc5ea4e479bd6389a4f0cca913c22722693cd270aa127e6456854f13f235146968e469c9b39342a34e51844a089c67d4e4f964233826f8c53f0a9e08946f84e4d8a4e0ec24dcc9b90aa139165988a9f183a38846398875188a3912725c55b0a4a34da724ca9f1c4221d469e4e479b8a2bca722c88f1a7b) (ReplayFast.packedGroup 6 0x306414089109b8715642ab84d319822ea459a853d17421534016855709a62e842a6842f0a9e36dc5658dad1b3e151427e853f02a2284c67bcc21198a34941a78b1c94272b2c5c885c314252e865d085569bc7378c3a4853d19ee151c1bf85431a32383c3aa8e1d13721a9c6b38cf11596050c72e87d3071225fc41783670f762bf41b283591a9221fc2a6898d0ab22fd42a88dc31b6e28e421786d70a9e22b457d8be50e721d443b78b0f1c321f2460b8c5d18aa26ec2ad8bf9053630fc4b0891f152a2c84284853f0eee01145868d9f193a386c3fd87c51706274c6268c5301062fbc0448b611c2a00a429c806d18822bac1748e1716c637ec6fb8d5f18c621cc44488a5188614fc0228b6f1996025c68e8af31b1e384c636889f1a8a356408880d101f2055c5438cb1045e361254ac53d0aa233dc1ac83650a8e0e241bf85431b8626ec2ad829b123e25844bf898d17ea2fe461f85b913721a9c6b38cf10dae2bec5f28559085e153c2148a391b6e2b2c6a4854d07de050c72e8d19105e0d9c3dd836110fe1d2459a8dad1b3e32742a287fb09fa1ddc4e9808317de02245a580290a720ba454a8b631bf62e8c6af8bb9074a117c5208c91192611fc2618c3a977301b44b08d6719e22bec5f288ad07de14f40a18e471772308c655847f1c7629f45468d4d156a2bdc6c38af312ae34746968235012a27ec4f249d39c1e1d5470e89b90d4e150c6b38cf10dae2bec5f287390ea21dbc5878e190f922bf43e98c1718ba31545c18c531c2a2bac21788ad161a386c3e28c4d16c2310470b8df718c60a6c48f89610b72153c51c81c70386396c6f38ab915ee2df45c08b0b1c461f0c60d8c71153e388443a8889114a274c442886f1542357c6228b6318e60ba450b8c1d160e311a4e9cc431c2236944508af318da255c7098283159a274c4918a77182a34d4720892093771564217854f085228e46db8acb137235242a683ef028626ec59085090a7e01146cf8c9d0a8a36fc50a809b137e366c59f8e531746071c0418089169600a45cc85b9050a0a2c51b89e5195632645ad8d93191928de08880d101f22a1a5ccc54d07de34dc5eb8a47097e32424ddc55915962cd46d684f91375370e2a88acb137214f46a4854d07de33dc2a3837f0a8634646b387d3071225fc41783670f760d940a1898d0ab22fd45ea8cc1176a2c8425184a10a7e1ddc2a788ad008a370c2ad8bf9053616e461f86d7029615143fd84ff17322a3c1768a370a72119c4e38023178a36ec0618d6b04be09740e1808d16da374c6a38a77022a342c03681251792327404a8cb904562f025ccc9b90d4e33c457d8be50536247c4b08551159614f46a4854d07de21fc0a18b9901062fbc5a5853905d237ec5d18a7908ce357c5208c91192611fc25f8c3b856638ec4ac8c3b15fe2bca5ccc7491c1e1d5470e8b091c321f2457e8c1718ba315443f8b8318a63854575854d13721a9c6788afb17ca1ce43a8876f161a386c3e28c4d16c2310470b8df718c60a6c48f8961008a2c842a883ef0a7a2b2c5c5825f04ba071c0e184671bce396c55c8af716fa2e045858e230f86306c6388a9f1c4221d444488a5188638445cc8a7915160ba450b8a770a722c1c69a80c31a1638ac5818d6f15392e665c5887f0a9a357c520886f110a3694579895912ae12fc118822d173232cc6c28b4b147716fc6c98c949b8734fc0a5854499ef378c5fa853d0aa2156467b85431b8628ec6348ceb17f2156c56589b91a9215341f785450946153c29f80450eee22b424e84a1105e050c72e8d191ace1f4c36b8e591b6e14242148c9d02a236ac0418bef169614e42e182e915d936ae3a48e0f0eaa38745848e1915e21fec5bc8c5510fe26e43538cf115f62f9439c87510ede2c3470d87cb182e2e0c6298e1515d615340a887bb0f8a31345b08c411c2e37dc6318a390536247c4b085450a7a050c4c685590aa2097c13081c7038625fc4df8de71cb630fc55c8af716fa2e045858e230f86306c6388a9f1c4221d444488a51b560d746188cdd022204540848a291c021d7c5c98beb15e536ae43f854d184233145b1834f1abe2e4c4378dab15e5396629e85510ab233dc6e18a3b18d233ac2ad829b17ea2fe456589b91a9215341f787fb0a8a128c29f8777093a1284590882f028626345ea84ff1cb2020c5f78b4b0a72170c17482ed174629e42338a4102a23244662847f1b5d39663a4853d0a86346470787551c3a2c2470c8af10fa62de462a8acb1372352443f86a71ace33c436b8afb17ca1ce43a8876f161a386c3e58c171706314c70a8aeb0536247c4b085b9115a153c2a681430aa2097c130825d038e070c4bf8de7187e2ae457b8b7d17022c2c71187c7189a2d846208e171bee318c0a887bb0f86306c6388a9f1c4239645c885c30a72008c5e28d0b16da35b46bb4e598f76150c662834f072a2e4c53e876115e636445ff8911050e3962634c14b0a7d33ae2a88559147614fc24e84a11b8626e456585451a7e13e47268ceb14722b9c5a884c1089605447298dbb0a4614e427185c318d229f251dcdc319821b5c59a8a4f147236dc2a38cf70fa6150c56589b90a7a35242a68143131a15645fa855107de2c6c2a78dad1b3e15143fd84f909fa156c5fc853f0eee054451d808317de2d2c29c85c305d22a54576cc39198a)) (q (ReplayFast.packedGroup 6 0x35ec29c4ca999da2d6c2758ca898ef2cc45798c1d187e31cc694cb19188a34a2632cc6518ed2c465888e1e95832b045844e1d9c3a2c22559cab30ea9383e707875497fb2ff45be4b7b96f63882633cc671c412c5658a8e1096272c4c7094aa5954a3852551caa31c2d2c265848e18961b2c3470d4dc984b237225e8c58b17a127de4fb89f8984b30942a84e539ca615625aacb550a8d36f62458dbc9c1704d47054cf78b9633da4e1c9c3138933d609b8cf49c6338c42ab4e339c661502704cced1c1132be657853a9beb12846fa4d7f9afe155a65dccbb0ab537966768de495c733b45714c879a522c62506c761020e1d7a669c5570726334a684cb3f1a1134a64c78a2f9b462aa45f949f38ab2151427c8d9b13e628bc6944cb5996a28346434c4398863842629cc531c29388e506855e9617085c6554c4196c2310470b8b811616388c3e18c1b18e22a7c710887515fa2de462a887918ae38ac5818af3188a25644ab8c730966307471d8b30945f34445174d639ac614e2705cb531c1635546044ad58a862f2456a8a7a96d3244448984470882157a721c6bf1442390a6a9c0711aa534ae4ef802d1a5601745b44ac983ca3262640c40f1901318e6318ac91aca228a6edc54f115a376a6ccc43f07ce117a69dcd151411292e2c38a4a93bf27744ef80651a7535066a08a790d1a0bcc3474c6b8aa20fbc2428c229b472a84607888b1142226c6d18c6b1c26387c6cc4b8783fa247a697c55107de34ba5b6c5390a7a008c5b680d50a9e14f429c8061004601045c38b6d192a275c0b6816f1cb627e453d4ca79a5a2a345c94c81885a3202642cc850a9939162a287fb1c7631c472249b9949e26e2694c49f094e29f2527ca4f0aa126e629f814d0a8e14fc4dc8d2906861542694c54715ba0e140a88540995f15ec64e4b3d89462cf42a78caf1a52329c5c88539169601046be4c4f9aae150a67bc40d0ab2349460fcb6314db13fc5ea4d7b804a35ea612cc23168a30946538a6d0942307a6abc0830b16022a6decb5b091e36f26f0c42f1bc134565108d149c9337dc7244a158a9e22b46ac8dc49b9b1cc46e6872e961f06046744d2f88fe2d12608c8ad18c634b4579854f1ada30425f2c16d1cb52bee57d8be4990b0fbc6428a63196732cc2df8c909bb734d46e24dad83f23562547cd6d151e37ea716c55909462c6a4dcc9b90a82054429f4c038a8a156c6018dbe982327e46088a7a9373154452789b8937b225c44a89bd181606340c78e2d1905293e527852d0ab1293e29a8557053e14dc2a34dc38a8e0e2456e4d978d1a1a3c03a8d96937326e40a9853e97c314f40118be09bc736d40598ce29497292c0434b8f8a7a2e3c2cb8b6c937315444dc853d159615646f180b3016202bc2a38dc316d60e241bf85570a86293c01681cb010e01c40348dad0946153c29f8ddb1a8e2f426d6cdc316d626e46f180b30a8e0e242ab8a4f03962b2c29e802d010e0dfc2a18365015e02c46608b1b1b6e153c6d6853f17a3153c03785570a7a085c0e5802d17a204442cb8b6d024e32ac5298a1b1a5e058c11d81a517622c3c5e44a53844e08945e44bd18a9e01bc29e802d171e360c0688225143634bc0b181a517622c3e0c3855c949f378c05985471b860dfc2a183890aae0d941ac8b6b016a36d42ac85510a7a15345278b210946153c29f8cdf16a22c3c5ea8bed17a2294c5d182e9142a14e401180c31686382c0a5810719c92c3e262853f0946153c6ed854d07de2b2c2148509161e2d8c5d1845f148232446598d930b7e14e45a58d56961f052c5734a3b8a9a324451d8cb2949f21fc2a687490a7a26e46f180b30a8e370c1bf85431a32383c3aa8e1d0d4e359c67883670f762bf43e9838912fe155c1b2835916d602d448f882f015e02c46da898d0ab22fd42a88b3519822c6c5278a390a9e22b436b8afb17ca1ce43a8876f161e38643e48c1718ba315429f8777161a386c3e28c4d18b2314c70a8aeb19be2d4467b84f90ab62fe42dc8c3f12c2313c3fd8b611882385c6fb8c6315ee2c2c71187c3183631c454f8e2110ea31244448213042a22946218a1700f6008c00f80e10a722e241748157050637ec6ac89571cc5285e3a4853d1a32383c3aa8cf115f62f9439c87510ede2c3470d87c5189a1fec5b08c411c2e258470e8b0f1c321f2457e8c1718ba315462c8c531c2a2bac50b8dfb13f236145e48cf8942f1fec4b0853d1a321d241748a15142e14e4672875f0186041c7054af799e22bec5f287390ea21da45c0876116fa0e6457b86c115713126456854d1bee318c5a88a3907de21fc48f853d10ea22244528c491696008c29c82e916c637ec5d18d5f08be21bc5208885192236942618d94989314f46668d83018a030c4fc853905d237ea627c14b0a7d33de29f814b0a89360e29e8b8f199a03145e44dc39bc602cc6da8ce2957b15642148abc9bc715646f185570aa214f46e184a3093a153c29f8d83071205342a34d838a7e15642ab84d313722b2c5d0854d005a284c6c1854502a22d3467b8543152634aa67bccf70aad360e0a5853e9b87378c2ab85511b860e242a3814d0a7d285e7088e0f0eaa1db45868e1b0f8a31345b08c411c2e21d444482e9142e28845838a9d1a962bbc6078aaf1b0622845898e1f1c263144627892318923054579892112ae) (q (ReplayFast.packedGroup 6 0x15ec5be84d30aae2dc44178e1902861a9c4bf84d90eee14bc6bf85430fa20d245838abf1692153443f83ef16822d7c6548e49042a30fc6888bf8968329941a18b511c322df426985571c0e050c29f852f0d4e2dc4417815102a6052c2bd8341068e0c0c36b8d7f0a862c1c5a4854d07de2afc1a484db09b22ce45e58c07168237246138de50a7232cc6e18a4914d62af453e8a7909fa28726e4cb7d069229941a18b510a7e052c0a98e1909a6155c0a184d90a5e37240e38257093a37fc53a8ccd1b6e26fc03f8cae9c932bf45bc8c5516fa134c2ab814309b613646568b5f0392071c10a891f1cb6365c68a89611b9a329c6b78cf11cae2ae47078af315821db439c8c970f922c343a88b811662305c3e28e35183a2e0c62687c318e6314c5b08c75188a2bac71e8c711c9135fe3a487bb15fa1fec4c68b7d09a6155c0a1897f09b6136467687770a7e34641228e391ace2ebc6c58e0f1afe32a46f5821519e2395c48f81c71c3a153443f8961194e35bc39c8e5b1a2a1f243b6875115722e145868769192e31543e28e351662317c3e18c1d1706318463a8c5316c231c45758e3d1c5e37dc43a8c4b069e0d441a487d318e6311469e8da195e630fc5fc8b97167e3384285846698971fec3dd87770e9234647078e1d0f9214fc26c8d6f0eda2c343e28c5f1706314c2a68d6719e2395c39c87510ed238d43e18c6116c238f46fb8ab9192e2cc460e8c7518e238bc43f8afd170a31545758ca712c22634269897f0aae136c52e8bfb1a222fe461f8af31412008c7058a9913ee312c2518da09a2314fc27c8d071a2232c45cb8e4e94cb2dc42978adc9c0f14fc2978305029a381a52ecb9101822fea583cb9101822afa684c55b069e0d446844e198a7a0d0c2978add16e3053429f4c7d8a7a0d0c297854d07de31f45b88c25168a12742a78b4b1c3229f2625cc63157221fc2a68c971662307463a8c711c5e21d469e8889188a22946d28c4b13a222144378d5f1b2229e453e8c2905622c1a4fcc135027627e2591cb21196135e629f804516fa2e2c7288d511961370e5c8854d16fa0d2429f84a30a9e0114250849d164214bc6768505195a2ce46e182451af22f2c5918a5d08fe29945358b4516a232c45c58cf919fa2d2c10a8b731b26323a6e1c55b1b862f9a52fc53f01be35540818cb09b8713040a68e4c998b14fc0a88cc4995b134c6768cad1b6129362ad84f90a5e0d3c1a88b97173629345eb4b8b829614fa656c59d195931466b18aef18a12b460ad8adc96370e242ab83850a7a0e1c5b58217005a32ac6d9cdb301092afe1bf8abe967b2ce47254d538a8604dc6a94ac78286309a71bce4702863362713ce271c6d2d7613c8b5c97972f2c2a149f993f2150a66ccced09a63362518c539079a0f3c23f8a7d185232845188ac69b670e141bf8b8f024e150a68bce390ab530865c8831b199930be2ad8e4b172e0d4418c8c2e98472d446114b1f948e299c58f4cd399022c7e53c8a71985229f41aa8ca0996732cc2a64a2b8a8a2dbc602834f1bdb37b453c4d4f9852353c53e4b558912122c2a68d490a7933de29f8cf7029a151a67bc55119ee155c5be838916aa2b2c2698063193e330c515852b0a7e054c0a6814b19822cd42a28ce309fa114c58e4dd987d637645388bdc99ef2d5429f85510aae2df41c48acb09a6018c64f8cc3145614ac24e8b1d02a6052c2a2835119ed2d5629f8b55029a151a5aacb7d0aae134c5aa8b1f19a6154258fcb1f16fa2d54610853f0a7a155c1c484d31a2e14ac6d98550963f2c7c2a64c2182a214fa5aac5570a5614fc5aa8c21167a2c6c5688b8b18422d542ab852b16fa0e24269853f0a7a00b4041813f02a633042298ce295a3155c5be838915a2370c24585509b87370c59e8c2116aa14fc2a8853d005a155c5be838915a22d6c269852b14be120c0a9814b19822ea459b854509fa29f41a78cc3198a28e45c88a27199e331a6c1c53d0266360a6e1c55716fa0e24568853f1b8614f424585509b872d442ab852b16fa044c6e14b3d82a214fa610cb551842154429e85570a562df41c484d3167a122c5274c2196aa155c2958b7d0a7e30840a6814b0a8a33242a84c2182a214fa5aac54d163f2df42ab84d30a560e245d085509b67155c1c484d3060a36cc6698b1f005a2d6c666813f16a92c6e2ab8b7d0712134c0a9814b0af62cdc58d85450a9e38cc27e8c21167633dc5d54b3d8a7a2df41c4848b06862cf46168c4e984330846ef8b911af533262ab838909a6128c2a78cc9142633cc56884c51b8533262ab8cc9098a36ca509c02d1aae150c5a683491426330a4e2c5c3198527e61a48cc298ff0e0c56e4de99bd231fa712cb5b042e389270dc9d5196d38a67148c449c33298c51d4e1795e630fc5fc4b179c9a156a693cd27162d278e4f18b1697f32fe458b4aad955a2c5a70acc411146310a709c55107da0d1c6114bf589f22d3a714cc7317fa38a2527cb8b17552c5e58b8a4f17e931965578c649a6734cc2a749ed93da155a607c76106761d7a550caa1181d38460ac8b889447288c5e14c858a9a11fc6424e21923e387a5bec54102a214fa677ce2f0ff631c2588ca211c952be671789f698a322146a588a1155e2c54632cb1318ca248c6288d6915f22c42679ccf319dd2c2622b891e9c3f29dc6b68dda9af7) (ReplayFast.packedGroup 6 0x300e0a6853e95630d0c6de8ab1168937a65be8dc10a5e136426d8d7f0ab613e46848e1909a6155c70381430a7e052c6f48c27195a14e459c8be7180630ba6f4cb7d09a6155c6768e19028635fc2ad853f029a39346f4834316a215ec0a581531b8214bc26c84db09f234240e481c703862c1c4f68a5d17f601fc6e58d109aff38645be84d30aae050c6768d7f19e62dc410b8cd90b7232aa5b8c52f16e229946714cd79ace1d2443f86a719ae31446fd4a658eee14fc5be84d91c32134c2ab8e07028635fc6798ced14ca16e465582151ade2b045788ca70532263414d891f12c226e426d854d0816390c61e887f184e14e45b8882f0d4e25fc2978dc1089e1b5c3dd8ad712262bec3e4874915661db458687c518be317462a8c4b069e0d4c1a883491746150c3e98a93157a34646b38c4d093a1ce455c8c5914fa1d4464b8c531b221da45988aeb10ee38d460e888d0f8631d46318c5b1a4638f4717887310de222444288a51b4a2bcc61f8bf905162b646a980e1173e020a625cd7f16fa370426c8e1909a6155c0a18cf319da29942dc8cab042a329c5ad8299131a25844dc854d0a5e2dc4504897f0a7e29745fd8c4b1b9a385a504c34115b937361f7853f0a5e39345a8857b02963442625cb7d0a7e386453289b914ba14bc26985571c0e050c6bf8cf3184e14e42dc8ced1956370456b8749089e244c3dd86d7060e0c0c26c82151ade2d6c14d891f0532136c2a6840b1c860fbc43f8b71105e1a9c3bb8add16a215ec53a87fb1896150c6e68a091a8213fc55e8cfd16452b5e1a1831b01c62b4456b8bfa94cb2df426d8d7f0a9a102c7218c3d10fe381c70c84d30aae050c6798c2716e220bc353897f09b21ddc29f852f14ca38246c58cd902a2054c0a5834306820d1c59c85430fa208543dd898d0ff61d245e58ce3069237344b08ca71ade2bf45bc86d70606116c2278e0f15821db462a8afb123e244c3e48b0d0e72305c3e28751170631343b48c5316c238d45758e3d0f8637dc60d8c6318e238bc43a8889114a2fdc5798c3f1c7e2fe25fbc7fb10fe153450489d11a8213fc17e8bf69aff2dc42978ce316fa134c2ab8d7f0532263414d891f12c216e47038b71105e38640a186a712fe136c26c8ced0eee14fc2978303060e370436b87bb15fa2c2c2a6887f07de2b745a8834306821d24698834f06a60d441a48b931bf6150c3e98d191ace383c6788e571c3a1ce43e48751182e1dbc62e8b0d18aa1f146268c5918a62bac63d80c5017a030c6b787691c6a1f0c60d8c5b1c7a35745fc8c3f15e6358468a8d3b15721fec64b839702aa348c6ea8af915a935862ab8143038e35845ec4d5d85360a2c59f8ad508ce2a642858d5c98f72dc441787770a7e14bc63d8b8b0ff531ee5be83490a86359c68c84d9069e2e4c1a8874907de134c2ab8299131a0a6c48f89610b72050c353897f09b633b463d8c2719562d6c10a8bd91ade34ec6d04c7b96fa0d242a18d671a320d3c5c9874907de0a644c6829b123e25842dc814304be071c5f08ccd0a7201f471d8c7b1a760a2c70b4d3196fa134c2ab8e0716e214bc6768e19028635fc2dc8b0b15ba0d0c3a4834116a215341f7887f1b821eec36b830706060a644c6829b123e25844dc882f0d4e25fc26d84d90eee14fc52e8bfb1a62309c6558b5b042a329c6b78bd91cb634542bd8a750ff6312c688854317f2365c6e68c3f1a762bca53ac14b0a7d2f660a18c270a7201945ec80830a9e30cc0f283bb193134ee72d8d3a9a631d242a683ef10fe1b5c5be84d30aae0a644c6829b123e25845b8882f02861a9c4bf84db09b233b43bb853f0a5e097c0e381c317c233346688e5b1a2a14e403f807d0632052c3468b930ff627b45fc8c3f15e638ec5048cd70e62150c698849d14ea37fc6d38db7195d38ee6b78e3b08fe31e46198dc70a9d27b629f852f09f236fc6ea8da70a9e32bc6db8d4708ce2a2c59f4b0b8aae072c58549bd915626f46204c0f8a720c645c98af319ae303c4e84da99b5229f26bfcb710a5e338c53283430e920d1c1a08b510a7e381c0a587fb02a626340a887bb16fa134c2ab8b71105e38640a186a712fe136c26c8ced0eee0c0c36b8d7f15960d7c6a489ed0a9a21fc1f78c610a861f447248b391b92286406280c31bf637346538d6f12c237940e481c7180e2c1c70b4de589a6155c0a18cd901ca020a603c6a70392071c48f8d971a7539261f78b7d06be1b5c3fd84d312fe155c26d87770a7e32b472481c9038e30fc5838bf89b9338647038a6516a20d0c1a08347060635fc630854316fa134c2ab8acb1a9215341f78ced028627b41af853f0296136c59c8dc9180e28646f28bd90112153c03582f31a8e29e468d8cae98c32df42698557159635242a683ef10fe33b40a189ed06be1b5c3a4853f02a21eec57e814b0ff6054c4c68b71105e1a9c4bf84db09b21ddc68c8e391ace2ebc6c58e0f042a33c472b891f038e38744b08ca71ade1ce472d8d150f921db43a88ab9170a2c343b48c9718aa1f1471a8b3118be1f0c60e8b8318c231d46298b6118e22bac71e8e2f1bee21d45838bf9187e2bcc66b8d3d0186008c622808d19f231cc09487d2960f2b2c29f852f09f236fc5738da7167e32bc6db84669aff1b5c532830306861d241a3834116a214fc703814b0ff6054c4c681510f76))))) (q (q (q (ReplayFast.packedGroup 6 0xd441a48b91163a150c5a881331a56333c5498b5b1a4a2e3258ecba10a9a00b42ab89b916fa330c64f835106922e442a181331a562a4c6928b8d163a2d6c5b38a99093a376472a8bc90a9e09ec0b28b649afb381c182852f1c3236f45d0854d005a155c67b89b90a7e2df401f80c300c2054c7168e550a9e35f45ce8b1d19e62cac5094dbd9c0e33dc1828e190a7e14bc5be8dbd0a7230b44fc8b51165e05445be89b9173a14fc661835102a637b24fccb7d0a5e14fc70c830519ee381c6de8539185a26e45ce89f915a22c5c7168e550a9e011456e8df3042e277c6a48be9005a2cbc02e8cc3010a2e3c08a811106a60d246a985431a8e294c50d4df396fa36f429c8cf7137238645ce852f162e14fc6f6835102a2330a56ec52f19e6072c2a683ef1bea29f4697847f14c632ca58bc29f05322c5a616cb7d13720c6c6164dbd96fa381c67b89b91c3227e4182853f0a5e00fc56380c30046018467981cb04be095412e854d07de30b46de8ccd16a2058456e4dbd8a9a14bc1a18dbd06360cb464a8df31a6530b60a88c9e9c0f33dc4dc83051c3214bc5be853d0686381c2ab8ba1091615345c68c2d19e631fc5628e33010531fe4dc815f18fe150c6ab81311c6701846c485389c0f14f467b89b91c3214fc5be8e070a720c6c0a88c9e9c0f33dc29e83430a5e0c1470380611c66020c5a580250a9a0fbc2478c249c6733cc0e580610a7e00fc5be8cf7137238640a88e329c0f057c09b8c7f0a8533de1828e190a7e14bc5be8cf702a2054c0a5857b1c5a15147038c7d158e050c29c89c5069e0d441a485431bda085c4ef8d49005a2b2c0548085193e308408a81110216286a6f6ce550a9a0fbc6fa8a6d190229f4537847f19652cbe0a18d49165e2d22640c2ed190129b62298a6d174529be53783c116c529be5ea8a6f09fe37b263ec53f029a14bc29e834315b9381e29f814b0a8a05340a88cf70a5e2df42c88e0718fa156c61e824504ae150c56e834916a227145f0853898fb31f467b81cb0a9a0fbc18281c70b2233cc5be8e190a7e054c716854f029615142bd814d02a214bc27c8e4d1a7e2cd45d98db7085210b422584a1098a13042918a3b0a722714659834f1a2528ee2a68b7d0186008c0308a3b193a27345154c3d9c0e31f467b83050386071c2c88b7d1c3214fc0a98e2d0a9e052c2a2857b029a0544297855b187a0d2456e8b4d198627145a88b91159614e40118be1011a33e456d8213042a273c4eb8a7b14ee089413a89ef1c362d0a61ecbf90ab614fc18281510f761ddc36b8cf70386071c6f38c3d15f6381c3a48ab31c3a1f2463e81cb0a9a0fbc0e4891f10fe16446798b7d0a5e05340a58545141238640a98e2d115a1fec417898d0af61a9c18383030a861f4c68c8d67182e1ce455c8b830ea2325c629876f17022c3471a87c50f86313460d8b6118e238f47178df710ea22244528c4315ba2dd429c8df5138a0d4457e8b91018a2cbc64f8c1f1ade0bb46af8b311a76396c4378c1d110a31cc4508c4515be2c045668aaf124635a460c8921182a2d5257ec54d16fa14e46fa853f029615141a78b9306a2053441787fb02a21eec3bb81c3038e379c61e8afb0e922acc70e87c9182e2e0c6298d190e721d443b78b0d0f8a31345b08e3d1bee21fc3538d671572325c5c08e350f86306c6388e2f10ea22244528afd170a31545758c6317f2156c1f781c9123e33cc0a9898d14022b2c2e182ed1cb6307c6af886f110a36944b08af316ab30fc4bf8b5509ea291c6594c1f983e30e2500c54d16fa14e46fa87bb0eee070c0e38de7187a2bec3a48ab31c3a1f2460b8b8318a6346439c87510ede2c343e28c4d16c238f46fb887f0d4e359c55c8c97170238d43e18c1b18e238bc43a8889114a2bf45c28c5515d6318c5fc855b0392247c4c68c9f1902396c500826312c225fc6078c3e94032df41a8834f0a9a14e46fa8b510eee070c0e38de7187a2bec3a48ab31c3a1f2460b8b8318a6346439c87510ede2c343e28c4d16c238f46fb887f0d4e359c55c8c97170238d43e18c1b18e238bc43a8889114a2bf45c28c5515d6318c5fc83ef0392247c2c88cf3131a333403f8a01187e25fc5aa84f51966291c5338b631bdd28063bb8b7d12c2303a5bacb510186008c0308b75178a0234705812514ee27bc50049c59c322df44e28cc49c0f14fc0a6852f06862b7263ec53f029a14bc29e834315b938ce2a6853d091e38cc64f8b91063a31f270cc53f1c32052c2a24bc1829614fa52fccf303fe37825a9c54f0a8614f429f802316a6382c67c8087044a27dc0918a5f122207dc5e04e198a5e378c5be84d30aae136c26c8ced0a5e386470381431afe156c27c8d091bd2072c10b8be91a92309c6558acb0a722f9c5fd8319172d37a65be852f09b2136c6bf855b09f2342470c84d30aae381c0a1853f1bd233cc61385391b8205346714dc199e6156c5be84d30aae37042278b4f14c22f5c59c84a9195a30a44dc8bfa9bd315341f78b7d0a5e136426d8d7f0ab613e46848e1909a6155c703814319da37046f489b917f62974613853906322e5c5f38cab16b632cc6708ba7093a29f252ecb7d0a5e136426d8d7f0ab613e46848dc107de37a44dc8bfb0a7e386452e84d30aae050c67681ff04be09540e381c31562300c7268b51199a01fc0a5815313d9) (ReplayFast.packedGroup 6 0xfbc5b58389074a2bc462e8c5518ae14fc1ad8e1706c60d9426d84d919da318c4b08111022a15144c68307060625fc2978c2317ba11fc5b9855b1a4e34e46cd8dbf096e2b3c5078b0913a12dce6f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f92305c1c386a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c530ff62d8471e88790ebe1da471a87c3183631c47178875111e21fc44488a50a9a0fbc1c4855719ea2bc462e8c5518ae15144c68307060636d44bf8b6b0a7e0a6c122891f1ac2379c72d8ab9192e2cc47228c1d18e6311455088a1162a2dcc61f8b1917f2263c68684f913da2fcc6ea8b9f1552153c4568da39a6a368a5b9cd191c1e38743e48c170ede2c343e28c4d18b2314c5b08e3d10f21d7c3b48e350f86306c6388e2f10ea223c43f8889114a2cc460e8c73188a2a844508b150a9a0fbc57989571726329c11884bd046612ec5468b7315b630d45ef83bb0a9e22b46858c4114162ef4711889697bf2dcc2a6842f076a2f7c5058d0117792f7e5b9802300c2342c5e2800d011a2f7c53b8c0b012a06445404adb96e634647078e1d0f92305c3b78b0d0f8a313462c8c530a72008c0308d0b15b626f40464e1790f221d44478c6312c215144c68307060625fc2ab852f1a2e27a45ad82171bd608547238b450a9a21fc285850511122dbc66588a5141e28cc606886f110a385c2ad8d27155611440e48bf5167232b270bc4db09b233b44bf85571b162ebc65381c7123e119c72d89d10a2e385a4f4c4db19da25fc2ab8e3919b22d7c4f48b770ab6349c0e38b39123e34e46ed8d9d1c95389e6f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f761f2460b83870d4e359c67886d715f61ce43a8876f161a1f146268c5918a62bc462e8c550a7e052c3fd8b611c7a21e462b854502a626342bd83a51b6a0e244bf855716d614bc5a4854d10fe37dc6318e2719e6116c229844f081e2d1c563891f1226390c29c8ab91bea325c5c08e350f86306c6388e2f10ea22244528e371caa29b469f82e9177e29c45fc83191b2230fc5c9886f110a36944b08af29c6f33cc2a2855716d614fc676835b1c6e38ec59085051962332c6838d1f042a29841228caa9c77155c7238acf195616e42ad4e3799e6382471b8d8b16722d3e2828b4e9c4f2df46f18385070e2dac1c48557169214fc0a5854502a60e946da87bb0a7a14bc7138e551c7626e464284a11a9e14e45f0825f184d353e6a78b658a9a0fbc297847f1966298c6974c858a9a14f47238be10a7237d46428d4e9c772df429f81530f76389c716854f0a5e052c2a28e551bc60e141c38b6b0712155c5a4854d07de0ea4417837f0fa61ddc3a4853d0a8634647078e1d0f92305c3538d6719e21b5c57d87390ea21dbc58687c5189a31646298af118ba31543fd8b611c7a21e462b898d0af60e946da8e3b164212846588b6516b608544b08b451ade1da471a87c3183631c47178c3319f22f244ea8a0512ae2ca427c8d5096532df41c2853d06fe150c066838912fe155c1c38b6b0ab62fe41228c3f16522bcc0928085011a2edc0e381c300ba3882619c545042a2c9c5ad8b210a9a00bc0118c33192214e41db83bb14c629f46148a8d069e2efc6aa8d071b3628145038a030a122e9465d8b5708cd2d9629f857b16fa14bc6f18b6b070a0e241bf85431b6a0e943dd8e2702a638b42a78e3b164232c42ab8b490296151429e8be119a2333429c80d716ca0d441a78dec96cb2df42a68c811bc60e1429e802f07de14fc0a5854502a614bc5b2836105d237b419c8d9b19ca332c65f855b0a1229641598bc71cc2119a5b2cb7d0a9a378c1c2853d005e14fc0a9852f0296151472a83ef074a3284614847f1922298c6974e3b8a7e052c2a281531caa155c5a4854d0af614f45be8e4719822cd45f08ccd1ca236dc27c85391962156c6fa8c85048a38c453e8d1f13c2070c03f834f19ca369c6574e2796fa378c1c2838716d60e242ab8b490a9a0fbc29f814b0a8a15ec36b83a9105e0c1c18183a51b6a0dfc3e985430a7a14bc67684d906ca0d8c1ad8e271c762c84251850519622d942a74e3b96fa136c26c8ced0eee1d2429e8d191c1e38743e48c170d4e359c6788afb0e721d443b78b0d0f8a313462c8c530a7e052c3fd8b611c7a155c5a4854d1bee0fbc5788c5d18aa21e462b854502a626342bd897f1c8e2f846688ccd19ea14e406b802f1c7632143b48e350f86306c6388e2f10ea27cc2a78e511962347c6cd8ccb0ab62fe428384fd0536091461f8a7d12c22f7448f84671ac2353465f8a351cb6379c61a8a9d097a34f465249f38a72151455e854d085e0ecc65189f31bfe324c2ad8a7d05360aac72f84669c4f378c5be835b09b233b41c28b6b0712155c5a4854d07de14fc0a585450af6054c1d2837f0a8614f42978d170a9e389c590850519622d966658d071a3e041c10a8b6508fe360c6c98c329c4f378c5be835b09b633b41c28b6b0712155c5a4854d07de14fc0a5854502a60e946da837f0a8614f42978e371c8e389c0e381c31c7233342ad807f13d9345e251842f1c8e2b3c68b4de38a5e378c29f852f19ee05346714cf78a7e33dc0a5854499ef33dc4dc83051c3214fc2978b7d1c0e36f42ab8ba10a9a00b46be8539173a05446618c9f1b12)) (q (ReplayFast.packedGroup 6 0x1dbc58687c5189a31646298af118ba315429f814b0ff62d8471e887918ae389c084875f0ed238d43e18c1b18e238bc43a888f18c625840858111022a15140a9898d0af60c1c18183a512fe2dac2978e3b1c5a39546608bd51a7e308c6a484a109fe2fe44dc854d10fe28c45d18c3f11122d145108a71177e22942588c0e9c77155c6768cd9195638ec59c85b9169d385e6f183a9105e14fc0a587fb16fa0dfc3e987bb0eee0e143a4853d0a8634641c386a71ace33c436b8afb0e721d4471381090ebe1da471a87c3183631c471789610216044408a8e0f1c3a1f2460b876f161a1f146268c5918a62bc462e8c5516c238f443c8c570a8a15ec0a983a51b6a0e244bf855716d614bc70b8e2d1caa153c4568d490a9a21fc1f78bcf16b6085472380e7168a12846f38ce91372353c12f8ac70a71379e4c6855b1a4e34fc5cb8457151a36046a28d5499d322b43e985431a32383c70e87bb0f92305c3538d6719e22bec39c87510ede2c343e28c4d18b2314c5b08e3d10f21da471a87c3183631c47178875111e21fc44488a5188615342a7898d1b6a25fc2ab8245194e33a448f8de7158e30ac041808500ca02a44fa8ae31762090c6c98ab715c1379e2a182450fa6346470786a71ace33c457d87390ea21dbc58687c5189a2d8471e87691c6a1f0c60d8c711c5e21d470e87c9182e31646298af118ba315443c8c57038e070c6b68de71cba2ae46e28c9718ed33a66da845703be07245ea8083010a2ed402e8065014a01c453b89f5179a33a25e7cde30a7e15ec5be83850a7a389c08a81110216054c3dd8e171c5a35242a6852f0296151472a8109074a36d41bf85430712155c1c38b6b179e308c6fa89b91a9d35266da8b7d06fe150c1c48557070a14f41c38b6b039600b46a489df010a02a450d4db38a9a37d46a74c239b6a2df46f183890aae0e1429e838716d614fc6118dd1839637440168db2979f153c29e8539004601846138bcf171e023464a8bc513d6071c0ca816f032629dc6578bc913e2270c67389db1815308e6f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f761f2460b83870d4e359c67886d715f61ce43a8876f161a1f146268c5918a614fc0a587fb16c238f443c8e2702121d7c3b48e350f86306c6388e2f10ea223c43f8889114a054c71688ad0a9e2bc462e8c5518ae318c2a2898d060e0c0c1d2838912fe2dac2978c2309422c642ad8d271a7213e469f842d08ae112c526891f17ae366c6df84b7141e274258ccde3075220bc5be837f0fa61ddc1c287490a7a150c68c8e0f1c3a1f2460b83870d4e359c67886d715f61ce43a8876f161a1f146268c5918a62d8471e88790ed238d43e18c1b18e238bc43a888f10fe22244528c430a9a14fc4b08111022a36d41c4897f0aae2dac5e382451c62247c4f081c31bce2ae464b8b31183a31cc6228e5d1ada310461f8b1917f2263c6868a2e9adb2df472d8d6d1902017403485390046023272ec543112a34d44fa8b9f011a397406e8e111ab1308e45687490a7a34647078e1d0f761f2460b86a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c5316c238f443c8875111e21fc44488a5188615341f7854f1caa2584088811515e2317462a8c57131a36d44bf855716fa330459a8c2318d636dc2168457089613e423f891f1226156c5fc8a7d048a38c461f834f13c2070c5b68d1518522ae46508c971596310472e8e01195d385e6f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f92305c1c386a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c530a7e052c3fd8b611c7a21e4084875f0ed238d43e18c1b18e238bc43a888f12c2042c088811515e2317462a8c5702a626342bd83a51b6a0e244bf855716d614bc67684d909b60d6c70b8d2f0a9a21fc5ee83ef11122d6c72380e71c4a097c4528bd90a16141404180850a9e22b45b78ccb015201bc036807113ea310c6ac8c9b146608042ad8d811a4d34be6da83890aae072c58d4bdd96fa378c1bf8543070e33b41c4855719ea2dac1c2853d074a0ea441787d30eee1d2468c8e0f1c3a1f2460b86a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c530ff62d8471e8af118ba315443c8c570a7e1d7c3b48e350f86306c6388e2f06b6385c26d84d910ea223c6318961022204542a2898d060e0c0c4bf852f0a9a21fc44488a517ba128c24e850b0a0a153c4568b6f1996310c5078a330ab6349c69c8a35123e274425b83371a5e29f251ac55b0aae16c42288aa999562fce59c8bf494670fbc6f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f92305c1c386a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c530ff62d8471e88790ed238d43e18c1b18e238bc43a888f15e2317462a8c570a8a263418383031b6a0e244bf85570a7e14bc14d8245123e119c6b08de71cb6369c55c8c97166230746398c451a7a28cc61f8b1917f2263c68689ed17e62e7c6d18aa894672bcc620895912ae22545198a3505020a0c4fa8a8514212f766f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f92305c1c386a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c530ff62d8471e88790ebe1da471a87c3183631c47178875111e21fc44488a50a9a) (q (ReplayFast.packedGroup 6 0x33440688ccd005239942a78d591146310c48f8be10a7232046fa852f1caa0fbc4c683891b66117c1a08347188213e46cc8b3f08862cd450e8a1f19b60d4453884c5197a283c65983c50abd310666887490a7a3464707876f161a1f146268e1d0f92305c5c18c5312fe155c2ad8bf9048a30fc65589611882244472d81f719f538065be8e2717c615346f1838516d614fc5f08539190237d4716854f008a0dfc2a183890aae3944658853d199a00a40178cd101ae375c4dc852f0296151472a87fb029a1ddc700840b1c862e0469f84f91ca636dc2248cdf1af2301450e8a1f19b60d445388bd706820d1c2918caf197a283c08282890516299c03c82f7150a29fc5448bc2970315341c28b6b070e2f8429c8c811bea14f4666802906fe150c66880d11cca21fc3a48d191c1e38743dd87c915e21f4c60b8c5d105e31545c18c5315d61a9c6b38cf11cae1ce43a8876f161a1f146268b611c7a37dc631852f1caa38b4456854f07de26341c4897f0aae156c5fc829b187e258448f8cdf19a62fb45ea8cc11ae213045388d6312b236445fe8af310e62e044448e35114a1f0c60d8c711c5e21bc4428da515ca36b44884cd3881614e46fa8e0f1c3a1eec3e48af1182e317462a8b8318a62bac3b78b0d0f8a31345b08e3d1bee318c214844916c6334c36b89131ac6296c6c88c13188e2e4c4398e35183a2bcc44487c318e631d44528c6f188a36947178aa099f708ec5e1810319f538065be87bb1c4e2f8c2a68de3070a2dac29f8be10a7232046fa8e2d0a9e01141bf85430712155c7288cb10a7a3334014802f19a203446eb89b90a5e052c2a28e5507de21fc4c68db31c0234fc27c8db708522cd46bc84c51966323458f8d931736148c5dd8bb105120a2c59f89c113b230146058d0e9c032df46f1838516d60e1c29f8be10a7237d429e8ccd00520dfc2a18cd101a2153c1c485571ca239940a6882f0fa61ddc3a48d191c1e38743e48c1702961fec5c18c530d4e359c67885451cae1ce43a8876f161a1f146268b611c7a37dc02283ef12fe14bc2ad8bf9048a0a6c61f8961123e2f4c22f8db70dae380465589f513ba279c65789e5011127d629e8ccd00523344068854f1ca239940a6882f02961fec3a48d191c1e1a9c6b38cf10a8a395c39c87510ede2c343e28c4d16c238f470e87c915e2305c62e8c551706314c5758045115a345472d8ab9192e2e0471a87c3183631c4717887513ee222467d88a513fa310c5d88c4113ea356404481f902b202945424e018dae383c6788e570e721d443b78b0d0f8a313470e87c9182e2e0c62988ad0a9e071c0e1807f1cb62ba46578c971c0238526ebc53f029a389c2978dd716a2337a6ebcb7d0a5e1eec7138be30a7e052c2a28e551c5a153c2a68de306fe150c1c48557070a14f45b58be1199a14e46fa8ae71bae020471889c90ab62ce427c8d7917352b9e6408df50a8a33cc5828e311672156c7258b9b09f22b9c2568a709baf2df45f1854d1bc60e145b5853f17c214e46408df51c5a153c022837f0a860e242ab8e51196214f4666802f029615140a683ef131a14bc66f8dd71a7e13e46db8b351af213146008c8d1b262ec45038cfb047626fc7188be7139126fe2a28b7d1bc60e242ab852f176e070c599807f167e0d444f64dd796fa14fc0a6854d0a9e052c2a28de3070a2dac666838717c214e46408df506fe150c1c485570a7a00a466880d11cca20bc3e987770e9234647078e1d0f92305c3fd8b8318a61a9c6b38cf11cae1ce43a8876f161a1f146268b611c7a37dc456897f0ab62fe45e382451c6230fc48f8bd313c2070c03f8db70dae396c5748caf192e38044518c4312c231025f1cced16fa378c1c4855716d614fc297814d029615145f18cf319b232ac59c85b91736156c66f84c1159e11245fa4be38a7e05345be8de306fe0e142a1814b0a9a15142bd84d919da0e242ab8b6b0a5e2f8c6eb854f137e080c5e985071aa22d4466f4d518aae14fc6668e51010232c465585b917ce35442ad49bf8a7e053429789bf16a2337a4dfcbe30a7e052c2a2857b1bc62df41ad84d90a9a0fbc1bf85430712155c1c28b6b0a5e2f846668e510a7232c44df855b09f2366c68f847f174e32ca4dfc5451bc62df41ad8ced07de0dfc2a183890aae0e1429e838716d614fc122829b195635845e9807f1b6e141c65789bf16dd375e251842f1bc22b3c6eb4be38a7e052c2a2814d16fa13646768de306fe150c1c48557070a14f45b5852f1c722d7c5bb855b1672378427c8be319be153c5a88d789c4f378c1d4882f16fa0dfc3e98777070a1d2429e85431a32383c70e87bb0f92305c1c386a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c5315e2317462a83a51b6a0e244bf855716d614fc2978153029626342a287fb16c238f443c8c571c4e0454088810912c21d7c3b48e350f86306c6388e2f10ea223c70b8cf308b6113c563891f1226308c10b82151c8e039c712854d10fe128404180850a9e22b4207840b11120194037806d00e2320c72188a515d2356450a8a931886325c6938ba31882329c6b18c3f153a321a611cb7d1bc60e1c6da83890aae0e1429e8e1719e62b1c29c844f1226116c48f845908a60ea4417837f0fa61ddc3a485431a32383c70e87bb0f92305c3538d6719e21b5c57d87390ea2) (ReplayFast.packedGroup 6 0x26dc53e4c2796fa378c1c48557070a14f46eb821710fe1ddc3a4837f0a8634647078e1d0f761f2457887d3182e317429f854d0af6085453a87fb17062a6c1c386a71ace33c42a28e570e721d443b78b0d0f8a31345b08aa515d614bc7138da9074e20bc71e8df718c60d1c1a08e091caa38b44c689611bd62d6c4bf8b6b0ab62fe461f8c27123e2af459084a1196235bc6538b270ed22bcc71a87c3183631c4717887511122294665840f081632547218af717aa2fb46b88351177e33946148a2505f21b5c4e88cd716d20adc15a83c5191d2bde2848d0516c5332e29f854d0af62c8465884a1123e2df429785451caa38b46f1837f0a860e242ab838517a610b42848c95199632ca55ec91f0f761d2429e8d191c1e359c6788e570e721d443b78b0d0f8a31345b08e3d1caa21fc70e87c915e2305c62e8b8315362a9457589610a9a2df46608b3519c22af421686d715ee38d43e18c1b18e238bc64a8a63081611245d18e4312260ba44fb8cd30046382a531ca6308bd32562a7853d0a72008c0308e0b192a2f944fb4a639966298c5208c29177e2d8a70fc6d7085a15343e98c4d16c238f46fb8c63115a21fc2a186a7038e070c6b68d151c3e2ffc5458d5f16c5309e2ad82450eee1d2429e8d191c1e38743dd87c9182e084c29f82170a9a15ec10a8a750ff62e0c3538d6719e2151472b87390ea21dbc58687c5189a2d845528e3d1bee22b42a78e5510fe2bc462e8a9b15d625845be80b503922aec61389b50a7237d46b78ca70ed22bcc71a87c3183631c4717887511122d745908cb119fe2c9c65b845517aa2ed427f8b2517462a2c1a88bbf19ca30a417d8d91195e21bc0328885179a2b9410281ab1ab132de109821519fe085c2a68c810ab609146f58b5b1966332c5da8509164a11a40f88205196e380c50180fb1aa9332e2a28b27199634141a78a6f14f92d762ad82151bd6085c5ad8b5d1982338422a8cb314c629f45468d55186e37c40fd8cba9b53053466f4e0996fa378c1c48557070a14f429f857b042a29d42a284d906b637ac5ad852f1c1213e46ea8d070a9e32c4590822519c235545468b969c132df46f183890aae0e1429e853f042e15342bd821514ea151426d8b6b06fe150c26c835b131a1fec3e987770e9234641c386a71ace33c472b87390ea235bc3b48e350f86306c6388e0f0ede2c343e28c4d16c22a8c70e87c9182e2e0c5528df710fe2bc462e8a9b15d6318c704814d1b522d64539840b1c86247c1a38341105e38bc129825f06c60d9467689611bd62d6c4bf852f0ab62fe46538c3f15e62ae42a788ad14a2008c0308ac715a6382c04380af016227dc0928b53122529463a4853d1a32383c70e87c9182e1fec5c186a71ace33c472b87390ea21dbc58687c5189a2d8455282170a9a1da471a87c3183631c45518df710fe38bc43a8889114a310c205891f15e2317454d8aeb18c62dbc5f68a511746358c5fe8b31183a31cc6228aa11a7a22845728c651222225c44a8d451602111c6aa8d91181a2a341ee8a7c96df1d2429e8d191c1e38743e48c170ff62e0c3538d6719e2151472b87390ea21dbc58687c5189a2d84552854d0ed238d43e18c1b18e22a8c6fb887f1c5e21d444488a515e2317454d8aeb18c6141c5b186d716de0bdc66b4ab996fa378c1c3837f0a86359c3538ab9123e1f4c3bb83850e9214f468c8e0f1c3a1f2460b87fb170633c42a28e570e721d443b78b0d0f8a31345b08aa50a9a1da471a87c3183631c45518df710fe14fc0a6882f1c5e21d444488a515e2317454d8aeb18c62dac29784a3085e37546708dff17da35c46568587014e1b5c64b8b31183a31cc6228aa11a7a22844888e5b162a111c64c8c6519ae0ed4580816d196a3032656c6a7184e14e46b18bfd166230746398c451a7a244472d844700ca3224041802f19452d662a282151bd62d6c29f852f053608040fe855b09f237546838df1196235545908a8d16b136a62978cde9c132df46f1853f0af629d40a6835b09b613642a2898d0712155c1c2853d042e21fc2a6837f0a8625fc5b5852f105e38bc43a8889114a320c1a08347175e247c5398cf31c12362c59c855b1a4e2fd47258d391b7e110c17c89d094e714f410b854d042a37ac5ad853f0a5e2f4c6f0850b0a0e153c6708ccb1a0e29cc658822514a635545698a8d005e36a25d7cced0aae14bc5d781c90ab632b427c8b3917ce2fd4260844d17b5320e2978cde96932edc5e94dd78a7e054c5be8de306fe150c1c48557070a14f41c38b6b0a7e375c5a481cb005a04540888b8f149633b4716854f008a294c5e881dd03ca34ac6418587010d292e5b58b7d070a14f41c3802d171e0e242ab81cb06fe150c5258b1a97a3155c0e5853d13be161c0578bd11b9d277e01689df143602126ebce270a7e14bc0a68dd716a2337a6ebcdd7137214fc0a587fb0a8a05344178b7d1c4e2f8c716854f008a15346f1838706fe150c6b383850a7a34641c485570d4e2dac3bb852f17c233446668e510a7200a46588df51902380405a80af0142029c04086bf0dae2ae464b8e6508162e0472984f91aa2341466d89fd020a288a732ce2d115a0dfc3e983850e9214f42a18d191c1e38743dd87c9182e1fec5c18c530a9a0e1c3538d6719e2151472b87390ea21dbc58687c5189a2d8471e8df716d6)))) (q (q (ReplayFast.packedGroup 6 0x383c70e87bb0f92305c29f8e27018a030c29c8df51ade1db458687c5189a31643b48e350f86306c62d8aa51a5626342cb8d6712fe1a9c5b5852f0ab62fe414e8245194e0a6c61f882f1956258448f8e3d19e6297c0e38af31bee2f4c2a788ad15d2396c6db86d7192e2cc46918e2b183a38bc6a28d3518e621d469e8d83173e31140408d9f0ff538e65be8de306fe150c1c383890aae33b467a84db0fa61ddc1c287490a7a34647078e1d0f761f2460b853f1c4e031406185391bea35bc3b68b0d0f8a313462c86a71ace33c472b87390ea21da471a87c31836316c55283ef1a5626345b5852f1c7233645bb855b19e6071c5998de11a2a2ba459f86d7192e358c6918b7b154627a2695cde30a7e2df469580450a9e128c1f58e2d158633b4697854c9a5714fc5be8de3070a14f471385971a5615345be853f1bc60e1429e8e270b2e34ac6e8814b0a8934ae6da8b7d06fe150c1c48557070a14f41c38b6b039600b46978d2b171e33b40688e2d0a9e2a0c0ee8a5313bd37466e889b91bc60ea44178b7d06fe1f4c3bb83850e9214f42a18d191c1e38743dd87c9182e0e1c3538d6719e21b5c57d87390ea21dbc58687c5189a31646298af118ba315429f8e27018a030c29c8df51ade1da471a87c31836316c71e887918ae37dc63183a5131a2e441c4897f0aae2dac297887f14da33b426d835b1c8a33d427c8dd50a9e22b40a587fb1b7e366c6b08c71141e2b3c717849d10ea22244528c43146e2ab451a8c3f16ca33cc2278e3a96cb247c6f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f761f2460b83870d4e359c67886d715f61ce43a8876f161a1f146268c5918a614fc71380c5018614e46fa8d6f0ed238d43e18c1b18b638f46fb887f0ff631c471788751112229462184f91a7234345788c5d18aa21e462b8c6307de0c1c18183a51b6a14bc5b2846714fa2cfc6a683371516288460289d11a8e2dfc6578aa71b462e7a51bcde316fa366c6df84f91baa22b42a7837f0a860e242ab8cf51ba214fc1c2853d1c4e031406185391bea35bc1f78db50b2e1eec5b5824505120a14145827d053632ac4b08a3719e6071c51989ed1b4e00a405489ca9ac3115c48f844b16fa13e469c8de3071221fc1d4882f060e0c0c4c683850a7a14fc2cb897f0a5e1fec6df8d9b18e2283c7178875111222946b08bd7096e27446934d6196fa36fc22b84531b6e13e46ea854f1bc60dfc2a183870712155c67a83ef1b6a0e1429e8b6b0a7e0914144828b04fa32ac6b089ed1b4e01fc4e5c9cb161e360a536cdf50a5e39545df8a6d1a9d39165be8de3071225fc4c68bf9187e14fc1c2853d1c4e03142ad8ca70aae2584579829b123e0dfc2a18245075220bc3e987770e9234647078e1d0f761f2460b83870d4e359c67886d715f61ce43a8876f161a1f146268c5918a62bc462e8c551ade1da471a87c31836316c71e887918ae0e94061853916d633b426d8cf5195633cc0e38b651cb62ba464b814b1c8937466da8b7d1bc60e242ab83850a7a0e1c5b5853f1ba2378c1d4882f16fa0dfc3e987bb0eee0e143a4853d0a8634641c386a71ace33c436b8afb0e721d4429f8e27018a030c29c8df51ade1da471a87c3183636d40a587fb18e238bc7078e1d0f92305c3b78b0d0f8a313462c8c5315e2317462a8c5b1c7a21e462b83ef131a2e441c4855716d614bc660849d1ada296c69f8bbf19022b9c22b8b631bda2a441a78ca1160e071c4f08e311679296e25189e89adb378c1d4882f16fa0dfc3e98777070a1d2429e85431a32383c70e87bb0f92305c1c386a71ace33c436b8afb0e721d443b78b0d0f8a313462c8c530a7e389c06280c30a7237d46b787691c6a1f0c60d8c5b1c7a37dc6da814b0ff631c4717887510fe22244528cc1094622b46218af118ba315443c8c57131a2e441c4897f0aae2dac297855b17f22f1c1228e391c6230fc48f89e1177e32040e18d6d1a2a2ba46f68c9714b635347228aef1a96221455788a1162627fa660cb7d1bc60dfc2a183890aae0e1429e8b6b0a5e330427c8acf166a112c71c8bf316bd33066f183a9105e2df41bf87d30eee0e143a4853d0a8634647078e1d0f761f2460b83870d4e359c67886d715f61ce43a8876f161a1f146268c5918a614fc71380c5018614e46fa8d6f0ed238d43e18c1b18b638f46da814b0ff631c47178af118ba315443c8c57131a2dac1c4897f0aae14bc2ad8bf9178e38e47188ca7187e247c7168cc11c3e25845794e278a7e054c5be8de3070a14f4713853f0a5e375c5a8811319bd375e4c68b7d1bc60e242ab83850a7a375c4b0821710fe153410a8deb16b6389c3bb874906fe150c68c8e0f1c3a1eec3e48af10fa6305c62e83870d4e359c678897f0a7e14bc2bd8a750a8a1fec72b8b830e722a6c3a8876f161a1f146268b61154a2bac7048e2d0a9e309c12f825b1b520d041a383a71a0a20bc2ad8bf91c7a0a6c61f8df7123e2af46318b21094232c46b78ca7164e1da45798e350f86306c6388e2f10ea332c444840f081622947218af717aa2fb46b8835119ca289417c86d713a2335c72d806102da2b22613cb7d0f76389c6eb8e091bc60e242ab83850a7a14fc2bd821514ea14bc6d48c271a0b151472a853f09f234fc59a842d164212842608cb11a0e341457b834f167e) (ReplayFast.packedGroup 6 0x102c65983c1148e29f4291814d069e13046508cdf159636d40414abb96fa378c1c485570a7e0e1429e8e27017a35bc6aa821710fe1ddc3a4837f0a8634647078e1d0f761f2457887d3182e3174506876d161a1f146268c5915362bac4b080e5018a25fc1c38b6b0a5e156c5fc8d2d187e2bcc6a2814d105e38bc6e2891f016a2aec0428d5700d201c40328b9f014a2f3413a8b0e9b6333cc5be8de30712155c1c2853d1ade085c43f87770e920dfc2a18d191c1e38743dd87c915e21f4c60b8c5d0a7e389c05e8d55141a1db458687c5189a316454d83870d4e359c6788e570e721d443b48e350f86306c62d8aa515d62634061896112fe2dac29784db1b62362c59c855b13c62fd472584f91442358c6ea8bfd0a9e22b45988d231782351460e8aa30ff605346398c671b0211445d78c8299e726345be8de3070a14f429f8e27018614e41c485571ade085c2a68cf31c5a32045e087fb15d133ce4c68b7d1bc6136c6798ae917821fea574cb7d1bc60e242ab853f070a14f471380bd1ade35542a78d45115a0dfc3e987770e92150c68c8e0f1c3a1eec3e48c17141a1db458687c5189a31641c386a71ace33c472b87390ea21da471a87c31836316c55282170a9a070c06181c715d22edc36b8c971a462a8c6fb8b31183a31cc48f887f15e2317454d8aeb12c225fc6338875111222946218e5b1a1a34e46c08af3029a30fc4178d289cb7156c5fc8e5b13ee30fa679cbb719e60dfc2a183890aae0e1429e852f1a2e0e946f04d6f8a7e054c6b74b27817a03145938d07028e35d407f8ad49adf2df46f183850a7a14fc71380c30a72165c5c887770e920dfc2a18d191c1e38743dd87c915e21f4c60b8c5d070e1a9c6b38cf10712155c5b5852f131a35bc2a68881039600b45258b8f1b0633b40688a0d1c5a1db42a78b0d008a2f0452987c50a8a1fec6268e57177e2e0c5b0873915362a943a88aeb0ed238d43e18c1b18e22a8c71889b904a232845478d3f1b6e322c5e84a8f8a86156c57c8911151e0a1c0348bac9c6338c44e4855b085a34fa6b7c98d16fa378c1c2853d0a7e389c0618539018a165c5c887770e920dfc2a18d191c1e38743dd87c915e21f4c60b8c5d070e1a9c6b38cf10712155c5b5852f1bea35bc3b68b0d0f8a313462c8a9b1a56072c0168a4b1ae6360c6768a991c5a32045e085450ff6395c5df8b610e7237ec552875110ee1da462b8e350f86306c6388aa3139226e4650834f14fa2be427c8e53167e2e5c4db4af992fe155c2ad8bf905360a7461f891f105e258457c49c99c62272459c8d369a5714fc695814b0a8934ae29f8a2d16fa378c1c2853d1c4e030c29c8df507de34ac5c883890aae14bc71c8bbf1902395427c8e53167e102c22f8bc713720a6c6848ca0978f0e1429e8389178e2cf45f84e5590fe1ddc5be8de3070a1d2429e837f0a8634647078e1d0f761f2457887d3182e317429f8e27018a030c29c8df51ade1db458687c5189a316454d83870d4e359c6788e570e721d443b48e350f86306c62d8aa515d628b471c8c8117222efc6fd8e2d0a5e3954695898d071225fc2ab855b17f230fc65389b9053a0a6c650882f12c2247c1a78e3d14fa2a5c6c28bc119de27da653c53f16fa378c1c2853d1c4e031406185391bea329c1bf85430712155c122887f0eee1d2468c8e0f1c3a1eec3e48af10fa6305c62e8d6f0eda2c343e28c4d18b22a6c1c386a71ace33c472b87390ea21da471a87c31836316c5528aeb1bf60fbc5b5852f178e38c44f08b05123e117c0e18b491a2a2ba45b186d71abe290464b88771966348c446847f1546318c53e896110e63534579888916f63832516c3ef008a28b271cc87f0eee2df46f183850e9214f41bf85431a32383c70e87bb0f922bc43e98c1718ba14fc71380c5018614e46fa8d6f0eda2c343e28c4d18b22a6c1c386a71ace33c472b87390ea21da471a87c31836316c5528aeb1c72136c67683ef1a560e245b5852f14be13e45ed850b172a2d246558be70982053466f4b4999e62d225cac557048a0a6c6558cf317292f6e29f814b1bc62df41ad83850e9214f41bf85431a320e1c3538d6719e2395c39c875110fe1ddc7078e1d0f761f2457887d3182e317429f8e27018a030c29c8df51ade1db458687c5189a316454d87691c6a1f0c60d8c5b154a2bac67684db1c72297c2978b6b071213e45ed80bd131a34ac1f78d0d1baa1b5c67a8aa9123e25fc0a6882f19be0d041a38b3319562ce45fa8b1108722dbc6934b3396fa14bc6f183850e9214f41bf85431a320e1c3538d6719e2395c39c875110fe1ddc7078e1d0f761f2457887d3182e317429f8e27018a030c29c8df51ade1db458687c5189a316454d87691c6a1f0c60d8c5b154a2bac67684db1c72297c695835b09f22f6c1c48557029a337c1a38341105e2dac05e898d07de34346ea86d719ea2aa448f897f038e2ccc68a843916de349a554c5570b6211345544cf5915a153c69c855719ea383c70e87c915e2305c62e876d161a1f146268c591536359c6788e570e721d443b48e350f86306c62d8aa515d625fc14e8245053620bc6558961123e38f40e38b331bee34545748b3f192e2a2c6b18d2314ee2dec54e8d3510ea30444518c3f1886321a52fcb7d1bc60dfc2a183870712155c67a87d30eee0e143a4853d1a32)) (q (ReplayFast.packedGroup 4 0x383c70e87bb0f92305c29f83890aae389c05e8d6f1aaa28343b68b0d0f8a313462c83870d4e359c6788e570e721d443b48e350f86306c62d8aa5042e15346388aa31bee21fc5788c5d15362bac679898d12c2030c062897f0ab62fe4696829d187e20bc5798e2f10ea2224631854f115a2be46a28dfb15ca28846b18e291541318e5be8de306fe1f4c3bb83850e9214f42a18d191c1e38743dd87c9182e14fc1c485571c4e02f46b78d55141a1db458687c5189a31641c386a71ace33c472b87390ea21da471a87c31836316c55282170a9a31c45518df710fe33cc2ad829d105e38bc43a8889114a25840628d2d12fe26345fc8c3f15e60a6c48f8af118ba2a6c5758c631372030c29c8df5153237ac5ad8b910a5e128c2178dd51c4a384c6708341074a37845f68a3d1ae2390c6b18bfd166230746398c45154234f44508911162a31942238b01191221a41e58ca299e714fc679814b0a8933ce4c68b7d1bc60dfc3e98777070a1d2429e85431a32383c70e87bb0f92305c29f83890aae389c05e8d6f1aaa28343b68b0d0f8a313462c80c30a72085c2a68df5153203946f58b5b17220e1c3538d6719e22dac2978e570e721d443b48e350f86306c62d8aa519e636c47168c81177e153c4568dfb17821fec6388aa3157613e47298b3f166a) (q (ReplayFast.packedGroup 3 0x37dc659840b1ca5346629f8d1902961fea68ccde316fa0d6c26d83890aae0e1429e8d6f042e21fc3bb874906fe150c68c8e0f1c3a1eec3e48af10fa6305c62e853f1c4e02f46aa8a0d0eda2c343e28c4d18b22a6c1c386a71ace33c472b87390ea21da471a87c31836316c5528aeb19e6094c12f898d0a9a28b406185391bea258407280db0b2e25fc5b58c71154637dc69c84f9164e37542a788ad044a35140a6882f1c5e2e244f18dc51b022e1c05a8201010a355c64d807103022e7a5c4c543050a0a2c13e8b89150e339c0388187030205f45cf8c0b0162020a6fbcb7d1bc60dfc3e98777070a1d2429e85431a32) (ReplayFast.packedGroup 2 0x29d8cf30ab2053c4dc854699e714fc679814d0a8d26e6679855902a614fa679c5510a7e054429f81530a7e33cc0a5854499e733cc4dc8b7d1bc60e1429e853f1c4e030c29c83890aae35bc10b854d1bea02f46aa8a991bd62d6c5c8852f1a3232045df8ca1069e2f0453e87fb14de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000500010001000000000010000000000002000000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000500010001000000000010000000000002000000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000500010001000000000010000000000002000000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 61, 112, 156, 172, 188, 190, 225] 0x200000000500010001000000000010000000000002000000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 95 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
