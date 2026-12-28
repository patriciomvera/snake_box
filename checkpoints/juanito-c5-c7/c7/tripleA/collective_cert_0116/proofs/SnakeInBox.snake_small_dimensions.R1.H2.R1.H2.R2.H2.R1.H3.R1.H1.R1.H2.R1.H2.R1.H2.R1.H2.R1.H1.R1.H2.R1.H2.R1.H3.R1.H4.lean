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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc458123c)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11ee36270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf0dda256)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14d8ea)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xdb5af24a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13866927e)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x106605262)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021e430841) (leaf 0x1f23dc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xd259d244)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xa213424811) (leaf 0x12ce52278)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x12e8ac)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x158880)) (leaf 0x820f41882d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1288a0)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1468dc)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x110619268)) (leaf 0x1c2364688a1)) (.fork (leaf 0x1a626c49883) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 5 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [22, 24, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xcbd90240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x126e46274)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xf55e3258)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1528f4)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x143856)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x133836)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15222442809) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xd65a5348)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13165b4b4)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xffdf825e)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xeadce252)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x157ea854e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1368bc)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 7 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 10 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc8589310)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x107145) (leaf 0x122e3e272)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12c8a8)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14f8ee)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13e6754e8)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x10960b264)) (leaf 0x1c23746a89d)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd45a1340)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12f65727a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xfc5f13e0)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x2bd)) (leaf 0x1021f42083d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xe7dc8250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x153ea053e)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x113e2026a)) (leaf 0x1ca38c51863)) (.fork (leaf 0x13a2644a885) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(start h 6 (by decide))⟩,(cycle h [30, 32, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xcf597242)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x129e4c276)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf75e73cc)) (leaf 0x1c234464891)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x1558fa)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12789e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14968b288)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10de14266)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x13a2344280d) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd8daa352)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1346614c0)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1035ff260)) (leaf 0x1c236464859)) (.fork (leaf 0x1021fc3e879) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xeddd4254)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14b8e6)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x11ae2e26e)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a819) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc6585308)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xca13422805) (leaf 0x139842)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf1ddc256)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14e8ec)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdc5b124a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13ae6e280)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1328b4)) (leaf 0x1c23746d89d)) (.fork (leaf 0x14a23444885) (leaf 0x2023e4788e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x123816)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12de54278)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfb5ef25c)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x2b5)) (leaf 0xf21d41c835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe65c5250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x14785e)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13583a)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 6 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 39 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(start h 2 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xcd593242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x128e4a276)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x12d82a)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x17e6f52a6)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xe05b9370)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x146685286)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0x10c611420)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c4688b) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd7da834e)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13365f4bc)) (leaf 0x1f23a46c8b9))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1015fb260)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xec5d1254)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14a8e4)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x11862926c)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e25c49817) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 11 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 29 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x124e42274)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf45e1258)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x173ee02a0)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xde5b524c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1428d4)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x10a60d264)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x19224444885) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd55a3344)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1306594b0)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfddf425e)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe8dca252)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xd219431845) (leaf 0x156ea6290)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x114e2226a)) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 36 5 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xd0d9a244)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13c8c8)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xf85e93d0)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x188f0a2ac)) (leaf 0x720dc14827)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe35bf24e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x14c69128a)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x134838)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1a625c4a893) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd9dac356)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x104e02262)) (leaf 0x1f236464859)) (.fork (leaf 0x1021fc3c841) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14c8e8)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x138840)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a26c4981b) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc4d82302)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xca15426845) (leaf 0x11fe38270)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf15db256)) (leaf 0x1ae31c43847)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1696cb29a)) (leaf 0x720a40c809)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdbdb024a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1408d0)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x107607262)) (leaf 0x1f636c6989b)) (.fork (leaf 0x14621441803) (leaf 0x2023e4708d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xd2d9e244)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12d653278)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xfadee25c)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x18ff182b0)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xe5dc4250)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x15069928c)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11161b268)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 12, 20, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 9 7 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x121892)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13b8c6)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf5de4258)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x153876)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xdfdb836e)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x145683286)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x10be10266)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x11e23445883) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xd75a7248)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x13e8cc)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x130830)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12a824)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x15b6af55c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0x11762726c)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13225c49887) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x120890)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x13a844)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1706d95b0)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12681c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13f6774ec)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x109e0c264)) (leaf 0x1c23746689d)) (.fork (leaf 0x13222443885) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd4da2342)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xea15429815) (leaf 0x12fe584ae)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12f82e)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x63e)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x129822)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1546a1540)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11462126a)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744c895) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(finish h)⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x122894)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12a64d498)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf7de83ce)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x15687c)) (leaf 0x620b414825)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xe25bd24e)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x14585a)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10e615266)) (leaf 0x1151df)) (.fork (leaf 0x11518d) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd95ab354)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x131832)) (leaf 0x1f23846c859)) (.fork (leaf 0x1021fc3e841) (leaf 0x1722d44c895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xeedd63aa)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1626bd296)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x11be3026e)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x17627c4e89b) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 50 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xc758730c)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xca15422805) (leaf 0x121e3c272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf25dd3b8)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x16ced229c)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13be70280)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x108e0a264)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14a23442805) (leaf 0x2023f47c8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd3da0246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13d84a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfbdf03de)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x2b9)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x15369f28e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11361f26a)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16a2744a893) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 18 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 39 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(start h 4 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xce595242)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12964b276)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf6de625a)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x181efc2a8)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe0dba372)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1448d8)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x10d613266)) (leaf 0x1c237c6785f)) (.fork (leaf 0x13a24446885) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd85a9350)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x133e604be)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1025fd260)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xecdd23a2)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xd219424829) (leaf 0x15eeb6294)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x13783e)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 11 4 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 49 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xcad8e240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x125e44274)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1776e72a2)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdedb636a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x14267d284)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x10ae0e264)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444885) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xd5da4346)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x130e5a4b2)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfedf625e)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1576a754c)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11562326a)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2744a885) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 10 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd1d9c244)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12c651278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xf8dea3d2)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1578fe)) (leaf 0xf21a41c829)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe45c124e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x14d69328a)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10f617268)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x12589a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13766727e)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x105603404)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021f43c861) (leaf 0x1f23d45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf05d9256)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x165ec4298)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11de34270)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc4581300)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11f637270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf0dda3b2)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x168eca29a)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xdb5af35c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x140850)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x106e06262)) (leaf 0x1be36c6989b)) (.fork (leaf 0x12621441803) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd259d338)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12ce524a2)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xfa5ed25c)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x158900)) (leaf 0xfa1b41e82d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xe55c3250)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x14fe9828c)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x110e1a268)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [22, 30, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 27 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x121812)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13b846)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf55e33c4)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x17aeee2a4)) (leaf 0x720dc0c817)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdfdb824c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x1338b6)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1922a444809) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x124898)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e84c)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1005f925e)) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3785f) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xeb5cf252)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x15aeae55a)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x116e2626c)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1aa2d44a885) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x120810)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12363f272)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf35df258)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1706d929e)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13ee764ea)) (leaf 0x2023f47687d))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x10960b414)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12e23c44887) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd4da2246)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12fe5827a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xfcdf225c)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0x2bf)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xe7dc838e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1546a128e)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x113e2043e)) (leaf 0x1ce38c51863)) (.fork (leaf 0x16a2744c895) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(start h 7 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x122814)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x129e4c496)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf7de825a)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1857032aa)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xe1dbc24e)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x149e8c288)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10de14426)) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd95ab248)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xc216424819) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x103e00260)) (leaf 0x1f23846c899)) (.fork (leaf 0x1021fc3e861) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xee5d5254)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x161ebc296)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x11b62f26e)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 26 6 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 50 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc6d8630a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12163b272)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf1ddc3b6)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x16c6d129c)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdc5b1360)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13b66f280)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x108609264)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18a29446885) (leaf 0x2023f4788ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x123896)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x2b7)) (leaf 0xfa1d41e835)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xe6dc6250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x1478de)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1358ba)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13a25449885) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 6 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(start h 3 (by decide))⟩,(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xcdd94242)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x128e4a492)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12d8aa)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x154878)) (leaf 0xf21641c819)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe0dba24c)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x144858)) (leaf 0x1fe3ec5f87f))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x10ce12266)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x13a23445885) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd85a9248)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x133e6027c)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x101dfc260)) (leaf 0x1f23646a899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xecdd2254)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x15e6b5294)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x118e2a26c)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [12, 28, 44, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x125643274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xf45e13c0)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x151872)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xdedb624c)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x141e7c284)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x10a60d418)) (leaf 0x1ba3546689d)) (.fork (leaf 0x15226444885) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xd5da4246)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x130e5a27a)) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfe5f525e)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fa2043e83d) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1576a7290)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x114e22442)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a885) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 28 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd159b244)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12be50278)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xf8dea25a)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x15787e)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe3dc024e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x14ce9228a)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1348b8)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1a626c4a893) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x12581a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x105603262)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc30841) (leaf 0x1f23a45c8a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xefdd8256)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1656c3298)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1388c0)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1762744d88b) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc5d84306)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x11fe3846e)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xf15db3b4)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x14e86c)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xdbdb035e)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13a66d280)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x132834)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x11a22442883) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xd2d9e33a)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d6534a4)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xfadee3da)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x2b3)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xe5dc4386)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x150e9a28c)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x111e1c268)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13a2644a893) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 6 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 18 5 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 27 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xccd92242)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x128649276)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf5de43c6)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1538f6)) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe05b924c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x10c611266)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c4688b) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd7da8248)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13365f27c)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1308b0)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1021fc3c877)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12a8a4)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14a864)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x117e2826c)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2644b887) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc958b240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13a8c4)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xf3de03be)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x150870)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x142854)) (leaf 0x1fa3d47687d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x109e0c416)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x19226444887) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd55a3246)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13065927a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12f8ae)) (leaf 0x1be35c69897)) (.fork (leaf 0x1fa2043e875) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1298a2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x148860)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x114621440)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2644a885) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 7 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 19 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xd0599244)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13c848)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf85e925a)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x1568fc)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xe2dbe24e)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1458da)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10e615428)) (leaf 0x116a2b)) (.fork (leaf 0x340580a012223044010) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd9dac248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1318b2)) (leaf 0x1f236464899)) (.fork (leaf 0x1021fc3c861) (leaf 0x1722d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x12b826)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14c868)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11c63126e)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 9 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 26 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xc7d8830e)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12263d272)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12c828)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14f86e)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xdcdb2362)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13be704de)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x108e0a412)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105209411822042804) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd45a1246)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13d8ca)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfc5f125c)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x2bb)) (leaf 0xfa1ec1e83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x153ea028e)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11361f43c)) (leaf 0x1d639471863)) (.fork (leaf 0x16a25449885) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(start h 5 (by decide))⟩,(cycle h [29, 30, 61, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 28 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xced96242)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12964b494)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf75e725a)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x15587a)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x12781e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x148e8a288)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10d613424)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19a27446885) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd8daa248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13466127c)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x102dfe260)) (leaf 0x1c236464899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x16a2944a885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xed5d3254)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14b866)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0x11a62d26e)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22844c895) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xcb58f240)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x126645274)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf4de23c2)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x108175) (leaf 0x152874)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xdf5b724c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x142e7e284)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ae0e41a)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a444885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xd65a5246)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13165b27a)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xff5f725e)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fa1f43683d) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xea5cd252)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x157ea8290)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x115623444)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a25442815) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 7 6 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 19 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 10 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 16 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd1d9c336)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xf95eb3d4)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x18c7112ae)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x128820)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x14685c)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x10fe18268)) (leaf 0x1c237450861)) (.fork (leaf 0x1a626c4b893) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xdadae24a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x137e6827e)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x105e04262)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43c841) (leaf 0x1822fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf05d93b0)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14d86a)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11e635270)) (leaf 0x1f23c474869)) (.fork (leaf 0x1762744d81b) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x255462c8956991332144478c8916b932166408c85193132266428c8910b9320664e8c81107532166408c85107d32764198835193701f436683df01061b2a64cc85910de21c45e788529903320463d882a990332045b1881a990331f4640880a98fb325c63e87f8992f1fc43f98c9199221b341d886cb00aa1b42648c0590da1322e6478c8b11c5323e46a8c5f11ad322e6458c89190a234445f8c95191e21cc42d885d109220f404a8832991f321c6458c7d19022d8c6428c7b11a2325446988bb1926229c4468c8f0ff2202c648881b105620fa64ac8c1117e1ca44314c93918222fc44a8731112d324663e8c8116c631ec46088bf111a223c43d887d10de216464787f91016206c415883b106620d405e84050d99323e43e887b118222fc3f887f3017e101c3664c8b990e322c45e4c87915e315c4584c8b9916321464488ab115a225444b8c87107a21745ae888d191b21ec397887c96bb2d744394c87912e22544198721106932266428c89108532166428c7b105932166428b63103932166408c851019322e63e8c8a990331f464087fa98fb31f462987e698fb31f46418c790fa21f4c3e487cb0f761e9c3d086ff0f45322e6458c81190a322463d8b6311262d74439889110fa21ec3fd880d103a20b4421885d107a20fc41988351056206c40587f90fe21fcc06084090d992d766448c7d18a632046428b6318f62f3c5ae8c7f10821f4442d87e710ea1fec42b880d107a20744164c89991231ec4174c8999122d8c40f4c89990a32244074c85990232143ff4c819902314c3f44c8198fa32043eb4c7d990631f43de4c838f6a31443db4c7f98fe218a645cc8b18f62d8c6448c8518a6320443b887910c62f3c42d8b5d108220bc40f880f0ffe1fa43ea8c7f8f921c243e54b5d90c620cc38f8834979f218c42487251095322e6458c85191231ec5b18c5318fa217c430884910962f3c3f487ff101e207c4178841108620cc416881d101a1fec3f38b5d0f7a1f4404b87c896bb1ed45ae87b6979f320463e87d50fae1f2c3de8bcf0f6d322e6458c7b16c632246428c53190231f463c8845108e20cc417881f101e1ff43ff87f10fd21f543eb87c90f7e00443d087a6990b314c64287ea98a71f7c62987e0991731ec645883098f7208c62e882499172d8c645882096c7204c62a881499173224645881099133224642880110061fc43f587df16c61f82645cc8b19122012645cc8b18f61fba645cc8b18fe1f72645cc8b19061f1a645cc8b190e1eca645cb5316a21e7a644cc7b190a1fb263dcc7f18f61f6a63fcc8318fe1f12641cc8719061ec2643cb51169e1e72642cc7b19021f6263dcc7f18f61f0a63fcc8318fe1eba641cb4f169a1e6a640cc7b18fa1f0263dcc7f18f61eb263fcb4d16961e6263ecc7b18f21eaa63dcb4b16921e5a63ccb49168e1e5263bcb1d0dca2c6a636cc6d142531d66368a1098e731b45074c7198da2832637ca0b18db1b6c5044c6b80121d940054c6980121d8c0054c6780121d840054c65800a1d7c0034c63800a1d740034c61800a1d6c0034c5f80121ccc0054c5d800a1c6c0034c5b80021c5c0014c5980021c540014c5780021c4c0014c5580021c440014c5380021c340014c5180021c0c0014c4f8dce1b7437b4c4d8dca1b6c37a4c4b8dba1b9c3794c498db61b943784c478c1a002a622c60b0015310e304800a9883181c0054c3f8c0a002a61ec5e7001530ee2f2800a9873178c0054c378bc2002a61ac5df001530ce2ee800a986317640054c2f8bae002a616c5d5001530ae00585d3001130a600585d10011309e00585cf001130962c280069847160c0034c218b02001a60fc57f000d30762be8006983715ec0034c198ab6001a60bc559000d30562ab8006982715540034c118aa6001a607c551000d30362a78006981715340034c098a92001a603c547000d30162a280069807150c0034c01800e15040024bff800e14fc0024bfd800e14f40024bfb800e14ec0024bf9800e14e40024bf78a42000a5fac51f00052fce235800297e311a40014bef886a002a5f6c43300152fae218800a97d310bc0054be7885a002a5f2c42100052f8e20f800297c30f0c0034bdf8782001a5eec3bf000d2f6e1de800697b30eec0034bd78772001a5eac3a900052f4e1d3800297a30e940014bcf8726000a5e6c2f900112f2e17b800897930bd40044bc785e600225e2c2f100112f0e172800897830b8c0044bbf85c200225dec2df00112eee16d800897730b640044bb780120b5c0054bb580120b540054bb380120b4c0054bb1850e00125d7c28500092eb6141800497570a040024ba984fe00125d3c27d00092e9612f8004974709740024ba184b600125cfc25900092e7612a80049737094c0024b9984a200125cbc24f00092e561268004972700141258006972300141248006971f00141238006971b00141228006971708ec0004b89847200025c3c23700012e160a580009707039c0044b8181ca00225bfc0e300112df6070800896f7032c0004b7980de00125bbc06d00092dd6035800496e701a40024b7180ce00125b7c00100c6000a5b6c00100c2000a5b5c00100be000a5b4c00100ba000a5b3c00100b6000a5b2c04500012d8e021800096c301040004b5f804a00025aec02300012d6e010800096b3007c0004b57803a) (ReplayFast.packedGroup 6 0x27b2721ca9718c22a62722ce450dc2390c37485931581390e72186cd157e0a845604e459c861b34560829f157d390e5608d59157d39065738c6715d138fe57c86e30bfe2bda71ecaff18d62c0271cce390dae38f43748b311a0a2cba71ecb2f166238e471dc6850dad38e65988dd1165d386e58f8b211c3618fc3744e37964a34345934e358226042c3764e33942a13bc50b4e318c7a19ca717c02f024538b6045808d0dd938ae03980811be5389e0178e269c53374c6ca4e2783263702712c3c90921388e26686d69c4311ec0b186d49c3f12543694e1d967a2cfa6c9c0f11b261b4a70dcb1f19de2c8270cc6e90b3e37fa705c079033a382a70bc10702061bb270ace010ef218da709c3011899384604382569c1f23dc22788f89c1b0a5c3744e0b807602aa704cc53192d381e0d886d29c0b285427b8a169c07288c5128213042e1bb2693c1551a4e1b62700c6350dc537fe35086e89bd314743704ded9bda37a26fec6a30dd137ee3648df98a5e170a6fbc6e104661c0411a4df589a6135c36b81570da937ce15182a71891364621e8d909be3379c69f8dc19b8202440564def899a1b526e9c10f020a31326e0cdc101561c646e94ded83b6135436b4deb83aa077c36c8de989b21b526f3c08900e602d26f2c6d906f607440fb4de38d6a19da651c4f909fa3692605c5c71816170a658c6e90dbe1b2c27a8b9b1962328c108830f063d2d86370822f16c208d26f0c109021a1bb26efc02f00e602ba6eec6d502c606126edc22f0dc1376608a8c4c9baf10743664d819922013c0298d810dc1365e6cb86d49bab01cc6e9c081189137466e8834f0dd5374633f86870dd20d2c36b4dcf8dd2183c3524dcd8bfa343433a4dcb84621b826e4cc251895371e0fe86de9b8b1b546df848102c61b5a6e1c5791b5d370605686fb016136fe0c186d49b7b135c26986d50dae058c0c14dbb8daa2dcc5b881829b7318543714db78dc208fc0fe822e9b6b1bac0e8832119f136ce2b2855d189536c6366841b0eda10626d7c5fb0cd936b621d847d092d36ae10d86de9b531b3420d87710839369e0c086d49b4b0fd41fd86ee9b471b346ae8c4b07ee106a689c4491a25368636583af09da0e3a6cfc61d0c32313a6b3c6e90e86359a6cec5fd0bfe36526cdc6d503be36226ccc0f708821b3a6c9c0f11b25365e23a86d69b2b04943674d9381e603dc3658d9187b612326c7c63d0d6e19b26c6c5791b1709ec36f4d8982fe1b526a1c5fd1a861b3a6c3c6cb0e02360a6c2c3610dd1360e00b86ca9b031b342ca8427082935d66ba8aa49ae735cc5794d7f9aea2a9a6becd75155135ee6b98af49af31b342c48d7787fa10626bacaa118c62a8a6b9caef18d22bc269bcd37157135c669b8aba9adf34dc55e4d6d95920abc5654d6b899a134c26a86d50dd60c840bf4d699a4e11bc6524d678dd20a341b9834106c135960e386d29aa334343268d510dd5358e63382dc9ac31b8c29586151abf11bc3184d5d879a0f846254d5b830e1b526acc5a30b421ba414e86e09aa3318c6a84d57824e1b3a6aac3ff01761b5a6a9c6d9084613aa6a8c2a704c1353e0d486d9095a06843694d4d8db2109c36384ea9a97109c36385950a52170a6a4c21f0dbd351e13782651891351613986de9a8717f42ff81269a8333c43368c330bea313a69fc26d04c6312269ec4d70db1327e35c8c9e9a77319c18182dc9a73161c2c78c4a9a6f2ad46328ab69a6b0c5c32486d29a671b8c23785ef0c6133ee2328cfa978f0d9c5e3836a9a6318cc3188c35187e313a697c6cb00fe03fc0094d039a0605cc2464d2d8b56312a692c4b10c7a1ae469284990ce534ae2c5859b189534a636780ed020a3292693c15308e21b3a692c6d30c7a12c42484d238da611d42494bc397863132690c3af0a35347e2b485611895347601983a10d95346e36782ef1a3300ec0914bd78c661b8a60acc1517ae312a68bcc151895345664d8d0302e21232689c44d189d34462f985f9189d343e1c886ca9a1b195c32786d506561baa685c6e90c7a1a92684c02f00fe02aa683c6a50dd134161a286870dd5340e07b86d09a0315d42b9856d015633fe01d86de99fb0db43754cfb88ce04c46278c69189933e61b586ea99ef0c1c3684cf58db203642754cf389d61b62678c6730f1219c2677c64506321b4a676cb4516a9316e62d8a8099d7316c53f4ce998b629f2673cc5b14f5316662c896299cb31644b04ce398b2257a670cc5912b9337e62c895a99bb31644ac4c8b991623d2647cc8f11c1336e64788de99b3323c46e4cd7991e236a66acc8f11b1321e64388ba99a7321c45c4cd1990e22da667cc871169333664388b2991332244544ccb9912229a642cc851115332664288889903320442a4cc79902214a64ecc9d1071331664e883698f731ec4144cc398f6209a5b1cb63103133065b1881698fb31f44044c97992e1fda65fcc970fe9314e62987e4997b314c3f14c8399061eea65dcc830f7131e663c87a8997331e43d34cb7968e1e4a65ac6e70d1132ce373865899631b6c1074caf8dca059a603c5c30b8a301c3c38c4a995b006c3654cab88ea1204654c1850da9329e255863d0ce9329609686ce99471b9431f831c994312c464fc63d0cd932662258451189d2d7636f852d0a6e1b840fe821a98b729dc62d8a7898b3)) (q (ReplayFast.packedGroup 6 0x382271ccb2d1c7138de58c8e369cff2b8473f4ea995be39fa742ca8f1d093a9e5468e8498b729d462d4e9b94e6316a675ca7119d53a665378cea99d329b46744e7994d633a2673ca6919cd391e5338ce698db281c6364e9d940a31b263aca0318e931ce5008c7298e327fc6384c6f93fa31ba746c9df1d193a2e4ee8e8c9d1f276c7474e8993b23a3a748c9d71d2139de4ea8e909d3f274c74f4ea193a23a7a660ccc11d4135d64e68ea0998333044e74e93936e3a4a6bfc9b51d253a564d98e949afb26c474a4e97935e3a5a724c9ad1d2d3a964d58ea49a6f34dc7244ea3934e3922660ccc11d4534de4d48cc19982262a6b8c98f198333044bc4d6f998225f262cc95318b133964a88ce49c8b253c6724ce3929a338a66fc94b19c533864a48ce09d073a0c66f4e4b928a337a660ccc11c953a0e4a38cc1998224b2740c931198333044894d73922e330666088fa9af723fc660ccc111d1335e66088ec99b7232c66d4cd99192336271fce3f19ad33564628cd69983330466a4e3f9982231a669c8a519a539f64518cd299a322846684ccf913e334271ece3d199d333644d8cce998333046664e3d913a3306660887e98ff33044414c81990231fa663ccc718fd330666088649cf721a4660ccc11099382666088509907320c7044ced968233b270dcb4319d932ee3c78cba98ef1e4465d4e379c6e31dc70d4e7f9cfe39ea720ce411c7939fe73f8e7c9c83390471f4e7f9cfe35ea720ce411ae539fe5728e7e9c832b8c7204e859d0a3a02743ce871d05390e7218e449d0b3a146b74e879d0e35c2721ce431a6d3a167428ab29d0f3a1c5584e439c862aba742ce851af93a1e7438d7e9c87390c6ba4e85952a3a12743ca931d0d390e5488e429d1b3a3473b4e8f9d1e3a22748ce911d153a7e74f8e9c9d433a847234ea3934a3a8a62ccc591cf133966728e9899c7338c74d4ce199c23a9a66fccdf1d51392e725894319b933564618cd4999b22646664c7d98fa3272660ccc1198931f663e8c7a998333046614c7d98fa2d8a660ccc1100e32fc3e68cbc997732ec65b87a49ba3374471d4f1584ea15c436f4cef8c7e33bc3744e4d9c9a1b32736c7231cd934c669886e29e2706ec3684e1198c23842735c3d31cd5357e6af86e29e23134c36c4dbd9bda36f2787c1c10db13c3664883b296bb14bc5ae4ba997521b32658cbbb1961361e6c38cac978f2f1c3754f0b98ca0a22784c17d0da93c1e31b86e29e0b132c36b4f03843a1b7a780c41b0d993bfe00c86ca9dfb00543654efb82561b3a77cc1290d9d3bde09186ce9deb124c3694ef389221b4a778c4170d993bbe34e86e89ddb317c21b4eeb98ba0f12774cc690bd13b9e28886de98af315c0664ee586d21baa771c3650dd53b861b786ea9dbf145436f4edd98ce176a76dc69f0dd13b660ba86d2996734346594c5598aa019276bc1f70db13b560a486d09da711843674ed188be1b3a767c45d0d9d3b3620c86cc9d9710543664ec9891e1b4a763c48d0da53b1606486cc9d8708cc3704ec198c2095a75fc2350dc13af600986ca9d7731541db4eb98a1e1b7a75bc5130dbd30e628686de988f311c61c4eb5884e106a67dc13719f53ace0ae84850da934166e88d050dad3ac637486b70c7a1a72757c08901223122756cc610a952eae0e581d10dae19f43754ba7974e2eac6fb4bef8dc614bc3008630987330e45f74e4f882a375c6018c1f1c9d3aae23a8dc49907320c3e74e4b9c9625a2754ce4b12d53a9e725896c9c9339244df4ea59c922702751ce4913793a864f089e29d3f27844f24e479c8e27ba74ece4713e1390e7218a9a9c8b39145614e419c822baa71fce3f15f538f671e8b029d37392c4b74e999c9625c274bce4913853a5672489c49d2739244e34e9193c2279a747c9e113d13a364f089ea9d17391c4f94e899c8e27d2743ce4315393a167218a9e9d0739145624e819c8a2b1a73fce4115d939f671f8afc9cf738f45824e799c9625ca73bce4713ed38e671c8b32991f323c4794e1b9c362c8a71bce371651322e645890c9ceb1b4c5ed848d07c6312a739c30b061a3132738c03b007a1432736c6cf013a39b2737c6cf016a39b60bb812c9cd7326c1ed80ab1cd300bc3654e67887a1b2a732c4430876313a731c5ff0dc5398603b80aa97cf1b3c22f8be708b9357e2fe8d5e9cbf1b3c2fe8e5d88de117272dc6310dc52f6e369849317b6123272cc0f90d95395e648804f08321dcc20b4e559922015c20a4d918da612bc6c84e539872313a728c0851891393e5f08c4a9c9b171c20a8419184635725f7cbef189d332e689849c99131bac65cc3430dad389636984791c4931e603c80aa992b11d424a4c8787ee0ff46254c5383a6137436a4c978442089c3764ba997522ec40644c938da612543be848e98ff31fc4354c8b9916323e6478c931902327463d8b6318fa325c6298c830f9e1f2464388cd117e331c04e88489927324c6428c87119a32544354c93990e233c66988cd1926228a63fcc7f179e331c4364c7f98fe320c3e78c53192e31f45b18c7b193a2f3c4274c83990631e465b87910f1e32e43d086f90f45321e6438c89199221f443d8ccb112a1cbc44b4e4b8da2259469389669c9326e46a789ba9c8f391c36b8e490db2073c4f64e479c8e1bac26d89ec9c9337b44f64e479bd6) (q (ReplayFast.packedGroup 6 0x400e555857515593d0e3718b0919ee2c1a647cc8f1f8f23947e388e69a931f2c6a486df1e861b3c1d187c89a931f2c01f87c8991724246454cc99c7633227b0cf611a921b7a800cc1d18953ffe77d870b19493f6e7af8fdb0dad3ff60ac8c4c9fef056c7fb4ffb942a080c50b4ff997561b527fbc0891b7d3fd607d8f5185da3d427f9cb751b7d3fc63658fef83fa3af26e5cdcb0eaa3b0a7f6c42b0b8533de67b86170dd13d3633a87830ce5314e6f58c52985b30b47a64feb9ee202d436f8d1d0a5e30e27f4c32319513f9e0ac8ed89a1f11fc7794fd185d63f425efcbdf1a1d2f667658bd91d993f9676487771de53f8e7398cfc9f071b5415a82b31f053eae1498faa9fc328943ab8a229fbf28541058a169b231b4c31e8d909fbb21f41ff887a9fb724ac67d89289fb32b245658fd7856a0acc6244fd59092024c4254e159c2a1b8a767c0391d9d32ee5278759149931de63b83831975352650a84f5142d3b762fb84f31db93c0e78187551a913f4e5278a4d045a088c3764fd185ce31327e1c03b1f853f3e1928dbe993323e464c88f69f9b289410a8a229f0b14dc2978f850dbd3f2e3748bab1bf93eb67d686e8988f311c7824fc998ee0e1465d4fc79b321b425c3cb870dd92ef65de8bc918993ed64c88fb49f8b0e7c68e86df1f8709e40554fc185220a6c6244fbf887e10e46274ecf84823152733c6cf1a3a00c47338ece9f7b293c1158a4c9f773abc0584fb990920fa44254fb78d9a3dfc6d84fb59d4a3a827d9c6d51d5e36fc7d8c32918913ebe0a786d09f5b19f46fe4fab85163122791cc6f1486297474c8e83147e29647914fa98bd6194c33a4fa78cda1e0433b4e2f81f238ba756c4f11d593e9601d8d4701553e8e024804d0dd93e8656485af15953e7e339877b0ced3e76325867698a7314c3754f8988aa3e227cdc02b015a3e665ad8ca49f033e043744f979cc63bea62bc2b118ad3e56527822914993e4e64880571de13e461e583dd18953e3e3708f7b1f0a1d546e54cb7945e290452e8e99151632dc7548adb193a2a2473c8a5714b2293c5268a3d045228a46248a250432288a68bcc231a2d3e365648acb054a0aa46244f8b80763cbc77b4f8988a6313a7c3c5290ada170a7c2c6e11d86376c0fc8f7a9f073124757815b1b7d3e0633e8dfc9eff157c2b38c869efb05740ab8f049d770eb475d4f7b811a022c64b8eae9ef32c447398b0e9eef0f6c3654f758d9a312c64383cb1bad3dce2b68df89ee302c438380b49edf321c6d84f6d8abe19bc60985c89ed71b4c36685670abe312c6ae8ef317c23c027b4c40107f2312a7b3c6cf1da61da47684f658d9600c40fe80531a5d344e30786131a253d8e6628e389ec328540ff8a169ebf24ac09989289ebb07f40298ebc9eb734e46fe4f598da611dc21c8ef49eaf308c6254f559a4e1b426eeccab1bba1b5a7a9c0f501d2374c7978d949ea307ec6b14f4f88ce11946274d999b3204043694f4d985e19b27a5c3d11d953cfe2fe8f3e9b7b37146de8deb0dd538a637e80fd1c513d260f98cf29e8f1b346438dd69e8b1b346438da89e871f2401e87ca9e8325d471089769b3f2c446cf8b0e9e7f398c2fd8f3b00761b7a79ec8f9022223da79dcef70e723be279cc0f101ee03cc76383d70d95376643e80b910f52df65be8dd89a2f2f7468b4f379ba6362279ac4ed18713cce36f85f10cde30ec75c4c338cda30cc3394f318aee36ba797c2ed05d23132796cb110c3e2c3a795c2091ac538d629586e09c2f385c71a8c4c96cb2d9400786ec972b2e546244f2987ca312a793ca4f0a2e2932792ca33145e32fc5228a4114b6295c74c8f239cf22a2c5448cb7193a2b6c7544c89899a135c6444f1d9e3a1b3a790c33f068e3c7e37584d30dad3c766e981951df531f63678ef90e7a329271ec0350d9538fe69386cf1ad21c2c77d4d7b8b8a304c6034e81947629526b9ca3b14a13a0e50c8a2698df28645154cc1998231ba6bacd7518dd3a8e4c68ea29c97392c4bd4d6f922a24ba6b8c915126934de47588fc99ab23ac4814ccd999a3352660ccc11a6e35c46b78e831ae63a02692cd250da535ce6b98cd799ae35ea726cc0b1c99335e66b8e3f18fe38f2641cc8318f9331e6418cc69903320c6404e3b990638ea660cc83198134de6418d369ae3320c6b84d6f990635ba741cc831d053a066418e809ae7320c6b94d7b990635ea66bcc8319ad38fe6418e3e9c7b320c71e4e099906382273dcc831cf531fe6418c7e9e3716dc2da4f198b6e0ed278bc68d0d153216187813a990332046424e3b99022212663ccc71c75382670488809cf739ec4404c7d98fa220271dcc7d110d31fe63e8c7e9c7338e459c4e37962a38da662cb131c6d39fe73f8b0c9d533aa45864e859d0a3312753cea7198932de7428ad2997b3a9c5694c5b94c2316a74dca611d3532fe52f8e9a96c728d45244e8d946a292a636cc6d14413a7674e8a209d273a4c7464e8b9d263a2a6bfcd7f1d15330e4c2899c9cfb26144cf4c59927e3162645cc8b124d334e6458924999333246694c85990a39f2704ce0910cd31f663e88669cf731f473d4c7b96762cfa65dc7a1197531de3d08c7699bb1e8c63b4e419c822c2a743ce8719b933167438ad4993b3a1c5674e439c862b3266ece4315a131f663e884e990331f46404e0998fa) (ReplayFast.packedGroup 6 0xd484a50ad805e02aa67ac0d519e942ae1ed802f0d953dde648805700a61b347bb903ea15318442c986a6a01f12cc369843d201d4066648805720323b2a853c4a50caa19ba827c277209d423e1368ec09b971d1476c4f63833a3402796c03b015d38d62fd8e3498f71bac63d8f2d1ec52f163708bc5179a372a71accf71c6935666ac908f0d9942962c69008a13b324484e50a3899a1b52850c6bf19e5427e7aa814f19e542766ac80c71d95426e51c8fe1146d426626986d6a12f071c368509585de3bda849d093010a01d47578d3f01593c7e1a083491e3d424e05580b5011234fa5b9c6d51d5e41147b88b731b7d36362b68d8d0dbe00ec0564b758bf6396a71ace351cb52e8605a8ba116e933de67b86e29c6f1b346ac90089f0b14b47c24e419c8238da647cc8f1245404664789209903320480850918b4e16a4377508f8b320a84374508d81b21b3421480df0db13d4e7a986ce9c5338a43674f8b9f161b3a71fc46f1c7d393e72786cc992b32543694da1805e368283dd07b0d992eee5dd86cca09b41343694c8d991a1ba2733c03b1ccd3f161cd8fc4a0c302148304cdb99de336a818cd4f20613ffe7ff86ce9e773cec3674fc99f921b2a845c6c10dc5422630a8eeea10f28942828a22a0b728f451f905b14714216595863d166e38e2841c28d052a3aba840c4d320cd368668e803b1b421b7a690c6150a563482606cc0f0ce93ade75b8c0d187137960c78de4a0ff3b943a68ee0a0fb41f436c4d2d8b4a34b283ec46f095233ca83dc3db075e3b2a658c0f30d9538ce7ef8e330dc12eee21183d31d95349e35e86e2a0df1a0c6ae4f15884e16542e14fa78d9e00ec08782e91aad346636780f11a3141c67d18ed4a0f31b8c83c86d704e61b7c13b90711f4e33bc35b8f15057a0b0c16482cb1b5e41bc8398d270d9d41be35b906f0db1349e67786df1b5e11642fd86771a1a353c29786d11a4e12ac27486d301e20d740e286cd0b2e3e042e68eef1bfa304c67b86151ba21b847708bbb1922014c6bc86ca97773b546ed8bc9177632c46e9802f194941e613986df04ee1b4467786b71e2a1b8c6d790790956381a83cc1ad0db13e9e67786b71e2a1b5413b82731f4e1b7c2fd86e2a0ef133436c50759c862b72838c6b720e141ce30184b30cd941c683886d904ee33bc1ae907309561b4c83a85970d9a0714368507584ee33bc1ae82730dbe3c5415e82cb1bfa41d48358676a0eb17ec371506b9a1a41aa839cf15057a0b2c3398cf320ba16fc8358dfca0e309cc36f827719de3c548378daf0dc541be677835d20de1d043684fcb9ba237f2837cd4f059a0b2c83786d30956128476b86d51f961b442cb81bf0d9941be0dd86d0a0db11f4627506b9ba21aa483350698db210ac25a8cf2a0cf1bac6f58cf8a0cb1b440298ed49c5f1b3c0ce8e2e9d6725d47598976a0c703ec18d82051ac52e860558ba10169418613883151d813cde79b86d4a0bf342c60e8eee9b7b36f4779504ba0961b3282ecd0d065e19ca82dca371fc23a0a82cc6eb055a077467c4ff385561bb25bbcb771fe5415e02b86d0a0ab33ac8178a8920a739e46748cbb14a54146328866ea09f0c8419e504d82b6062c76c504b8e5a3b12690c6e109da34825bacb7518913e6e7cd86cea0931ba42cb8dfea08f19dc3be866ea07f1b34213903ea08b3abc6a380aca087165c2e450418b2e1b3281fc5971d953a1665f8a5b1d322a2c52b8e7915123a145298e47150e3a1c73f8adb20272b7456b8d6d1c85384618a826b0526081c7084d5590fa355443d4cd999b2404a81ec20b0d9540be5458e85193a40ba81bd037144940ee1ea8c4aa0731b5406e8de4a06f1404511503588fa324a819c55f0ace312a818cc5309ce3b5a7b0cdd302b232a2718c4a11c613f7e7ef8f610d9540be56d8ea8a05b109c76b4f8991f23e2447b4e699cd23bda730c02f1cc134d61ae8d351bf940ae3288678a053165c21385c29e8325d44bb8f4109021b5a813c47d1de9409651284ff144538d61828e350dc5408e67783131ddd408626686d6a03f14dc371501d89ae1b5280dc4cd09a61b5419086ea9c270bf4709501987a21b3280bc0530d9540566958ecc9eaf14bc6bd4bc396fe2f0a6bccd790d9a3e447ba85911d952f667668bd91ead336e73183330cd937060188dc098b31b642598cf299af1ba419f82fb1b092fa65f484449a931ba43a18d849e471ba419f82fd1b09400e37484cd036e1b5a7a1cf4320063c8a792cf4320063c9265bd0031e8632da743d0031d0d3f1e7e38d4919ad334e6698c58990735246414cc79a92331a704cd491c1139ee6a48e7a98ff352463f4cd59f8e3352640cc8119b538ee6a48e3a9d4f400c7534e85a0063a1273fcf431cfd34de7e38d369d533d0c7544e419e86390265ed003197932768018c9c9c87400c7214cc19a923f1c66050139f8e23ba808cfc711e1323e647890aa01f18f4763500d860a1ba25eecbdd183e312a805c487098e37f27abc5c31816171c2b38f569a3b347401e86cea0131b346438f00a00f158c253865519e140162f586511bc52f0e5e48bc2999303a407a8c4c9ae732ec6b94c8d8b1a1a0c6ff4c8b8d9a165c7808d170b913ace0b08eb30dad334e6478cd31222243c64588f70e7623e2640cd491902225c44a8c8d199132ee5318cbb14c9)))) (q (q (ReplayFast.packedGroup 6 0xf3c1f18db31896172c60881c51d723bd42f6906ca24b06d43684edd8db2134c36b4c1d9e2e3bbc2098d07183a356436c8c9b17061b3c7e186df03561ba4371852f21821b8482b904b0dae1a0436881c5067202ac8568d1d0d961dbc1e78edd1ceb39d477a8db308fa313c891c5ed09f63ae278bc63d0dd132d626f8cb51e2e13827b8c1931ee202247d2512189ae1b6288fcd890e8e369a88ec17b015d446e680866ca2330f3c5ed8e2f0d952e860d590df005e09c45d04e698d9e36643b78e68a22f2de46244ec382b642da650ce4b1d4533467fd8ccf19a2225c678cfdd190539e673c90f69b6f333469b4fc383563f0a71ec1971f75437e0d590ac9e3b1b042fd852f1af6411a5c1cb83037e1b425c1cb830dc63c740e486d09e3b1b6478e83d70d96437c37080510eea0f641e48c9b0dd218f43688f310dbe38f46db8573085641a485c8cf10c5e35ea6dbc6e100a20a646db4e3d8dd218f467b814720be38f462586cf0ac617f46504b838d8e1b6278ecf1d18a63c746f686d89e3b3c7437481c90da130f62fd852f1af619e2850cdfd1842172278ec77507ae1b8c78e90a1037e1b42850c6cb0db21b44850846f0d9e03cc19d83371eaa11bc0178ef69e3b3c740df86d09e3b3c740e486d09e3b1b6437186b50c7a1dd436881c5036a1b5c78e86cf20fa11bc81385fd07de0fb433c8e5d1da210fc61e8c4f1eaf1a046e74f1d8eea1b8c36886d90d6a18f41eb86cb21be1b8402883c9193603cc71e86df0bf615dc33c8f1d08563d5a78ec6e30d6a326c1eb86cb21be1b8402887750da203cc71e86df0aee18f42fd86791a1a06d436b86d90532428483b852f1eaa11bc87886d5032a3c7415f8bc7005e43ca78ec6e10da23c7476a86d50d9643545c18ec29e3b1b5417f8b831e3931ee63d86e2a22b1b64364907ca22329943708bb71f7a3de488850a1a1421b62885c4d30db13c7617f83031e392f3637083030412376a5c1ce630d9e1b540ca8e3d0d9643cc01e8fd1023a30e4654820b17063bf286ac6d10dc20bfc86a4ec38dc23b0c6ed8bcd0412442a889c2091d79437e86f86e2a21f35bc6388e4b220a3a8c5178d75221d44468178cc4a21f291c886cc6f1486416c82aca5d18b64152633cc671899442e7148f1c9c8f391c881510998e643ea707c92b1e9e24a2850c42b21413ed68828ce118e2441c7da4ff3855a3fca7a1cd751e8631bc84d8a431c1d430637485932181365e3678d970d95330e67091069c531b3c0ca8e289983320c66650278872409a5d8cbad1762419a742cc712209365e0148c7d16ae32b25d5cbab039a365a6eccdd910f533666b88ce1220e26447528e9118e643ec817910518e23a7e7508e9f13923a8c7af8d6f1c953ac686d86de9c8314ac36f4e43897a3bd2829cc6f1486416c52b905314a643dc7238c9d22062b6c7218ad9162e390286fd0df0dd218542c98eb0a1db17f485c4e339c6643b282dce3320b53fee7fd8cd8a1a343447424f439c6643447a14cb7a1a232da7e3cffb1f8d33367fd8ccc98db38cc6364e839c663a0a753d0d11d4d31be7198c6e997b434465e4f419e823fec6604e9d9c663a72725cf411c95334e6698f41198539f67a08cd31cf9441e7a0897ea20b38cc50d5103a1a22a1a647cc8f127532066408906a203323c49e50ff9e82260287ecf41130543ee7198a1ca1f338cc50f50f7a1a22a2287ad0d115153816640890498f72c5c63d50e9948228a4707ca5d1c1d438e6cc8ef49bb321f46ec90e29843308487450c381e63bda792c5c7181630846254b6596ca39ca728c0751ca143ae369863d094243aa817d0d1146628bc5238a5b1d32316c8178f251512426c86150738ada41ca72ece5d0d9d2df66cc8dd316fa1b3c2378ed29b3b43146ce4fdf8ada19da759c56d1b5d404656b8fa120a9383e51e9055a1a2415281ad0350da5415652c90549e073c0c36f4cd3991e25046694c8f9902323c4828e0f0daa404479e890e9c1f320464789052022383c4884f419e823acc3694e339c661b7c7ef8e050dc143ce79d8d291fa143c626986d8a1df116c01e8f3a990332047fdc8c1211a22fa702ce051ff61b2a7aecf5d0d9543b68688a33148a3a6c3698f41130e3c9452d8a1b1d3231c48178ea115123a9473c899114ae25fc5208ce1145a24cc512892b125230ec7a750eb88f23bca874cc131895439e37486811bfd43965648d2d1595438e20186d69fc328cc5228a47146e3f8451650e1932a392286fc1c90da1384670886e0a1af1ba4371852b0c2a386486b8f06a1bb191c2218edca1b71b8c29590d98c2a396a86bcdd11fc73f8c37550d59d862f3476a503d89ea40f2869c1b10da54346542901f15052e566dd8b949ec30bac36a8f611fa13eb60e081ad1f5a1b5a5cecb9d1d5e02b2864c2ef2191433e27d8c4ea193432437150cd8d6e172a865c6cf1dee1b8c17790c98a5e1b7a6cccd990da131067778c411bf9431e36c907709aa32a2858c43d079e42c26b1cfd10622358a849c18d212543162fd85fd0dbe00ec36750c3945239e45218a569b1715c46c550c18dd21afc77750bf837e1b4271ece3d1fe142f629685c2a17715b436f50b9a11615cc33650b78daa356c3a68da6a16b423406e8cf29e9342347aa8f48a1671b3c6e98ffea16311fc24b50af8daa3abc6df50958d9e) (q (ReplayFast.packedGroup 6 0x24a27e6c6df14723f3487450ed896e43b27f0ca451fc228e274cce9921e931d663a90f898e739dc63990fb1ae2338488389911d4a3a846389105145e334c6bf8e9d14663a3466c9053198a35d45888b0f1d4618747258e0f1add415651e905498ef31dc3654e2986063fd25bac6e30a5e2dd2879cd2921e63f44714509581f242527f4c6d51ba63fa46264bcf95922b2c2d885ad0ddd3b764998edd221d32ee3678bb7197538267048bcf1cf532ee07590b29f9f02447e74f9d8bd63e7262dcfa500763dc40389044987f159461f4e9b9d36316c65d8a5aa05f1b84532902ea25732446ed4fa5971e2e4403d8fa49f733ee4625884907d6212a825c2c515ad3fee371852f1ff53ca61f38f28a0e718f47634d3d998a397e7bc8c5f1b3d30fe2c78eaca17f2d8c66c510f8dae27247078ea1221d3b7676e8ea49c7b14b47924ed39da62e0c36981c50da13d0e7a18cc4971b2e3471e4ed39da642fc0d986d2a17f3b4c85f8c3f081a06bc768907d0dc530fe76981af187e397c69e86d49cbf42fc7688e5f211a41f43714e5f8dc6397c37486d90c7a42fc2578ed11da6326c2fe907306760ce4058808901221ba431e91270dc23f048258f770da141ce23790729cbf06e47695073a0e619b436f8d8b1cbd3b4636286e29ecf1c3c7624ed38dae30fc36884d3037e1b62689c6151a261b847698f671da236643658d1d00a23fc273ad12d0da930fe61f8e75225530fe36286e2a25744ac3714d5f8abe1ba48198d3918471a0c6fe4e5f9cce44b27f7c0311fdd44ae89586d9037e1b42895c6d72256397c61190bf0966357a5f3ce5b17ae2f9c7688c3f0c26394a6afc6e9217e11bc67a8c9b03de17f42378d8b18b217042668d5f17ae1b5461f8613225a34745f38e531da144b689680aa98470724368512d8e4602ca72fc6d10392397c36881bf0db1397e374912b1cbe44b285ec59321793fde7fb86d49cbf42fc2378c9b06720cec2fe84b319ea02ac68e8e5f17ce308c89486d0984717f431e8e67087e19e436f852f1a6144a60e286d2a25b1ba485f86d1096617f464f81c50da544ae89581c90da144ae85f912b211a035436c846f18b144ae36b912b193644b40d18d00a25b326c36c84cd0daa064c680512b8dd21b5c37590bf193644ac1bc8fc303560ddc3b386d90dbe11bc30090db17de14bc3708cf70c26183c8148bd70da2015c89686d3095237b426686d5225230dc6278c5f204e10e423e8cef18121a5434785cb1822308c36590df005e03cc6f3826704e20cd46248fd71e562ea47394c2399360f3c7e28c4b08c6308c6234e3d84ce38f2894c6df1d7234741cf8cb1224944b60e286d0a2571ba485f85fd225644b431e91290da144b633684af037a1b4a895d0bf0bfa1ba436c84b3193e1b44894c1c50da535ee1128f0a9ff717b45eb4cb794ca3a6c7bc8cc50dc23f6465b4ccf999e3fea607cedf0ed63ae2817cf95205d449e374861521813466367819d1a3134de37185fb21b542fe85f86d3038a1b4265bd111196e313279acf350d9539ce7398ee29e6b00ec68e90c51e6a1b7a85fc6e30d8a42fa7d3c6cf03263e9a660ccc11a6d41b64998edd9986264288cc6d9095633ca60ecd4f034633ca650cca11ae9301673190c2a0af3dc436a4f1d8ada3c7285fd0bf03921b42861c6cf005e430a6cac6cf1b2a1cd46ab50bfa17e035436c84ab20ad417e18182ff1ba5449636f8eb9224a3b7a734ccc7199e3fec4808919126635c44958d370992333443e8c82987b1b3c6ca8ef701ea374a82bd0bf01ae035436c908d0dd21b8c3678cf50da2415c61e803b1cd2417c30a862b0c5a1b8464f8f17180a157c0e28bdb1a7230727adc6e91dea2f6c25e8f5aa0bf1b3c01d86d121821b8478b86d120be341c37491190dae1a040e28edca23306d43684e698d9e30f401d9057217e035484686d901ae1b8c3688cf51e921ba40d5827905de346473491191b2a3bd483691270c2a184c307862b0c4a18b473a86e10dae3c0c83b84bd08fa1b546fe8c4f022234e42818ee9181e35ea893c6d11a0e12f40da86d6a0db415c85f80d5211a1b6406b86e30da230f47a486cf03560bbc68c8e691dea00ec6ca911919ea1ba4297906d0c26183c31586251cea1b5c83b84bd08fa1b546fe8c4f0222161c69c84fb1b6635ec774506da17e1b3c06a86d90da23d240d58c3d20ae0bbc68c8e691dea341c25e81b50dad30f637190bf211a035c06a86d91e92415c61e86de9ceb06d43684c3d8d9e3acc0d583370ada39a488c8c3ca0af18f437450bf8dd242fc37186cf20ae185430786e10da239d425581bf0db139d636886e90c7a2e0c64d8eb30dbe00ec78b8e750dae07146918edd0daa31947b84e75836a1b4282bd0bf0dc6415c25586d9037e1b4282bc6e90c7a3bbc82f8d070d9e3acc36f803b0c7a3acc36f85930dc2104c6ac8c9b20ae412c36b86810da2071478b8edd97b63bd4819847d1a813c5e64d8d990ede3d7285fd0bf1e2e12ac36c51258ed640f475e4f17a17e3c5a60ecf251bf93c5e36786e30dd23c5c60e912519362e0c7e186df0a5e1b5c368860f0c2606ac76e8587038a0ce405590ad1a3a1b2c3b783cf1ce93b7636786e30dd23c5c60e91251dba1bac1bb8c9b17063f0c36f852f0dae1b443078613035637f43418339015642b468e86cb0ede) (ReplayFast.packedGroup 6 0x1b7c6c78e670aea43ec63c8bef015543ee76981f121f61b54896818d17df01dc80786caa2171b3c7558ed320a61b4465e910b0d9610f40e28ec6a2173aac367846f0d7a10ac885807717de02ac68e80310dbe14bc3008be697df15d413c80770da2013c65e8eab1da6414c0e28beea21707c40cb90fb0da93aae21590530da21af465e90b1038a07240da870f224e1b5c755910b1cc206ac3658f2b08fa11fc23a86d518460bbc7d28fc30076326c06280ad1d8e3fbc0a8814d028a3e3a611cf570dbe14bc86e8c23187e313c86785ed181d34560d58fc31a2a346a61fc3e3187d308e2de8c231b65433e86784fb1a71433e6fe8c410d06433a815c5eb2055442e75586d1085606d436b8cbd20a606fc0e290b10d7a1b3c23790fb0daa065c2fe910b0d9610f47638fc51cb9442e36790b10daa065c2fe80770156347401886df0a5e2f9a755c6d1036a1b5c8588eab2036442a871d0c30d953aae36881b509a61b5a885c6d1036a1b5c0df90fb22161b527f5cc17181d442e88590b10856099c138872b197a414c36881c9224e1b840da86d7038a109c6f68feb0d963cac755809917623aba795d053197a3cac6894feb805e01dc6f38bb11891442e85882790dbe10ac13382710e5615d465e90530da2072489386e1036a1b5c38781bf038a109c35e86cf1ca643ec30086cb22161b5467680771bda2ec47578feb1d56438a5d8cbb105223d9a7f5c6d50d963abc6248dbf1fd62de41058efc97df1b7c3678601204e3b1c6cc843f17dd414e31e8cbc982330446074d619b3203c470f4bef8d9e11bc35e86df0a5e2fbc6b08be717ae183c3708d1d20a6313a6e7c47d097a373c6a04f39832a067c79c50c18da2046c7e881351da9437e65e8c9b17061dbc86f86ca9a271b440e28ef4a1731b540c98fb29f9f1b540cb8fce9f8b326c7e24e618356398279cd1290da93fbe6cc843d1ded380621385cc9ccb30fc6258e65189e120c7644c0f981e1b7a867d0cf1895394e36784a9087a0e7c7294c438d7a14bc8144d0ba0364202858c6d1216206fc36c4e219c421b5a73acf3b0da942c68588cbd095639d464d863d00f23bcc35c8d0b0da142a629690a918863802858ce750da21b8c65e84ab193618f403c8ec71de62fac35c860f1a8207240da86d708fe357a73ac6d11cea06fc36c4e75997a18f473a90b121da1b8a858d0b1197a39d45c18fef0da21b3c255863d1e721ae485c86e2a16342c436f4fef838a1b42685ccbd039206d468584bd0dad39d635c86d11cea3fbc68990c11c36362c73a86d10d9e00ec82e80ab0daa068c0da90770dad386e65e84ab193e386c2fe86e29c37386c6898fef1cea1b4437186cf007632f42558c9f1cc618f435c8c330bea07240da8d0b0dae1a04627847d1dea366479d90a2975b1b3c0c98c3c9c3732f42558c9f1fde39d43688e1b0d9e17f43714e1b8d7232f4255863d0ce6386c0e486b9197a053c255909f0c7a3bbc685840f20d63d9c5d681b51ee21b5c87d86d49c371ae465e863d1ab207247774d13838a1b427f7ce751fde1b8c36786b9197a12ac31e8d130bfa386a7f7ce750d7232f43688fef1ce606fc0da86d720d21b8a739cfef0da239d435c81c9037e06d436b8e730dc53d667ac8d109fdf07143684e758dbe42c665e863d0d7212ac75986e2a17312ac31e842b217215cc876909f0076398c79f8ef70daa068c69250c1997a12ac31e81c9036a1c3c68590c10dae1b848138681216234446af866c9a271b3c65e84ab0bfa11bc6898e671ce942c65ed90b11b323fba82bcef31e2e3bd282ec03b225941a6255863d0c2a1b848348ba90aea327c82e862b2216353482b8bb11ecd41a6834862b21712ea601d912d0daa348c23a8ba89ce732f4255863d0c2a1b8414890570c5619b46808d5f0e0a11fc5ed8ba99e2e3bca795c76f1de5415e87d906920ad44a623a8ef29ca71b3c3008e5c9d63398c1778eb09f7706347dd4e7b8d8636ba829cc37224942fe63a90bea20b3314638ce391c39441e88586ea9a6f3d5469b4ced9a1a406c3374c7b98f633b270ece1d19d941fe6e8907e99c33a646394e1b9b1619b2633cc671e9d391672286d699db33b47688e1aa1ff24dc8804c819202320287ec19b0d8e1b62673ce8119cd43de83b86d49c8b3d3c09c4fcd947228cc5228e9b145e3f647e6511b9cc6446c672d0c51ded3cd60178f349d871b540448ec2a0b74344637cc6f20b5440e0ac90b69cff31347de90d0a0eb11bc62c511b8966446a7e6cfcd20e932f636981c50da1339e6748ea915b63a1c6b9ce471ae6339a7ebcfd718ba34b2873d0e7189d41d66248fd9205d3fbe7f786ca993b327472390751979446e2fe911a9d4f3a9c73f4cbd997a39fa754cea71d51339e6739102a20344046724c8f991e391287ad1011c893206640891e99ab320448e4e059c0a2472666cccd19a933ae67590f499d333a487b4ce599ca43f2722ce4521f9338e67190fe99bf337c87f5111976644425f3cbe70dc5349669286d8a1e706548794d5f8f0a357a7b0c73d1ec1358e5da8d629b1b15cc6c64e27a11a389a87dc4cd0db1425684a86ce99772ed465d5027a04e1b4a5f4cd9917d143e66cc84449a0733bc681511fa23e1b527b3cf670d99437630990dca1df3d54877507fa0fe1baa844c6e90b3e4222874c92b026e))) (q (ReplayFast.packedGroup 6 0x33bc1a88fca9e2b14b478a5011836241dc36b503b878e40ea80ad0150d9942965fc90a49c2341347088bc6a13f0ddc87886ea9a4f349c84f5015990e4052708cdf321ae38427adc46f1eb538367068cd6970f2e1c39b86d0970f2e1c3684fb59d5a321a5c3cb8706ee3ed274fcea11d3e272c6788db69f6b1bac0d884d30dad40be30a902f12823ed25c3cb8709661b3a5c3d023038e06c45c38d4f0cce129433584ab065a1b5480886eb193a05647e88ee1055e416437186e90d7a3aac36684272192173282cc6e91d56165c3664ee19bda2f1a64ec6eb0dc6437437086d50dd21af41758eab0d9a408c76c808500ea327408681050212046c82f8dd31be63b846e885971bf93b863758ee120b20c245de9070a02306c436b81c70dd219f48084c9d9bda32a27c6c0851d5d40460e386e91d561b3433386e30d7a165c6fe4b878dae09dc6a7901b06793486370859f1a412f7e5ef8dd69dbf1b7c7738edf072e2e1a83fcf8120fe37f26bbc6cd0b1a35da73cca571cf233ac8088a531f1a32727d1c2ad1f452e9e6e98bc3179633f2811c33120453e0e06d80d10dd93d2e36683af1e9534d66488ed499331b345fd8bff078e40227c4cf8919321b5479e86ce970f14946d25023a0461b440d884cd0dad408e6f690229f470aac7d15071a0e21b42811d023203e1d245c386eb0daa0c8418986e91d561b3418a8597084e1afc69a8dd119f20afc7c185c6a04705ac5c386eb0daa0c843a48dbf06261ba475586cd062a33bc37186bd21ba165c2138d3520461b446e88cf7036233e436b84c31b621b2c5d38eae970f134c36b81b10da1430636f8ca3181d2ec66f68bb0a1bb1ba475586cd0d7a4222815c77f19e53f865198fe09eb71af46794cf58dd233d43668f5b099a1b5c0d686d09eb71b3c251846f084e33ca5edcf650dbd406602986cb084640626cbc19320ba3cb47368ed89eaf1b7c2978c0ea17f3a7485f510b9b3219b466d84571ded40760cb901c9a7311bc3678dd3199235a2769ceab0dd207243684e718ada17ec2978e70a16f1b5404486d5189a374c85b505785de3652893ccef0e963b1a6e7c6df04d208fc0fc8daaa16f059485b4e478e963bca660ccc11add3aa652b8d6f1cf2392c7548ea315b635d47238e869b8f371c3654eab9d561b8a889c6cb01fa444a67aceab0dc5391e7238c6f14a52ec680d8cfc9d5732f42558eaa9af737cc1a68d7a9dc72f2c7715053840a3b02755c6d1038a1af475590530da22ec475986df19ea1b3c01d8eb30dbe32f40e48dcf224e415c3704cf588de33d25d8c6d10d7a32f47558f4920a62ec4769908d03ea41f4367870f1a7233ca5d8cbb10d7a32f4755908d01aa41f488580d3019e1c746f68f4920a61b440e481b50e1e030c89386d720ee43c480d8f570daa365c6cc8bdb1dea3d6c23e84bd17fa341c3098c4f206640aa6cbcf570356346c36f852f1b2e1dbc86e8ef51eb611f42af8c4f0bda13ec6074d978dc206ac36886cb1b2e00bc8618c7d21e634a482f810921aa2f1c8608b8697631b4435e8cbd1d563d24829908d01aa41f4885870f19ea34e60e481b5224e1b5c69c86e0a2171af475586cf08de33d2755d0530da21af465e8eab22162ec485886cf213e03c403c819d1ec6446c6c750b197621af4829910b1d661b7c8588eab197a11bc876907d0bfa01e40f88d8f1cce3f0a5d8c6bd20a6442c8588ed30da23bcc6e7ccbd039206d436b8dcf08fe357a7e1c5750155442e36881c50da21af47558cbd2216427c82981c9037e06d4387912720fa33cc36b86e11a723b4c65e86bd20a6442c3688eab213e072438781bf20fa33cc0da86d7224e1b8469c8b8319363f0c36f852f176237f425e8d1321be15d413b85c2976332f435e905322161b44755909f03921c3c0df907d19e606d436b91270dc234e45c18c9b1f861b7c29790770daa3d5c80d90f11bda06ac6ac85870b2e2ec47628b8d17422ddc62486cb04e23cac3b783cf21ba02ac23e8f5b1b66313c01e91229a733d5c0d58cbd1de63b1c5f584bd08fe36646838dfd1a72346c309862d0c56163c2af86df189e433c6078edf1d721b2c105803d00ee3af2885ceab0da21af465e86cf037e41f2755c6d11d5606d436b4eab9d563b4c21590530da21af465e910b1cc23acc36f803b1fe21b2c6d681c51de63b1c807847f08ea36646a186d51eaa064c62d8f3b18ca398c8198d8e9a873acc36f803b1da632f47798ec708fe11d46cc86d50326316c63290331b1e35047318d4318d6183c8548f571ba61b841ab8d3b83f634ea7f8d10b08561af48298e611d661b7c01d8eab1da61b4465e804f01e601dc0e491271eae1b847f88dad1a8215d47b18ba89cc3442c755842b20a61b4435e8cbd1cc21b2c87d8f391eaa34540e28cbd1da636b43688ef308fe07246114f39997a1af4368905308563aac8858e610d9643ec7698dad1e7237b488391271eae1b8402b8c7917de0bbc7d28fc31c1600ec68a80711de602b46ca8151029a120423a8fcf0daa3f0482f8f8e97df32f473086cb1d563b4c8298dad0d7a441c3688c2308fe07147794c798d7a15d413c86df0a5e43746278ffb0bda30dc607510786fe0dc488350fb997a3b4c21e90fa9cc3442c755842b0672398287dc1c51d8d442e7558ed30856414c35e8cbd0d9e11bc8858eb30bfa) (q (ReplayFast.packedGroup 6 0x3d663bd8f589fbf1b047ef50bd8d6a42f262dcc5b0dd12ec62698bb09fcf3f9c3694cf199e21b2a612cc250dd1427e1c0909ea25312ac8944ce1899e1b62879d0f30d9d358e5d98d62a05740ac36c4feb836e1b5a6e5cdcb0da5327e2558c9e9a1339a4684503f9d5640fa668ccc719a137665fe8dd89cd703747354e69a1fa066436c4e8b9a1a3fda759cd9902de3b1a633c13718cd3e2636690fb837e1b426e4cf690da606ec3684ba9805a02340564f699ed22ea41bc8b2b06ea2cd46e486cd06f643ec70e8e390d6a165c3688c4121121b8458b875303de079c0f181eb035a06ec4fd86d71f1219b47598d410bfa1b7c23e8beb0d9e3bd48558f169f1327244c38cd30d6a1b342cb8eef128231043098f89112a1b5c7ee8e3b199e320487a89991d163a7448086d11bfa42243708ad7095e12c425086cf1222218c36a89a312323f546be89391cd2320c7448cdf198636dc63a8995132239247528e771d3e44247428fe1146628bc7468fc314ba3fac64d83db07c20f3485580b50d964394044805301e633c46708e6f21713fae35a908914ca272473b91091fc228bc7e18a5d1d323a6c25089a3095e244436785971bfa1b5c34189871dde2504368861318821b8456b8feb200a366407a90351cbe42a46628c691d523322802c9c91cee442425086d5096212bc367861319ee2b5c35a9005219a36740848e6519cb398c6724e65939239dc88489110d9e19dc6868c131cca00ec7c5826f16e644441598ac89ccb343453289c91cee44247f08a2f1f86297474c89a30daa261c36b89410da21b8451b8e650d9600bc0298de720ca33c47ec8cb7222233846399113172a42e45278a4d173e1204657822d144605a482a8c85198a39146158d9e9b3b12bc36786b51b3a3ffc6528677005e304c713500589421b5425786cf0c261ad48024feb8d6a42245328e7722123f845178fc314ba3a6474d84a113461b5425789110d9e12c42cb8dfd0d06261c77789410da2184c67b8c410dc22b5c7f590351d9242a46cf900b090231a42f58cc51f2619dc7548d0d199232a4082905c9fd71b3c3098cf70d6a36647f5900598be2ed45db8105215242cc6ce8ca5200a19dc0178e279cca1b2a7f5cd9914ca39dc8848fe1145e3f0c52e8e991d3624444c389410da2165c3708ad7219a41740298e551f261b2c2dd843b1fd6367c7c58df99d52331282ec5971cee44248668fe1145e3f0c52e89110d9e261c4a086d10dc22b5c35a8ed520ba1b7c2fd8df91fbe304c73286cb005e379c7138cf11fb23382732c6df1cca30ec7ab505d8d9e417401d8f8b015a2f148888b7117323f62866cad715964334888852f1f161b7a7b4cba906f22cac1ba8b351b921b341bd90fb1c3a38e435a859718823bbc3098f8912821b446fe908914ca1b8456b8b17112a15d42b9856d0ace157c43186df14723da471d8ccf1202320487a8e7d03de079c0f181eb035a06ec4fd86d71392261c6af86831efe266423f83cd21d6368c7c98e8b1de6324c36a89a30b723b3c2578d991faa35f456586cf12223cac7ff8f9b19063a246c6803b123233040848db701163cec7e982ed217e34f287dc6b50b2e1aac6fe4fdf8bf63f7a754d0e91f7a3aa25f5cec717d63bca5d4cba90dae06b43684ba98dd61ad46e486cd0b2e0d6c7c04dc9837e1b426eccdd91ed21b32800ce8f217d2e0e1e98b829807013c02986cd21121b82683cd071dde300c8004b8397061b32854c60f21512f862c68f010d4e2f846e450a98c26313a85ec4250ae642f262dc6390c26341a7adcf5b0db1363e6c786d898cf04c46334d439922014c80a86e0a01f06c43694dad8d7a1b8a7f8c6d3023a42ac6558ef2992b32546a2c3db0da5370e6e18d44a257375c6d4912aa0531afc8144f419aea3d047ee89ca97bf33bc31e8d849f23162c3658d2b1f222f7a5ecc6cd0b2a2f6287bc6d30d9e00bc85680f9015e03746e58ed90dae39b487b4e618d721ba2810c15902be408436a50d58d9e43546e98ca4a19f130c6d851238da6423467786631e923d6c36886cf01e2365a6d9c63d21b93cae7ff892916fe3e2c874d0e90da13b764e486d71c1e323c4cc8d7d1d1231d46698d7f1d3a28cc74686cf12223cf448c8db71db93da643e8f6910f52dde31d859d1bf93ed682a8cc49d5b15a47564feb8dbe17ec1fb83fd1a3e378c7f58fb4a183347c8604fb59f223ed2761c6d51f7a3e546e98ec299c31b845328f9519c141b6068808b015933c610380811d793d7e6638ccf120224644998d711ebe36dc67886d69d2339dc74889c91d4a3d7c8365055946228a4522905498ab00dc06d8151009a090c62a4ba182f604640574b8d83ae07647e94ec581023b0286fc6e1052608fc0fc8dda9a271cfc76a4fc39486290484d8a28a20b2c5c63d8e5f0d5e4412733c5911ccd32d60db86d09bbf02246ef4c25852e1d3c6c24be397c630942618cb49fcf03bc7f350d98dc614b486c4e678aca37e2814ceab20521b32761cec3189141067559040a1db1ba42cb8fad0da1363e25a8d5299630ebc65886d0a2371b0437150b183761b6282cc3411dc30a3c6c24c9d8d9a312c2c49008998338ec6678cd5126e337c48089191266330c4cb8e491d2e26844c98e4b1faa330287ed0fd193a0674367819b1a9e1b8c2378cf2993b3b4c21386cc9f97) (ReplayFast.packedGroup 6 0x17ec2f586df007606dc0e386d7099a40d436a8c4f18d62eb269aced30c7a3aca72bced3096a354c0e086d0a12f3b4c25a8d271706108c84b86cf03561b4472b8e470622340c65581b70dad32ae7558ded0da21334269901b195612ec36a8dd3174e375c17e8d349caf3b4c72b86d1096a354c84b86cf03561b8c6938f91099a134c80d86d50dd63cdc19e904f015244446f38fed187a35647914f379d563b4c26986eb203613346f686d103562e0c25a842305d60b9c79b8bb705fa3c845d88bbd1b1e3b54648909d1d963c8c34c8eb29b1f358408b8caa9e6f1b5469c809f1e6d3e4636881b70dad3ade7698eab0d961b7c1d7907b09da14ac75b8f909caf070436850999ab2335a84bced30dc6108c83e81c10da1349e7698f5503d2354a7b7c6cf007632247908f530da92f667558bd89cd73b4c0d182771cd54156363866c997b3b4c75585950a5a39325ecc52d17b1429e2b090a6a25306dc0e39128a17b14bc3715129a2521b5a6e1c2771b8536ce6d986e8a1671b3c63e8d9505ce33225dad0230679350675588949da71b34755ceab1da61ba27c5c03b1ea73d4c7c54c2783263cb27f6c5731fd9369e7108da69da7070c76986d8985330a461386411a813e2e7c58bb5216543ee29885231b493aae3688eab037e1b62691c49f1a45322e0178cf0982b1b348218c151915396672c86d921f61b8a72cc63d0da606ec3684e419c821b8a7a5c1bb0db1390687d86d90c7a1b4c0dd86d0a1f743ec366859f0c7a1b4c31d878d19de39047a58e592179390631e86d31c821b440788cbc9c831b4487d86cd0cc63c5425286d50cbe12cc30a859f0c7a1b4c3c68cef0362071c36b8e191c82326c82a86cb098636c282ac6d301e239a401790551eaa436282ad0551db1390687d86cd0b3e130c7804cbd99de1e3431e863b217a1b4c36881b103761b5c83b8cbd0da942f636886d31cd243ec25a86cd217a167c7a586cb1c823dbc36b900719363b6430a8d27212e071c0dd90991cae32346c78e651eb61bac81d90210daa37b40178d2f1c5e35a45dc8e6302f23d8c1bb82ef21ae1b7a7b1ce630cde304c69250078c2a1b342cf90971e013dbe3698e6900fe372a720d0fb0d9a167c3698e410dae06c43684e418ac60fc48044cbda1f61b3465e8f7f1c821b7c31d90fb0d9a167c65e8f6f0aea18f4369878d1b52401c64d8f6303da448a720c63b21f61b342cf8cbd1ede1e342b08f87190e401a7b7c6cd007600bc36f86cb0ac23dba65eccbd0076390479a4cbda1f61b3478a8cbd200f43ec366859f0c7a1b4c7348cef1b5236c464d86cb0da23b6469381bb1eb6415687b87271cdd34962968e00997b18f43c68cbca12f425c6924cbd997a1b3430a90551a4b130c70c4f638d9a3d8c78a5055a12e1b4a75dc53307323aea80cc94119bd439e85490e69f6b2c5c3718c2b206e367c7da50c187ee0ff48608c8697c702bc39380b49e9b3d3433a86df1cc617f468c4e259be60d347854eb3a0823acc35e84b51c4a354c2118ded0d7a3aac0d681bb03821b5c36990cd18823ebc26784d317062f8c7804eb38d7a12d47128d53099a06b436b4e25a0823892687cd0f0da5389625a846f0d9e364c7aa86bd1c4a1b5c75990dd1dde1b8467b90191a253ace35e8eab1d65389635e8eab1c4a3ace7aa84b5212e1b4c5c18eb31de5389671284b508de1b3c6c98f5508461af475590dd219a3bbc7c08faf0dc233dc316862b0dd61a0c80c8ed520aa2e0c2618f00a0ab108c64c84b50da606ec73284c30daa3c0464d83d520763c9460683772046413c5d88fe720a9389623786cf032612d423786cf1cd21b4c5c18ef317d6108c35e8eab0daa38940d181ab1a4a3ea4803856b21522f846254eb3970612d4759842317763c0464890ed1bfa3bbc2638cf7172943b60db84bb0dad32160e381bb21ba1b627b4cef71782329288fc03b012e1b7c88f8d0d1fbd3ff60179112977f1b546e98f371ab62efc7fe4f418d9a165c645863b1d593f967f286d29e2b1b2478a4b9197222e4c03a8fba98ff31fc6db8d6f1c963a8c7a04faf8dd23b6c3c58dfca06306ec83b4c959b3203cc0788c950d953e2625786cf09561b647c486150da21b84818908d01ba165c7b986df00763ebc64d83db0d9603cc7ae4faf89561b6425786d10d9e3ebc6a78f6919ee184c30786150dc240c464281ad0dae3e2406e8597038237f434190ed216242347b986df0076128436a90fb1caa3c042638f7f1926410c2e18d99219618a46ce8ef71daa19dc1768d0d174d321625581e10db140c625784ab0db21b3c7d78f6920613036606866c9b5f347c6d7505597923f42657c6d11eaa1cfc8324b9f8da618f465384991de936467558d910d9941ce83986d2972b3b5439f86d69c8f33bc7234cb78da213046eb8da919221b8476a8f5119f538862408e20a22309e48884de78aea379a7b1c6cd1ec6109c7bf8c9b1e01351e6a391109bcf3aac366827904ee310c36f4c1b8b86306c2e250fba1f63aac36c4fc3945e3f0a85dc03b21763cd2888c52f0dbd41fe83f86e896ef2ddc3744b7389a61b62894d1290da5399626686d89bb32fe46ec50cd8dd237446fe50058dd2165c7774eb59d561b342cb8eb49b2f365c367510b99de442a761ce691d85350e0278d42a20b44143714ba18e722e8285cc1b10da1))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c2cb86b11f593b8e0158b5b0159390601790c90dc62d768888b5c9ff73d5430e8ffa9aa7066c693d0fd0db140464a08cc2a1a737243714f319e621b4c86986e9038e1b42869ced321a612d421190111eb61b8a64cd01f2051404679886d303761b42869c6d116e715cc7698eab1e621b4c0dd81b10dae2dcc25a84231bda434c80886d5038e1ba464c8d270d9e03c47348d531cc619b43378ced1c8218ec7fb86e11dc60f4460c8d1d0b2e40fc75a8ca5219e40241c48387097613040888dff0ca23bb485486e29dc71bac36780f11cd21b2c03f802f1a52014c6528f6919e2444c82f8df3189a41945de8ee298333b4c75586cf21a6108c79886d3038e1ba425a8d531cc619b472086e10c7618e40dd81b10dae33b43378cdb1bda404436a8d2701e239a41f98725183236246df8f47201238dc5ee8bc120be32443488f7d1daa32dc67d8c6717723ccc80f912a9aa73b4c79886d3037606c436b84b50846354c80886d5038e349c36780f121de346471786df0d960f441f98eab1da60f4425a84231aa62fc437485971d6a433c1fe8b771e52345c87d85cc99333b4c75584b51a4e1b3c79886d301e2108c2b981c7037606c480886e91aa61b5c36a8c9921de346471786df0d960f447a083f299333aac76986e90b2e108c64c90d30ae640a482184b51cc619b4337863b184237fc31686e2a1a73cc436990d30dd2071c36850d38da2434c25a8d271e623b4c36786d301e239a468d86df0ade310c37150d39da612d46938f310da6408c3678e6921a6326c1e886cb005e03e484a8e2f18fa372c76c86df1cc60bac5c086d10dae3f440dd8d651d66427c5b986d50dd637b480d8e10a1a71b4479890d30dae427c79886d30d9e2f0c36a90d30dae09dc7349097013e406c6b5811d1769425e7698eab096a349c79886d30dc61b3c86986d701e239a42118ef718fa0bac0868dd30212425c5b98ded20361bac5e38ba7200e0ab415586e120be41c284bc1bb0da52f0e36990b90dae06ec83b4eb38da603c47348dcb037641dc36b4f319e621ba431e8eb297971b4476a8d1317962f0c5d886d69d671b447698f310dd23acc3714e4f9d563bcc7638e4f1a6b32446cc8d129f233e443674f318ae63aac76984230dc61b440e0907d0d9e12d46a9847308da3cc46938b831a6a18bc84b85c51fda306c2c881b70dae133436a8f3f1ac203cc876847f0d96375c6258bad0756424284bc3730dd62dcc0db86d69a6b1b440e08f311a6a0dcc3758b73036e1b5a69ac6d1036e1b5c2688ed31d56350436881c113f2108c25a8b831a4e1b8c83e86cf1a6a425c3758f3106e219b432181b713921b5c26689a3038e261c4a089111fba38ec6678cd521ea26646be8e8918ea334c6bf8e9d0daa3cf44808919127240644ca8e491cee44245198e8d1fc20d6459b8e1d165638e43378c291e2a29943708ad71aa611cc2368b1719b21b2c0178d81179a32746438f47180211fc70f8bd3125624cc66189911d4a3a847428fc314ba3a645f68cdd1dd638247948db71ade392c7518d7518de2f3c5ea8a4f18e643445648cc506c62c3a5e7ced31a823f7471d8ccf19aa43d44cc8d7d1d1231d449c9019132a392456b86ef179e149c5fa8c7297db2fb45e88f0d21f12f3636786d101e6304c2e2901f03262f3486a4cd99da635044c389111fba38ec6678cd521ea26646be8e8918ea334c6bf8e9d0d9e3cf44808919127240644ca8e491cee44245198e8d15ae2e0c66c8bff1826306460b90e50b8a0fcc7ab86270a5e064c01e8b1114723d4c6628fbd1c6533667558ed31a82261c7ee8e3b199e33544808919127240644ca8e4915ae2e0c6bc8c9d0756300423f8e1f08760e341c48d9f18ee0fcc6628e091e5236dc3778bcf19b2149c5faca4f17ea171284bc6d103822dcc0db86d6975b0e5479483f29e633b4c37184231e323cc436b81b70da13c6683e81c10da13cc67698f311e322eb46cc90970dc612d46938b8308461b3c7ff86d1038234d43a190771e2237b47b786d5020a15cc01d910b1e7e33b477b8d4919fa3cbc84e8bc91da93cc63688ed31d5612d484b86df0aee1b8c2fd866f1a1a3cc43218f191706108c0e081b720fa1b5c6f686cf099a134c36a86eb1b0a35641a98e371bf6420460c828d052a0adc15c8df307e63abc6dd803d016d361676984b5084607040db86d709a61bac26686d50dc641f43678ded1aa611cc2368743212e1b7c2bb85fb0cde343479886430c7a19045d6848919de3c646cc8d27170636147918d051e3e3d3c6438c631946304c60c8edf07e6142401e90ef073a171465286cb1ba637545dc8d83211e445c8574f4f9d561b5c6cc8da91bae3c146488ed51e9e30ec5e9838907163b9a78cced30dc6108c0f2907d0da21b3c0db86d7099a064c36a4be99e0a2f4e5e98be91e1b3c3478c8446975b12d45c186d1175a071c7634bad8da212d45c18bad038e387a5d6ceab1da62e0c2118bad0dc236a487686d0975b3b4c7558bad1cae1b4418286e31a6a12d4211846f0d9e2e0c8938d27036e071c36b8e1f099a134c25d86d50dd63c0482c8d591e46361482986df1f23064c7b750539d563b4c2118b8309763c046ac84cd0daa38846f684b50aee33b40c98ddd1b8a42bc6e9809b0142414a5d6ce570da2190437184b508de1b3c5c18d271cc6) (ReplayFast.packedGroup 6 0x32d408e90031a921b5c6b586d51e3e3abc85e8c6121813bee367802f0d9636b436990ab1a3a12ac5ee8dd10356346c3a181c11bda32446898ed50dae1334788901b19561b547798e1f174e1984332838b1df6432461c4d639b5a1b4c2558bdd1ba21b3c0d58d1b0dbe3fcc370874305d6358c77b903d1ce1444636f8dad0da612ac0e08bdd19e611cc5f88dd7036e1b5c80d8e4d067a3bcc88890c50c8643027f9c6cf035636b436984ab17ba37447f982eb01ea430c77b8d1b1a3a431475b4ff38d9e06ac3a181c11b5a1b4c2558bdd1bda37446998ff321663c847f584cd1e22406c3758ddd06e22ec45e4909d2156351463e509d9c8e35846a4909d1da93fce3a181c11b5a1b4c2558bdd1ba234cc6d08f211fd6133478886d50dd6043408483711a163fcc6d484bb1c8e35846a4909d17953fce6d686d3095637446058d450d962f2c648804700963fcc65e4da18382374c36a9077036e1b5a859c6cf035642cc68e90ab005e00ec6d08eb71b323e5a699cd330d261a6c34b8cf70da207046a9835d06aa0d6c0db86d71dea1b5437186150dc22f746f381971b5a1b4c2558cf31e223d6c6f6901b1a162ec437586cf067a364c17582e705de3fc436f8c7d1a723dcc5c2810d1f462f2a77ad0770dad37a60cb8e2d015d34ce3688d33036e1b5a699cd331b5a1b4c2558de91dea1afc25e90ef0d4d43ce25d8f009bd336b431e86d29a672f746998c911bd21afc6cc86d10382354c6d686d309563c4483b8ded20361bac36a8371032e43bc3718de71eb618f436786a706ba0d7c1aa90cf067a3b545d886cb1fe22f248794d338d7e36b43698d3317ba3c643714d339a6637a46cc86d11aa61b3c0d58e2f1e0e1b2c861802f20ca0d541ad82eb18fa2dfc5de8bb09e0f36b43698c0b207d393625d8dd69c5f354c35f8d990d9e06ac68d86df0dc238bc6f486d11b5a1b4c3718d210a561b2c72690c3005e0df473182e705d63c1c6f78c4d1bda406c2698f211fc537be6948dee9a6737a435f8d990da2354c18282fd06021b8c3708e2f1a661b3c0d58d1b0dbe34843658e35218600bc1738d391bdd37a636881b70dad34ce37086e30d7e36b4369852d1a6637a2726cbdd1c9934ce6998e15188a3efa6a9cdad0da612ac789cbdd0d7e37426d6c6d1038e36b45ee86e30d8e3c4c7aa8d5308de1b4436780f11a361b7c37490ef1ee52d763418dfc9e271b440e386d11b5a2f7437490ef0d7e3c4c33384b3036237f433586cf0dae170c86484c31b621b2c0178b5d0dc53c4e37486bf17ba3c4c6794dad8da21b8c6d686cf08de2e1c0dd8dcaa0473d6c3714dad8da206c436b8dad09a61baa6d6cdad204606c436b8d5304ee0ddc80d833c9b5b06c40e386e91b5a1b5c01d86e3005e1b2c60a86df1aa637b4269901b099a427c3758f611fee2f1c6f9829320c240f47384dada046071c3748dad03621b5c6a982771702417c37090f11d62406c19e50f1a0be1b8481181c70dd236b479881b10dae03c47d78d5304ee43c460a86e30d9632146b4807f1da602bc76c907702ee1b52878cb81204606c436b8d5304ee406c19e505f838e1ba46d68faf20be3d543718faf038e1ba46d6905f08de03c46a98d6921e23bda82fcb8717ba33ca878c2eb170206c436b80f11f5e37b4878907720361bac36a8f610212417c0868bcb1f462f1a5c0c1b1213e1b5a60ac2ef0dbe34843714dd19eaa07a46794d059a0a37443744ed39da618f43744ed3838e1b4263fc6c11efe19ba6a0cd4118fe3b4a860d0c11da5325664a8ed29a4b34947694eab9d56305275dcebb1da53fc67f88ed2a2573aac8954edd9a823b72802d0051da5433e75590ce9a9b35347694d219a423b4a658ccb11da5399e7338ed296ef2ddc76950159d5640526bbceab1aed3a7e7698d411d3d33066a08cc09ebf3b4c6a08f5e993b3aac64e4f159e2a3b4a621cc431da538067008ed2a11342247694db79a8236da666cd411999333e6a08cce991b323476950aba1563b4a84ed09d1da536866d08ed2a0f73aac83d4d559aaa3b4a821d0431da541268248ed29af33aac6bc50099d5640227eecfdd1da53ede7558fb69eeb3aac7ba4f479d563d1a7a2ceab1e893dfe7bf8ed29ed73aac7b54fc79a823f1a70cce191da5364e6c98ed29c9b3aac7264c87990e3b4a651cca31da536c67558db09b533aac6d44da39d56368a6d2cda51da5372e6a68ed29abb35747694d4b9a963b4a84ac3ab1da53c067558f009a5734ac7694ef19d563bc2610c7711da53d062ce8ed2a1f716247694d178b2a3b4a794c58d1da538be2cf8ed2a1df165c7694f33875e3b4a633c4111da532de1f08ed2978310947694bdd884e3b4a71bc4231da530661e68ed298170f6c7694e4187fe3b4a837c40b1da539ae1fe8ed29baf3aac6eb4ecd9d563b32765ceab1d953ebe0e086e903761b4c31e81c10dd23ebc35d86e29f5f3b4c0d2814f03821ba47d686eb06f2314c81681bb0da63ebc73583db0d96165c0d686d71bfa41bc76986e90b2e39046054d459da603cc0788d450d953ebe7d781ad0dad3ebe7d781bb0da53ebe0e086e90c7a06ec76981a5029e070437486e30b2e3ebc35d8f810dd60de460c90051f123bca776c389071630e260cced31d56165c5d584c7205a3c02852ced31d561ba45fe90a4a05b3b4c846902c9f5b)) (q (ReplayFast.packedGroup 6 0x1bac6d686d321721b7c3688b6f16d22d9c5b68f311a661ba46f38b6b1c5a31f47298cf50d96009c6de8c9b1bd131f680e86eb16d60c845b48b6d16ce2dbc7988e2d1b5a1b4c2558bdd1ba21b4469986e91bce3ebc015810d20fa366c63e8f99093635825b5cdad0da612ac5ee8dd10da234cc3748f311bce42e436f8b6f16d62da45b386d519ea3ebc015907d20ee3e6436b85fb1b6618f43708ef31b26415c24c8ca505d619e470b856105fe393a67ac6d11a6633d280ecbdd0d663cc480e86d11a661ba46f38dad0da612ac5b78b6916ce2db46e88be520fa44843678ded0daa00ac716810d1f323294710cd5b1c4235825f2c6d109a606b436b50b9a1722f943708ba91b661b8a5d4cbdd0da22ea40db86d69dc73fac3684ba98da207045d48bbf0d9e41d43714bbf8326133436a4ba997ca1b845d48bbf0d8e3cc25d4c57504e63c543714bbf977e2ea436a90b917ca1b843718d031b653e865658ac905663e8437551199092023c4254bbfa11a2efc0f690750dc52efe85c84ab177e44643638f491dc544665df802d217212ac5f286e10da21b1c7a48f99223218f437191291b65446636886e9038241dc88c4f998d9e326c6a28f99015d446636881b70dad2efe85c8be50dc22ea436a86e31a0636ca85ccbe50dc21b4436981c721721b3c3718bdd20e542e65ee86d30da206ec8114dcd9b621b2a5f2cbe50dc5398636881c71cc12f9636186d117ca37340e086e921722efc37185fd2232327c6f6857503da36425dfcdcd0da206ec36951199b9a06ec3684d9583761b426f0c1bb0da142e63688dcd03d22f940168ee3217206ec36950b98d9e068c36881c10dd2139c0f48f5d0c7a364c77b86e31cc606ec8754e03836e1b426e6cbdd0dc6373459a8b1713f22f945958f31005a218c5b48b6716d62db470186d116de41d4367891121721b544d18ee31faa38b46f08f3d03263d546638d951ebe381488c8ccf05da1b4c4c48ded12022efc6698d5b12322edc8748fbd02ae37d449c90ff0dae27243758e1d19c626647ee8d7f1ef238e44ca8d7d19063a746628e491d1236dc73b8c75202235bc8848a3113223f847468ea51d423a147e1907314ca43446378d751d46250472550738dd2396486e50b997ca41d43678dcd005a1b4425290771ba21b5c85c86d31eba1ba4369863d094a43ac8398e630bf636647798ef909322d7c71885751e05373636881c70da612ac6e68bdd1ba23b8c83b81b70dad373636881c70da612ac2378dca9b232f942fe86d309663cc401686d116de2da45b38b6d0dd2364431e86cb1b9a07f40298f170daa38b48968c9b20e63bcc6cc8e211dfe2d5c7844f178dd21b4c36890eb1e2e2e7a811c6d1038e1ba42599022a1d71b4c25286e90c7a43ac64f8beb181a3ea48548d069dc71b3c3688b6f16d62da45b38b6d0daa38b40c98de11ffe36640788d4519261b4c7108ded1ab53d7664d8c0b1a8a3d7282bc6d309561b3c3688ef71b3232546a290731fd61ba25f2cf31005a1b446d68d3304f21b4c37484ab17ca1b3c0d590571dc62d6c7a480af1a36326c6cc907297cb1b8c6d686d31e6209e45ee907d034e2f9436a81ed175136f636a8dad0da612ac190863d1b792f963688faf1a6633d282bd0570d9d399e37186eb0bf63dcc733856d0a5e3f7c87d8bd70b8a30d45f28fd718262fdc659ccb30b663c6c32d50758d8641d270cc6e90c2a386288dd11b202632c288dc6d10382445488d86cf052e1b44182863d095633bc0e08ee119e6374483b8f1119c2359c23986d50dd6190c0c983731c1a35247b786df0bf641943658c0b1946324476a80f51ac233245be8e21064e431a651c6df0bf63d1c6eb856119463d5a832c0f320c932c636881c109561b0c78886eb06e641f43678f3120ee1b540c98dd10c861b846588ce51a2e06dc7828c871efe31fc6098d2499631b446a28cb11c9a3582782c1930c7a33bc3688da91936122c8558be31e0a420c6828d489acf12ac36881c10d8641dc83e86cf0daa3cc431e8f1119de1bac6b38373032633cc2398ce11ba2190c18282971c1a30946a4813f028234147b786df0d9e064c672856d208e33fc3658df1005e0b341678f6919e234a46ef8c4d1892444c1048c631936321c8954cff8dbe14bc2b68c0b1eae430460b8d631e0934866908cfea02335c48084df1832600bc6f84bd997ba2f62681c6d1038241dc0db86d69e5b064c03a80891e5941462f590509ac711fc64e4ce7990636da761d1051d86434273fce7f22093a1e7438ce69d4f2cac809c65d1dc139ee371856d1cf5339e67390131d4d2d763748f2916b93b8669986d09e3f3c7c7704ff398161b2a699cdad0da607045ee8d3320fa1b8a699c6e30d9e06ac0e08dad0da612ac5ee8ded1a663fcc3708d631b32351407480f51a06387c7108efb1b42133478890f31fd242643754da1836e1b5a77dc1c106e21bac7888fea9ac707046b183710dd63c440db86d69ac73fcc37086cf03561d0c6d686d309562f746f68dd11a66358c77d8c7d1b423c847f58bcb1762342c266901b00a601340248b8b170a2f2436a86cb1c5a302c6e2909c9df7358c6d686d309562f746e886cf0356346c8558efb17e2391c65581b70dad2fc66d686d321562f747658d591bae00bc36586df09560704679847303562fc469991111cc6) (q (ReplayFast.packedGroup 6 0x3e3484684d320e61bac70e86e114ca38e474c8ec10dbe3e9c6908fe7184e05140a18eaf1ea2250486f8f79189a2b5c6fc4d219d821b7c36c8e871f2a1ba43718fa121fa2e4c5d786d1036212cc25286d50d9e1b5c7c6908d20e6134c3758ded1a421b8407880951ca20ca46c4811b1a763c0c6e98ba3178d3b0636c8e87205e3e5437486e3162e3e8487e8b93175e27e436881b1139212cc48884a50daa1b3c79e8e051bfe218c36b8fd519a2240448c893920323f746418db72022265c4c489911d2e39dc88489a31d4a3a84742910113363a547448c7519a635fc74e8a331d1a3e34846907309a61bac35c8ded16562cd470e8e391a423f847e18a650dc205340a880f122322dbc0688fd31d82326c04a8e511e82318c87790089d8312cc48884a513461b544c486d11db23f9c5f1813d02ee3abc4a089291aae0a4c6b78ec11c962ee47518f791aea416c6624d218dc2423436884b30d9e03c425286d50d72028c04e802f007604648268d890d961b7c1948b6f18920a4c76084f51ce13e3636c8baf09661b3c25286d51f4243f43718f950dd237fc7438d090d963e3469086d9175e12cc3678e87205e3e543748dff1f4243f425286d51f1a047c08c89f917261b440d889c912223cf470288630dae3f546688901123224e4880901913363f746418db72022265c74a8e8918ea26244c88e971cee44247f089a31d4a3a847428fc319a635fc74e8a331d1a05340a88b170d722cd459591191f96411436f8d3714ca366c0588fe71f76051409e808b20c625044948fd31ef235bc7258ea31aea31bc8688cc51c72134c70e4d9b8daa394404b83291b353e360558f8d015941166ff8b91007641140428f709f971b5c36c84d30dd52ebe7aa8dca97271b647aa84ab1a993e8636c8f550da612ac6a64f958db21b447aa81c70da612ac6a6502f8db23d546d686d309563532743ce870dd21b643688f551e2612ac25986cf02a205347038d558db212ac3698989094a1b544d184b510c612cc48886d10d9e3cf47ea8f5f0dc62c5c5ee90730dc2355471d8ccf19aa240448c893919c6265472489f9220226646698d7d1d263a747478c75205e3e545328c831b6e36b45958d4f0dd21afc8778b351f421b5c4e484d3202239dc3758e1d1322442471c8ea51fc228cc7508a5b1d1a3a1474c8fc3172634148668baf1f963b6c5bb8c5b0cc6197c4a08cf718e62b5c6fb86cb1b621304643892b1ade392c7518d7518de43446628b111cbe188c7fa8c111c0137de03f8df705920b3c8564b938db236b45958b3517ba1b8c36b84d31c3a38e437589c920e629943708d551c76333c79e890112322c5c36880f10dd237b435f90ef17262e3c62b8f011d9a36c464d8c910d963d9401786df16b232b4889852f0ada37ec5ba85fb01163dec5eb8df319ee37dc7728f0b047a2d9262bcf9513f2355471d8ccf19aa24e488089991afa3a3c63a8e7722123f8452d8e990dd61b646f686e90d7e3e845c98b8f22321b4472084c318b625046398ad71be63b947858b89044e325c7bd8f8318ad40be36c8dad16561ba435f90ef17ba2cd47d086d113f20a2c56b8b6f0dbe28e47b28b631b6206c436b89c91f6e130c73b85c31db64424311902f162233142698c709d0f1b643688f55038e1b4c2558d4c9ae71b645ee8cf29bff1ae47984edb9db61e346ff5119a2321b8a870ccc7199e24047af891912723a4467190e099d333a46b98e869a9715b46a54d7199a635c467189951d2a3a4c66189911d2e400288cd119011a1b5436884cd0dae40740d886d2a03b407488c808d0daa42e436f85fb1b2a15b464f4d959a061ba288cd01d21721b7c2fd86d122321b3c259846f1b2a1b4c2b68c9f0dd207046e54d9597ba446436784b30d8611bc6ca8cf2a23340743618f3110c644646638ccf21721b7c2fd8b2b146e1b44628802b21d6353c27384ab094a12cc4fc86d313121b544d18911038e03c46698f3d021a335437489011ebe35a448c90db12721b84532910119c626644ca8d7d1c923a4c7478e9d18ea2d8c7a08bdd16b2326c6f68d5b02ae1b5c4e48fdd19ce27e473b9109134640444c88ea51d423a147e18fe100fe1b2c58b86d1038e2cd436a8ebb09a637b426884cf0dd638746c483291c7239447ca8ead204a28a451e90d1198a2c4458786211b4a1bbc84a8dd69d5b1b440e386e9190e3ad27a0c6d1038e1ba43618f310ad218ec7a08c4317c6326c03f8ead0d9543ae80e86c321721b7c87590a717f62fe46048daea14f43ac64d802b21721b7c5ee8b590da6306485c86df203a1b0c798802b21d6326c5ee8b590da617ec78e8be303261b548538c4b18ca361c6f04b598d863cc436890fd038e2f8c5b786e89b0f1b448758d45193640743618f31005642e436f85fb18163c743658d8717c6014c0068b59034630746788d3f189241dc6a886d7194e40346574de18da21b8483981c120ee06dc36b50eb97ba4074361802b21721b7c2fd86d11ba243ac36a8193021a37843698da70dd2070483a8ca51bda38826d3c6d30c7a329c7798d0d1b4d378636a810d0d86064c01586d101e235a46f08cf2a1d743ac36881c120ee06dc36b50eba1721b7c80e86c30bf61b448758b6920ee06c436b4b6983761b425b7d0ef1ee540765ee901d034e36b436981ab222a1b3a80ec6c3203a) (ReplayFast.packedGroup 6 0x1b8c3618f3103263d2425586d3038e1ba484486e1205e398c33490c50bf61b7c7818f2d1bda2e6c7578c49015e2e940b68dbe97372e6c6e78c991b5540be4fc907913461b548148f3d0db240bc36886e30d863cc47ea8863198e333c64089011d0e3e547d08d471222246449c91011ebe338c4cd8d7d1e9212ac4c489951c923a3c63a86d3038e1ba473e8e931d3a064c0a6815119de2cac7aa8e8b0c26447c4a08c2b1d22330c88489911fc228cc7528e8d1d3e3a6c7428fc314ba31a45ce8d090076046436f8a37206e28a451e8b911c0e14bc36b8bd71a622d7473d8de318ee347a5c8c6d50db21b8c3618f311722064c5ce8cef0da2071c8448a650dc22cd488c8eaf1f76366c0b686eb1f9631ec6ad8b8d1cf131a636c86d11e9212ac36981c70dd240a43718f55205e2cac7ca8fa120f205440a68e870daa1b0c6a389111d16184c88f8c2b1b3e31a44a08cef211229943708f310326218c58b8ded16f63abc73386eb0c9637d430d8f9d1ab636fc5eb8ba1023604640888e511dd22e942838f029ccf1b643688f490956399c70386d69ccf3d548178b2b1f2a41e481486d90da205440a686e3162e1b0c79888631d0e3e8436a8d4712223d242558cef0da6071c84486e114ca1ba44c48e8b0c26250488f8c691856367c5bd908d13f2268c7ea8f3d1ebe330c4c88ea51d3e3a146638ccf1902240448c89392202338c4cd8d7d132a39247478c751cfa3a4c74e8e91221228cc7468cf7166a44642698e1d1c72331473390ef059e0b041638dfd20fe130c7fd8b611b62371a5b0cb611d7e2e247c14e678daa2b5c73386df1e5a3f325bdc9f913461b547ea86d90da23cf47af8cc7199e320448089191272338c4c489951c923a448848cc313223a9474f8e851f8644044cd8d7d1d1e31d473e8e931d3a28cc7468fe10da6071c59a819322320c6c7038fdb0dae27247ee84d319061bac70e8db71c7235bc6628e4b1d4635d463790d11f7a3f4c6e98c4d16f6440a745c6d90dc61b0c3688cef038e401288fc6d91f2a33bc36890290dc640bc3618f4909561b4c0e390890dc23a1c7d090791e621cd488f86cb1eca34240178c0319e23a2a88fc6d91f2a40a4371902f0d863d2425590790daa3cc40c98fa11d0e447c80f8b9d007614bc36f501f8db21b4437186231622407c4fc89a30daa1b0c7988fd510c63cf46a389111ebe331c6678c811202246449c8ce31312265472486d3038e1ba44a08e912212330c4c88ea51d3e3a147e19101133635f47478c751cfa3a4c74e8a331d1a3f84854861319ee33bc8448a650dc22cd458b814d02a22cac88c908d184e31845cb8b9b0636381c6ed8fdb0dae32440298fdd16ba134c7ba8fc91f8e1bac70e8bff1a8238e48728c6f198a443c8688ad701a23f4a613c6d90da21b8c3618ded19de1b4c0e390890dc21ba436a8f3103263abc7458c27007639440b68d5b1b7e046c6868ba51bc6142c781511fa0f2268c36a86d9205e1b4481486e30d863cc44318e871f2a3e846a389111e9212ac36981c70dd225048548c5f0c2633bc8448a650dc2064c39a8b2b1eaa2f5c88f8ded17e600ec7d38f2d220a3abc6248c2702da356c6df811b1a1a2e946f1856d1e0544164fc8fd50db21b4479e8f5f198e333c6408901123224e46718989132a39247489109198626447528e9f1d0a3f0c880899b1afa3a3c63a8e7d1d263a745198e8d1fc21b4c0e38b350636381c7ed9105189a1b5c4e48fbd1fba134c64186eb1b6e43446b78ca118dd2fce36c86d10dc61b0c7aa8bd7211a2fcc36981c70dd21b7c75d8e8b18c2381c36b90c121de36c2745c6df211a1b4c7458b598daa1b6436886e31d5e37b4369819316b2381c08c86d71b12356c269815b1f621baa745c6d50db21b8c75786df1bda33bc0c9816d1b7e34347ef511f8db23e5467786d120521b8c81786c31e9212ac3698e871f4241e436a8d4712223cc40c9814d02a2268c5958b9d1a1204647e48e7b1f76366c88f8fca9cf71b6467786e30d861b4436981c7211229944fc8f3d1e623f544318cc7199e32044808919127244047af8ce3133635f44c489951c923a3c63a86e912823a448848fe1198626447528e9f1d0a3f0c73e8e931d3a28cc74686130dc22cd40c99119010a0c6c0588e071fb6022c7e58d411fa631bc86891049e9341e436a90290db240bc37186c31e62064c7d08f9519de3a1c7a48b9d007639ec36f4d479e62064c25981211e922e765ce912ca0531b647aa86cf0966372a83cc6d91eaa12946e54fa19f2a40bc74386d91eaa3e8436984ab1a993e862ba8cef0db21b4473081c721fa1ba47d084a5200a41e46f690290dc6351c3148e8b1bc53e867aa8dca9f2b3a1c36c8f551f2a1ba43718fa117262ebc62c86d5094a372a62ccf5518b21b646ff904d0d9e12cc6e5504da09a1b440788f70a09b15d405380752126351c8144f718aea3dc482686df1a7e310a62cc5750db21ae4368908d0e4e029462c902b20521b3c36a8d4701e241325d7cb931312334c36c902f1f4243f458b86e31f2a1ba46ff8863166a2cac74386d113f22ebc25284b303621b544d186cf12221b5c4e48fd51afe03c479e8fdd19a23a747028c83120236dc48c9011127240644c889972202266c74b8ea51d2a39dc7508e8922123a1463a8fe114663f0c7468a5d1d36)))) (q (q (ReplayFast.packedGroup 6 0x3e563698f9503761b625c1cbfd180234ac5c18f4d17823dda7a6c6d10dae3d340d686d89e9b1b1c7984e599cb22ff46008d2b1e9a42347ff907b0d953ffe7ff86cf0da203cc5fe8c011a563d348468d131f0e437484486eb1ea6396463280dd0e4e064c01786d91d0e1b1c6528ef71ed212ac7988deb0dc642d40578c9b1baa38ac7bb8329197233e285ac0dd0db242d43758deb0e4e3194757908302f60b042b68bc719b634e45dc8ec49fff3d348468d1317fa30046958f8701ba1b6483a86e29f0f422c7c34f539da20dcc7c34d138dbe00c486e86d11a26070436c4d1394721b7c7a6908921ba3964689908b17b342347a58bd91ea641d43714f539e6212ac3758deb1e9637443688bf917fa3004367819301e63d4c7ff8bb305fa3fac6a18f451daa326c88ed11d174d344e7a6908d21ba3d2c72c84ab13f242243758d13130e1b444a08a631e4e30046ec8e3b199e2fe48728ed106e63cc467986e315ae218c2378fd50d9e24446418f3d19aa33348028db721ea24e40db89991c46268c6b84dd19d0e3b446e84bd98dc615d43938f149e9b1b8c86e8f4d1e9639645fe8c011a5631943618f3117b22f746f8d07d20f637c43674bd98d863cc46a58f1517b22f7436f85751e6641f436586cf03263702734cf551ae53d3686e86d103821b627bbcbf917fa4022778cbfd180234ac7358ef0a11343743688f4b1e2206dc36b4ef19e66302c7784d13838e1b4272cd0dd0da2071c36950dd8da2437472c81bb0da53c4e0dd86d29cb3437482086b70dd14106374863d2081437636c90dd17ba1b643698e611f021ba472c90230d9d4376374863d21b936a637486bd1c31437636c90dd0dc538de71b8da89db73b6c37450059232246c4878f3d1b6d3d2e0e086d09d2f071c3684df19be21b2a674c9891da6261a60fcc1f1bad3a067408ce89b532e0c6d44e499c923a5c4d089911faa3d7c6614f819f021b5c36881b10da2410436c86d309563d2c3678d931f021b5c8028f131a261ba437190891eee1b82789d0410db21b4c2558f130dd13d2e37190410db21b4c5ee907ca0833e0436b81ad0da1401667b90049f031b447c090411e623d2a820cf8120823d342728e691f02373482084e309ce139426686d51b923dac36786e321121b843688c550dd243bc8028dfd19ee130c2628db10d96300c6848df120ca04bc1658d549cd337347c086d11ed61b3c0788e690dc641046d68ce521121b8437490ef20d619dc7ef8fb717b5300e6e68f810da23dac36780f11cd21b8c84486e10d9600bc601807f194a444c6e94f4d9f0237348208dad0da21b8c7a68dc320d7372437490ef05820b448358dfc9b8737347c086d11ed61b3c0788e690dc641046d68ce50cda37246e186e91a121b2c8778bdd1f6d37367b586cf0da23d540a78dcd1ae53a367468b63213628c26e6c6d11ed61b3c0a786d909ca37247c08f6b0d9e1b440a78e870dd243bc16882cb1bfa34242618dcc9ed73e047b584b320813dae7c08f6b20831b440dd86d89ed71b8c7c086d108de06ec6b94d199a321b7a7c0cf811ed61b648208dc90dd2434c06e81a718a63b5a7c0c6d11ed61d0436c50419ed61b6436887411b921b4c7b586d120823e04375903918821b645ae8de50daa11d47798c0b1aba1b2c6068e631eb21b3c0d190c29bcb1b6406e8de4a0731b646a784a12071410687786e89ed72f747b590410dd13dae6fe86d309561ba47b58eb5098e3bca7b5c6d3095637246e88b5d1ed63bbc84f8c41219a37f46ae90ad0d9e409c68886790ca23efc72150ad98161b2c64d8f3104ee06ac85682c11a153bbe6208eef0da612ac5ae86d10dd2327c3398c33185a398c627902717d61b3c6ae90ab1b26195473a4dc98dd243bc6fe8dc90db22f747d08d4d16ba2dbc36984ab1ba23dac25e90a11de52dbe3718d4d1b921b645ee86e921de37f4368908916de1b8436f8f65098636c26a6c6d10dae06c436b8dc90db22f748028cf70dd243bc6fe86d3095635346e8903f196e3064792862d0dc540fe36984ab207e1b427d0cdc90db22f748028cf70da21ba46d686d3095637447d086d71e0240fe81f8d351d8d3c066e486d91b5a1b4c2558bdd19e6401437490ef1bfa32dc60c8f250c5a1b8a7d0cdc90db236b436984ab17ba33cc80286e921de37f425e8ef3196e3064792862d0dc537266e486e921de31046fe90050da23e840dd8741035a1b4c36b8f011f3e3fe4619866d185a313c731902717d61b3c60581a321c53fe66a784a11ff240b27cfcb5d0da6157c8198d5d1a1e353c629902c9e032d7436986e921de3c042af85671b453c063698f0121431ba487786d1196e302c60c90a10d9619cc7cf90471a9e3012780c6d3200a1ba48778dfd1e02131c7798f890dc53e8636881bb1f421b446e486e90da632dc60c81a70e823eb40d686d72052314c81650298da640a45ae86d11f5e1b3c6e486e921de310486690051fca410c75590a11a5a36d436a8d2308ea30c46654fe596ba1ba48778f6aa0531b447d784af0d9d3e863688faf0d9e372437490ef1bfa3e8437590290da63f945d59078a05306ec36850798e8206b436b84c708ea3c0436a819120593e863688fad0dd137263748dc90dc53ee67dc8fd50da9405628c90149f2b39847984e878db21b447438f9519de3e8483c86d52052) (q (ReplayFast.packedGroup 6 0xd8c6594bb397663aa469e4f5d8da236b437481c70da63e0432186411e963a9c7658b371ae611bc58b89110d9e250483e8ce919a63cc4431803b1eba0ba41768fdb191e26647318d5921f6345c6818fb90dc2299436a89a3060a064c79e8d391f2235f45ef8e051ebe3fac7de8e931a4e43846618fdd1e223a744e491091322320c3758e1d1d123a946db8e5f06e638e463a8ea115ae33147468fe11d0a32fc52d8fc31d323aa2731cf5d1cc61b446d686e9038e1b4c7c08ee10c862f747a58d7308de1b3c83e8cef1c063c445df84cd0dd63dbc36a8c1f1b46157c7b68ced06e6352415d90669c07380c36b4f5d9ae611bc3678dad0dd22f7483e8f5d1dee064c68186d49def1b3c01d86d10dd23bdc6a28d6121e6349c36b4f5d9ae611bc367803b0da236b437481c70da63e0477086430c822f7483e8d171a061b8436a8f5d032630f479d8c6b1fd636646b090351ac6313c2af90509b5b35cc237907d1f021b446d68e630c7a17ec68c86d29b5b3e046d6863d0da536b65ee90ef1ae611bc367907d1f0233bc79886d11b5a071c87e8ed301e218ec83986e103621b5c81886d520123d946d88fb7219e31fc6439049182618b470050098d9e1b7c7b9856d0a5e19bc2e68c132012321c6d886cb1cde0b3487b4d738da23c4c6b94e6f8da601fc0178e6f1db141f67aa81e91ae53e2e0c98f8a9f033e0483e8d270dad41f63688f81038e1b4c2558ee120fa1b8c3678f791e9639a42668bbf0daa339482a8c1f181a343c819507d97ba1b447c081c70da63d2c83e86e29ef32f743688f81038e1b4c7a58c1120fa1b8a608cc111a4e1b5a608c6cf01d203d46088f7903821b640e386d30dc61b0c2558d930c823f6c3218d451ac2261c6698b7310c63b2c5c18b1712223f7464a847f1c76250436a89a321ca333c6478f3d1faa33544cc8cc11ebe320c8708d7d1d1e330c6db91091d2631b463a89911ade3f847468ea51c963a6c74f8ea31d0a28bc74b8bdd21e63c4472684bf1c3a30844e4908514ca3d0a74bc6d915ae2f7425c911a982307043758d271e221b5a804cc9b00fe402460886ca9e1f01fc87b4c0d8d9e42ac60f8f3b181a35725c1c6d1170636b40dd86d897071b44369908b17063b847874ecb9e9627e2743c1e91d0d349e0db86d09f6b1b7c51b8fb4981b398c6064f13837607045c186d2983f307c36c8bdd1e26349c7658e97183e3fcc37186d10dc22fe45fe8c0120fa1b3c01d8f5d193a3b8a7f9c6d11d963fcc0db86d69fe73c4c3708d270da2307c36c8bdd1fe612ac6f68dcb1eaa1b7c2b690fb1d963a5c1828e6b1e223ddc6d886eb19361b2c6fd83730dc617ec88a8ced0d9e00bc0798193222641945d38d689bf71b7c2b68bdd21f637ec3714c1f9d9607043684e978da23b2c74b81c10db13fce64880531fe6307a74bc6c30dc53b2e3748d270d6e2e0e5c186e8983f307c7654d278da6349c74b86d09a4f06246934e978da606ec36c8bdd0da63a5c6d48ed1038e06c436b8c8d185e33dc0dd86d90dd21a0c7358f2919de1cdc78986e118ca408c8528db11d9a41dc3678c9b0d963d946488ed9005e1b7c7be8cf122262d6467d90649b5336a436c8bdd1c7a1b4c6d486d9038e1ba431c8f291cc243f47438d2b1e261b840d887370dae39ac34190a51aee32346d88c9b192233dc3658ed920463b547be86cf1ffa33ea6d4c1bb0da538f674b86d29a571b4c6778e97838e06ec7c08e610db13c4e3688f1303823a5c35b86e89d2f3e0478986e90da218f40dd86d29e273c4c36c8e970dc61ba435f8bdd17fa30046958bf91c7a36a274bcf130db22f743688bfd180234ac6328bf91d2e1b4c255907b1ba21b2c70c8e6b1eee3c446a18e3719361bac37186c920fa14b478a8ee120ee37ac36785751e3a064c07990bb1a02377c36f80af1cda3af41008fb29c331b440db86d69e273c4c36c8e190dd21b446d9900f0dae1a0c6d486e29b67386478986d91b661b8a70cc6e31e261b6474b86d309561b4470c8bfd180234ac63d8e8718a641ec36586c320ea33cc3678ded032600bc0798d691a523da47099041036e1b5a820c6cb0da203cc36c8f31005e064c7438c6517f22ff46008f771a863c4464d8ed517c63af4757817b041a2e9a629cf1317ba1b6263dcbfd180234ac768837d06e62cac3758c7b166e185431e8c529e271b440e086e30dd21b4478986b52081314e33d86a69c3338646f68c530db1386670c8db8970718f47c04db99b721b5c3748b830db21b4435f900f0c7a3e025c1cdb90dae06b43684db98dd22ff46008d2b0d0636e270cce19170639645fe8c0117f23d4c36c8ef117ba37c436b8f111e8a405464d8e970da62ff46008d2b17ba41ec3658d4b0d8e1b7c60380310aea2f648964df1836e1b42778cf530db23a5c3698e591c322e0c5fe8c011a563bc43658bdd20f53bc63688ef1036e1b5a778ce970da63bc437186d91d2e1b4c368830517ba1b6436186d100a63a1c5fe8c011a5631945fc8df120ea3d1478887270d9e326c0c980f3005e444c832911d19493d4e0e086d09c3338643a886d91cb21b8c5ee86d91d2e1b4c3688bfd180234ac83d90750d961b3c01781b70dae3ddc7888f5d0dd63d4c36f4e199da21ba47c0863d1da21b8c36986d10dd2386434181b10dad2e0e5c18f950da136e63748db91db5) (ReplayFast.packedGroup 5 0x29646758bdd21de14bc29385351b62133c51c8da5190e3a048438e829cb73e0483e866716561b4425586d3038e2cd46b98e1d1c721bac27389f90966244425286d50d9e3cf47028ce91e623f5443189a319de06c436b894121c244244e48f5f198626447528ea11d0a3f0c87a89991afa3a2463a8fe119a635fc74e8e8d1fba320c6db86e90c722c5c371865f0cc6353c88c8e5b17ae1a5430a86e114ca315427290e7185630dc6cf8cc51eca36c460784c104e600ec495906d1ade392c7518d7518de39fc8688cbb029a3f4a7b2c0f10d963d9403f8053005e4492873d07d1f0233bc36884ab0da606c436b84b312223cc436784e7038e35cc37586e90dc6197c72d86150dc2199c5958b3514ca133c272869517ae27e425286d51e7a38146748fd510c6268c4a090e1221227247af8cc313223a947508e851f8643d44cc8d7d1d1231d47f08cd31afe3a747468fdd190636dc31c863b01e2353c8738e0f18be35bc7258ea31aea31bc73f8ebb0d9601fc029802f17c6444c67880911d853aee36f8db11d76430273fc6cf01e23e9c7148e7e9ae741f436884ab0da606c426986d69e1f3c3c369507da0fa1b8a7c5cf8b0d9d41f683e8f810da235cc23786cf1b5a1ba40e38ee10da6190c7ae86df0ada17ec3378d0d1ab2340c36a819321861b2c7ab8d270dad3d5e36f85fb0ada3d5c60b86d318162f747768f469a1b3434297856d0da2071c3698f810c862f747b985cd18261ab43758373055e419c64483430daa1b5c60f8da29ab336b43748d591a4e1b5a6accd7308de1b3c7c08cef1b5a1ba46ac8d030daa064c3688d170dc20c1487d8ee11eba1b7c2fd856d0cde14bc0e386d30c8619045ee8f4b1bda3a9c59b894108e641f478886eb1c3a38e46938fb91a92304478f8cd71a0a34747b48d39177232446eb8c9b1816405c75e4dd78da2071c3698f810c863d1c6eb8c130982446c2e24c918d9e1b540c98d170dc234343698c9118ce41bc7768cf11d5e37145f48c929ddb1b7c2fd852f0ada1b4c7ab8eed182e358c6494d1d8daa064c68686df0bf614bc2b686d31a3a00bc8558e71023a3ae43658ddd182e35e41c58c929f732f747a586d1038e1b4c78886eb1f023b843218fb91e62218c7ee8c8309a23b2c4d18ce912221b3c36a8f3d1c0a43d44cc8d7d198e333c48089191272337c4ca8e491d1e31d47af8cc313223a9474f8e8521c2442436f856d0cde190458b837315ae17146098c871aba312c6eb8d6318ba32446b08c93186a33147498fd91dda322c3654e9392221b3c79e8e0521ea26646698d7d1d263a747468fc31f6a3b7261acc130dd62c445878c3517ee))) (q (ReplayFast.packedGroup 4 0x1b4c0e38b351ae6387471c86eb09ce27e42598911094a1b543678f3d1c0a33a47988fd510c6268c67781b10dae25048709109139243d44cc8d7d1d1231d47f08f5f198626447528ea11d0a3f0c52e8cd31afe3a747468e9b1fba320c6db86e90c722c5c37180f10cc6353c56b8f1518861b8453286df1c523a645d98fa7216e397c6268cc51fce02147e64d6d9f0241f43338b2b0da212ac36981c7166a35cc70e8e390dd6139c4fc84b31222129436a86cf1e7a38146748f311faa218c4d18cef03621b5c4a090e1221227247af8cc313223a947508e85145e43d44cc8d7d1d1231d47f08cd31afe3a747468fdd190636dc3748639162e1b8c0788d4f1ada396c7ed86cb00fe00bc76c8be302ee32946ab8e8702a205340a18145027a3af44948bb91ade397c7258cc51d4635d4886904b1f093f6e72d86e31fb614bc36f4fdb9fb63e0483e86d109561b4c0e384b30d9e33bc374865f1c5243643704fdb9cb635cc3758f8120fa199c59586d109561b4c0e38b351c3a38e427389f90966244425286d50d9e3cf47028ce91e623f5443189a303621b5c4a090e12212272487a89991afa3a2463a8fe11ebe330c4c88ea51d423a147e18a5d19a635fc74e8e8d1d363f746418db70dd218e431d8b170dc63f6c72f8d6f198a392c7518d7518de) (q (ReplayFast.packedGroup 2 0x18ec6b986eb1c3a35b47aa84e908da11cc83986e118aa43bc73786cb1b62321c7208c63218238fc01d8f8b021235ec1398d971e5a424c83680851f56325c7124d7b8d9e1b4c39382c71b2e3cb40428d7b1ca1430636f852f218139be3678e6f0e4e3c3a860c6df218236c270ecf8120fa199c59586d10956) (ReplayFast.packedGroup 1 0x368911921163c4a88cc6d90d8e44643688f311f0233bc83e8d4f095612cc252865f0da61b3c36a81c7036203c437186e90dae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000200000000900010000000000000010000000000002000000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000200000000900010000000000000010000000000002000000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000200000000900010000000000000010000000000002000000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 61, 112, 172, 188, 191, 225, 249] 0x200000200000000900010000000000000010000000000002000000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 95 ≠ false
    have hv : Q7.OrbitH7.ext p d 95 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
