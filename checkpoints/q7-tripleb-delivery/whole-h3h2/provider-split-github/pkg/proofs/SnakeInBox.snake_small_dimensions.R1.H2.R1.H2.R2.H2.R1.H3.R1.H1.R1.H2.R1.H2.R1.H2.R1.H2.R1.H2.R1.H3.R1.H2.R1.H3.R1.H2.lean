import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x122e3e272)) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1626bd296)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13f677282)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x132e5e27c)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x153876)) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f88f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x14685c)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x114621440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 32 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 40 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 37 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12a64d276)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x14f86e)) (leaf 0x7)) (.fork (leaf 0x1b627c4d893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x146685286)) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc3583b) (leaf 0x12689c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf61cc35863)) (.fork (leaf 0x1762d459833) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x137e684ce)) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x188f0a2ac)) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1498e2)) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x129822))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec598ab) (leaf 0x11ae2e26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 34 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x126645274)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14d8ea)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644a889) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x142e7e284)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b448831) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x134e624c2)) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x15587a)) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x153ea028e)) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44680d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 33 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13d84a)) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x151872)) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x149e8c288)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x13b66f280)) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2b7)) (leaf 0x1422741081d)) (.fork (leaf 0x1622a452889) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744c895) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb5563234)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x11ee36270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 43 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 39 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(start h 3 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x124e42274)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1d436865) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1656c3298)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x141e7c284)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x133e604be)) (leaf 0x1c234466891)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x154878)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e25c4781f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x150e9a28c)) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x115623444))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 33 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 37 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x12c651278)) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433865) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x150870)) (leaf 0x5602c)) (.fork (leaf 0x17627c4d81b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x148e8a288)) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13a66d280)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x18c7112ae)) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d452825) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14a864)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb355f2bc)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x138840))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 35 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 39 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x128649276)) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x14e86c)) (leaf 0x10ea1b)) (.fork (leaf 0x1b62744d893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x145683286)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2d459833) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x136e664ca)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x185703604)) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x156ea6290)) (leaf 0x1da3946686d)) (.fork (leaf 0x16224447889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1d239c728e3)) (.fork (leaf 0x1722dc5a839) (leaf 0x118e2a26c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 34 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 53 0 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 47 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x13065927a)) (leaf 0x19a3144684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x152874)) (leaf 0x73066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14ce9228a)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1418d2)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x2bf)) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14b8e6)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11b806)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1398c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 36 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 44 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(start h 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13a844)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14c868)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1428d4)) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13365f4bc)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1da1b435865) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x17def42a6)) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4b88f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x14fe9828c)) (leaf 0x1ce38c53867)) (.fork (leaf 0x15a2744688b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x114e22442))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 58 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 45 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13c8c8)) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x16fed829e)) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x144858)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x140850)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc31833) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1578fe)) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x15aeae292)) (leaf 0x1e638c59873)) (.fork (leaf 0x16625c49883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x11be3026e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 48 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13b846)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1696cb29a)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1438d6)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc33857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x13666527e)) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3582f) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x184f022aa)) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x148860)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d18f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 52 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x12f65727a)) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a433829) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x176ee62a2)) (leaf 0x6a054)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14585a)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13224444809) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x13be704de)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x2bb)) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x132834)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15eeb656a)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6565234)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x11fe38270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 39 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(start h 5 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x125643484)) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x165ec4298)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x14267d284)) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1cc33857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1346614c0)) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc35867) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1816fb2a8)) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1478de)) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1368bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 33 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x12d653278)) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1736df2a0)) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x14968b288)) (leaf 0x1e639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x13ae6e280)) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2b3)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15deb4294)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744a893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4561234)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x11de34270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 35 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 43 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 39 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(start h 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12964b276)) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x16c6d129c)) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x145e84286)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1cc32863)) (.fork (leaf 0x1762d459893) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1376674cc)) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c436869) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1568fc)) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1035ff260)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x157ea8290)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1722d44c839) (leaf 0x1378be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 34 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 38 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 47 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13165b27a)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a6ed2a4)) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x14d69328a)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x13e675282)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124898))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x161ebc296)) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10e195) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb8569236)) (.fork (leaf 0x17a2d45689d) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 36 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 44 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 40 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x12363f272)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1c61cc35863) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1626bd578)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x142854)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13365f27c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3284d) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1538f6)) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f81f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1468dc)) (leaf 0x1ee39c71867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2dc4b837) (leaf 0x114e2226a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 32 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 37 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13c848)) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14f8ee)) (leaf 0x87)) (.fork (leaf 0x17627c4d88b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x146685508)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1386694d0)) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x15787e)) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x15a6ad292)) (leaf 0x1e638c69873)) (.fork (leaf 0x1a625449883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17e2ec5589b) (leaf 0x11b62f26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 42 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 38 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 48 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x126e46274)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x168eca29a)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x142e7e4fa)) (leaf 0x1ba3546689d)) (.fork (leaf 0xee19c2b837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13f8ce)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1558fa)) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1546a128e)) (leaf 0x1d239454869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x11762744c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 33 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13d8ca)) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1518f2)) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x149e8c516)) (leaf 0x1ea394718c5)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x13b66f4dc)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31833) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x2b9)) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x15eeb6294)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44c895) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x11f637270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 43 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(start h 4 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x125643274)) (leaf 0x2023045f8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1656c3584)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x141e7c4f6)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc33857) (leaf 0x12589a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13466127c)) (leaf 0x1e234466891)) (.fork (leaf 0x10c16d) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1548f8)) (leaf 0x11620c05803)) (.fork (leaf 0x1be2fc4f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x14785e)) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x128820))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x13683c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 33 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 37 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12ce52278)) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1508f0)) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d81b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x148e8a512)) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc59893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13a66d4d8)) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc31833) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18ff1862e)) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14a8e4)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a804)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1388c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 43 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 39 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x128e4a276)) (leaf 0x1ca334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x14e8ec)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x145683504)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13766727e)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x15687c)) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1576a7290)) (leaf 0x1da3945686d)) (.fork (leaf 0x16224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1722d454839) (leaf 0x13783e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 34 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 38 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 47 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61ac2582b) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1528f4)) (leaf 0x7506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x14ce92522)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2e45b897) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13de74282)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x63e)) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1616bb296)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb7d68236)) (.fork (leaf 0x17a2ec5689d) (leaf 0x12163b272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 52 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 44 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 40 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(finish h)⟩,(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a8c4)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1b432845) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14c8e8)) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x14167b284)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x133e6027c)) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x17e6f52a6)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4b81f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x15069928c)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x11562326a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 58 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 45 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12be50278)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1706d929e)) (leaf 0x4f01e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1448d8)) (leaf 0x1ce39471863)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1408d0)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x18bf102ae)) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b452825) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15b6af292)) (leaf 0x1e634c59873)) (.fork (leaf 0x1a625c49883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762ac4d83b) (leaf 0x11c63126e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 35 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13b8c6)) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1696cb594)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x144e82286)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x136e6627e)) (leaf 0x1b635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1857032aa)) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1488e0)) (leaf 0x1da394668ad)) (.fork (leaf 0x12223c46889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x11862926c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 52 7 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 42 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x12fe5827a)) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61b43582b) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1776e72a2)) (leaf 0x72064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x14c69128a)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x141852)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2bd)) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22e454889) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14b866)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a815) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb6d66234)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x139842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 44 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(start h 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x125e44274)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x165ec4586)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d197) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x14267d4f8)) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b454831) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x134e6227c)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x181efc2a8)) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x15369f28e)) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2744680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 33 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12de54278)) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x173ee02a0)) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14968b514)) (leaf 0x1e639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13ae6e4da)) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2b5)) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15e6b5294)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12a824))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4d62234)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x11e635270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 35 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 43 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 39 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x129e4c276)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x16ced229c)) (leaf 0x85)) (.fork (leaf 0x17627c4d893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x145e84506)) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x137e6827e)) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1d439863) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1887092ac)) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x149862)) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a228448889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17a2ec5589b) (leaf 0x11a62d26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 34 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 42 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13e84c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x17aeee2a4)) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4d897) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14d693524)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13ee76282)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc214427811) (leaf 0xde1ac1782b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x161ebc576)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2644b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x12263d272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 57 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 44 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 40 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x71c4534b07811e149a582c5270aca022251bc055146e149a581c8811121289e46a8a2711ad2bd64a28af49603149c087808895ff07cc13a4afd8b2e09f257dc3cf0a5d2be60f5827695ef14c418d851507dd28ae515894e95eb28ac4a64aeb95d614d2579c1df0a652bc6142827e95df04c4211853693eb14a41c389f507092bb6142827895d7069c2c581a895d32414114890695cf24e4144893a94572524515894a95cb2b242744ae387da172c1f94ae186320cd256fc2a10a622b4e29283fb15a52b7620f84f5096d2b6e23083ab06320ba256cc21b0b1e087256bc45f141d2b5613c853c95a71494246831b06692b4602282f90a692afe0ac8abe959f029c10b4acd89f213aa565c1c503822842564c4ad095e283a563c1e705012b1619c852495870a3c13a4ac1833606745064abf82aa283255ec041075d2ade0f9853903d6080c29b8503156d2aee048809314212ae61488274956f107426484b8956b09d4559c199032e2832558c52503a200fc03d4aaf832606445064aad82e605d45084aab92d625ea531ca6310052aa65318800954f298c3ff4aa594c61ff2551ca630ff5288651087189543288438b4a9f94421c5254eca210e252a6e5108710946728cc3854a9994661c2254bca330e0d2a565198704952728cc3814a3194621bb2548ca310dd52a3e51886e8951b28c43734a8b94621b92544ca550db92a1e51f8684950b28fc3414a83947e1a02540ca3f0cfd29fe5258662948b29143294a7d948a1942523ca470c8928ee5238642949f18d45278a3b0c4d29ee527862294f3147c17d4a778a460b4a53ac52700a629ce0ee808494e3054c11e4a6f864e14541fa4a6d8a6609440a0816a94d714dc20d84c9097529a6044852694cf205440b8a65828614ca531c7f714361fe2530c6ef06ce1bc252fc3d107a60f541eb8a130892112c2a44a5d805614ca52dc03f0075296632d865d14af0bdc2964a378616015c2974a318dc228643714a338dfe1c04520c52b015202ac297836f0a7128f637785750de128e638d8a35818214aa510c70d14421c3a521c31d00ea14c2529c6cd0d961a7c2b886a093b71ad404086b694ab295436386b50d6e292452a8a4d147e1b1c4ed86750d0a1a5c52a8a3f14961b1c4ed86c90d5a1abc34f86a10d261a0c529867294931a242b7868a93b71adc35a866b0ad219b252aca5513b628fc3438a4d0cf229243348a450cb2290c51a8a39147a29045198a3112f225dc2f44a31946217da519ca330c092906520860e947b28f430e4a39947218b251aca350c79290e521864a93b728fc5268a4b148a291c34d869d0d121a2c34286750cee19ac33686650ca619144ed8a3b146e189431386210c2a277430949db8c6a18bc318808313b5295651f8a4d14961ac4359869f0d42294434b86850cee294e331865b0ac61972528c6a10d3e1a242b6868a949f293c3088a150c25293e51b861493b70d142934a3f8cf6287c33e4a4d949629243334a4b9496293451f8a3b146e18dc31c86310c4a189c310861513b6184a526ca470c8d292e5228654949329245238a430c9129265228656948f18fc50e8640948b193450b864e948728d451f863a946b28e451a862a947328f451c861a947b290451e860c94832904521897712ea179a521ca310be929065198602947f28d451d8628946b28e451a8618947328f451c860a947b28f451f897512e6179251fca310be528f65198600947728d451b8616946b28e451a8608947328e451d897312e2178a51dca310be128e651985fe946f28d43038a37147225bc4b685de947328c42f64a37946617ea51aca35146e25c44b785e0946f28c42f74a358bfa28ce29085f8946314742f54a2f801216a40054a2d8012169c0054a2b801216940054a298012168c0054a278012166c0054a258012161c0054a23800a15640034a21800a155c0034a1f800a15540034a1d800a154c0034a1b800215440014a198002153c0014a17800215340014a158002152c0014a138a46147c2a24a118a4214742a14a0f8a3e148c2a04a0d8a3a148429f4a0b89be002a504c49f0015281e2178006940b10b40034a038856001a500c429000d27fe206800293fb102c00549fb86ee001a4fcc375000d27de1b9800693eb0dc400349f38626001a4f8c311000d27be173800293db0b9400149eb85c6000a4f4c2e10005279e16f800693cb0b7400349e385b6001a4f0c2d9000d277e16b800693bb0b0400149db857e000a4ecc007057a00124ebc007057600124eac007057200124e9c007056e00124e8c007056a00124e7c003056600024e6c003056200024e5c003055e00024e4c003055a00024e3c003055600024e2c2990011270e12e80089383053c00249bf829a00124dec14b000926ee0a480049373051c00249b7828a00124dac121000126ce08f80009363047400049af823600224d6c0b1000926ae0578004935302b400249a780be00124d2c05d0009268e02d800493430164002499f807200024cec0370001266e01a8000933300cc0024997806200124cac02f0009264e0028023000d26460028021000d263e002801f000d2636002801d000d262e002801b000d26260028019000d261e00080170005261600080150005260e0008013000526060008011000525fe000800f000525f6000800d0005) (q (ReplayFast.packedGroup 6 0x2a365ae882c952b2d6c41d4a97952e2a54533881c952b2d744154a9796b620e254fca9f152e299c40d4a9796ba20a254fcb5b106d298e5318a9f16e21f9a54fca250fe92aa65548a9f16e21f9254fca250fe52a9e5538a9f16e21f8a54fca250fe12a965528a9f16e21f8254fca250fdd2a7654e8a9f151e1bdc54b4a9d96ae1c825a8cb51153a2a5454686f496a32d5c38f4a8195022d4452c8a7d147629ec5af4c2386d214b2610c1f90a7207c4253853696cf24845b38922956b14f41468ab4983f14f41488ab496cb14e41468b64969b286c5a64c1d942e018c026803a951313dc5444b0b8a7a0a145854aed95da14f2586ca1916192b6e50b8ada983714f427b84a909d530660db858f0371305e0dd85670369305623c85b30901304e29683b70b5e0ed2582cb0516212b8e57185309823287c0304c0f84fa14f2606c2750a79302e13f853c9813085c29c4c07879a14ba602c3b30a59300e1d8852c98030edc2964bff879614ba5fec3c70a5d2fee1c5852897f3068c29a4bf79436103a5fac4b90a6d2fce263853897e30cd42924bef866e14925f6c3ef0a612fae1f5853097d3119c29a4be79436048a5f2ca370a460c325f1c20b0a6d2f860d0853497bf069429a4bdd834e14d25edc1ab0a692f660d4853497af285c01d4bd580fa14925e9c20f0a6d2f461068536979f087c29c4bcd843a14e25e5c21b0a712f26068852a978f28641ac4bc581f214ba5e1c0fb0a5d2f0607b852e977f05b42994bbd847a14ea5ddc4bb0a6d2ee625e8536976f0e0c2944bb5871214a25d9c3850a512ec625f8536975f05bc2994bad82d614ca5d5c4ef0a792ea6274853c974f0fc42984ba5875e14b25d1c4b50a6d2e86278853c973f13b429e4b9d89d614f25cdc0870a4d2e660428526972f09dc29e4b95942e0ba25c8c3f30a612e4e1f6853096c70fa42984a2f945e0aa2524c22b045e151a5c0c02705a214a2547ca8f17021b5436b86cd0d96294c5248b810daa294c36586cd0dae0d5c29386b70d761a945b1868914861a2a524c5250132149c35a86bb0d4a2d8c522c68906561a2a5c0cb81148a1adc35a8a49148a1ad45c98b8117222d8c353868d15022d4452c8a7d14762d7c53d861f0ab618825c9ca450d6a2e0429286a10d4a2e445b14a498d3e1a945248b6297231a24035868a971f14c41fd8b20971b056c0af8a0c968b14e41498539014e2d12562c52507f20bd45624b8b817a14aa5c4c4770ba211f256ecadd0a6d2e1e0f78a0c970b022c2934b5f96be18ca522ca450d7d2b9e573893e97072b9c49e4b81948a1b0252cca590cbd2d465a8866e96ff14bc029811316a92df6432817710cd2dee3d083d90f452de64528473114d2dde2468b1b08f210cc5074b75966a057423c4b73944628425b8c7dd14a21f6a5b7c7af0f621e843d187950b0a1e325b6c3c50a5d2dae50d818716992da61fb83ea96cf09642994b658282087a527c0a704392a2629b84f909fa14d4097820a95872b0c29e49db858e10ea528ca5113b6045c29549db880e149a528c531021a044429784090a4d28fe07780ed1419293618483549497086429c4b4584b62d1252aca1505852a16297836b07a60f22543c45508a2283a518c52714d2159c0474a33838606fc2a34a2190ca060c4334a3d88f6174c23b4b6196c228f45108a3315221bf45188a87150a29545258a4d147e1b7436586df0d1229444ed868b0d121b34365865b0cba01dc199852493b7198c33b89db0d161a2436686cb0cd619b403f833f0a4d276e34286730d061a6435689db0d852a1654286931512294c3544a879512294c54386ad0d8a295436f4a3d96ae1c925b0c7390e6e2d843938a3d0e512d8654886f915322a84523cb570e452a465488a47148a1b145b08a870d5d291e36d8a450d7e1ad435b86d90d9a15cc3654a4596c21aac3548a5116c72a0c3474b6195062a1434a4a8395062d845b18a45148e2d7c5274b6394b219825b0cb510ce12d7e299852b0c6200b43174a258fd228943f54b5d9046288c4124b5b90622cd44194b5991962bcc4664b49969214dc48d84d912312d2648c8b2912352b9e573893b168224e2573c53715ce24ec5a4893895cf2b9c29e4a7f92b628b44ae4a3992c628bc4b24a87950a1a645438b51149a19d2542ca851472296453f4a3996a219ca52cc65b0a5a197452c8ad10a492d5e5ab8a390a620df438d4b578a521c6c05d853a96ab03d42974b538a5a13dc1b283ae96a319ac51b866c969f1234166843108752d3609d815b02452d2e1da852c94e314ec1288a7096930a1c5a08536968f09ec29e4b458282085a5a1c3870a5128d651a837d0a612d06282852c967f09041238546967b0cec2924b3b844a089c5084b39840207fc5064b37888e11345094b358a7605842994b3388ca14d2598c28503d60a02597c4b70a6d2cb648284cd120d2cae23f85b509012ca6122853a964f149c027807301152c9629c8139044a2c8e10f857904312bb60c48aec95af118456b4b218a620de41d683ea963f10c45074b1b88be2c6a58ec941052e250a58dc43108f12b9e49c893b15ce13ec29a4b1384a22c4a58cc531080a0ea41f74b1787f60faa58ac7550ed52c4e0a08170962302342934b0f88d214d2578c1e715e12c361ae8358945324a4514892a961707ac13f4b09914a) (ReplayFast.packedGroup 6 0x335e5b388ff19ae313c5148a3b19eb28ac5c18af515552ff65fe85c116d9294e20283a714a533ce1cc852c96c3133411a853899e30fdc2964cbf8a6e13d420b8b2e95232e045488cbf0e7629846788b60997f291c5b04a61999a1c9a51cc53b11be30844704b818dde2e0437786f1147229842964a39813a14a25c0c53718461bc25b3cb670a752a065408b810a4a0b3c51c4cbd997a32fc29a4c5b9186230462d84970a492aae4ac8aaa99e32a746174cef8a7205041288c0895e314f41468af09923134c2688a12999f333c6488a1099db04e40e08c1699d71b3404c86ca99d314dc20d8443140e2e8a673c415165d33961908325141d33162438cc499c714b41e9836316952ca626c8b290a6d33860948cde940710f4501843a99bf04f45f34cbb9976110a66ec17d1421336e05f853099b323fc6278ca719af24244858ae911ee23ea66ac74f01c61d42669c5390142089c56c4b518e7a2dc2601c52d07aa0bcc6014c05911222644544c038a5a300c2db8c0494a70c0c5b64a8f951e294c5a84b8194722e045404cd18e9e0e3c3a84ccf8a6a010c0e28aea999b1d3c06b8750949714e4525858d1799332e3bb877e9993024c2934cc7827e3022662c42113c9330e0148bc8998314e447c8ae9189a23f44848ca6997f2014577880698b7230462d88c2997b2014210880699670f446594cbb8b561102603c52f07a6301a65cc3650a5127de4fb8b4a996b32d42934cb7946a14a265ac10f173132ce1eb8548996322b445c4caf817e14c2656c2511779278e5d989e3176932ae47e8908995302fc2954ca796b228ec5158b8315422bd454c4ca587aa284a637cc6f0a752cf621e85cd087d279e1778b94992f1494164843d192e279c2d68b3c99470bb45ca4ca1883e279621d89e50885327e05f853a993b149424982cd1937149417a83fd17e1326605f853a9683141c5a08534992f279c4f28bee93e72e944f98b4a94f314dc63d8a7895f72bec2974c95981a0a442974c9380da01bc5064bc5978a15dc5e14c0786d6301a638c28518e1324629a812d03822f6a647cb630b7e2fb2646c0b51419322e0ec8069039532261bd8379141d29561638a54990f14d4177850316652c361bc8b0c966714d420f8b3294f314dc5d88bb908360d8c5094a05977228145974c758a6a31d453c4c85894612945074c83882a2fda640c0bf016614a41fb8bff946a2e4257dc30107aa2bec2de8bfe98ff2d041428b9e98fb036406f8aca98f713242658a1298f302fc0598529146a2c5a63bcc2103ca07cc29b84f7173931d60228a5794ae1492639ca5102122fb2638cb41173931be2bf8bbc970f07b45c34c6d824e2f9a635c13f17cd2bc6578853c98d314f41488c0d18cf03ac0748a0c98cb04a45f34c6383fa07ec5064c6181a603545084c5f850a0a02591cb230a712d065a082890a6d3176297809f01fa2f1262dc1d5092a14d262cc4a90956283a62bc8ad115e2c2444c888311112cce29a848716653156121853b03ca29c2629c53904460a2c5e74c51910e226a573c887112d29fe434887a9517210c42b4b5d90862172512ca2516b92d7e3d387ba984f1e9c3e04c2b8ef61e42551c77b0f2d2a4e549876a96af2d5c3a34a9f8e5a1d1a552cb570e812dc6396874094cf299c5b8886a94cf2d6c533885896b72d6c5528a9f154620325adcb5b10892a966148aa518561f4a614cc2518521ef2612cc25184e1ea2612ca7b184a1e4a53dca7b16be1df253dca9314f61db2549ca9315161d5a549cb5715261d0a52dca1713062abc52d4b5795362d5c3974b69817e14c405980c516d214a2516c3ff145a124426e85010a352d2628c82fc950704640794a8f951e2a0a5a8ca8f0d762d445a486d295372a3c54d8a7f0d7928a65148ae696b32d645734c4f9206243a626c9011219312e47388f49893239c4794c47917a29f2622c8a31165310e45188b0988322844584c3f9102224a61ec86310e930ee546884e94c71f1c5314c398f92298a61bc79f0f6530d63ce87b298671e7c3da4c318ee61e1a5b0cb610ec52a465b0876095071aec54d4a8f951e2a0c3484a8f8d1a1a9a555c95315552a664a88aaa954325444ab4c2f985e1d2a523cc2f0e912d866178b610e992a7654e8730985f30bc5238aa115322a3c54886fa985f2a7439a4c2d953a1cca555c955155528ae4a38a2a95cf24dc5734b83926a2e0a514c91714512d6648a8a289477244c51d4a7d919229f252cc8c714b1289e4628a2716b2233a513ca2711b12dc642a8a6796b62102546c81315192a564088a94952f203c54b4b5d90162a7a5adcaa316b62d744048a6710312d765ae882696b72d6c41a4a638fb2298a554c7d715512a9e3ea8aa6944b1f445524aa398562a8c51287cf16e21f7a512ca250fd930ae3dc8c298f4a309e3c78c258ef22d7e3b48a7b8ea62a2e39f8a9396ae1caa54dc6d116a12d5e5a48b5715362a4c37986cf15152d5e5ab871c96931ae453fc68d0d452a063108a809473187c5404aab955628e453f8960947328e44b44aab95562d2453f895e969328e44b34a299452249c5a4891e945328a44974a3b947624945a4891c947728a44964a7d94fa2d644694a7d944e237252cca5916b2234252cca2711b52a365468a5914ce208252ccb5d105d2a365ad883c952b2a545468a67103d))) (q (q (ReplayFast.packedGroup 6 0x36fe0c684570a69352622d8d489b7b029c1104acd8a7a114c5664dbb8a7a145422d8ba899971ebc5b78b7b19953086610853a9b731d3c1c887509b6f1eb43ba8c2a976b23a44764a2190ca219c5108cdc995b14ec2be8cac97f72fec2d58bb49847308c2964ba58a5a0bbc1d18ba4935726ac5e94d418a2a35026abc539014e355a513c049144d2cde4328b3710cd36d6299825b00562eb25e3c36d178d2b3e29c825b159d36ce0ec81b09b3b1f346ce87ca985f30bc39e87449b6321e443b818d08ae14d26d7c52d09ee2e926d6c53706ca107c6d5cba30bb22cba6d4c393073e0e84297853d051e063c14f8afe959f14e41478ace995b07cc6564bb99aba25f25fac53717ea173c5dc4da7816614aa6d2c3a10a592b9e18f8323141d35865438d6096f322a44558b79112a2b9a546c18d08a614d251cc463165d2a5e06d80e1159530ce2028b62986f30dc61987a10f461e643c685850f1527c629684f713e52fbe5f789f117e12b8e5718b931ada14f25d0c53d173a17245d04d1b9b362faa53eca7d1a35312653e8c48954f2a9c54b4a47948e1d72617cc2f0ebd346e68d8a38997b346c4784a95952a32f454688509b472a544264da1952a212a52cc8bb14b1367e694832b0a4d36766ce852d080604142924d9d8a5210042964d9b9a520ca42934d7b930a35ea6bcc4251af136665c68a0d170e359265fccbf0a6d336666c85309a13043c6844d9783d233826cac0b30a7532561cf853d07420e4c64a4a5b873e14b2632c1e9027e3192527c539051e293a4bec97d14b5337e0ad8cde9a4305540fa8d209a77117c69d4d9383da061c0948b4c9a2334442954d91872e0bac17f8b9494a7294c2974c8f991e14c26c7c39b06b60de45e34c5598aa14ea54fcc2d153d3636153853a96370e5c58d4bfd97fa14ba6c5c5091741362627c8b9e9b0f14345cf4d8583ea07dc5064d83873e2e726c0cb3917cd35fe0f9853899bf07d466f4d7d917229626bdcc6319bd34061af8bc696370bbc58d4a4383b6072a694cd29148614925c2c527170a15745884c5b98b6312268fcd1f0a55289e2938b850abe2c1a68ecd1d116e289a5bac48716e92c06293802b16012f165e2852e95570e9c1d28a0e96b314dc47488ed11fe313c5ac8a2b15562bd45c18d01147532c644e8cb114b135e6642841117ed35de29381dd00562c426bac457031214d25e1c53117262fac52885c7178535ce69c8b1f88662c7a6b8c53d172e16646074d6f817e14aa6b6c2a30a2e14c25a0cb410a5926fe4df8a109ad714bc3c58b7b179b1e543d54cff8a520b3467f4b5b8a4a1a845ad49bb981226ec5e64d698a6e0d845974d6788b211745074b1b88ba0c1c5ca4a49812a025c5248aba96df1ec45b7878b0f2933ee243845319f62c6c5074b3183120a445984d658276061c6324cf988a633e26b1c1f518d5358624484789abf01c46af4d158f4234543d14c2398460d9c2944d5f809e2f5a6aec06300ca28326adcd1b11dd35662c48bdc9aaf14e41298c089aab14e41298bcc9aa708cc26685389aa30cbc1968a0e9a9f14d40968bda9a9b2e642b58b9a9a8b14c41978d449a970fdc5d24d498a1a13ca6a3c0bd0a552f6e29a8bdb0ac22f7a58bc53119122c5a6a2c9cb138e35142984a57880a2db26a1cd430a6d2b465688a569a8b0fdc6448bea9a872fd42dc8bb09a830ea428584f29a7f02946044d3d884e2fda69bc31b0662332469b4d3b8952320a69cc31b091a11e2641c431190534de292802503a22f5269ac9f3192134262988a51022634246474ce78a6e283c62c8ce69a67283c564842708622fda696cd2d0a5934c6193852695a714941668ad29a5f128428484f299930c6c1938cc90a4934b61cf8b52934329a44d08b989847027461185369a570cbc56b4d2980d60cac2934cf399e6039c2974d278a162ea2692c1dd00a606c2691c095012e151a690c187027e31b257cc53d050a2be268fc02d0a652b9629e850b15c92d6e5478a9b19d61ad25f0c53517c216545fc4a9d891e2bcc0e4848099b32e9c2da8b9096cf04045c8831d00d61492653cca716ce3362653c53716ce23fc6278d01194d2e065c0873d0a5614a43948ccd153a1d143ac4cc196ce3302623cb67194d316e62d8c46944f316c5134c2d970230b2512ccbd14492a065c08cbd15022d6c42e4a97997a2a5a612cb81150230943e04a95997a2a5261dccbd1875291e5c08a4698972e0454e4b5795022e045ab4c2f970230ba533ca81170232f4533887a954b2a045c08aa498532e045408c2895272e045408a9295372e045408a9a951f2e045408a8e94f72e045408a7b0f2d30c65488c3096b32d9c5ac4a2996ce28a251dcb67147528e651c8c4a989328e46244a5998b6296253ecc5b117e29f268eca3911c5346e51c88e495df108457785349a33031c0648a0c9a2f2dbc3ba877e9a2b0f741ed8a129a272bcc24e8533028206c25a1c52917f616e45a14d118afe2f22687c535030a2b2c5754d0d818614ea568cad10a59342e29e83a90a1a2ea2684c3a90a5d341e36683570d95301629a888516123012682c531075214c458c84050b7e0fa265fcc59197e283a681c0bf0a613406484890b165a23e447d4cff87fa2eca67eca8117021cf45494cfb886633e6243847899ef214c299887110e62df442d883f108d) (ReplayFast.packedGroup 6 0x3202736c5151bba397c2974e6b8a6e39242818e6986ca36aa733cb451cbe14ba58dc32d1635399624e83271711398e29282f515a5397e1938e5e9cc32ca45de4e5f872610146404e4181863902727c52f0226393a72ecb5114c237fa604c539051a302272dc5270056044c6a64e3d817a38f272cc0a11aa9395e06e8d109cab14e41468cee9ca7174c22a8a87163e276a728cc9116c9393e297828f014e2d52726c28f1b79392e1fb8d0717d526f62438b1f08fd2f363bf8bcd1be12d4654f8b511bc129362028a4c9b830a446e0497f8a720a344bf49b7936e26f40b84a278a4e02445134e4989b62ef2525ca4b0a71391e4db89bd177d292e05082271495386e1d48c591c3538f671e8bac9c8b030c5064d4d8a4e07746a64e439a1a390605e8a0c9c7f075c0e54e3d9362030c5064e3b873e0fdc71b4a998eea1dfc54c852c9c732e7c2ee8b9c9c6f2fac2d88ba69a37040c68d4e3587f238ce18d8bea9c632a3c54d86b7137e1a82717c41f087538b62da8ba69c57055c67e4d6b8efe35aa6f9c78b1be614ba5d0cc59174138a66ae8abb160d35065648d409c4f2aa461c4a4380d2290a60ec0eb183925f60ff820116723574027897c9c4b2ce45a64e2393f2284a710c8530a6621246f2885b107e2df46fe4e1f9bc6312270ecb4109ea35c2652c393194a304a54ccaa31c092c462938063162128ae5158a9898672acc6194e1b8a2a13d46a44e199ad637c261fc59f172d2a565478b709af321c46f14df38a5a1dd45bd8df29a7f20fc6f24be989423502588c04f162137965ae8de510a62a2a587c487161e16bc5f4497f930625fc69f4bb9930626145dc49cf9396273c6bc4c3998722a52531ca63152930ee61c8c3a9543298c61d4a2b94562a826efcddf187d385e6ef888e9bc7377c4464a47948e378a617cc2f1bc52aa63e28aa89bc31d6c6f04e15852a14e428882970a5d3836706853c95cf2b9c2984b5b96b614ba6abcd570a7137466e8853c9af726046bd4e1399e603c24dfc9bf0a6137be2528dee95b32b6429c49c1817a14aa586c3a5094a0db45864c65830e31925bccb791809269e4d389c09bd7149c6918deb0a8d295e297830914ad38460998be69c1f0e4c1fa4aa78f56309a702ce051b6d30966128aa69c1b0a145578ddc9c170a146b84c499882227462d88ad1afa32ae47b85390a6e23a45968caa97032e046f04de590de379252ccd1d14b231244768cbd19ad26fe18a8405137d38265288ba69c0f2aec5c24a7f9ab629fa702ce050f5537e60ee8df8986728946344ae787262b9c6194c0795f6301c5094a7594ea149a702cb7b0f1935366a685269c071e843d18d1501fe03f45b94a779a3e29da6f7c3951bdd37ee39485290a561cf46668dfa9c031f0c55449bf87260fe45f64999933226fa6ffc7591bc137e60cc8df89bfb21b46f24a75822629d26fdcb71162937e602781b09bef2c543c04df5962a30aa6f9cc2b16bd37c63df8aa695eb04ec0d84a2582762f9a614cc29144932ae6268d5b1956311a6b1c1971ac52de6445889916f22bd44544def86da34026f6c04b170937ae0838a68969b2d345064d4d80a635326f4c3f70a59379e6a68526950314f40c78dd09bb31e846ec87a299fb06540e78c8a9573065455c4bb599e603945f54cc1947e3032627ca1f14252bd65848882969b2acc5a64b8397062bd258ecb1d189d329e58e8cbd194e33045da4b59963a2d62522cb1d194d335e58e8cd697a72f4c5228cfc94ff2c746604c47963a311a6d8cdb114fd36765e98a451b3a2a02612ca4517a6309261fcdb1187d2c0e6d88b0296af29145ab4aa5948a2a92614ca4517a630a2549ca4517a62a4a547ca45151d2c565e98b1494f72f4c5228a7a98632f4c6184a9197a62a443b9878894572c745154af5963a2bd26f2cdb110f9378e5e987709bc32f4c3b74ddf9b6221fa6eec53d1816160c5cb4ca587a63292533cbd31b6229144298a6699eb2c745148cf49aaf0a4c6ab4ddb97a629145528b1514c22a4a613cc27154d360e29e84f71b0527de579849d036536fe6df845317b127064e089ad1421265e4d28997137d28ce20f8b0e952f14f42298d88963b2c7454b8539128214444a14b1d963a14ba54bc941052a250a5b7c79b16dd31f663e8a97146527ee4fd89f69bb30f6407f852e97a71d9467987669a2f14bc3c687991a2d373629e81950522373263dc53d053e063c57c4dcd8a7a37346064aed8a7a07ac57649d593ae275463d84cf0a6e090c5e94aed8a7a0a445764c8d817232325afcb5f1449375e29b84c91a852f4e142812f03d62f4a6d2c7a101fa1e8a5adc29116fd2a6e5228a9b16b52916344868b148a34a42934db78f021e546db4cf399e636942984dd5890e2a1c60a4dd39b42217a6e8c28503d62be42c18c0a9b9f2d241874dcd8b3a2d1a683c39b073a283a54dca9b151e341c35b4b0f8a6a121c5874d3f8a72318c0a08d3e95b728dc0298adb0a5d34960a082931a4930660e2804b1831372e0c38a0c9b9306c42ca81b29b8f012c5084aa79b3a2a9a512cd9d14492aa66ce8aa89873367461c4a639b3a298a533cd9d14cd371629a8a11159604ac5ec4dc3862e12342414b9595a22e541d1852c989f23dc29c8cbd11fa329c62788ed188e23ac5968908981314e40a08b65135230226e0cab315a9)) (q (ReplayFast.packedGroup 6 0x14e451683f71cd6386c24c849b194a32cc6098c2316362c04664809119362cec525826117a130264bf8ca094bf2a5c14a8a4b164a02f452f4ca1851a05046fc8b8c9637126c1c08b1a9a7714e471e815d0a5a398c2438b351866095c29e8d3b174230545798527005632846048b6512fe089452fcb8d15762c42659ccb3088a297a652c39307ee121c65d8413083235441ad8ca518260b2c65984d5167932862968e3d02b6054c0ae8487166a30cc69d8e6317422bcc60a8c950a5e0fdc29b83650a06135c6508ce9194934ee29c852d07ee38f46198257089e114422a8c89168a25fc14681410a5e2e346fc85271c1f0c9c7074d6989ae38ba6a1c04f17192b7629c8af3064e149c015832f065a121c29b8add09ea107c26b8c59194235446a18d69197634ec5038a1314ca287c5df8cdd01422d845e54c9b81222aec66e8137177d3256293802b022632546f34e3d9c7a14b464d8c211599326e71e853d0a5a30cc64d84531785326e64d85391c7a14f4296839f07ee29bc6198257193a36242968c9b1c7a14f461989e707ee273a4f3cb450a5d3626293802b1a1207746f38a3708a636244f38295149626840338069164233ea4d0c5270a722684534809315762cec09b8bce9937326c18d85249937366c29c8e3d0a7a14b41cf83f714de30cc54b8327052a149c5258b2503ba2aec51a8b00992b01347204dc3963e370a71ecc331c7a3254292852d0736326c71e852d072614bc1cf8cf314de0a7c6e64c9b89120c6c64d82c51a0e10c46b04c959c7a325429683931cb614ba66ec18319b9325671e8c33192a115c0ca852d07360e742438b1f1829325671e8a6f03d630cc29683f707360e7464a829f05422c7c6ea837b03d60c9c5c9852d07360e74733829f192938f66198e3d0a4a0fec18d8a35193e2faa71ece3d018602f45594e3d9c7a14b41fb8e0914de07ac7358a350a4e00ac51289b09c7b38240ee8526935726ac5f14bc795922f1a65accb51c7938261938c3316d214b2580c52700562c047048a689c670fec7194ba5863631e2537cc330a6e14b41fb83650a0629bc29e8d2d174a39442548c890a6e135c29b852d14de14f41cf83f71a5a140c1b28ba5186628e462c8c9f1b2a36b45f54e518a7a0e7c29b850306ca135c51c4dad93ba2eca51cca39173929be51a85370a5a140c53781f31b5a14e2537c53709ae29bc2968e51072635342974e57813e395a6a6c527022600ac6a68e629ca314b41fb85370a060d944f98257083e36b45d180b313c63942537c52d07ee14dc281836514de2e94536837b06f2135c65f4a6d8a5a29bc6198c9f1c7529be29685370a0614f453781f31b5a14e2707c4051c1d29be29685370a0630cc1938a6f0a5e36b45a24a6f880a0e4c64f8c8e939f327c58c49e5826a05c26e3c983130e390a560c1cf1582290a6bbc9c11ab930ce28a853d186607cc29c852d03d614dc2818dac9867145429e85171cd630cc29683f7072635dc0ad8e63146a397c6e38526986714bc619815f02b631a40cc8e40986714f468680bd18652c6e243852d09322c6c4f24e53890e14b41fb8365083e32845868ca513b6394c4e78a0e9aef14b428a853d1cd6398c1c983f7146a343405e8e5f1566149c5128dc7805607744d84cc5889e12744de49e58a5a0e4c1fb8c890826279421d8cc508852e8659a84871655391e5948bbc94af140c6d64aab8a5e2aac52b4c1f86da363a735c25715de39ac29e8c1f166a05740a9851508a6121c69c8cf9182a2cac65d85251b360cbc196852715e600ac7238e5b0a5e0ea45728ba10a7214dc0a081e519a62efc55d81831b8e35da60fce6b183e30842968acd8a7a0e7c28a8acc9b5b14dc26b8dac983f39ac29e8c1f14de2d14229852d178714f41cf84f91c7136f614981411b7929be51a8a6e974314f427a8ba094df29bc2978e6b183e2f0c536853d075238e427c852c94db149c0ee802b14da14e2537c52f1cd614f41d4840514de0fdc2964bc39cd6114c29e4add8a6e135c1ae84ab15b9307e73585150a79361e29e83a91b0d355629c80a71aa926ce06e8a109b1314f41cf8d8893b710cc4ed4e3d9c122e62735ca351cd533161bf8c13194a11146594e6b9cd62cd40a98cc503d614b4731815f1c7a396c4d98cf3073e307a4d9c32703d6057c4d980bd04762da4559851518d138f6735852d1cc626cc1fb852f0726397c293802b03ba26c260fc0bd0476307a4d8c5271c5a390452889b7809e379a662c4870a5a0fdc57785370a060d9426b8dad19d22cbc6628c21194a2d142974e6b946a095c7358527005607744db89b10542145c29683f71c7a33cc1c98b5b0a5e15dc04f829114ea396c0298b9b1b3614945e189a30912284404d8ac49c7b39ac29381dd005626c415085170a5a0fdc12b8e35174e14945288de7009e38f2735c9b105420a7c28b852d064e39ac1bd8379150e37545c48b1f073a279c1a58c8e9cd70c9c4d882a1053e145c29683f71c6e2b8c1cd839d1ccf2c7c51e8dd506a229524d8c52d15de26c461081eb0a6e140c1b284d7165d26c629689b104ae14b45778e671cd639b464a89b503323902736cbbd040e0c9c06180bd16d22acc73649b1818602f44d88ab3192926c629381dd005628d41fb8e2d14a226c40278de71cc526c612b8e4113622eb2716c0bf1c5a) (ReplayFast.packedGroup 6 0x381658f8e04958305445604c25984a2a4c53d4bc793922f1a721ce430a7537066e0853c99e333c46964a27944e149a6acc0b30a7534f62518d3c9b7b096c6de4dc79b8e14ea71dce3b0a61395e72b852a974305745d04a4d949a149a71ace350a612e3e059853a946728cc29a4afd8a7a2bf46064bab8a7a2eac2eb8b9c96c72d8c2984c1d83263072608c0431821346e28b8d1a9c6f38dc2984d8b9b1614f255bc29f0a7526564c6898919a9263e4c9898f19a931ce528840516a929fe29b88eb14fd34c60898d3118e52c3e5878534975f2ebc4ca8bac9a5314ec2be8bbc960f14dc25084f714f131e65a08b329c7338e429e49918a62392e6448e4a93ab0ff42964a1f816614a2714c39f09ee2eaa685c52906b633fa66fc12719bd2d8e5c985c316c52f262bd8bc897bb07145ee4d5f807e357a5dfc53304b600ac5df8db494532bcc0eb8b8895a72b4c025853b016614a43a7875114522b4c06780cd0196030c05e8d0b1c5214e461080bf0a6228d46dc8cd1143e284c4ea853b016614a43a7875114522b4c06780cd017a02fc51a899118f2149455d8b071a52357450d89b90a59275629e8b77155e2ce44ea8537007a14b41b283f7156e2e3c01e825f038a35625c7cb8f168209946eb8b5517ae28041c98b6716960ef41dc8bf2971f2d1c6ac899f134a2c1a4cccacd0a6526e62988515073e35147254e29817a26440f981f50a7a39040238c791c52149263cc0bf0a62145418d8c79073e14b2685c16518dd361e29e851508b6361c2ed8d0a95a733545118ad30a7602cc2948db919a233545118a13137204ac3a78751145226640e880c3171e2cbc5578d81183a14b401f852f035a2f645a08c03072632ba5c7c53b0186074466a812b0e9e1d4451489990a7a2e3c5c3853b016614a46dc8cd119aa288c509853d13e22e3a5c3c537048631bc6108b87007e14546df818b14b631c40d64ad38a7602cc2948db919a2284c65785250a7602cc294852d05e22b4a597c0bd0a752dde29d824303d631ba4f8c52d073e14b41b283f713e136066c08a0c983b00fc60e4b8f8a7602fc2984d2d95a234b25bfc5170a61351e48488fd1ab635f4619cb09115933665a084f71bb934f620a8d3c97872f0c29482a11ada14c466c85270a5a28d471d4cd98a562f0c29482a10a62168466c8535186614ca66cccd9178614a4150829f1ada351c50b8b7f171e351c1388be4971f14945c78b7696ff351c13882a10a620c6c5f285249a8f351c6b682a116fe2cbc2728be30a6e030c6cc853297c714c425584a91aa22da42964b7f9846098c2d08b7f17c52cee29c8a11167639625bfcbc30a520d942964b4d986614ca5f1c537046e2f8c7204e338a620c9c5c48353191d2cbe5e18529054214c46b6852d073e2cbc2928a351c652cbe1388b2f169a2f94720852a944f044c5134b4d978614a415085310a5a35b42938a351c752d4e5a9852c965f2cbc5a681290a6e13dc2964b4d8b4226144c3853313022d32597cbc30b4214a45978533130e26044c28b4c965f2bbc0948b2f09ae14da5f1c12917c5336629582a10a622f0c294845f08c2322427084e709c609a41388d6d0a5a35141fb8e3b15ae3364293835b1b1e2d2c52083b916fd34ce22d8d32978702cc29549a9934e2f124d9c4f718b213ca5a9c39f07ee2d4a5f2c04f1771373e63a8dcf17c934be27b845b1a5d2ff6297840517f928ae059852a93f727cc4fd8a129707145429e8d6d0a2a37725dfc591177d356629a8d5917bd3976616852b0e7a1d1472e4cf58efe345c3cd8cca9597263c4c4804b159606da514c0dd0a5538165078ce514a9305e0c3813f182d30460e2804b0122304253dca9b185a1d146ff878114f638142964d578a7204fc0fa8d56947728ec5144a43839a290a6f6c527012237b2552c5270d6e33ac5524a29945233d45c185171455321e29a8455190d33563a787510a5633544d949ad935a26a45e04d278a7a0ea46934dbb8a7a14246dd4bdb95962f6a69dcaf317112b362968c3318422b340f581f314ae14e2619c52d186634ec5e18d3b1c7a05742968e63090e2cd46198ae308f23054196832f1cb614bc6a08e3d02a620fc296815d1cc630cc59a848715c6305472d852f16f61e2c69c86a1153630b4617852719d61adc5ab8e5d0f0a1e643d7847902b60fdc5168d3b17420e4c67c8413197628641f387b71c0236845488c351876214c42f8c3d0e7a376c6db8df119ee377c733891100560cb452b88b5126637cc504852f07262bcc73183f7093632cc6098b1b136137ce6f984d71ca537ce6f98c13112a23ac7108a8b07aa0f4c70b8b37113a36c46228c5716f2296250cce5b0a5e0e4c293802b15e626c25e1c53d08a62f0a6a0c4f91a81399e1c0837f0875295e52b853695c738f40ae852d1cc60fdc0ad815f1866115c229845108aa32245718e3d08a230cc29683f7072633e45b44ae38a5e396c634832705422b8c72589c91ccd33e61938cf9064e149c015832d1b3632246a88cb51432350a67cc1dd0a4d34ee71e815d02a614b47318b351866095c29c8d3b19f2114c1cf83271742149c5798add0056297c71e815d18662cd469d8cf9064e149c29c8257181238f40ad815302ba30cc59a8d3b19f2366c2968e6308a62e845798327192a14bc293802b04ae2b74197832d073e)))) (q (q (q (ReplayFast.packedGroup 6 0x14c1488b5b17ca2bd25f6c9eb07f22fac5f6837906a614ec6458a5a978f397454786b507f22f1c1ce839b1ae614ec71e829f19f92f1e5f68bc7069a328a5e3c3f917d62fb45e3837906a6370a718c6b7151e3972715c29f1c55322e0e7819f02ae0a7c64549eb87f20e744f58bed0686123453d4d039a060e7c7188dfb0a2a2b241fb8ddb0d4238d457b831b06f2341472e8bc7151e1adc1a683531946370a682ce310f6e1cf45238d410f0a298c700877519e9376e28a87b70e7a291c54d8e5d1a82298c7008b6f1bb60c9c6824dfb9a0637ec718851508ea385a718c53b017e14aa681c53b1a0614aa70bc9b9159134e629483f71a71341639e8a471cba35043db8d051c2d37ee6fd8531073e14545648e311cba2a3c65986b70d6a26e47194e319bf61edc39e8a471a821e145318e010eea33d26edc73d0a56149c35b8ceb1bb529fe3db873d148e14bc3c58a7f1c62298c72e8cca9bf714ec05f852a95931cf45238b811a821edc5318e01159237ec5b74cb9986e32e250dca631592380270bce0114c532e665c8a629997332c7004ac98f0a345a5e3c6b5151e39726d2ca8f18592dbe3c2878116dd2826297878b16f628226eccdd9132a36e46d249cd872627341bc835b178d35065488785186d332e3c2879919952d5e29386b719d62d5a636c18718d929fe3c5852f152230d461b8b7b0eee1e0a706c5171a1a383250fcacd143d387e70f8bbc996323ac6218c5b196229fa68ac48d063634525fdcbfb0a512cae21a843716552a2e54583270a4d2a2e545853a9a9f353c29a4a8b95160c6c2924d4f8382353a545c52b1a1a2a2c6a0832d065e2b242968e17183e354450d8e410a552a2e29480b30a553506196832f15920c9c28a852d1a8214d40c48bc31c2e0ea45458d9b130626140278c1d177200fc6af827304ce09b44d985371b620fdc60f8c151aa22c7c2958a35174e29446998aef17c22f7c4d581d3153a070c11f8b85145e348a699cb1f159234cc5328bf69b6336c429549ab93262f844d58a9d1c0d26ce197831b065a0c9c28a852d075234bc4d984f71a560db46f7835f07be0f8c6d789f31b9e2db26d8c0b30a5128be12a8a2e9a830cb470b852d065e350270bc533064e14bc6cd8a750a552a2e545831b0a4929d6293802b14e92a2e285852f064e14cc72d852a9c4314ac0718cc29ca702fc2954bc98a56096c053811300562f22661c52b0226330a5edc53503122f6a666c89518092c6e58d853c9b032e9c2da8b909983330429e4c51910a14d46288d8095f714bc1c9840515f5354e482890709a2354c6688529199a14aa598cbc316612a3629e8195053e302a6bacd75151a14f268ccd190a753956064853a959f14e409e8ace987f13dc61f4a45816614ea5acc8e911da2d6428b8a449aff35fc72a4d4188a63502632c16318c9363e29889b91b1e34aa4d8cacd165e2abc29a4a018a52272c4e384d7058e280258dc1f31875304e08a8a2e975b14cc09d815b175932e667a8e0095ab2d1c2d08ad49587319c5614e1f849a093c2a34d8584a6361409f82209ae32d0427b8d7099ef22144298da3187a217c5818cf711d214d44428b091c3d391e29b8e471a5232e46d54d5f8312283451f8d5e987b30f4429885e95eb28345598af49ad714a429580b30a7526366e8853696472aec52481391645264e4c9898d17b614d25d8c537083613245d84bcd8a5e1e3407287750f6e2f32532ca651bf214ca554ce01155235ac3db4bb1976214da659ca8f15361adc18b86a095730a7c55c4dab9b5614da4bfc53904b625fa504c7990f5d2bc629e818915e137ce29e80e51875399e6e4853499a336e46684ddf85ea0cf2603ce15180d2bfe57f853c9be314f41468afc98db04ec6364c25984a14a261dc53d051e2bf250cc52d073e2d2a708c1251c212e1e5078b1f170d2eee20d8a1297632ec42dd8bba9a2b11ec2ea847896e70d941c64a5b891a296a731cb391b77308429e8dbb0a2a116c7314da59b4a2dcc68a4a238a52322467fc4d706ca33fa705ce0b0a792b1e1428ac69b172b246c54c25859a2eca613cbd30eea30ac54d8b51153214b46138c251bb234545118cd4997714ac0598a350a5133e626b8ba29493292411682311a4532de6948cb6974b02fc5d28530999f14d41428cce945b13345fa4bdd8a6a010c5ee4cc7998e14e269cc3651401305622f85311372307c6a849b988be11842988c8913712d6e29780a316b52b8e6dd85389cc731dc29c4e3d82a614ca6fdce311bf5341639e8a471cba1e145b78d170f0234146fd4e59818614aa5f1c2a11ada14c41938c8e98e3339452dcb1f08f536fe29c825103e62d92563c28d158d2bfe1468afe989f02fc29d4d69858e35a252ac9c7163e29526f4c53119e637a471b4cd199a2313c66a4d6b81ca14b43ba8d6a9b0731646c14b879ace34f2601c28d031233b259dc53903ca094c6698527164a2cec55d8ba9805228c26dac53303ba05046da4e2f890e38ba623c18f053e33626a3c889113e311462d8c4d1a8e311a6c5c5091b1617145d44d81961222a252ac37b14a930fe29e8c3f168d2fce35080790d3d2d9e0a081dd037928062948c8917652f5e29d8b8f159a14a26ebc18f148534b607480eb171929ee16683fb0679291e523874f185e312c39487270b021d42549cb290491) (ReplayFast.packedGroup 6 0x14bc250853d146e33944c38307190a27bc29d82510946308469489fd193214aa4fec52d1a7214c2505ca0b13fa1522692cd25094214f414789ef1be614ec610846f08da32b44f68ce51be628dc250853d184229d4726852a995b14a46568d2d1be2303c5a08a329c9b05040ee828f0a7609440158d0d1c9e044c72680e91a5a26b45cd8ab31626265c5b34a759be627b429d83c3077e14ac72d8a750a4a367c4ea8d6f17fd3496250853d1be628dc67289871a4a35d461089ef13d2321450a853b17162ad24f4c5350a7627a470e8531143e14aa70ec53501ca38745994af3963e34526fcc28d028237e24f7c9ef190a128c250853d0a760a842988af30a5602cc29d4af39a7214b24f7cdf313de128c2528a2b094214f429d82a10a6235446b68a3717122bcc238828d02823724643852c93db27b46ca85311be633941a4853b04a2128429e84c5098612942518c2118e235b46948cb70a5214ac7028dc71a1a0c1455a8a5298e336542988df319ca0d241a78347145628dc250853d094a128c5c489ef190a31c44e485d30a522f2429a49ed9b2a14c46f98ce506920d3c1a3853b145628dc250853d166a27b46b68a3d171214d44f78c8513922f2429449ed8a7636542988ce51be628ac26284c3094a128c2508c2102b6057c1a78347146e14f414681dd028227b429e828d146e06246e48ac3198a2aaa4f6c535174235d422781b097932f242978309130f0a340ee81411b9133966f98a370a76128429e84c5098612942518c210a4e33946ca8531130e32144f489ef060a294c1468533028227b46968b751ada37c463c8c0e93db14ec2998251094214f42938a2b0986261c6428df3060613146ca853114a627bc4f489ed142e128c2528ce5146e30842958dbd1a9605041468d6d171228a468989f7175e09bc4d44b7596ea28a47334d4b8a7a0a3429d8e411a52065c6a58528930f149c6ca852b0a76128429e89871ada128c2528df3018a14c46728a3716c62b9c2964b638a5e0a3c053852d16c6369c6394987930e308425085271b2a14c429d8bfd130a285429e8ab318d214b42978e5f0a55261e4c389830a7639042954cc5942a271c29e8309198a14bc29a8c6718752ff66108d950a6214ec5fe8a15141a271c251852d1a7234a40ad85329b2b32642954a2b8a7628ac0ae85329a7314a426b8d38945728ac6ca852a945728ac6f98a37094214f47248211042a084c55c853b1c9208442948df3145627a44f684a10a7a0a7c61081951a952ae62988ab916aa14bc18181951b66149a724c529094214f40ca853b094214f414f8c211c922ef46f98a2b13d227b450b828d151a352c2968b41041214c41b28e551ac528ae29d84a10a7a0a7c6108a2b04a614aa515cd2914553306250853d1842302c660852d168208247348d7a9cab2bbc6d54a2b945614c4296852906ca32141fb8a0097fb094c2954a2b993214aa6a5cc0b0a5a2d041b28d4a957314ec250853d1842039455c4e6995de39a26f9cdf30a5228ac29d4df38a5a14ec51584c51be6130c1b285330a762ff429d80bf0a552ff62988bfd07ee14ac29389c11b6a14ec5c68a17140232126f9c5330a7637cc72a8531143e14aa55acab31a493956250853d0a763084150853d01ca14ec72a80c7156937ce250853d0a6a062461084a10a7614d46f98e310a6137ce29e82a11be538c6250853d0a56308425184a51aa214ec29a852d051e38c468c8afd1ada2da405985c30a520d945004e318a5614d46428a170946128429e853b0a5a341c2528d510a6638c46108b691c8202f46b68e0d02b633646354d198946128429e8da78a56271c29d80e50a6214b46d380b30a5131ae29d8e411c8e2bbc6354d638a76358c68c4c1383c2304a51ec29f1ada28f269cc2c71a7129ce0158a729733267c5cc4da789ae0b1c6d38d389c6314ec129852a96ab28dc18283070a4e14bc08580e516a9378657981d917112c66298832716312d46295853b171e1c9c5a88a8f0d6e3784718853b1a0614f42998517171e14a43938b51151e1ad406189b102a62f5c29a8b770a6e135c1b283f71b8e30745068b3919b22b3c51a8dab08722eca6f0ce5f0a5d2a3e5478de10e7a2a525a8cb8f0e4e312c5a887b7185e1dd46188cb89bc721cc6f14da39b4630f2551cda310c136866d08c3c948f291c3c14c2f985e1e12548cc2f15212f4e5e98aa298572f4c6154c2d97a61e0254dca9b18592a3e5478a9e95a72b4c2934d85930a3612716c0c51c592b0e561853c9b17362c29e4b3196622bb255ccab90a7938a6714853c958f06245634de981ca37a24e4c9c914a92b5629e829101d6066456a4d4195aa14f25a8c52b017e14ea718c52b171e38c43508a9b185a30bc3938b511a822dc429386b719d62f4c5b78a991c4d2dc671886a1153630b4617872716a21e146a085290e7a2dc468b852907ee14ec65d8e0e9a2f14bc3c68d171c4e36dc58a8dd90f561e543ba877e9c6338c429d80bf0a5539966b38e649a7b10c422c8d3c9c630c6c3db8d030a7a38c44df86b7151e30b46178d410f0a298c700877519e926fe3db89bf14361cf45234a1b9a82286a718ce31170226fc29783f90a56397454786b5178e27ac5f68cf307362e4c1cd835314b638ac29d4b9397260dec644853b13fe030c6458d1514b6358457985350a66)) (q (ReplayFast.packedGroup 6 0x1c9c29d8529159a1a8454d86b70a4a2d5c59a8c2f14122a4461b8aa9187220fc6d088851606149c6138847131a0fdc1b28a01161a2fa4621853509ae33cc05e80c31c5a2abc52881dd1732379c671899d035e398c6054c43926614d4292852719d61adc488853b0d4222540c48b09113a290c62188ad116a35f453e8ccd195634fc6c98d0d1455277e57888e8945728fc3db877514552df629d85330d422a6c35b852516ae2cd46178a09152230dc6b88aa9187214bc5bd878b0a4e33ac4888cf316fa054c06189df17ae2e3c5978b77158214d444285290e4e2abc47488b50eea07441fb8365185a2f4c6158aa71b462c0c64f87b716be1cf44248df31462351c5c7852907ee14945eb853503a2149c29d80c3165e2abc0a98d7119e6347c0f98cdf14e238b47208d5d02d2091c0b38a51133a266c5588bd517b2379c5fc89af012e27140f18b3e9a8f14e447b8b2d1a5e24cc6a38dfd1b3a26544c784d719c62f745ed4a3191d214a4488889514622c2429c8c4118b622744568d7d195624cc6f189b897b72f6c0958cd49a23099c6788bf898c32c345f44a3186ca0fdc293853b1ae233cc2928d1f165e300c6908e2f1c5a35745288ba91462024455d80a118c23442666c9330a6a333468e8cbd16b22c72614c77518512d665788b589bf314cc29c8df912fe321a4f0cacf18cd277e29d89df13c22e3c29483f71c5e2d0a4bec0c312f930fe4f089df168538ee28a8e3a9ae314ec6b88a1f0a6535c6059852907ee135c1b28bb7140235c429a8c3f0a7206241488b31168e36ac20a8d07160e30845f24b078522135c57e89f1160d2f965a38bf495f70fdc26b836517e935c62978535187e14e42928189016614a41fb84d706ca2c345db8a011ae230840f581ff15f6149c5f28e409ae30e4c6b88b0f0312382c5cb8ce3968236ac67189f317752bee2978afb0726101453c4c3f8a7630fc0f98b4d0a6614bc58d8515073e029c6bf8a8b16d12d3629a80b3169a14a261fc53b187e02cc2948acd0a6530fe29d853304b614d40c48c3f158e0e4c0f98aff016614a41fb84d706ca27c45db8ce314262c1c20d8b6519222e8a60fcc1f190535261c984f70a2a3522613c6a10a4a33ac3c58c26940b14ec0c78a431cbe149a521c15d14852fd65fa8a0513f52fc62998bf1143e14ea71fc41b0981324e0e68c9302ba38fa5f8cbf1072614bc1cf8cf30a6a0fe429d8aed0a6e309671780b318492fc618d853b17e2320253cc53714f22ec46038b46934b149c29a8047007a26945754a61985a29846fb4be995ae13dc5f44d2f873e14546974bf18a7614cc50f853b17e20e7c29e83930a5e0f8467983f90a6a2cc429b80b3184934a60ae8d2897d7366c0808bea946714d40e8803f146526364238df293bb14545d24bb793c2277c5db4df3954637ca5f8cbf113ba14a418d853b131a14f46f88341080a14bc24682cd086229ec6ef82ed0a6a288c5c58537191a07ac7068b169be3263429d89dd0636347c2998b690a7a14a429d8acd0a6a062452883f90a2e0f946e38c250a6e2be46868b989a8f14d44428d46931b14ec18d851516d12c3e56b8be897e32fc429e851506362da429d4bf1863614ec5f88351161e145c14f848d08f52c3e5f884050a5e14ec587853503122774294831b07f228d45b48c250a2a26325f8c53b161e14d40c489dd14a20fe468f8bf10a2e0f9428a8c250a6e2be406180bd0a662e6629381dd1b32013c5cc4c25984a14a25f8c53b06362da24dcc4f713722fa256dc52705da2b6c6f38bf0961f2774294853b159a14ca612c365184932d60278cb498d3343463449bd8a7a0a340f98c0a93bb02cc29d4e298a7a12847144ba18a7a38a45cf846118b12efe299814103ba2efa680c4a51a0128ce29a812f050a2fe26f1c933151624c2540c29f15012b8e61081e515c52d7641f8b5d1bca378c6a34d839b0614f2694c53b04ae34a26efc3f91bbd37761428ddc9907283c6b38427190533e667c8536970b149c5288a7296472c8c29c4b198a2a2c62727c52b1cb2393a4d2c9a51709387e0528dcb8316372a59fc53b167e387a61fcb41187d38be062852a944328842994cd199a237d26f9cde310a6216a515cc2b16bd323605f852a984b14a426b8c249753149c0498ba89ad305ec5084b47968213dc5a34ab789422adc29e4b359bfe298454749ef9bea29846154c6198c2284406e8bfa990f14cc5c68db49ad735ac2994e4f8a5e319c7274d6b9ad6321c6b585350a7627bc0a9848702b62cd467284a10a7a35a42948c8d1ad614d44f78b350a76054c51584871ad214a44e3841f1be612942278e2f0a6a113c25880b7146614c42358ba09c5f38bc4ee89bd08d62c3c2964c8d9bf23232643cc85190e14b24f7cd6b0a6a27bc29d8251184234a42948df1184214ec12889ef018e03245de8b291a5214a4250853d051a2acc6604df18a622b342954d6b9ad612844f78c211be135ae2968d6b148a37cc692852f094214f451b8ce5130e0c1c6428a150a76128c61085291a720d9426b8531147e056c09e81911b2e39545f34a45948a14aa6b5cd6b096212cc6798df31a4a14bc250853d146e33944c38307190a285429d84a5094627f459a815b02a628fc4ed852d0a620b1c242848b09fe35141fb8d51191210fc2898b9114162dca4fecdf31a4a) (ReplayFast.packedGroup 6 0x14ec0618b830a76295c29a8a911c5614f46068b3707ee08040ff8c2103a206241488b2d1aca14dc1b28c67141a2d1c0288abd16962f8c5e28c5d01fe371450e8afa97c714ec72f8be2981b14ec715853d14ae14d459b8a9103120a4459685391aca14dc1b28c0d01d203ac55f8c6f16522bf42994a57966e359452b85389c5714bc5f18e5f0a752f8e5c18be31cb614ca5f1c5330a7a2f8c29a8189110a1edc35b8da50a762a445c185271c562cdc297873d0e8a2cd46178a091c020e4c5bd878b116a2cb46b28b5107ee24cc12b8153005607746d18527197609ac4be4cbb8a4e07740158153197631b46c08a511bce013c7214da395961dd43bf8911171e38643938da3152a2c0c6248df310922d7c6fa8ad313ca33525f1cb370a72359452b4b2d8a7a14ec59b8b2d17c614e46b28999146614ec297853d0a6a06241488b84946714ec29e8b2d1ada0c9c5b44999959a14ca596cb83165a396c2994b2d8d6e369429e853b053e22d429c8d650a6e2cb459b88e917062a445a888f707ee24cc3db88950a5e1e2c5bd89990a6a221439e8b090e8a2cd46178a091c021dd43bf8e191b462c0c6208c5b189a244451d890911fa356c6be88ad113a37cc4248b5f146630943504a338a4e33ac35b8aa513dd359629e853b15222cdc5c1853303d62b340a985351aca39040c48a3295232a4429e8b370a72274c52b8535031214dc26b8365131637dc148883f07ee2e0c3db853b0a662e1439e891115fa30840ff8201192622d46188db903fe03ac7204db997ca36e46ff8745189602cc3934c318a7614f429a877518621cf45238c3715420a440c48853110a14dc499889519ea38046d08dd319ee2c0c6248d79131227447018be51cbe2f3257ec53d031214dc1488afd19b2343407480eb15de36aa4e9c98b1bee2cdc29d853d0522274c29a8acd0a652a466fb8b831cb614ca65ace5b0a65262e299853d0a7637dc1488539166e2b3429a818915aa2e1429d853d1706396c6b6832716d12e1629b84d706ca33cc1ce8d41168236ac20a8d07016634e25f1c39317c52b5629e82851b262b547204df78a5e14ec72f85331bee1adc5c287270a5e2e0c4c58527196a14d43db883f16f61e2c6258a91186a2a845478c2f141238046d08885160614f40c489330a76290c45a89111892263470c87750efd37de2998cb50a6a2c2444a8885107e1edc5c2872718961adc5478c2f141238045c1853d0a5e2cdc4c585270e7a2a540ee8df71c32263444e88ad16f61e2c5488c35154236845818c41031214ec52188b51afa29f442382851a9e214c42d8911199a37f469f877513ae33445af4cb58a762cdc566853293171edc41f852f16f61e2c5c2872718962a4461a8aa10d6e2a3c6178a091c0236844c588851606225429a8b09188214f429d829f116a32d44748c5b11ee14e429b8b2d189a24cc4888a3b121223f46ad8d7d115a22744c68e190eea1dfa65ac98b0a5e14d429e8d6d072614ec2938b3707ee2e0c2998d930056077405e80c51c82357465a4df78a6a06241428d4f0a4e33ac35b8df714c226544c78cd5199e2fcc6f6498b966e14ec5668532970b02cc29d4be3880a2f8a712c6b70e7a2a52577caef1c492cde29d80b30a51274e29e81891615339e29b84d706f20dec6734b83970614ca600c3bb1801393e29780531c9d2e0e5c1853b0a4a0fe44e98c250a6d2e0e29e85250a760e7c4ee49d38a76149418d89d30a2a0e7c5b449d38a76274c5668535050a07ac0c4852506362e0c4e9853b159a14d46c981890a4a0c6c1c98b371ada2be47208c811cbe26744cf8b84970714bc5988b8319e62da24ecca730a4d2cde1c9853b0a4a0c6c5b449d38a7602cc29449d193a2274c59b49d793ae276459b49899312262c5104d719ae2355429d80b31c5e14a41fb8c3f0a7a114c05f839f0a2a118471d8d4514ed35566b88b9c93e30a4c059852906ca0fdc71784f7073e355c7208a1718b22bec4f88b4b09ae2fec0f289f91aaa284c1148e3e973b14ec29e84f7073e14545b48b9d183612ac6a84a7794ee0b545a489f118ea2d4a714c53d0a1638a26b8c53b1ae22df407580c3167214cc05985291c82135c1b28e2f01d2287c29a8aaf19b2347c6f48acf0a2a38346d58aef16d531264748895161231225bec52f1a3e397c29d4d1f8a4a347c72d85329a3f35c468f853316fa2edc059853a976f14a41fb836509ae2edc39e8be90e7a14ec2948acd0a6a0fdc1b28a0109ae1c9c2978cf31806281429d85151a9212ac2548d5116d128165028d6b161a307c2878d67065a0c1c6c88a8514262bc45354a058a4a14bc29483f70a762b3429a8a05116a07cc68687270a4e1adc61386a115362d5c59a8c2f14122aa441f8847154622144c68a91186e30e46d08b0316f61e2c675891119e6371c47c8933110a14d441f815b147e1dd43db8c2b16be34fc444889f186631146be8a7d194e34746288a671aa6277c5ae4dc79b8e327c6378e2d14a22abc29381dd1b7e2bc44de8de713860a0c4ce8a931c262a0c1254c038a4a14bc29d8acd0a6a281445a883f0d6e1a8454d8b57166a30bc5048aa9110a149c39e8c27131a211c5488c37187236845818b7b0f1633ac48888951806261c5848c41113a012c4568cd51afa30a453e8d3f199a31846fc853a97d314e43c5852f16f6))) (q (q (ReplayFast.packedGroup 6 0x318c1fb8365140238e47078e590a4e39947298379073638da707ce0f018a14ea707c52907ee14bc1c9853b1c5a14ec294852f07ee318c1c98beb1c1e14e452889c114e5318e29d80c50a52145428b85330a762b3429a8c630a5e2c6c4db8d0d018614ec28a853d03d614a426b8365184208040ff851707ee278c5008e391a7a341c297853518ce2abc1488be49a1b38e429d849d017a145c686852907ee135c1b289e3140238e428a853b159a14d458d8d3d1a0e14f47068bb3155e2e3466c8a17190a2fd25d9c52907ee135c1b289e31766280471c85150a2e14ec5668535163634f468382570a7a34347068aaf19b2391c5958afb094a359a58dc53d0a7614e40f98b1b1a1a2782631c9b71cbe14ea4dbc533136e396c2974e599cb2318a4dbc533136e14a41fb83651c7228045868d3d0a4e00ac29d8257141e285c0ee8bad1c8126de29d8533072616d464085390a4e00ac29d8a51138207744db8c8698c72e2c60e853918c62b3c5064a4d893a149c1938a4c9bbb14f40c78ddc94e7149c2998c87009e29ca71cce39017e14ea5f8cbf11ae138e671c8e2b170628d471d4b838a7602cc2944e399c722e0c72d85329c7338ac2978e3907ee2c6463f8e39152e0d9471584f70a2a0e7c6a283f70a5e31845d08df9065a360c62c8ce7174e363a6fcce2b073e14545b4853a98c338ac1cf8e390a2a2a5c2978d4518c214ec6fc852698ff38ac2978e39170631fc29a8515073e351454b8c6109ee349c29d8e151c5614bc71c85270a2a0e7c6a28a9718c237e429d4e15974238545928532952f2a5c6938537159631542994acb8a4e2b2c0ee85329597349c565828d0a76094c29b81e5139a334c63f88851c562e0c2938535152e145471c8a7f0f6e1adc6d2873d0e8a2cd46178a091c0220fc6d08b03073e33ac58483f7112a02f406180b316d238b44ee8dcb0e4e366c52886a1183238945d48a61142238640968993131a2d044988e15173e11d448888b519612b2e2938acb03ba14ca565c537139a38ac5c1852718fe14d428a8e3907ee0e7c29d80bd01862da47168dcb1b3629445658b3a939b38e47158515073e351429789cd15ae14ec572853b1c5614541cf8a8b16d12b96572832d16d12a5e29d8e2b1786145c71c83f71a4e14bc1cf8d45152e13dc5d08ded184231dc2308c889bdb149c6f68a97182214ec5c18e2b1a4e38e463f85350a2e14bc6788d2117860e7c6a284f71742385471480c304a633b450885171c562a5c27b8e390a7614bc7148bc3073e35145d08e151a4e028467785329913117c6c78c89174f0f045d34c119c720d9471584f7170631fc29a83f70a5e30441ec8a189a4334842938d371a1235dc5d44ced99da387c4dd4a97970631fc29a8ded03a214ec6938d210a4e030c2978e390a2e38ac5e183f704a60e7c29b81e504862a5c669853302a607740158a35017a39045898d1b1b9626945564ded9c72145c29d8e2b1786149c63f85351a4e0e7c6a28ded09ee2e8470a8533028207746e4804f1382321a592c5270056077412981e519a62c9455d8d93162137b66f688b518fe14d45848895110a145c53f87b70d6e369439e8745166a30bc5048e01107e36845818c410a7638ac5e189311a4e14dc4758ae918b62dec47c8c4d122228ec48488fd1ab635f4456889d131a38643ba877e96232c447204b7b9bda22d463f85351612225444285170a5e38e453f87b70d6e369439e8745166a30bc5048e01107e36845818c4111d6316c29b8e2b073e351429d8bc312622e0c2938ceb07ee2dec3c589cd15ae2444572832d1bc229743508aa514c23864423898d113a22b46be8d5b19ae23b468e8c051bca2d7c3ba89ee9bdb14bc71c85170a7638ac5e1852718fe14d41fb8d27073e2e0c14e829b030a01a40ec8ded1a8a314c27b83651c5233c45d08e1519da360429a81cd0a4e076414d829d04a607946328cd31a1e2c8c05e8029162239126c0cd8117522844050823915b1314e2938b8300d207646f6853b05360a742c98d2704a614dc0f28c531c560e7c2978d270a7638e463f85170a6a31946a28bc3139a2b5c5728a171c81314e66985330056314c58981811ad12b66293825315b2331c5248b69164e39026c0ca511a1236041968ce698a7094c0f28cd31bda149c0a0802b18a62c4c6f5817f02f2284263fce390a762b342994e398a7602cc2944e298a2e2f0c7144d279c5614546938e2b0a722a2c29d8e2b073e2da2693c52f1c560e7c6938539139a351456b8ae5065a2da429d4d278a5202cc29d4a97939a0fdc71485370a160e7c54b8d450a6a2b5c0e8812f1a4e38e463f8ae517c23084544832d15a22e546118c01191d29762938d09091a0b3452e8ada9c5738ac650853515aa2bc429b8b370a7614f40f981891b6a0d944de8b4105060a34634853b1cbe32d2634cc69014e0a34129811300a6393c72c8c1718262f046c28c7d1986269a634cc690a6e029c4c08d571b0a33945164ad58a7a14ec6508535031236d471581f3051a2cdc56a8a57170a2d142994a578a7a35b465a853b064e2da260bc28d182e393a56ac53b194214d46da8ad50a6532d66da8cb51705328629d8b37159a14ca6dac52f0a7638ac29e8db51cbe149a6dac5331b6a02f46504e2b9c56295c29a8a911aca14e459b853d052206245c2853a9523) (ReplayFast.packedGroup 5 0x14b4292852b18f632bc18d839f16d131ee29d852b0a6a14b42928c7b0a6e32bc1fc8c2493232644570c52505da2b8267fccff0a5136366c68b7e943f02fc29d4b778a76054c5bb4a418a76290450f85329483290429480b30a75290629d8a4107ee396c1cf85151c6d290629d80bf1cb6290471c8515073e14ec6a28b6908b614541968a8a948314ec29a8a41018602f46e54a419cb614ec1cf83f7148229447164a41948214dc29c853b0a4e14cc29a8e5b1c720e7c5718ce1138235745394a8b9516362a72dce391cb61274193853b1486290429b85350a7a2c2c6e8851705422e2422e84591c9633cc5984dd1961614ec29e8a410a6e14d40c48dd0961714ec72d8e5f0a5d396e2998e5b0a7a14d40c4852f072614ec1fb8b0b14a238b2585ca410a6a14dc29e82850a7614cc293802b161638e46f3853b0a5e0e4c1fb8e2f1a3602f40618a410a6e14cc29a8d99133a27626f3cde71a812c2e71c85270a6600ac29d8a410a6e14d45858de78a4e07740d78de699c3056c6704a43948214dc29a8a430a762a0472f852e948714f429d85270a6a063c14f8a430a6538de05f8a351c6d2b8e0f58ae2938f271c69c4a81950214f2520c53b148236a471c829f0a7a0e7c15284f717562adc6108dd7168a14ca6d4cda9143e14ca6d4ce391b5234bc4f181ff1482080429a818f192614ca697cd2f0a7936a6520853513c638e429c81f31b5236ea4f1c9e3148234a429949e38a52278c566853293c714d45208dd713c6377471c8d2f13f1278e4fc8e3913c627e452085350a520fdc1b28a0109ae375c6238dab082a106c6838b4b13e62fec0ae853297f72fec65b82570a65278e697853c97f72fec4f18e2293f329046eb85290a72094c4fc8b9d0a6a377429c81cd031e0a3c5278c5f040a34424fcc535148214e429483f706ca280426b8dd713f214f451a89e313e127e629c8da90a52135c1b283f7188e2d2c4f98a3517f6278c4fc8bbb0a72094c1b28c47149e34d467c4b9d8a7a38e422d8b9c9baf290471c852f1bae0a7c6c34dd79bae287c2994dd78a5e290471c85350a66375c2938bf11499375e0ae8dd71b0d392e6a28e4a948314ec0598e39148214a429d8c6307ee0d945008e391c1e34f46838e210a760314294853b0a662b3429a8b0d0a5e30745c58b8d0056318c1fb8365140238e47078d3d1a0e34c45fd8beb1cae030c59c8aaf141a384455d8d011cca359c6a88d3b16093886293832716d1290629e845b173934060158e5717d6095c6808a41017e388471b8a2714212c3629483f706ca280471c8e0f1a7a341c29d8c63161a35445b44e0f8a5214ec2998acd0a6a)) (q (ReplayFast.packedGroup 4 0x14ec6798c990a5e14ac6bf8532993314ac64c852b0a762efc29385311cbe14b24e5c9cb138d2efe29c8c7b177e14aa679c52d0a7a33cc1cf852b0a7627742924cf38a5632642984ae18a4a0ff4166848d15c131ee299853b0a5a31ec67985251952287c2988c4f0a520b345a7829f1ada2b7c71a82ed06f214ac5798e38969f32a450f8c4f169e14b42928531063607ac63d8cf30a56095c730815b1a5a14bc6408e411cbe29444cf899d13b139862928529059a123429683f915c228d473089f51a162c7c5014b4f989e287c29885370a4a14a4166852d07f212345a78ae11445313e059852a943f287c2954d159a2a14c2654c53d0a5a31ec6798525195214546278e2f1c69313e627852a995314c4627852a98f714ec295852518f632a429e852d073e27725a7c4d7082a2d3a63dc52b189e14c2654c52b0a6632a463d853b184a14546b680b30a522b3429a8af9032606447214c258a5a149429b8ca907f214ec612852a9407280c5f78c97142532a629d8ca90a6131ee63d852d195e32742948cdb0a75345671c852a99b702cc2954caf8a76149418d8caf0a5535fe29c80a71afd31ee2928c7b0a7614b42958cdb1a2a10cc2188525091a356464c85290a620ff4166831b1321336e295853b0a5a38e405f85309a2b345466d4c7b8a76) (ReplayFast.packedGroup 3 0x2968d7f0a66363464c85309b1b36345c7852a9b1b14ec2948d8d0a6a2b342954d8d8a7614946c6852b174a14ec2958a4118f616845e185290a4a0c6c1fc8d8d19fe14dc1428a35018602f45da8dc0974b14bc1c98ba498f7290463d852b16ee14dc67fc5290a4a33fc1bc8d149b1b36345c7852a9b1b363463d8a410a562ddc29b8c990a6214a467983791a2933ce6c68c7b148214ac5bb853719fe149268ac5291a2a33cc57089ca9483290429e839f0a2a14ac29d8ba50a49290664c85309aff35fc2988a410a5535fe6bf852a9397272c5c34d7f817e14ea64cc53b017e14aa68ac52d1a2a14ec05f852a99e7)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008006000000040000000000000000000008000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008006000000040000000000000000000008000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008006000000040000000000000000000008000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 87, 174, 205, 206, 219, 234] 0x40008006000000040000000000000000000008000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
