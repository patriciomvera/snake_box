import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4728c9)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcd593242)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4781f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1308b0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe65c5250)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1368bc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdbdb035e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10c611266)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6604c)) (.fork (leaf 0x13e2744d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf3de0258)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11d80a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x125643484)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c5786f)) (.fork (leaf 0x19226444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd4da2246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5563234)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11de34270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe0dba24c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x14227c4e89b)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11161b268)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11f88e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12d653278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd159b244)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10915f) (leaf 0x103e00260)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x129822)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1378be)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12689c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf7de825a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd85a9248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15629451883) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x109e0c264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x7)) (.fork (leaf 0x1722644b889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12b8a6)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x121e3c272)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1722dc5a8b3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2844f897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfedf625e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x120890)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13e84c)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3783f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xcf597242)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x102dfe260)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x117e2826c)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x10f18d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdcdb2362)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10d613424)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x6d05a)) (.fork (leaf 0x1762744d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf5de4258)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc05792f0)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13b846)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744c821) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc70881)) (.fork (leaf 0x1ae27c4b817) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11b806)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11fe38270)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xe25bd24e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3945a8a5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13583a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1322240c809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc758730c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x12fe5827a)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x152874))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105603262)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2644b893) (leaf 0x148860))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea5cd252)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb355f2bc)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4a81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12e8ac)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc3d802fe)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c8c8)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f63cc71873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12581a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba16c2a853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10ae0e264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5702e)) (.fork (leaf 0x1722844c889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xf1ddc256)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a844)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf825e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcb58f240)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13365f4bc)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xce595242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd260)) (leaf 0x10d1cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11762726c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdc5b1360)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10ce12422)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x6a054)) (.fork (leaf 0x17627c4e89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x126645274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1181ef)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6565234)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11ee36270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x148689288))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12781e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2ec4f89b)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x111e1c268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfc5f13e0)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc6d8623e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13d84a)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x131832)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x10e195) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe95cb252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb255d2b8)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x11018f) (leaf 0x145683286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1348b8)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744d895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a64d276)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2744688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd95ab248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba15426845)) (.fork (leaf 0x1c629c51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf0dda256)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x122e3e272)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x114621440)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xda1341680d)) (.fork (leaf 0x1be2844f88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xff5f725e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x132e5e27c)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x122894)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x151872))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1035ff260)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe7dc8250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x118e2a26c)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d452825) (leaf 0x2b5))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10de14426)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x73066)) (.fork (leaf 0x1762744d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12d8aa)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x128649276)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x5)) (.fork (leaf 0x13225c4a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x101153) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb8569236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3545a875)) (.fork (leaf 0x12e25449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee39c5b8a7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11361f26a)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f8ae)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc8589310)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x130e5a27a)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23bc738af)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x123896)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeb5cf252)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb4561234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x138840)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe05b924c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c4f897)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc4d82302)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12c651278)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdb5af24a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x133836)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c828)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xbd5732e4)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x10a16f) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da394668c5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x115623444)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1540e815)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x121812)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x133e604be)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a472869)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcdd94242)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x101dfc260)) (leaf 0x3943a86d0ce1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe65c5388)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdc5b124a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10ce12266)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x6704e)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11d88a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x125e44274)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 3 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c48821) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x11e635270)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x17a2ec4e89b)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11161b434)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x14620c11803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfbdf03de)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12de54278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x10aa13) (leaf 0x103e003fe)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x110a1f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1298a2)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdedb624c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x134838)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xf85e925a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63dc79873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20230440841)) (.fork (leaf 0x15629c51883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c416)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf05d9256)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb9d6c236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12263d272)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc024e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2ec5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11462126a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfedf63ea)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13e8cc)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239454869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x122814)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c738c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc728e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11862926c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10de14266)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x72064)) (.fork (leaf 0x1762744d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12d82a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc0d7a2f2)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13b8c6)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc611421803) (leaf 0x124818)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xee5d53a8)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb7d68236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x139842)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de39c578a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1358ba)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15222414809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12f82e)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc7d8830e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13065927a)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04262)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeadce252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11a804)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdfdb836e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x17e2dc4f897)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2844e895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfadee25c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12be50278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744888d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12589a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x10ae0e41a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5a034)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf25dd256)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xbcd722e2)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x10416f) (leaf 0x13a8c4)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba354668c5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11562326a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf83ee)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcbd9031e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x133e6027c)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 18 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3785f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xced96242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1025fd3f8)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11762744c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb224a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10d613266)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x6b056)) (.fork (leaf 0x13e2744d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbfd782ee)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x126e46274)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023c4768d1)) (.fork (leaf 0x13623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844e899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023fc78881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeddd4254)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11f637270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12789e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da394568a5)) (leaf 0x1171a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x111e1c436)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc758723e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 18 1 5 (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd259d338)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1318b2)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe9dcc252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb2d5e2ba)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11b62f26e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12223c46889) (leaf 0x145683504))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdf5b736c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c848)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x19a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd9dac248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf15db256)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbbd702de)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12363f272)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a626c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x114e2226a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xff5f73ec)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13365f27c)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd0d9a244)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1035ff3fc)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744a815) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc838e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13783e)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4788b) (leaf 0x143856))) (.fork (.fork (leaf 0x102145) (leaf 0x12681c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10e615266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7506a)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf75e725a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11e80c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63d479873)) (.fork (leaf 0x19623c45883) (leaf 0x141852))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd7da8248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227448821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10960b414)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x85)) (.fork (leaf 0x1422644b889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12b826)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12163b272)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x17e2ec578ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x113e2026a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4d897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfe5f525e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120810)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13165b27a)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd45a1246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a824)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4d62234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b9370)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee35c5b897)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x110e1a432)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfb5ef3dc)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f80e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12ce52278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdbdb024a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xda1ac32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5d03a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12c8a8)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xbdd742e6)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x125643274)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13683c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x130830)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x121892)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13466127c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c467618bae9d373a6c5644f0f9d362b1a786ce9b15893c2e74d8ac29e133a6c5604ea79d4e2aea783cea715713c167538ab69e073a9c55a4f019d4e2aca74cce9915393bfe74c8a9a9dfb3a6454c4efb9d322a5a77cce9915293bde75e8a8c9deb3a9451a4ef39d4a28ca778cea514613bbe7528a2e9ddb3ac45094eab9d56280a775ceab14013ab675689f49d433ab44f94eb793ca3adc75089d69dd33adc4e94ee791661baa772c8b30ac93b8e45784929dc322cc2294edf915e111a76ec8ad02113b6e17988c89db3092437088ca9daf216c24686189dab1ccc4634ed385d20b5a768c8b907560ecc4668ecf8aa616d2766c51f0a422372765c6d70fd61c02764c0cd116d3b1e5e48bcb1d8b1ba44634ec397563a045d64ec1830622e275fc8b11d46047a6f1ca0b141a3a7624788ba9d2f12a44634e99952239fc5494ea7955e2ac4751cea30abe158445e811d11993a8e45c8119023622f42b188cc9d3f2a7c48b8aa09d372af47438abe9d53133404d88be9d7729f453d8a4f1222294275aca65017e299a75ecebd14ee29945338eaf1d7a3acc7528a771d6a289451a8a471d7a3a947588a771d6a29e452e8a5f149e29445218a331d76288a757ca39121e28ea75aca6714ca286c4818a1c9d7b3af475a8ea5146e3acc5148eaf14323aac5048ea91d363a7c7518ea71d323a5c6ab8d5513313a5e74b89a69d333a644da4ea79d4e26fa751cea313993a7e74f89dc9d373a6c4f64ea99d5227ea75acea51d663ac47558ead1496293451c8a3b146a28945138a1b143a285450189f51d6a3a8474e89d513ae27444e28de313853ad64f289df13c2030475a4ebd9d4a3acc7588a6114c6293c5288eb9148e28d45138ebb9426282c47f8a0c9d7329445278a39121628ea75bceb7138239ec4e14eb79d3a271275ac4f9116d3a965158e8514593ace7588eaf142d3ac67588eb31d4a3a8474e89e713d227844ea89d713a227146f089c29d673ab44fb4eb19d562812757ceaf1d5a3aa44fc4eaf9d56281a756c9ef1d0627c2755c9fd1cfa27fa754ce9b1d4a27aa74dce9f1d36276a74fcea31d3e272a751cea71d4626f2753cea71d5235546a989969d533a5c4d24ea79d3226ca752ce9b1d42276274dce9f1d36272274fcea31d3e26ea751cea31d4a354c6a889949d4b3a5c4d14ea39d3226c2750ce9b1d3a271a74dce9f1d3626e274fce9f1d4235446a789929d433a5c4d04e9f9d3226ba74ece9b136e3a7474f8d4d1a96263a74fce9713393a7674c89aa9d373a6c74e8d4f1a9a264274ece97133d3a6e4d68e99916226a274bc8ad13353a56004894d00153a4e004894b00153a46004894900153a3e004894700153a36004893d00153a2e004893300153a2600288ed000d3a1e00288eb000d3a1600288e9000d3a0e00288e7000d3a0600088e5000539fe00088e3000539f600088e1000539ee00088df000539e645988af11b139de45888ad11ad39d645788b311a939ce45688b111a539c600588ab001139be00588a9001139b600588a7001139ae00588a5001139a6450800a9ccf227c0054e65913a002a731c89b0015398644b800a9cbf22540054e5d9116002a72dc8270015396637f80069caf1bf40034e558df6001a729c6f9000d394637b80069c9f1bd40034e4d8de6001a725c6f1000d392637780069c8f1b2c0014e458d92000a721c6c70005390636280029c7f1b0c0014e3d8d82000a71dc6bd001538e62bd80069c6f15e40034e358aee001a719c575000d38c62b980069c5f15c40034e2d8ade001a715c56d000d38a62b580069c4f15a40034e258a6a000a711c5330005388629880029c3f12f40034e1d8976001a70dc4b9000d386625b80069c2f12d40034e158966001a709c4b1000d384625780069c1f12b40034e0d88ee000a705c4750005382623980029c0f11c40014e0588de000a701c46d0005380623480069bff119c0034dfd88ca001a6fdc463000d37e623080069bef117c0034df588ba001a6f9c45b000d37c622c80069bdf115c0034ded8862000a6f5c42f000537a621680029bcf10ac0014de58852000a6f1c4270005378621280029bbf001c21180049bbb001c21080049bb7001c20f80049bb3001c20e80049baf001c20d80049bab001c20c80049ba7000c20b80009ba3000c20a80009b9f000c20980009b9b000c20880009b97000c20780009b93000c20680009b8f10240044dc5880e00226e1c3ff001137061fe80089b7f0fec0044dbd877e00226ddc315001136e613380049b6f09940024db584c600126d9c261000936c612f80049b5f09740024dad84b600126d5c231000136a611780009b4f08b40004da5845600026d1c2290001368611380009b3f04b40024d9d825600126cdc1290009366609380049b2f04940024d95824600126c9c0fb0001364607c80009b1f03dc0004d8d81ea00026c5c0790009362603b80049b0f01d40024d8580e600126c1c0610001360602f80009aff01740004d7d80b600026bdc059000135e602b80009aef014c0024d7580a200126b9c04f000935c60028023000d35be0028021000d35b6002801f000d35ae002801d000d35a6002801b000d359e0028019000d359600080170005358e00080150005358600080130005357e000801100053576000800f0005356e000800d0005) (ReplayFast.packedGroup 6 0x430445b8c8d0616323a860cc8d1fb6323a861d0c32182232c678881719dd430e4608cef074633c2860ccef209e33c27d6cfad1a3641ec68c4fad91963eb468d90891a313eb67d688d09ddb34e47498d3aa17f350474a8d429deb3bcc5248ef521623acc5124ef39de642fc6f18eeca17f42c45114de3941622ec5068de31eda22d285ecacb159a050c4674ec791862f2c5e48ec704b2233285dc1cb117942e645d8859216f152c30750b5917a15743508628a16704440c8818aa163286c7b88a1ca15f29ec53e90ad8a5e14a473c50ab917a15743508f769b2b22e40c18d95030d42a67428e76a14f1b643ad50a58aa616ca851ce81047a08ca850c4870c31427e30a88baa04f22d417982e9204e3d3284eccd306e6335284dc4c1098639d284cccd306d6335284bc8b90b6238a47008e78a12b232c3e5897f0f99424e3a888c4a123183445d508f834a236a714c8b9209638a42d8508d91a2210c4c2884aa117233c1d58388a1130f9c83d88caa10f0f5446850858d4e140a841c13d073605d2840c045050541fe09f8589117d41f615488c8a0f721ac45d5079916e141c70890778a2239e283ac8570f5e2132839c6870d1622d401980b4a0e3233c1cd8139070141be27488b4a0db232c1ca831f069141ae04280891ce541a619b83351ce5419e1c7839911b54196393872f1cf1384645b85071c22140a831cf1b04d941860cc85991171417e0f681f7126219f282ec7531189416e3e388caa0b314ac29688dca0af1fb43f487e70fd639e429290558a4e2372829ccd30fde3352828c5cb11b9413e1cb88cea09b04147c2504b8b5a22e2824c381119d411e45f8217025e07ba822c04b11853cb67968380a0873cb4800504196a6076c5aa503f8906138a81ec8b911863f8c1d88fb30506060c6d78d951ced40ee45f85850bea19ca81cc87910fa23347b588bca06f1fe43f988dca05f22fc346902e9f5b346468d8fad10ba231281ac55d119940ce45f86a30bde19da818c78b0f0e39e2817c8bf0b0213143538fa4a05b24640c4502b8fe21fdc46e50298ee6231a813c4891189409614288c2a0472c1458d5021918e21e439e901f8dce40763bc895d0ee5406e06888b6a03322fc2c0867aa02f233c194901587564002809c75b1189404641090029fa70c647e9500f919e0ca4806c3ad2001402e3bc895f0eed40260f688bea00f0dd446d50058a8214da801c8cf06fe24fc1c14fc9919e0eac7e44ed187623b42800c37f119d3ffe7078e150a113a3e6818e8f1a093ff649581ec9f2f22fc1078f969ff71b9c3ed4ff999a633543fe87ff1cf13fde06988b69feb39e436a875a9fe722dc48080cc9fe3211c4bc884c9d2f232416c893905a93dc67b88e97116d3fbe61c8c4a9d1b32647468c9a9fbf34947ef4fed9e7e1dca7f5c32907a13fa649d83d69fcf18ac45e4fe5863a0f4a7f1c8c307620a127f0c7411f1d3a467488d2e9fbf3a446964fdd8fd21f9c46e4fdb8f5a231a7ecc57f0ab23d927ebc87510de23727eac6b10d4e1ae47cb88bc9fa70f941ec4fd18fc223327e5cfcb0a113f3e45a868d098a13927e6c8c11c92392c38c4fcb92a6142a7e2c24b1f893f2618b837e9f8f223c43a86ad11453f1636f88ca9f8723343ee898d0fc1394670c8e509f83135c26d85089ca3394473c4fa99f5222f27dfc4c108f13ef62a38e789f77230c1d882869f730b5c4644e519182394472a87189f6f177c29b4fa7910a3e9a7dac8c710f23d6c7b48e191cf1394670c8e509f6722e41d88f549f6316f42e088dc9f5f334c1b48cd49f5b34641f68d1a9d2334a47488d2a9f433e8445b4fab8bee17d473a4fa990f63e9e2ae86229f2b1cfc7ca4fa58cea25e433d4fa39c5639e27d0c50312c214127cfc5f30be239d27c6cf8d11693e7645a868d098a138a7cdc5571ce93e662ae88b89f2f22fc0d58f789f2b1cf473a4f93831a22e27c8ce1b1c6239e27c7c2d511913e36271896109c13b1676288cc9f171e9c7c4c2d911913e1e70e8e789f0b0d3449b834e9f0723243ce87a7118a0a6c16b4e519ca239e27c0c8c70eee261c3b84f7f96a607545aa4f7d8db6215c3e34f7b83de22fa7a0cf4111893de60f588be9eef22f42f7887b0c453dd614488c29ee717bc4684f7180e222f425588c69edf07d445f4f6d80d212444624d9b91960d241a88d9b06ca39da7b5c8b9022e0eb47604f698ede39343ba4f67917a21f43114f659cfe179c29f85369ec7045c1ad4f618ab639d27afc8b90ab216b27aec8c70dce1dba7adc77713021dd27acc1b111793d5e46388790e661dba7aac18711713d4e3de87bf1ce93d4643c88d09e9f391c73a87c10f7e1ecc46888cb07ca0f4a7a6c4e711693d2e1948f4987e60f427a3c3f5111222f279fc77d1e7d3d1646482f105ae3d0e15282a71ce53d0679287571e7f1e0473c4f3d89d622d279dc5590f7e14da79cc8b90b6e25ac2d84f318652233418e8339119621a47984f3781ae036473b4f3590da216c1eb4f3390f2231a798c6d90fd61f22797c7310e6a39d2796c3230f76232a795c2f111693ca603788bd10fa231a793c30b118e1df43bc4f25918a1d4c72887569e470fa43074f21853a0a647394f1f9da6232278ec2a3054239ca78dc28f052239da78ccd491ab13b0e7618bb69e2f3b0c5da4f159d862eca789cec31761)) (q (ReplayFast.packedGroup 6 0x232a915ccf921ce33ea914c7b90a86179c8c1522799063b6c6404fdb9fb622dc18688c2a0a31dfc3bd90511e7d489673f8147022603f2911c8bf027a433a882c2ed2209488617688c510ae441290fce7d08fe11e2852c8b90b76429290ece7d00f601bc03150578132069c108815103ed401673f9004a09b232c1b3904ca0eb41d446850598fce1fa482c9056a07f22d4264903e9f8f21e4466887d10fe3d8c45e4fc19f8222da74ace951f8d3d6643c88d1110e22147ac83d09d973a24765521b91a221643db88449e7739fc79d4f4b9e96234290cc5c9033e29f453d851d0a2e43dc07688b4a42f0dfc4675215875e3a54181840aa42722d427289571e79484645f9009124607c2907c3d711a13fce7f9901a9fff3ffc45b4f699ed2231a7c2cf8511953f663df8fd89f4b3e9445f520d8b6222e2905c5b7117148261eb88d0a40f0f44468520587b22342901c35b1199480631488bca3ff184c45d51fd8c2222ea8fdc627117947e631288bca3ef3a2c35f51f58b6622e28f9c5b5117147c616188c4a3df3a0436651ed8f92232a8f5c7dd119947a63f288cca3cf1f7c46651e59d121c028f1c7db119947863f188cca3bf3a4c20251dd816e22d28edc2df1191476616e88c8a3af0b6c46451d589c622d28e9c4e11169474627288b4a39f19dc45f51cd8ce622fa8e5ce85097d47263ac88c4a38f1dc446351c58ef2231a8e1c755118947067408232a37f1d5c46251bd9d0611aa8ddc723118146e639088c0a36f0d2446551b59cfe03f28d9c2c5118946c616388c4a35f0b2446251ad9d0e15f28d5ce7d00c546a605988b4a34f02d445a51a584d623028d1ce7b004946860c488b8a33f0d44465519d868e232a8cdc34d119546661a588caa32f0d3c465519586ba23328c9c363119946461af88cca31f061445c518d9d0601528c5c387119d46261c088cea30f0e1446751858706233a772cea31dc9460e73f8536a303073445e517f839e22f28bece8b044945ee0e888bca2f309cc460517784e223028bac26d118145ce1c488cea2e31f2c465516f8f9a232a8b6c719118145ae3e788caa2d31c6c46051679d2622628b2c71f1181458e14588c2a2c30a0c461515f8eea231a8aec76f118d456e42388d0a2b3212c46851579d2a228a8aac84311a1454e33c88bea2a3183c45d514f8f8a232a8a6c84d11a1452e42488d0a29321144685147819622da8a2c0c9116d450e1e988d0a28307c445f513f83e622fa89ec1ef117d44ee28488b69eb73d6c46351399cfa11e289bc50d116d44d628188b6a267142c45b51318a0a22da897c67b117d44ae28388b6a19b19d445f512d8ce222fa887ce9508153bf677e910f150a2a1c53e8a7b1d7644b48878a851d7629ec53e8a870a2e22dc5338a6b14aa433451c8ea9147544b645a80df14ca29ac52a90cd1d5f28e451d8eab811e2322887d10f1d56299c5328eaf1d562994896910f2256433452b8a3d1dde42c46f18eeb1d42432c77489cf11e62742896ceab14ca443c45a8a5114aa44ac8664eaf949e295475790cca25728e40418a3aa25308440fb503198c240c46315127917e19cc4b78676a24b025c0498e72a24722d4343848d1e99448617b8f88a23f22e40a381131d813f3e45a84411f9d447645c810f03223e4a88dcaff0b862c027becf7d119544661908e72a22f3a542055115819e22da767c8b90b763b3a889c385119d432e86589e29d573aac5374fad9f5a347a888cfad1a39443e7558a709bc7378c50750b1a162287a886c8c50db61e7c3a9510b8b5e22e2884c71d1181441e45d86330c25441646282f105ee2304881c6db0eb5440660d8293183943fe5a9863716a943f6630878318c543ee460826b1b6609b287cc8b90d4e11342db50f78ba2068c73c90f59d1239da879cb9121a22e3a878cb6116c62d4c5aa8b47125e2cfa877c623117943b646482d512120b7a875c26f118143a63538670a1cf0ecc46150e5822e0d82871c8c104e623c413750e1848a231286fc18b117143763bf877b11b9436e39987371e933d2446850d9916a02e447880b6a1af232417182ff05bd435645e84a71ecd434e1d881330715434686890d304461aac45c50d38d5e22da868c8bf042a086c45e86b5116d433e45f81fb20113ade45f81fb03da3bde0da81b31ce53ad61828307116e3ae625385029d4b22e42ae904a9d6704f48044eb1918237dc6ff87189d7b0b343c188c49de70a1c4614ef59cf610ca74cc8bb0c2e25a43094ea79176216474dc5430c1d3a7e60d8297183943268648e9f1d363a9c77f8aad1d323bd47798ebd1d623acc7528a8d14f62a3c51c8eb91d6a28ec51c8a7d14f6282c50680a309aa22d275aca13144e3ad451d8a3914fa29ec50d8a1d017613bc45b4eb5946a288c5198a4914ba3ad45394ef39de6290c77b8ebb14b13bd677b8ebb1dea297453a8ebd151d3a7e85e8ad6a1932ba457390c91d3e2b62864ceff15523c1c7878eada17a2b5277fceff1d5a3aac53a90c91dea297a756ca8b1d5629bc5328a67151229f44898a7a9d57432452d8a591d7243367788a3ea1933bc47798a449de33bc486490cd1d563ab48658eb6a19b378c50850c9a1622882865c8c32196432445b89e108a2277a865c8b913c201344ef50c993be41144f050c7973a3a2c5cf50c597ae3a245ec50c19192) (q (ReplayFast.packedGroup 6 0x4cbe89b895d225537ee8b48dfb23753fd64628f411e7e122c7fa532d887a1444837532b9e7e39e436a91c8a653233c09e9327919e0e548245325916e143c24e913aa6470e548695321918a1b6c434905ca6234c44467531f894644e298ec3a507154c6e45a879d08824c6645a848d0d26475298bc8cf0296400298ac44d262748346fe912aa623052c1d89000a61f0e941c69172a61b22f42ae84a7110a43ba83dc86d20f62312985cdff1bf6474270bd1511c2e427a984c8b50a1e121c7a6530791964b2496c52cda59a22f2982c1c103863b02813c8c510d24432795cf2b05e2143c81353038d0a4062980c087011639ca97fced9048e231297ec8c1073600cc8d25181a30224648bf4ef59cea4bac77a52fb8aaa480297cc1ab25954bde34285810cf94bd68739184a5e704cc80652f181e603c446d52ef8b1e04f489652ed90d222ea975c58d0b1639d2974d2c111724b9e2c79188a5cb04e473952e3a01e22e2970c5870b0a39d296fce131c3644ea96ec8cb10d21b6c8f650058b0a401296dc8b50912143c7a652d9919645ac8b786d725af152473c52d5a2de394c82d52d38a9247f2968c7b10f6639d270fc8c5091647fc70f91bea59f0e4c96052cd893618cc7f3896d23f54b2e04692a6a5931fac3f68e78a58f48b418b8329119621648a44e9d9d3a22d2962d0d1041e473a816c8b9205a3d52961c08b25454b068c4892522e5446618f9118a57f082c10f88daa57b1a6c3408fa4a57708ec8e052b98052022c09891a29fa73f4c46852b7a39a19f40d586a311794ad60d881af1ce54ace11f91c0a5631a6c33f91cea55f0ccc1988e72a55b06440ca8e76a557230412283a123494aa61f283daa54f083c0fd812f03ed41ee83d83ed11954a963d78f2d0726232a951c02b029a468a950c4cf22714a7e17e879f118939063db87b91ce9391671f8e4523c5391e7238e4123c53b6676c86dd11814a761c988cf062e422a94dc7270526230294cccb5198d378e6548c851bc54a5e6328c74a52b310462b52939882314a948cc1f18654a3e8798c0aa51b2fdc60550c597ee3042863d0c721894a2e5ac8b6ea5132d645ba5235a4662d0a91ecb2d16853c465968b489df33be458d50bda17a2bda786cadd15ed3c4e85e8af0a47f2b745784ec79d8e48fc6104ec7a1e63b1c60650f3a1e63c4c7868f11178143ce8798bf89e2748ec789923d170d48ee91c923b16e148e691b923916b548de9199237168948ce9199235165d48ce77c923316393be67808ef9160d3c0685e8f0115e542f678490bd15bd4a1e73d804500494a167ed830ea1ef17240cf90f6a50722fc2c686a709a219c27dbc58b0f6639fc2ac85431f6d3efe39f84811cfa17a42518fbe9d271a54749879b1036219c44c52818d76159a93fc8930dd949f64498454a4f7224424a4fad86260c42776c4030775430e20181209de310041274eff9dfe3bc2858ceff14d642c48618a829e133bfc7848eed14d93a3e7478faca48b3a3c9225241a482491293cccd119c149de6678ce0a4eb334466f5273999e337a938ccaf198149be6578cbea4db31f4750526b98be31c2934cc5d18e1499e62f8c6ea4cb3174637526398723132930cc3b1895497e60b8c2aa4bb3064615525b983230b292ccefb18053b0e5bd8ec2a4af2df4761525596a22d92929cb4f16c949465a88b66a49f2c8c59c524d964a2cea864d0c91625492e8648b109de329ac7844eff9dfe3bc45204eff947a295a78ccd331e313bf66988f189e0f34cc69b4f0f9a6234da924d24915f53ab69248af8a19349248648afc9e173c2c5705249a4923ab47878f071dfa3bfc55552499e162b92923cf0b15c53c6669a8f189d23349c7484fad9a2e3eb2922cd151f5944466899110a48734448884e8f99da3a3a920cceb1d1d432e67490caa183339c8654ee999ca3ba2750cc8b1d413bae6448eea9d1b321c74690c119253a367468c9ea47f3024763d0f317e93bee5e38efa9e072f147814f0597863c12862cbbf1e1943ce78890f3218a2ef47638bcca18b43145ed50f397ca2f9a761cb8d1d853c5e5c58f169e2b2e2478a50c7970a3c4a788d23d1e22431c5c190f31725431e8638ba0a47b2db491dcb5724732d0491bcb2b246b2c64919cb031df32bbc780d0bd15b53c2654090b0a17b430c85e8f091e022a8c53f8ef8a17b42f456750c394d23bb651e8a529ddf274477750bf939e3bba78ccf19217e3bb469f50bfa17e351a78ccf1921863bb469e50c3a17e3512747ce8f1a02430c67b4e8f9d1e342a865d0cb19fe430c67a50cb9d1e3422774cee919fa430c6794ee99d1e341a750cea12182325a750ce8d19453bae77590c119293bae7468ca09bc7378c8608c909bc73a3464e4efb9df6378c7638bd49bc743145f14efb97ca2fba781cf031df63b1c5e94efba18a2f82781cbe517d93c167828f031d8e2f42781d0c517bd3c165f28bea9e1b3c347828ec7179d3c168628bdc9e1b2f945f44ec39d863c348798b9a9e1b431c5d44f179e2e3c348798b989e1b431c5d34f159e2a3c348798b969e1b431c5d24f139e263c348798b949e1b431c5d14f0b9e163c3477e8aa71e093c2e85e8ad2a16342c47858f031df62a92858d0bd15a13bbe77790b11bc63bac7508ee9219548c62a688baa45f110c01a88b4a45b0cbc46683230f6a) (ReplayFast.packedGroup 6 0x2bb445c8ad927563c2c57a8b08a70b48ac9c2526da4564d12913d22724d942fe85f92271bc53ba69158ee89d1b489c74652479dde491a863d37f218d4d76777937f26ba43cc6084f05a6fe3c1291cceef26ba48e45ba4f03a6fe3c0a92cd37f24b13ab67778eaca8f33bbc78550bda6ba3bbc85e52499dde4922947d35d1dde4dfc94752359dde4d7491a52379dde4d7491b4ec7a6ba3bbc9bf8ec7186551de9ae8eef1e2548ee777935d247551d69ae8eef24722dbaa39ceef26ba3be2780ceef26ba3c02784ceef26ba3c2277fceef26ba3bfa919ceef26ba48cc5a4524fa496493a926d24b2499490691592409d1f48ac7475245a4564912865d22b2195430691590c0a4e342fc938526fa17e49ba775d2271dd53a869138c7f1d4151c685f8caaa8df42fc656546d8992132c73a4fc58f4a459a76cced91f8a2312a35c3f707520c24110910ea8d305140a48e72a1d343a445f517b822e45eaa33c13d119d51964628e7528a61b3c82e546382a2054c7395461a1e22c9c598545f916e37642269078a8bb18fc31e8e78a8b722ec2ea86331d3151662f585ed11721a84466855d1c8a39d49758deb1d49515e0fd813d02e551568e1897b237d514e39c873b1ce951461d681151d814f3e42b93cea89f22dc0409114a89b233c1d8814d20013db67b688baa89723442f7887d22a9512624f9028a88f22f443d855d2401511616a88c8a88729f428b8a7a9d5f28e451d8eaf098e22d2a20c8b90d4e482aa1fc7af259245ba9c1ce41270639d2a1ec8bf0296083c89f543b99b633748298cc5199150e636c8e78a86f334ca068cd4a86b0e6c09e9433a312250c8c24f6f917e07ec09e8f6ea7474e8c46354319172083ca17c11721bd50b62ed85e3117a06b41078f6ea857301c4618c27185250a68808c0f284f2fc45fd5425984630948808bf12519508e8fc897121dd50862ee88baa7031fbc1b888cca707232c42b90c98da6416a925ceef249643249d58aeaa1933ab486450bf919e32949168ca69ddf2a7c7778a9f020e2a82777c8cb24622a82915d22b119d4d769ae8eef276222d422290bea6bb230485f80371ddd4dfe9bf88c526ba4e0c460522799063204a0f922727022302a0fd3dd11694cae99588c4a71722fc03f82172715507603f813b2809506e09e941987560e2aa0bc8b5011207ec01491a8a82b446c56c54138756480aa08c8c9011a4d32a07c03d004e468aa06c80b101239e2a05ca7d01be29ea727ce4f23c15026368905aa80f395472591c6a6734ce445e5405808a5002a01c87d11124812a00c02923454ffe6f98dfd22614d369a688c8a7fb44ec6f89134a7f7232c45d854923fa38e48f6532d916a144421e932d27f325548e853f78a26145446e532da65a22d29fac8c51db2123482e53f392ae404a9f8d3e912aa4b4a9f7c8b70a1e126c89d53ed804e00ec8d152d9919622ec6eb8ddb0a924b6471c909ea7d70eb41c552d3917618c496953e9917618c42a4909ea09f205c82788caa7cf08fc9ef53e5888a04ec8d153e39172011c45c83b7022e052476053e1a2a238c48ff53df84aa47029eed3dd0f4e0bec46053dd8f4623129edc02d23454f6645b84a71f41393e72791e2a7af0f741ed53d58a36146446e53d3919e04f49e8c39523114f3e3d7915aa79b129c31653cb852a39da9e4c3f307b54d860359360a78f0e3446d5359917e083c9ac53c59c26386c89853c38b7639e29e0c8c710fa4efe253915ca77b39fc73a53bb999a49e49a293b999b633747d78cc319914ede70a8e0f22614ed66648cd6a767446c576923ea1630fac8ef4ebb988631546334eff9dfe3aec85853b1a17e00d477753af97f6303a76bc5450d263b5a9d6ccd3101633529d5caff03322c029d3c8c71e7e40747ad86e5274d4ea679f901ca74f127473c53a59172154c8f08e3723e5407680e88c6a7471e0424e915ea74332dc664539f8dca39e29cec8c51db222b4126539b9e1e3bf29bbc8b91d4a15749bb539995fe1744580539796522cc29cac8b9117a15448f98e351fcd4e4e45c88bd0aa2480471a91f2a7233cdc80d538fa3f638ac8774e19a026386482e538d834e06a4739538b917e07ec0978f7aa71330fc621538795fe17245805385919a33147d792731996336c9a2538397723f145dd538199024a7c641537f97723b645dd537d96a618f45aa537b8a72460a9bcc87d094e435471591faa6ef37cc8f953678c5e4d9a9bac5490fda453a97dc8bd0c624bea9b9cf6d091a46a29b8ca7d14f64dbe07680ef1ced4db68c18e74a6d738cc84f5369916e085c8a253678c6a23729b2cc5918d54d8e7008df524154d8603291aaa12f37646ea8df5212d4d7e18288b6a6bb2ee497f8bbaa6b722fc10b935982963de29abc3ab22e54d5602392b8a6a7095c8e053519bee37bc898534f9e7e457a9a6c2ed1f714d2e65d93499996336a9a3c30521d93af675e8e76a68b49048608e9124863c3c7ef8efc9bff37d46ff9130a68718cc73c53418afe160c73a516596622d1a960d2c1119d4426884897b22c94cfe2429138a67b233c1d693169f0f231c45b84a722be3da47c3913aa677122c3ae53398c66127c8fd5337916a230421e9109261637fc4aa906ea66b120489c5333a0b638cc8b55141917e3de448f9140a66322f42a88631240138b671c8e2d2401)))) (q (q (ReplayFast.packedGroup 6 0x4eac575923eab0722fc04681fb1ffb22fc7fe8f7aab0346fca2a957f9db62302abec8c9060a3a5aab6d56d119155ee35184c5227555e6463873d1eb955dea388c6718d243f46289292a08b3f6c7c4547da8fa411445b55758e82231aab9c6d927e555c64638f3f1cf21b948e2556f85de236aab6c2e923b550e6a1c88b4aad71d1c82d556991721ac475254398912143c83754ab9196215c964943f2956151ca1c556786560cb4a915251886a3cf292ad25524a22d4c5aa8b4b167e24bc59e55659196216482d4efba3a238548ea4f05916e29947578efea8df306c60e91010e5a230282fd05f2399489e913946e9d433a84a37526f9d4249ba78acf151e093ab67568b0ca4e34924587546fa8de49c29bfd46f19793c0e781937f1df63012ab1cf03180155867818bfe9dd731ec7755523813a548aaafd0e7119d557675584c7116d556e463888907f222f2aacc8bb0d2e080c45a55579d56134c45b551d9bae5472957cd63255d53ae6e794eaa87f50fc4655383a706232a9d2d3a51199387e70f88baa7cf0a649f3553f8f3a54fa90dc8d10bc6486a9d8c8bf0d4e4ec2a2fcdd728bd501603e9404a86b50d44675451828e51429e7d3cf11a14fc69f888baa6f34de445e55558d0e22fc34b813b1ef54b8e2c0907f25c54bce97988cea6074c0c45f52e9a5d2233a958d2b1117d554e2f0848525414af695e88bea59f4b3c4675007a1ce0e22872c8cd07e64392a87c0432a1d42666698cd52132401aa4dc3792935533ea6788bea8ab515446255518bb211f424b9138a2134424460529da53a233a844d089105e421a771cf6d1dc53c369238f0ca22b22dc0369114a847508c45e554f842222f2aa6c8792299552e42d914aaa9321f48a5554786560cb473955458bc64522aa1c8d120d2450aaa0c1f920cd54fe2469538aa7b41a48e0553b90ae2342a9cc6db10d21d72a9bc53f22a154d6720915aaa670ca4466500ba016231aa98c8d10e6621e49e750b99176123434990b8aa5f0e4c8c4552d86564f7aa95cc791dd554a64638f2f1cea38fc8e2551daa3a232aa93c1492a4b011c8d152afa55e4f7aa91c09f1ce55486220922f2349547e39988d0aa3b4b242a491ecaa37150c8c15519919a1fac37291e6aa2f393c73c520b9bfa37c4905551583564f22a5ac5db2969544e19283271ce553a645d94e922a13aa618282e09d573aac75488b4aa23489c937550f80fa04c4a00550da0a62332a85cf0128e6408c9d58aeaaa07540c46390fd118951f6a3e845111713fde45b911511f23fda746cc6728e351c463b8e8caa13200c66a5181a30222f29e1c5bf2785541e351867caa0b17b42f58e74aa0731841688c62aa0335bc6b68a7d14f64dc407188b5288622daa7fc6a3116d53f64319166a9f743344bb91cca9f3129c46350bf9f5e3fe44665297a52e42faa7bc8b9029652f2a7ac8bf225a258c8a954f381be14a445a507ba0f622eaa78c49d118d53be2ec84a5266953b609b813b1ce553ae797933ea9d325c484854e798620a7c61754e5917a2cf487f94e3968e2d72879c8b514a243caa70d0c1269751bc9a554df99b64302859d0b311715376465885922d5536e8208f7f11b55366465854720b5535e45c85bb0aa247caa6ac8bd27fa4e3c7c34fa79f4e22f27b3c8bd094a17cc7b354d391962164a1f54d182a6356c01594c8a78f0e449e350f196c643c459e8b46a99f44fc4838f78a99b23343d792c923c13f2e7e588b6a0eb21e483a54cb812a468aa64ce7320d6468a803c36d11b542766698cd5213a401aa63cb5328ba2d52762c1fb02e951eea3d8ec4a98b2304875893522e9526e1b48377119a39dc3fe949aa98731ac66d8c7919963baca60d46f197552fe09c949ca97b0ec476054bb8d1220448b354b9891239e2a5bc36f0fde23328a3d145120a451a918c8cb2462453aa5ac87d109d3b6687383ab119a21e48f452ffa5fe3b6446054b3918a46bc47e91b2a94f37346e494a7117d52c635190eea95f01247f154a3a946232a6bbc8cd23d225ac8f3503d917240f446188b900820ec48128d771f6552b601f8ff2a957232c42b87af29453a76343848d23a93db67b68e9ca93b0e6ca4e54a9a81a3a0c73b54a78d0a4b848e654a58bc6216c42754a3a3da259c8b554a18bde21ec427549f8bc622eaa4ec03302e5418e83188c0a9373a0c73c54999ee242aa8face2b23e947be37391eea92f216442754959172468447b90dea07b012481e549391820be497e5409919639d47209408a92343449004d859b0a22eaa47c6e52051523610e8ec0a9171ebc43c884e9cab1ebc72a4d858bc642e2764cec91b0a4512a44c1072462232a72ac8791f2a213a6fdc8c905da0a7c7dc51bba37637ec72a8e78a84350840d688bc9b1346a46c491a6a90f413c8c2548595fe2c040cf81a31ced41de28790769b3305cc6cc8174a90722dc895895b2265520606d80dd11b54bde35392f6a8ff20648c24fe591a20f947f2547d809a230aa3dc259118543ce77f8f09281629926f1c8c91e424d3277cc8c905e23ee2789c081013222d4754912ea68b07a489784cd010622d29ddc7990f4a2372915c8c510b64fd29f9c8c527e6470aa1dd43b24564eeaa1dc8cb2456333493c943b26894ec6262912e9ddf3bbc57588b52762294478988b92046505477c4f0b9dde) (q (ReplayFast.packedGroup 6 0x597646688cb0fd635dc37288c6aadf2324468920722860fbc1f883e111b655bc18091daacb7084409e81fb00fe07dab2cc8cd1aee1b944634e4d9c9a39646bb549f91a2557c464813d0422508404c949f1ef13e1609e8395228244fc048809502c644647c24f6f8bc622fc108807f1edd595ea1089792bc1595646688c70dca35dc72c901caca72324182965181023e228ecc8c9060a02048ec564f9d5e22dc533940b1e01593672496371bba23346ec964d1aee4b244658eab247e5924575564d8dca231ab0fd5df2309592e755923f15d63924466964b11923aac91f8aeb119e23447bf955f2842587c2f188baac9758dcb2586e5118d592e4668ddd1bb235dc96488cb2c93233c18e92ceac8f41f47c75645a7ba476ab0fc8bf01324d627bfceaf116e2994a218f009d573abc78490f29d5f28e451d8eaf1d5622daacbcb33168e57a2724ce491ca635dab1bd637119d5086a109597117d58f69ee8f4cac6f58dc6bb963d1bba23346ec92c911960c749e955ebaac2304ab1fc8c50f3a5902b21d643118958f646096371aee396445d955f2c7a30f44628ddd119a376496488cb063a318c6598e571ff2348c45f85e30baa17946878b3f189e58fc83e88c918e630bc90391431b7e0fc41f08b272c8622fcaf5924f16d230745f88cc311860bfc1828f05248e49c45908b3524aa2d2cb089259180e497c7f792652a2249cc671926d19b6332ca60952b18d631646238c37184e304cab0961316ee2d847bf94db074a587ab21d1db21da1e7c45a9641891a424ab1fc8c5203a47149f99013116e3f6c46488b50f3e02047c4563d9bba23346ec8d772592232c72c88c9053658ec42085e3203a471445f88b71fb602647c7563b87ca0c747f2892d24095386a9594e0a3af2324176808123ad58e65b5866716d158de46686e5118d58d64a09086ac67177c2f08e74aabf2334aaf8d770dca231ab18d629119d3c267848eff2886299aaafc8cd117a1574727955f119e37646ee92c9119658b42f788bf027a400ab17c8c51f123e3c3cf9575202558b646788d1063a0e548b9562b919e0c749945629827a589e1cd9184ac4b3cfc3b0876527f9588e7e8898123c158860a3814d1e85587e467831d278e45cab0ec8c905fe0b9c7c4561b828204e47a1530d917a1ac4986556f85ca55bab0cc8bf0d0e449ab0bc8bf0bc6449ab0acf1516ba2dca6cecd9d1ced45368a69154ab0f040c8db4f17918a1234b074f15a4923c52761d24924aa2d347618b6124b22ddc92f8f171fde55849328c132a22309c9398c372b0e49b2863d249218d584e9248f16a4af492492b5611a4923b0a947d249251d3b1e9248ec6ac1f231442d905ca29b25d48a6560d81423ee293cccc3119a4dfc665943b24f232dc9368cb320a6336aac5c8bb091a562ab05c0970086468ab04c3e323bd581e2ab9228ac0b566c96a8e391cf1580e46783172c030e548c355ffa8fa113c76053e5808e4f92afec8b50f3a11048ea55fb91a2216c399915aa6970ec4801526197f63054afc925b186e4984623926518b2544463592732a564d2c93655f9982a50aa9b4c8b700924da2afbc03328ad57d626286870cf957ce87e8c50a72f2d8487890ff272d52467bd8ffd292157c642c88baa96f52dc9c08e76a45b48b4467545da8ba22eaaf7d5df072642529c9c8cf073604f48c455e1917e50f44839358abc7578c4c495e0a72b22f49ca895f272557b69be88baabd72c54acb8b16abd32d7c593923cabcf32c465b55e5919e0e6c97454a9a70252a2af1c74f0e9a453aaf0c74f0e9a416aaefc39d209e230294cc8cd23c626248f55297a492330c4668f1116ba2dcc78a8bfb181e308c61a8c4318aa319ca38937f199649e491e928b218e4a349489293252e32e46649298a7971ac42ae862ca53333748608e8f1d224e6c7ef91111dd2335c66c905319664a62a4dccd319aa1ffca4d4e9f9836307474f93caabbb215ca455357919e4d5c4909016abb735946af8f43119157666ec8ddd2655575e45d84850bd24542a5cd4b9118952a6a5b94a89b2f365c8c955d5918e3cfcab8849f1eb5574ea339048aba3128c89a54b9a9723d02ae7c44f2ad155ce462877d2ae55736467839b027a4122a09d413119956d66e58dcf0afe15042ab95b4ab9701b47fb55c98932487aae3c5e70bd239d2ae2cc1b20ca3072ae1c5450c6216ec8d655c191860edcadfc04922c14b6e468957522a950e645a9439129e4b6aadec6d50f1a4722addc43d23a556e6292852b1ff149265c0955916fd49c693892492b6e2bd2924d249161956de57f8b0115da24a4575549b99a6526c66a55b59c824db2ad9c8bb0bc6216c24694890d0e4542ad8c29b269956be465854b0db656b68a7898920b5519ea3392e7117d563e35086b12b1e22faad5c51d0a4639e2ad4d55f2001569e87383ab23c15696751855729ed568e25394d4ab43129c9fe4feb8baa178c2f288bd11a20fcc14d8feaab3f23041c9823d23493d8e46683f31ec54d5e1949356ab3b0504a02559b919647b44be916eab3322e40998ec0ab2f179445d5595899e134473a5593918601241829160ab23120c89c51c7918e45744c191c6ab1f026445b558d829607daac5c8bb10b61a4c2f39536ab132c2488d9584ab0f311c66d8c59199631aca9594c0ab0b2b647868b091616) (ReplayFast.packedGroup 6 0x2bc0b956d3a8ee5b4ab4cc4c52d315b669ee8f88ad431234b5056d78f3a1b6c8b456d5ab1239dab67c0a72d9d4e1674791112709577639995dcada7408ca0a8eaea84b301c4618bfd181e50928abc7ab22ad5b469928e78ad9f02940b95671821a59c2b66c6db20b950fe4658dd71bb61524a1f566191961b64b3056cbaae652e2b64c6d320b95b1e2e485d11cf147d671a91f4ad6f5adcb2e88c0ad8b41dca2f844d2d87257489b56c196a62d72b5fc6d32c655af66f88dfd24195aee42d88baad7338d484856b7a42600dcb46d65d2d1a3d32b5ac733118d51963ce9464a9cf539c8ed56b38bce17a4a32513fa27e22fa9ebc3ef27ad5a76013969ca27f07e4102913ead6337c48e956af8fea1fec46e535d8ffa39e2a85c8bf03f2081c7bd55e7918200b48d1827d21d54e167488fdf273549862538885238d490e9218fdeacdf3e3401b90eaabc323441ee83ef24113e067c095e0acdb59b4b379260a4f359bc93c543bacde4dfca1d93852bcd4a5eb37966d252d3abe7c08eaf2a153b0eb36966f1d853bbe7578f811ddd49b6b37926ca52359b494852499f023abc924935ca4733abc7c09238a4c759b49314fefacda3fba85eceaf21794a3e7578f81251d48d67578f81246948de7578f81246d51de7579476a4773abc7c0923aa8eb3abc7c09474a8e73abc7c094729e033abc7804eff9d5e3bfa811cf81204548ce7c08eaf2465493e7c0924ea4973e049258b2316753a46b378e909fbf59bc7ef56adacda30d2b55cf8116415aa67c08b1ead4f59b461b549fad4a2304a4f9178ad4b1e74b51c44523a95a863ce9320ad3f1234343968f1bee4752b47c8c10d0e448cb479212ad3b00e48d1520591a248144969142ad37131483b84ecad3322dc1828f8e9e834f847a056979f7224348ed549fa7ba527a879cf2521e55a5618280991f1d5a4e46685530fda588a9a1c63126854a1e0169286ad23123434388c1098a41dc79e91232d1f00dcb46d3dd23495a2e0168097250d5a26aae8099239d5a1e016960aad0b52248a85115841a038488a5683821a46d2b40d1251f1d4bf646082f125f959feaac8ffc9d8f3e04b368eaf180e3b1a965d38d25955036a5b8e85281959f6b199302acf72d7c594923cacf3216445d56778a865592b3ad23d25134a2478a567391a22164aa24d9fa296262c96d4db99b72367c73b567181fe46d2b37c8c72cde233469088871a4559be690955b1a4559b64648c2f2cda30bc4638737186159b6462829f186159ae5a690f0acd3121c7d1d24d2cb952bea5788c2a13f375c6ef8e2711761a1c8a8909f090e3e8ab33d2eb0d4e19f2b2ecf4d12a23cf277cc8c92aae13149af8e96a6d738e49b555898c6e076445e50f38c06448c8ea8df71f2149368a88f9123fd557e46286d52c7d3e0658a9421162d518645e8b3f16965182b16c8d107ca0a6c8a15637a45a574ab21c8c9011a0bc47dc4fe591a20a6c7f25641ac82590c460529b98364a6c60e5651919a37746ec9651118e1b946bb92c9119658dc2ae8e4f119e439cb16563791862324724965111a258dc4678ddd119a376446386e51aee4b244658393063a45ccb248aeb19c62cfc6598c4f1a1e3e0461e8c731c9630747268c632abe508458a8d231ff2330c92683af074a0aa4617914321e60f8492388bb164e49c457a9641249e2c84ac482ff166a2c7ca6d8c0724aa2d2c5989461168e495c5ae8b792c263c0c92f8fef24ca5444939926d19b6332ca60952b18d631646238c37184e304cab0956317e63c54b1f8b73116a2da40468ef8a49b393472493f32026595445a8edb2ca622dab20c8c521da476c45a8edb2c8158d64689635240d59467c088c52ca21ccc4635651919239247268f8120264fcc45a82f7118a23346ee8dd91bbe5954ab888b71fb65942784d29f118143ce7578f051ede43cc5278f089edf232417891d89f03233c46688c70dca35dc7248f8111a23dbcb1b4f8191923e0446388cd0dca37746ec8d772592232c92685e31175493645f809f013a44649e954e784f245e27c0c8c7119a1b947268f812aea47147ed8e969f033e042f188ba9f033abcaaf88cd118e1b947268e4911923e3c7ed8f810c3a2cfc8e28733187e3c7cb1b8d0d17e237746ec8d77259232cc62794e718e6318ca108b151a463fe466188bf16d64d645759411116a293c755924724e22bd45909589249a2c7c59b925516965844a30925916ee584cab088c3060a22dc5328ce328864984a3b8f1516e6565c81194152cb9599689288b6a0c700c483154e198d65382b31d4c119953dbe6ee8dd925921ff446583931edd598646587eb22d54b960a092e4acbf4a2c8634f85919609141f2919ea93f00dc8ea565991961faca514e4b9c96395c6bb4f6f87ca091418e919eabc33abca4295012a1559365a981d716a950b62f188bf011a04bc0fd942cac9707645938b551662538ab2eceaf28422c54744965d1d56557c91f8aeb2c9622d4b2688d12bc2178c45d55e1919e5084af0565da0462bfc580892915d65214a80947314ce2994b2e88ceaadf22fc1088099228159760d081a52abe5084724965d2ade557ca108f6f2cb2178c45d5659919a59643fe8ddd1bb24b24726955f2842392445f8211293e21047c293f29edf22d47b788baaadf2344b1b88d1063a2324ab782a92ca9))) (q (ReplayFast.packedGroup 6 0x5e5486354e198b25382bf1c2ed204d46768ce88caa3af0a6c8eb53a98fb24ea2bf0c8bd0bda12943508fa6ae732cfca30959716ee2dccb099738a95b22dc06c94acafbf113489557dd8ab652c2bedc27921d95f66045890926023d0c8e0827f23b55dbe53e8a7b2ede4dc2bebc43d1e7d5f5614d82ed1f7142b645a91d32bb242b2b9bd23d2e6d5abeb578cd4afa722d43ce8e9d086e58caa58c8bd094e52c2be8cc6b189e3162be7c8b520b24b24244965caf9b09448e0514580de4512be5c6a327f953f63d094fca4f3343c93c5475a8ea431abe4c2f12ca55a1e0989686a93f527c45a57c78d1e1a0c7ee5719ae32334abe2c7f519a95f0e27b86ad09e243747ad57c196d25c82bc4c8bd110a1a84bc457bf8d425ef62ea867ca93f527c87557bb96ba4a2288ad115116d41566698cd50ff633547fc95b90fea41529c5d38b2b2d5ee64608edb234a00b47a196dcaf6f23041d088b5117631cc687971d22022da45f98e9d2d3e00dc85490eb180e5d9c6278ec2a4f3316c635952b1d4249e4bdad47118ce5ece6278c54af575eac46051e59e7e4b248f28e78ad233eacaee4f15916a5a4c78a9690ad8b22dc6ec96c4af630a6c7694f1590d255ca91cd2391e295ebe2ac95169d3b3a7445a4f1d87ca3c7490253ef916e129c466888527de44ec9fe92c92c4647a42aa97ad8dca41dabd5c29b05d2539abd4c2ed1e423ee2bd3c49d23955e9659f9296af47173c82856c3916e41dcb6190789b7736ecaec548f910a4d0c79f948eaf43499462c951118d654acbcfccc3119a232c65890532691455e35b9156aa27544c902579dad265e6e79f953eaf331e048e45797a0463c42bcacb2728e955b614d956caf27113c825578faf1e22fa81bc51320ee14542a990372c455e4622793d8a70b43047749384af1f06acab7578d89463f2a8f2c6e50db24792bc5c8bd110a129c35897898aba508abc3c17911de05da785cf0b2d515616ac296a8ad5b3094b56574d898a1a8cba657859db64692839c8b5006641cc8d381fb22a55e0e2629290a7175dc45ae4e1f85e209d2b59c8bb1e4a5acc9f08e1ea877362c9564ebb98d6303ca958c231d423aeca1d4f059e0a3aac9c58a4eaf0351c466d939b996e43046648e8f19ae3a449cd5137889a44dab25d0231d12592ca42519994fa039453d5753a0465d4c580573f94fa29ecb9f9370a33f232c8cf891523314a1e04a9286aeff41ec1f2905ca3bf0e7c1f082f50402477aaa9c4a12aa55c6e53d80e72e355df696692fb1cf15dee42d88d0aef337f46f8910aaeef3a1c74f5775a7ee5972bb9cbf11d855dc687f8b3eaea72b64ba9528ba516431a854ccd319aa3fe41bc837721515dbe74495aaa99f22fca67913d01123bdab6acb5316aa075cb6a576d949e22d456c88b714ca510c75752d7a5ae4252bb5c21d22893aeeb568ebb28e15d8659f8b5d2bd25d84a63576996a62d54a6381d903ae43d2bb3cb5316aa07640eb8f1aaecb4dfc6654f8183f207da945d731251546768cd894123395d265278ad92e92408c7448f80a147544c851576397e623044618c0722025c2abb0d399204537de6fb91d4ad6f22d424685130d225adabafcad911722bb49d5973aa19f22fc83590ceaebb22fc04690ceaeb7303cba157599e0a3aaca028a4eaeaf2bb40c08aeaaeab3a1c73b5753a0463abc90c8afeaea331ac621952b18aa3a84746943aae9f2ddcb0954b799a652dc66a574d8baa1a1c8e7574b96125aa2ba4ca4f116a2b648118eaf270e42baba3c09f2bcd5d1687b8b00ae87308cb56574180663b12b9fce872b555cf676692c8ae7748fc8115739aac23c54b365719ae3233528d6c5550fda152431891acae6f4a24b365735aa2254ac9a4526d984e4994b539511188e49cc62c926cae67408c5995731a04648f27efcc1b183a51bc39488dca7374e6c7749111a2223f7ab97cbfd181d5cb662a972b98465ab4621572998360a5460e5425a84a5ab2b66c8572d995c9e226910aae4b4ddca8b4fd1a5923f42b91caff1602521474296c6acf72cccb3d526da98649b2b3dcb3d29ca2d1cb3d572196e63c52b8fd02316662d1ab8ec8c100620a44875571b81d2236a8bbc8c122f223d48bb523ba476431aa8bd3a52a2d4d2693994c1269249b2b8cc37706f239dab8bc6db10ae3862a06ccd3281a3352951c04300fa4a8ab8ac8c901020c14a0297139e863e3ab80d7011e855c464648fb91f123d0cb87c28128015c3673a8fad8946554a948c6a721d225cc866528fa51e3b1c9489285a2022fc26ddc9591fe937166e28dbd04f236ec1dc92851f5a0ef2b85d28d25215c2636791eeae0f11349d357058bae176473a57038f0251528a3d147116d5c060228ff30156468aaa2c8d110b65512b7fcf891d2e5602b7ec8d1053658ea85bc8bb10d242daac4cb532b122d52b78c8cd0dca5bc2aa7c8bf2842176caa78f789c3f387c73c56fb9002201446e56f98876144490956f78aae460ab7acfdb21d95bce8cf919b20f65a12b78c7fd23d55bbe372901ca6b722fc04c935aaddb22fcb199618add741dc90956e98db6424aa24c8c70f025122ac8c5ed2b215b9e83d96caadcb0abc15f9204adc71ff48f256d395d65b4c45c4df79bee3d32b70c5db11755b7e18082e51f113a6e24688691d355b769ee8fb8ab231294ac856db8162) (q (ReplayFast.packedGroup 6 0x21a49ba95c515b251e49388b3515d62bd4755923f2d522cc45a690f12496495492c925f1fde4994a88927311725d4c788938b2c2655846098c272d563164635952b29825e7c6658d0f19b621e43d794dd21825954a52930730661fa474796c7111a223c7668f0f14fa3bf491b91111dd2335c6648cb728e2319c62a8c432e86303c5fd9771a5125dc491c583fac26495abd2c869119a11342278e7525a25c24b498ff50e124792ab4d0e71fb63a543d788c9060a5f64aab813922564c9c8c485210a3e577c7ee94dcb02f5f6c60d925f1fde499446490ed05fe2cc445c95830d4e0ebc1d28ce31986233463990e7302e3ee417a82f129b62fc4ab08c13184e5aac62c8c6b2a563a84bcf83952c56574c5b495692f49605e6718c7311920234bec955716d204e48388eb5264e2fc4c0b5169919e0eac46154598d4e162c97595952ba1387e0198e1eb06f4b948c4583d91722324ba386db119e439c45e983d306e233c1d588c2b06f23342ae88c7110a230c94c86e7306e22e4bc588bab06f22dcbe48081060a567487691211e86586c1528e7f20923adcaef86a12fc260dc73a92eb28b23a946f09168ae07122cb8151bb9c3246ec809583d91725d1c46790e7116a22ecb50983d119e0eac461583db07a59bc463583d91920a6c45f88c730772334464978b11865a5445b58399bae5b12c1bc8c7119a22f445c855d110a4a6437392eb0d423e9c9ca876d2ba960d66338eea9f2f22fca918f96b06720343f3916ab0631a0c7a64ea981023aa2bc9c8b90d4e5e4aac1c8bf027a560aaf1d049264e577caf1582faac6304ac16ce1d1f9560ae6348eeaaeef5ddcae2577399c62b64a3c9271249650148349049264e0e6c6589772b05306c490e5827891a1a1c9f0566f917a22e446685d50d4259bcc0997e12ba9604e45e85510c62604a99dc7812675609645c86a10b1a113c752536da5d64db2c11d78b118d3f9e4af8fe6b0434494754581fabbe0e6c1ca916b20b638cc8dd581da5924b448f0579989125e62776c4890f021d72bd0d7eb2d4e5e826e3c5432b3553a6246868729d1579e788938a9dbb06bc7a54d9983623d2aba3c8cf2e8e4bf4464566f919a22f4bc488850aba1db494c4f158da647bab32c5d526861862ba3c8cf2e8e22ec46188c10736439c1d583b12f5622e4b32922d066a0cdc1be9263116e3c54463566591820e6cbd583b1116a1a1c24688691192439c9c9918920e24ba4b0d969929ce5a3ca4f8edb2b02387413b827920ba3c94b4f8e7923823e3c3698ec52cc9460e29e9182abab22e446688850d421574aea929926ee57de37392ea9d8b1a1c45c86a7276238a42279632af7341ec42b9142ae8f233cba397b9117e04f4460833512860cdc18e8ec52bee22e2bdcc8bf2b9a2302ba3c8bb116a123446788bf027a23041cd88c32b9a0cd419b88c92e8e36f47a18ef72f723e3c80495592cdd533e2ae8e4e9b7b027404f90692725534634385e32c2e4ec441992eb1c7e47a2b37c8c124c609e4b3788b6a1433c3c77e526391924494b4592629c37386c8504ec5917e0df419b8335073600cc8358eb71d8a05f4a6855f7917e23041cd90e70066438c0fd906b2bee3adc7628dbd299e366476e95e702fe371c0858eed0771606e2a991eab03322fc2ea86a1225d605e6589738ad831b9494c5761aec25b02c0ad6a1204e594c45a58139fce257c9985811a9ca5c82c07ca7d2b5629eac06c5c50b8e237289bc8b711725af489b580b916a1e7421b8e9ca397122c24f91ca9b1307fc6c44e9b9176177c3438e9ab0133bfc7558a6714a2601e34393b0b00b3bfc91f58039826600661396aaafff313c94957fd85365fee1749696aff33d0c7a457519826309cb5392652ea146a601982f123514bc653e92f114f55fde21e8fa2aea3303cb55974318b25d42af4cbf12fdd5ca657588b915b25d0cbf7929b2e5257a2bfacf712f115fce62d8c6aa31b00bc8c657f195fe068458057efa18a5ab4603928cabd35c8c91b965eac9722dcaab9290a39325648e451b7ab6646dabb0cb3f117a5d84b2595e8ab231324ac85745ae8a2bfa89ed4ed22795fb666994a919a95b1e57f96c71601498e1828f4328893c0e226920ca7bf0a949ef50f3918a17fc87955bd918a1e5cade55b59ba617c4ada54d19abe3574a685257a4ae3c0ab08d6111e05496692b92589e0f584492c4e919d223c1a787ce911e1d5a9eb539262afd75a9c62456abad4e311a756cead2d5549c693896aaac272de4b0956a996165aa27d1cfa3116958be74b962eaf575eac4644f1d9e3a2342b4cd5572d315fa69169048a56f508495b51d7a3ae2322bead7d511915ec6bd888c8ab6356c44645783af0622fab66d6cd11895be6b7c88b4a5234a4445f554f8bc6553ab6fd6df11915c5eb8b88c4acb706acb2d56a5ad4a22d26cfcd9f11a158eeb1d88d0ac5358a446755d99bbe5762bf3d5b11191578eaf188caafcb4d2c467557baaf622daa8ecddb2a3953ae6e494eaa55f357c95750c7860a23229f5c31702660e549f54db9a84206dabe4d7c911915d36ba688bead435a844625697ad2e2322b2ed65d1169588eb1188cca7cf0c6c9f35451a8a222e2802c5eb0f66156c8024edda9123b72770d47d1dc13b9ea3d8ee69b17362c6dc574782765d1a943c13b250d579e09d95e6af2b) (ReplayFast.packedGroup 6 0x5edc79285e324994676ae992fd11915e26b79813d117e22e4ba388cb063a0e54a3388c72ba6230445d90e7117a605c35088c307562334bc49377110a157424f8f3f1cf21b94b7891eb233e46747c28e5320f6056cbc29012ade75d1c465831d072a4122c04d809117d5e06ba1952b1886530462a8ccb18ce5e02b37d4210bc6481ac13d82711754e460409390aba75d1c46595d32c5622faae9c8c92e8e232c18e83952ba6586c8c455d3ae8e232c18e83951176574c45a8687091a1e74b3788c921ce231cb79979d236e576482e86cf11865a64bfb56f3916a1a1c46688b9117a605cbc486a10baa1574442849f2de65bc4bbc8e78afef3a74be997f6a36f232c1ca831d2dfa0f948db5779887a5de48e955d391925d1c465831d2ba6586c99355d3ae8e232c46491df2cde338c4668c7315b251e45758af5117249c4925831d072a2c9c59a92551176439c65988c3074a0ebc82495d32c565f6c876814102722da44638c4f18364c4c7ed830505fe09fcbec90fd17e222dc5328c0723825f5478386a71f5a5e2c77f8e73187a497ca6d923f03623d647f796a927ae4e8c9328b3111b654445a690f12fe25d3c81195611e224e2c6099721184e2fecb558c0f18b25d0c6358c432a5649e494b8b3f0aba4ddcc128f532a2d5e7683d885b240959be1d588c2b02f22f435085d530255d1e46797470762230ac1eceed25915d1eba388cf307a0df419b8335119222ecc0b90e7117248b41be89432cde231c45d88c32f3a22e49168335066e0c741be8943119a59bc46388c3075e0e9487e8ad928f249c49258b27166a495445d88690db654748298ce31962330c5758af518e6232498097152faa5874b888a65189e30f4b50879f05ea0bc48828eff14a23fd4a6d8bf10efa48fcba993992d522ccc7888b4d21e24e2c92c96132ac2409c1e58d0f2cda4a24c079236a04f232419b88b921ce48b419a831d06fa250c466966f118e230c980971105e22fc456c947924e22c9c59a8aeb15ea5c545328eff247e5aa445d97d52d422944ba98b33169a43c4788938b2c265584925925524b221a4882877f074a58741d782f529b61b6ca8e879f1fea409c7b695831f6e3eb4b8197a5187a313c35390fd3066414c6718cb1198631cc8768fdb05025754a008c07167e41a4a6e923d0362204494491ab2cda3dc468791311d2a3b32bcec8b50f3a5e74b50848d0a2210f499691d32aba3be4b3f5817916e449446197152afa605ab37c94306fa0cdc46388bb21ce22e446188cd119259bcbc588bf116e60ecb8a829b302f5a8445a5169894244d2c1ed747119e60f44639169302e55c4464829b119a22d43ce88b921ce22ec4619569119222e446688c3116a22eca9f877d091a21a414d879d23ae3f6c182933b117622d4a1081ab117e1a9c262868728be3e8a99dd33b0f5e5e74996843d2aba3be47c688bf2ab23aca99dc8b52a7e1df436d88690f3a4cec46688b92c765b947dc955d265a5e7473c87b126ea413c82495d3027a3b1445f51d7919a22d43ce8e9723b65574b72932d23ad55a645b978f2d2e3be474e96e5087a475aab8d169116a5d1cb5088baa3af1ebcbce5817919e0eac461571bae3629f28b4c8c711925d1c8b488cd302e230c8eb88c70f022324ba3849d1eb63f6c876829b1e1e22ea8ebc8b7060a475c78788bab02f233c8b4983d1192560c56c947915d62bd4ba386db24e2492c46183a5075e605c176829b2b62504486b965321da5f6cbec8b69116e299460d9313027206bc77f8c0717e24624bdc923f07325aa4a6d8b3724aa3c1c92f88c92fb204e48c495df264e32c460388b90d4e3f6c67188cd118e43f46278c7321ce22ec5938fad26ea2cc4aea8b4d21e22cfcba78b472ac22d746099721184e2fecb538c0f24ca5d0ca8897eb18b231aca95979f1a1e21e43d79571294a11344469568b02f233cba3983d22d2231c62788c3075e0e944668cc31192560c56c947915d62bd445c8c07302e22dc53380812cb6594c77f961d16d20bd491f94db2d52232418290ed2c364624aef8ad928f249c459b9327054e020489096532f9230f482990fd18e61b6c45d8b2710d24dd4c0a8b31220a57147fa877b0efe578cbb98eb10bf618243018d0f29161ebc446888f30662374828869923ed3c3e4349702a6270e6c70f58179172233cc1e88c92b061a9cba39169180e30f487388c7189e338c46183af074a23348298cc321fa2b64a3c8aeb15ea31cc36d927111762c9c43496a11f6e3eb459a8a511d5648fcb548b312f4a605cb0d82a7264e4624aef839b07324dd45f895c529ba2994040965b2ca65c54c0a961d16d244140d794db2bc65dcca4485fb1a1e46d4a4587af1d462234447983320a2442ac0bc8cf21ce5d1c45c88c722d222ecc1e88c92b0623347db8fad2f4a2b64a3c9271164e2cd45758af52d422944755923f2d522cc45a690f1249649546038c3d11861b6c876830514ca5d4c7889817271660fac0bc8c721fa313cbed8c1b24be3fbc9328b31169a43c4788938b2c26232487682ff060a3f6cac18fad11721a9c1d783a519c623348298c7321ce605c68788790f5e5a4ca5295d5274e223459f923d2ad23ee417a82f129b62fc4944956117f657e4b558c5918d654ac750929716d219bc3369312a9bb330c46690531962231c87e8c4f0db6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee47be55e390fa40e410e88bcaa9323442f79548ae2b5c5483f95e311a24bfc1d893d73086461491688cb2bbe215c82d854b1175471ea3d91c69d674c44b9b5715ae2a0ec4b13554b91a2178caa5584f8336236ab96d4712e5a319a83ac8d10e6641d2b8ac8c12e2a22d4220879d309e231caf188d125fe0ec44648eb3245a369472b88b7009208741829145290e45b4a57872f0e4e400cb2b4eb391924c8c1d8984f1d664bfc4639715116a578c468873311821e7446588571dda0ec4c20868d098a4e54a5592f311993ace45b8049043a3acc1828da1228a4002b2bc79d0e66232c7be88570a8e3bb473c4e57a45a230445a879d11a23f3c72b81332005395e46084410f3a232c42b8815294653648b68e5720ed5c56c2795e311a2231c39983b111925c54af188d1118e1cccb2b9855245a551445d5715916e012410e9347060a5c548a38da305624e740378ef0b0ab595caf188d130aa178c45d5855a6225cdc34288baacaf613c46395e311a2595cc2a922d30a60c5c46688792bf622eac2ac3b102664002c29c8cb245a4bfc460881511a2215c82d854b117561461fb821f2429613eaf188bd118e22ec468887d0bde57ec91683b102664002778cef10555613634684c51f49612e7ed830529a96126465927910d2152cad658478bc65772af1d5e3063a232c45d854b245a4bfc434905b076204cca3f5845a3b63f6c7ad560182665802c21d07f2005578e99195e2aa6f177ca9b5841abbe45ca8e4cff51e7e472277ec04728015c36797970caee71754351912eabc74bfc46583b124f222ec2a58869229e416c4c4935711996056a1093112e6d3b169889152afb30534bec563b9d46168c7604eb3860a01241d891609f474eacba5545f99c6430299dd68111915426a848cd2a68f4d1c46451099196151c3f691709de70c0c7c452df9bfe45b2ab8c7311182129c3518f2f2b2a10e4b88957125be37ac77990652211475e6d68db31de546de19b91b6aad33164ba79802ae7b1f9c3f4973caae351f40249134ac4f04ccb13567fa8f63bcaa6ec2c10562450a778cef10559575645e83f3022e42ea8bdc8bd07e645eabd2cb312cdb538cb9050278736434a9d9cf0d2e964eccb5457118d463ae2b8acdad1b660a32ae5c8b701ae572a93cc81922e54dee2a7937aa7af41fc800544d87625134bec9000af8b5f146695145916e05340a38e73224a4512b40c3052d013d669f994d91e7d5f660a38e72aef3011c96157f7863a45ca8dbd3011e89404e2f186852e6d5e1639988c69ca722ec45a980b1d363cbaaf3cb271662579c45d514ba29626348a45737a39a25948a954e9a9d222eab78cb5d2c253e9e739930128013c9e77f8eab14ce5d3452857dd917a2214bee5803aac2600a7d4cdd70a9259929cac8b5087a14448e8580b916a132cc0551a780660bc48d34f85919e3e141d888c2a88f10f48e850e7a1ce233ab27c8b514a2593aa48c8bf03f65d7404694212921515ea449456a88b260cb1f583b984e5a9a7bbd65f21fe22ea711cf9f1c464352b4fc3212a45573eae788b89f0b3e1445e969f0baa22eab4fd69f1f0a3ddc45e88b9117e22ec2ed88d120fa60ec4634f859f0a232ca2288b9117a511c3508f77119a2084b4f93950e763ea29cad395117a22e47bb88cd288e1a84a22969f11a241f445d88c7261a22dc79388c2a72b22e4a238f77119a4e54bf088c6a72b2fc446088cf1f0a232c65988bd11723ddc4668821288e1a84a22937719c631cc2ae8cc32d3e2b64a3c8aeb15ea2cf4938924b1f522344687831d11762c9c87f8b3524a62d2c5b09259118e313c87e8983261a22149ca8fa7093e22dc5338e791ff23bfcb7886d5247e467cb54907b07ca2cc4b1f8c3d29ca22d4b09940b2ac23bbcb9b4fa9917a23347528fa9245a3d4c41b8de7265244b27c2cf77119a22f445c88212d3e511c35088c7117a23342ae88851f4e1da494c524d919a1ebc7d454459172511cb4f858d0b163cbc4634e2d863a4c9a709c8b9117a23342ae937721de384c900544791765a7ca23907d117e3ddc45c983b118d511eb4f88d10e66231a7d4c8bd119a21ec45c855d1f52511c9bb8e139c2638b2793c8c92f920c1445a8f2728894e4617896969e4f1a1c7894f259d3e3a14ae24f7791860eac467558fa1a2563c8a056e1ae425bce59894e4ad3f22e445e88c711925a7c46688cf110a1574b7990e711a25b8435085ef1eee5f8485a94b12a623dc470988b711960e547fd93771d4a4e547928e7928fa56cc0828e890dca3c9c9c888b49ff723342c692eb1ea63fea792c8b9117a23342ae888526ee4e547168e79245a5bc48cd56e191a2233c45e96e1117e04f445e88cd110a54c446588bb2ba648b499357abaf5652e2b62d6c51cf15ede4618c0722025d6ab4fc8cf0756230abfdcf212ff53b6e79f85cf21b9539e2f7915aaf571b549f955d391a2176cafd5789a8da5862716d1e11c9e38b473c519d863e462278bc79d1e2d3c66446868922a55d4e45b8a652ea53a467488f18ae8f5bcc1d888c2ade75bcc0a081392e8e3d0c4645747ae8e232c18e8395164e2b64a3c8aeb15ea46745278eab247e5aa459896f3027a22fc45d88b50d0e123446183ab19862334bc4979d118e43f4ae98ce3118249c459a8cb324962324bd594e72d3230f476d91232d3e) (ReplayFast.packedGroup 6 0xf2c80052af916a1e7446586db119e04cc46688c307624424800918507960cd4827933b22d622dc9ca97ce9c4f389c8f6507d9172233c09997e511855a6e6ec843d2d355dc691b9770a9d32cfca3a56afad5e334abb5c8b700de5daaad7d22d063a456a9c1c8b9119e04cc42b88cb2fca230aa3fd60b1ce5486e45b8a67281651da81fc8b50f3a40fa8c5c8cf062e0eb48c54eb3905620a48f454a1a48a490c8505139893244e2a0fc2f7283d52a62f188ba9b33366446455d7832a010481650b1873e42c2b10c29b25b5498e43d849b0c593f1e45d885923f9506e1cd941a9b3f0e54a0d4f6f9fb60c149925187aaae02347d2556b9d4651ec901534f918e4e3c9a75487919a6156c2a88caa0274b848094d85916a1e7422091d2a4f3052c8c2508d91a23d4c84652e3a7ba5a5ab37c5d5117a0fc4b374da79b4e0ec40999002a22f0c0c1f89116a04b40946d79160ac774344b1d4f479e8e231a6d3cda7119622ec34292e3116e49e44688d850bc642e445a9487245a232c45d927911a2178c85c88b525c622dc0248da7076255acaef8815230e23044648f6f060a55d46cf8fc7118d55ae46588bb24f223442f186851b0a21a42a58da72ad61ebc97988cca90f23442f188cb10d2152cab59487102a2302a43c8d10bc64524aba8f6eaad755ac8a45279a4f2232c45d886906522334a4388c1066e0cd497188b70266498ab40c8c91e865a0293cd2792c422324aeb92e3116e22ec2ea88bd043a508446588690a960ec436d9487229e233487288c71fd645ecaea90db1e1e361ca5455d7a04e2302b10c8bb0d0a232c85b848d116a4b8c45b83b111924d1cb109000a4f3232c1d89278a5c7232c45d88690a961a146d392e32bae528475985870b0a4b84a29921a9d67528445d92e31b4e5e14aa2922d1176369c97186850bc63acaa50c8bb0d0a232c434854b25c6575c1d894a120fe161c2c2947f2705528645d88cb0d0a4b8c6c2848d116a21a46d390132f0a4c449168329066a0cdc1e688cd20d6528495388bcaf7b1a8cbde52e39192234446588bb10d2152c34283b125c6123485b85e12b5e22ec34288cb25c6123485b942110d2152ca7488bd098a3a6c46888c7076241f49578f2f1e9610d446693191f9e1d0c9169848ab5f56bc9168329066a0cdc79888cd219222ec4658869290e1a1424690b7098a369ca7e88c72e2a0ec484a88cb10d2521c6d088c0a12b4254aef880f28fe5adcb47814b2f864332ad7c8bb119621a41d892792b5e0ec446588d111761a1424690b7284221a42a594e9117a3d2cb109000ab5f2334ad790271181425626288cb10d2152c82d90950da65bac21a9632a5c722d4971971525f9432683f92e128fe4322971c8bb11a2232c434854b0d0a369c1d886db102a521c82d88cd245a4b8cc0a8ec5117a3d2cb1090009d8b48b435185d51d894abe468907d255e0bc4bbc8fb9010e41a481352af918e234483e90ed1fb61cc439a92e1268e232c45d88690a961a146d397150762230436d8815290e416c466922d255e605445e92070baa4fa42538f47238e3892794cf29217538ae7f79264a9fb204ca7e51099ac2359488455ef85e23d0c7544da1a6023682976d3fd1f0d442619b944ca55b04cc956818ea28b56747394d99a6023ee26d3cda71191425646585470fda4252bccc21d223d3c563d88f149b4f369c91697991b3223444bc88c710f257ec45d4da7876204cc8005799919a4fac6cc88d111965e644bc88b5217223427e3c8b71f8e21f46d39144af335e649168d9911a225e488488c710f257ec45d4f59a05e2bb2884c8cd1b322344bcc922d062e5c5497e88cb102a3df42a588baaf330ec409990009e57216c7fa522f9d464a628a2c8bd043a4512b5fc0a901a9498693088c69b33366445b830500920ec446396bf245a0ca418e8335066e2334465912526763a5cb238f892c423d0ca3f960b245e3cac45a96d92f3209a48c257999196230436d916d2f3244247ac4f2ba45e0ec445b914711960c1402497c905ee02ac4608ff30db622f48b6910928923d668328fe2a893231c4429448ad7f0ec40999000a873577c8b95147a8f6564a6cccd99063a232c19488cd066e48b4b8a83b1118e451c45a868d098a5be445d8e9b10d2152c2468fcf21224544a1c829b2c423d0ca3f8e7b2d7e3d62a1cc8b50d1a1314b7c831d1196152c798931b245a0ca44669439118e3cac96492ed1cf257bc409880f1c5618ecb4793f71cca588a795c8c70f0212747959844a5db232c9768fbcaddf231c79f96ef1cf13f3e45a868d098a5be44658f2f086a484c28792c91f9e528c3a387431f393f3e3a487451f3950e645a868d098a5be446588c1102a1b6c3ce84412bfa4424a1c8fcf22da5bac7288fbd0a2614547e6872510be397c3a488dd1cc640728a3cd99063a232c19488cd066e0cd49808da1118222ecc2ac869290d3686bbc8f449b33409c6cc54ab917a5414a584d99a646366277ec4c514a1366646088cb0db60ec445d984925e62332957d2af1dba36649808e732fb23bf2c20c48d216d3ef646592c922de59847de55719dfe3aac5329347149d389625386a323f652c47129570add722d434696eaacaf232ca57c8150a963df2a43c8cb102a56ba72bd12b1c225cf2846c8792119610e899896522614f5e46588150a82)) (q (ReplayFast.packedGroup 6 0x233445d8fb7090a39d4b8488c6a8ff22e49aa88c29deb39d42278ef49cb355643439008a9a31314a684ead9d5a2bfc938947915b2249c5804edf918200dc76f531985e24c62a47d48f118d43ce30290f2aee35dc445d4da19b963682bd5c8c50f3a5eaa8e4d1c9118948e6a399238ad1b5a3445a5473a8e63962a92cd5f2a495f66bec947e9d8b51cc7625601ac02233ab4dcdd72d35578eaf188b8a89b51344674fa99bbe3ea2a2cd459116d626e468829b240d60c6c1888b4b1334764464539da73a232ab9cc3952e71575eaeb88b8a4f349e44675109a212233a8d3d1a711695c46b8888b6b09b613445f5807b00e22fab13d627119d46a68d488b4b06760cc4655375a6ea232a76ecedd11a15c0eb8188c4affb5ff44644f199e3222fa78bcf1711893c3e78788c4a33b4674467556daada2322b84c7312e1137168738dc4a403439c4114fe991a23fa4903514991a245644c391489fe33fc44684ef185463bc279dc58b1e753f9e45e8fe72401610ec2188b6a9f753ec45f53df86624f7aac8c7352b213eb639a8fac9d7b3af46304f9d9f3a3e8a9d9d3b32b095536aa688d0b12f5ff446458959ad6359ca4258939ae235b4a425737917e178c3439736a78b38449e286450cc647fac18c5133061624642c88ba9aeb458c6ba9160b11f4b2473c86e51aed44e623d9138b11b233c800892122e5389e46688cb0fda389c8f0588b8a7a566a80ac8cb0f5e21649834eeb9dd6319c63490fd187e4a4a7ccc8cf20024c447cc95a6a2972344467914b229223349169014a01b2344467914b22922334916900cb113491c4678fa31f3a2bd457583b12c4d621e45d96331f9a45427a3d4211e8e20d490353bf918e22149df58859d0e40c2707c7ed1f6a383c9645883a7fa39e26ced0df1ae636728e2d46320013cce79991c4b0eb41dcc3a5789917e178cbc45881919a464c48d9190b0ff232422788c323b222dac3ec31d264561ee88c9322b0f317ec2fc965c9f8f25547e34ebd98c6540c75e587791920c0c8ed58758ece1da48995085916e113c2689084b0e7178c42c9158b0e322ec42c93f0b0df51a40b29524a20f441c45d5599a8fa5662ac9d593118561b69c69128b0d701047aa55938762564ac34c8b7060a01247644d9f862e367ac33d32d1cf161969f588caa20f121c88354c587365312c31d47d30c353dc4614d73a1be35cc760585fac76463e48e918eb0bb233c9728e5eb0b71a1c8e88f4d087a121c96451d985da4762aa4d54911a15d061cd9740b0b3232c2a5885925a95526aa4898b2895615e2f1985390b2456aa9ed53d1ce53bc60339828aff75fec46454e791a221eca73539d8a9621648b754699ce651a4023818e9b475ecc6364e638266461272fc8cf2bbe46227e6d07b10b248127b7cf6f118d47c69098f3d23a23db4a0f91f0ad2b5a544644e51917e1314b0c4f9dae96446cac25203827a163c45f5467a8ce4622867c335066e0f348674d979b2e480a7dec7850f122372c22cf4710fa481a712c8c9011a5f528e3c7af11954fa687e8c3e9e7717d479d538ba71622ea762ce592e4160566349470a92f178ca4b549fa1c6527a831c8c10736359c6b49062aacb152cab252ad821e4ab2ac3c8cb072a561c4654d9b91960e546cd52ef82664bbc45c56eb8bc639d4720854326d956fe46190c72b7d5f0e45c81330762575ab47c6990d524372b00c3b12c015ade56c8ec69b4315649b650959c2e4dac73c579991720ec40249798ae2b55640fd91d4a27b22fc8359141036a44f2b7bc5d72ded5496a3495249f47491c45c8aed15ea3e8aa7ecb3128c22d349cb513d917e07ec89e4d7d9f1e43b4aae88b4aaff1e7cabf4d7b9af635f47c74e599d56491c57a974b166648cc9c588bab0930cb41959300ae730e6caef8f7d1181528686094a0a5bf233c099839523395d4622088150b215e8665897a09d530bb47545369916e0c1404c9368a643163c800521d8362487445d8f6d00ce4c8285dc8bd0d464de2776c79d1dd94c663cf82ed237538ce46783ad0652444a957d2af118d4e0e4678133074e41f61c79184a55f4abc83e88cb0db632c49c188b9119e04cc63988c919c625e4447888d15b251e4938924b27562bb457a974b166e495487e873311860ec49aa9627200246145f8922d209e0e6482d916b1c664c645328eff180e5d7c5998b4d21e249649a88d0d2a62456c4668cc510fa556c7e7832d117a2cfc9808e731bc6614496595972c3a30f45b496132e4242ecab08bfb1b32304c627879f24b65d44b8b95c4a6a322dc46783b1200248b446586db230a413c8b5905b1c661ccc464900f221241a41e58335079a23349808de31b3243b4c19879f244244347ed90dd1e7e3db434d91ab1ee24d4496f50bb917a045c6be8d83189e42ecb9c820b21314c6691688b9268e01241e595e322b54abe83e88cb270622e4467813312f222d495793190992131426588b71c823b548ad88c72bc601244615319a70641f498c98491cb2230a864d2f31199396645a879d11961b6c45c88cf02660ec4b139001230a48b4827905b22d638cc72c930b1e61396645a8e791cb254fc45d4f31887a45b2c24c733118d3f3e467832b25e54c6646586db1daa22d43ce8eed118d4abe41c88b520fa4e0c45c88cf02662324447888d201e4abc46183b12d32) (q (ReplayFast.packedGroup 6 0x40c47418ebc9b3b36740888e769cc745acaef8e62ace743443508f7aaf035e044669673118e4554aab900f1cf6134445b84cb116a07ec82b88bd0cde37ecaa456739196367c46150579192415c6f1500fa2aa23444638e3b1172199432d866f201e22f4b3995492aea3e542ab90d5116e5a544615673af0223344658d9f1185403e4618ef922aa2344bc088cd2aae19bc45a900f099e367c6fd88cb1c8259cc45d500f916a07ec45b959d2f0223341d59557027a44a49c6832b31195456aef9048a317556c43e8fe8a2ab455477c88c2a2ab389445a5781af02455471288d0a2ab45547129780a2ab231c43c8ee32f021994aab866f1bf64552bc0c8b51df2230a709c8bd110a384ab3ac8bd167a43fcb3a579b9e5e5e6a71dc13d1c762334bc0839523155e06bc088cb2a2a22f4337900f2a92231a807ce3b119a4d5c4615781af0238ec466813d201d5e06bc088c511a21ccc4635781af02232495388b51df2230a953d557053e4d32ab2c8152ac95e06bc092a7116a3be446151b992fa46e2953ce2511a15e06bc088c905364a9c91288cb2a2a22f43378e4111762164a5a88c6a44b132ca0888b4a54f555c26497e711695e064659515117a19bcaa488c6aa2b38ec46686650cde04f4a8a81ab11a222ec9f588cb10b25e04a8a88bb0356234471d88cd027a19bc33293eb119621648068733118d5e06462900d0356234433295570cde3834aba934d116a132c7209780aa2b545446886652aae19bc95388bb116a132c26492251c76233409e83952315489646588591c82452446355159c76233433286472aae04f419483f3254e22ec45a84c5116e2324a8a829b118a123479a91512912489496d9864aa2b38ec4669557254e22d426288b7027a2324a35820f03ee07e41d6832921ca54546e18e33060235f2719c13d20ce38ca71dce3b2aae4da40d5813d041e07dc98c8337244a05b496053199c7604f49b4955703564a9c45a88c9098a22dc45d88c32d324b6cc3e88caa5b73d0c154829b00864f6cb5088c0a8b722ec243945aa6d338ec33288bd118e4da426284d1099e5f7445a88c31cea1b9c46493551c4a23149308fdb1afa44247a15369917a231c44286650cb622dc10b88c3009243c48778f7126d22322733c3371e8538ee09e88d11c76232c1ca8f2d11a219943378e67116e131426884cf116a231c43c908d25b650444624e67918e2324aab88bb11a219bca548fe1060a230a71dc8d10f5e1994337978191a222ec42c9149118d41b6465823f20d944ae14d8fcca09f19b433091489c1f231c45e8f9f10fa5352ab2d565119552a643c954d12ea4552878cea30aba53dabffd4712ffe31a2771d22d0f5e4ca4465527b9d46045c8775223ab725aba8b3c79d10c620443479166a58b178c34392c49eaf233c19690009fab0a6c754529faab207747d2504d91960e54826542f91720eb4a1754d99e7a5974a3fc0371181469689391cd239e22e48688049026a3b02aadd55b119a221c4635581ab024bfc8d24d7b9bba376ca05980f116d47be46491ef1af651fc45b94d9066e0cd4980831d11961b6c916885706522334c1983cd07965f9c6cc8f8f253e44148868fdb1c323db47ea8e7d23563dc44638f570efe1b9c73a93d724465a44447888d0e064374382869b24f63b8c7db867f255d3b8e77193f709b244ea7eac329119a3f5443c88c69fab0c7419488cd1faa615445d4fd5a45a0c7419494d923de35ec4658857066e0cd498097e7079636648868f8f1fb639cc4618c07220a231c3be90fd189e0c0c1788bf10db64a7c70c82f505ce30f4639947f14ca3bfc9239271249622dc466983320a6330c65883cd15b2561491192e526aa2cdca0088b915d64954a3e828104f63f54b63923f1836408c5998b4d21e2496492f8fef24ca544493994a91c7e35dc9308ce3230a1fb470788bd167e0e3c827980f2b2e536c75896132256558426c8c1314a2309c91a96ab251231645fd8c6b181e5e02a54c8b92d2251648c2888f111a3ce4b9c8e2f20a151fe1e59347118553661e594d923de35ec6f58ded07960f3419b8335260239ec834947f23563dc418e88cb0db648b442b8329119a60cc7dc8f8f220a231c7ed9135226652a471d8e6721ba223491154d9a68e230aa3fce7b20d247bc19b833526020c74465885707963db4033910d1f7147be39988c69af70cdc19a9301063a232c36d8329119a0f341e5922d244635ec8f782d51fb635ec1e583cd066e0cd4980947f063a232c19488cd245a53649118fb9253e0bb4b668f6d23563dc436d88571c324414c0f8e7d306620f4419888f111a4c6490e88b7118e55e47b488c31cea4d4446690e70762389c45c8e790ab24bac82890f8a6a3461409988b91f6e22ea98cd0ab255e1914320984b118547be46391ef2d2135ee1e583cd066e0cd4980947f063a232c19488cd245a53649118fb9253e0bb4b668f6d23563dc41788d7b295220f4419888f111a4c646bd8fdb1ee2356c18e88cb10ae0f2c90e9085118e22e4461813326a14c6685592af0c821914c2588c2a9530f3419b83352602488c18e88cb10ae0ca446688c72952522aa6cc8cb0db6215c40a94d926323ee2a3fc337066a4c041e5947f0e66231aa3fcfb9066e0cd47398e7b28fe0f3419b83352602488c18e88cb253e0bb4b66922d0652) (ReplayFast.packedGroup 6 0x39347258eca9b3b02344644d87b1aa230aaead861272545ee0208195031d35ce45e81171ae645ecaea8d871b3952a6a5488d0b14b1a1cc5258cfb19e2322ae0c8c304aa5702c67d8cf118a47e4c619861315a232c0f49557013e023404c88b5116e564435184a72f72634cc6288cd110a230c8c588691175462e8c59029118a22d445b95a520ee53e4a9886a31cfe3d0c8ed93dd2d9660e498888b8a05322d473a86e720523cfcc1c93111171462e45b844f262222e2ad2d0f9118963160f4986131aa230ac69c8b70d462314b6188c321f2635446657b9813222dc35198cf118a023445a959131866184c5688cb03d2079caab87372f72233cc6988cf319e231439b986103ce1ccc4689845013222dc351808d116a5644c5688cb03d20784aab947d318a618498888c2b18b22e422788c31e5e6354c6295a52b524a643b393eeb1a75b0c46198d52092631446695df2cc1635e75181c929616336c6688b8b19f230cc3098cf03d26352c67d1f9319e23344648099116e4c3445c98612622230ac67c8c9319e62b446598d7119a1ebcc6981e730c2462c8fc98c303d20784aab808d013222d445b88c30d46129c83b96c3227255eca3e87ab119e4c447cc90f111725f1c31698392b5239e494c86390dce62bc7ee888d2ccd635ec3081e931aa230ac69c8c330c207a4c6988cd31ab233c1d59000b1a762b446587eb319e62b446587af03ce61848c581e91f31618e6ee8dd9260e233caef9048b19f079cc3098c9319e62b40f488c3119a462c46598630aba4c4445c5863919a1b943f591eb21ce4002c67c1e730c23fa40e4918b23f2630c0f09557119e2324c67808d013222d445b88bb20ee1a8cc68932f3072618ac68ce792686127c31658cf83ce6184c6488cd0aba22e430f98c303c2555c464808d013222d4b6188c3317a233ac62d8c5119d47e62ea88bab187630c461538f917a1a8c253938eb187630c45b80991191630ec6188bd30c207a435184a723f207a4c3098cea3f323344428555271e47e43308e35119e3b4480058cf919e0eac80058cd876e3b02c61d8c3116a023446458cb9172154cbc95389a1fa4e229e6c6a32799630ec6188ceb19323441f98fe8aff35fe446857cd846e5f32c61c8c330c262b446581e9318640041d598c8a307153c8c158c9a0024c4487398c7ad2622e2c61d8c311866184c5688cb03d2079cc6398c911a23fa41f988cd25a2232404c9311116e400445c86a721ce16342278e28b1931ebc46683ab2001631e45d98c3119212046e48dd12c661a1cc3098ad1196026445b8fbf11a244ac9f058c3b15a232cc3081e92092630c45d58c5b15a232c0f48099262222dc80090e707562334c1292d0b1872314434839b11825a8436d9444abff0ebcaff58c1919a60e42d585a52592588ac5fcc610596318ac5ed47d1d461694a7b58bb82d62b62c5cc6d71cf162de2a39750b16b4fdc99758b3818602f45338a7b1d5d5e9e24497a6a73f112c73a56d7adae2302affc3f1221d48a64618c071d3e497ac30d861117556663b48d76a27322dc28a87a9227562be45b86e51cf241dcc579138a2e345ac4b49170a2df152c2c85861b0c2178c46888cf066e0cd4a9188c8b0c3618445a808d11915a363539838b0eb22dc3729874b1632c9cbb85861a45a62b446581e91192027c04e8099116e233cab39069119a234442c88792292413c8ad865d111a223cc30850f0a224164c58918521ce47a446186e507624e9483b5861813a027c83488d10e7a48b4c5688cb10b2413c04c88b71f7e559c04681e903c2555cc3098af0e7a233443c88b71f7e232c42c8687245a36946d4968d06f6577ca1f916f0fd65b0c461947d22c23dbcacc88b70fd64b243e996c3089648a47ca5599919a478c8f48ea30fd64b24b6198392b3145beaef88b7119645ac8b791e70736150c75188c11cea1b5caff96c2ad1b233443c91852d1a439c24388c3076222e4c1c92c91db24e949cf5861aa4639fc6c78e75265e51f42279860b163577c1cd930711814cbe99788b6b15f1da43b3913aa2ef09048bb4fbd9f7a318ac56d8ad013a2322c56d3d31192027c88c88ceb157144421e91f0b1535934bb758a78d9e58cac52c4872cb9628e0ce88dab1431cfc98f52ab91820be401992aaad1b5364b46586b91720654c35589f917a17bca58589d84725f32bd3c50f0f025e9a87ccddd1bb2377c46388852ddd48e67578b27247a3aac9d995e711764a2491c9589298e3a24a425537aa6e22eaa97d52f119d5a0e0809682a9f322dc7ed94f92af5389e873988ca6a32c0457f8b5316aa562431f90f6a43b22dc46483052c8e024c04b9069243a0ec40999000a43b232445b83052aea4d1c45a8d7d2d2a20ec42088b92c3222eaa67d4cf11994c6659388bb168e3c4459f8f279e4e5d7a96dd58925b5404e80988bea6d3310cbbb97429c6705049ed4dc3919e052cbf25635aab621e4b1a52a985364aa2c32d2ff25f94b3e88c92ce9b0b22d498d8693091a25846c257f7919e0e4cbfb52dba1fe531c45e8e832c9a39da74ac81f1d2952d645c844d0b7e3ce288bc213075e445a912c7331bf62312c0dc7ff30354a9ea1081ab2619472e9a18f3f239639e281ed03d11853e4e45c90df11f63e4aa83c5ef2a0d55267c490579fb64982807c1ab2de722ec59396f2a2ab)))) (q (q (ReplayFast.packedGroup 6 0x4fb4a1098070b1e233c46195e52002412499383af11820e941cc88cb117a06bc0d898db118e232445e81ab117e293c7298eab0536435cac28ebea9cb22f49ed8f0b118606ac0d881af117253945938b31043a0124a7183b1119d5f06c6d88c2a77f233c1d890009f7722ec56c9585247e5e949a89022b1b7232418290ed054a4512a72c133119d4f6e9ed88c2a1e33aac91f53dba7da4f6abacc8c92c364d1a9edc8cf07566232c66c1173199369646482f101023d147c480c528013ea6343848d10d23ea2b1fc8cf23120e6c1ca88c12c7e232ab51c8cf07364622b1fc8c510d21b6c79f963e9def35746b28ef6ae2723249aa97129d7f536cbd258d7aab6635ab9dc5a10b2a2bac580973a9fa70a6c7e9548d9172045ca46526daac2497c6098fef24d94fb69f68ebf1e1659d4baf8eff14ca3aac52788cf2b3a230a75fcebf119a0ca4467513d91961b5c3f59170a2d34c344634ebfa7da357c1e48d931d7e23249f68d5f1b2645a49f688c91b26233c89e831d11965a8c6d283c91f1e4f6c45d81411f6e231c4648d5f1cf62b64461975926765db49a69355118a2bac797923f2d4243c29edc14111824bf49ed80c52ed93afeb3a95851dfe299499d88c2a27b23249f68d5f079222fc89e809f1f1d5a8eb5188cb063a233ab51c8cf116e5a8c9f6959d11855e9645e8b3f03562c9c5b497a4ad0f5d84b9056a394ce2b6477f95852cea293c7578a7d116a29ec294852f31b222dc45d8fb7245a0f249f69749247e2bac467831d0d0e04c473d96a31cea51b4240968711915a8e96481312d460ec446156a3918636748c288c12bbe1b448b85687ad2e5a1cb05941f2d4623029f6d3ed1dfe299ca1088cf06520cd446692b51dee3c2c98688c6a7db561477b8335119d4e469c888c89b4b50846d288cf065223349f688cf02823afcbac88c29d7f3afcac2967531b253945b498db2e414fb695a8ef72b0a3c2c77f8a67261a231ac2dd05930b5636e6d28d93119245a4baf9585119e050456c98db117a2cfc45d8b2716622d1cbb08b5d247e5624b268aeb27da39dc6d68db31f76011c461516981164494bb658db87923e3c7ed88c92ebe233c0a08e7b063a232c19488cd0d42636cbb6940128fa45a47db88baa2d322dc8b48e431c7e4efaa72d75f119e0ca446683c903ce23247c798db116e4a9c46358d9917e2dac80797209d7f3afc5328eff2b0a59d4bb698d9079243b277bcef729ca5f02baad50123325d548574ebf9b4a0f246c9933b1185539695a96f2b1b336946c9942131b23bfc53388bb164e5394c6c8eab1b4a3bfc5328a4f1d7e233aa72ce73256a539459888cf06522334785930d118d36e657a974a9d7f356c6c991451185538e7608b692e42538c6ca8ec1260a3afc6dc90c30371538e45e8b3f037a538ac57d8af11816366ac296751b4a44f46c988bb164e2cc4a7298d92b0a2c9c6c98da511762cc4a728e731cf659d4baf913d25fe0f249168f99118a233c194831d25ca23344658fb711924c047dc94011c323cbc4634e19918a55fc43491051c32607c8c28281118563664678da51ce663645278ad92eda62cc18e8e331182232c5278ad92eda62ccb33957d118545a645b959522d239d2c6dc30511856366bb6975f15b2010c0628aeb14ce48fcba45667916a394c46358af91920bc46cc57c7ae9e584c8078b68a1e32944ba954e396a6538a7cccda51f3145c68b888caa9cb06d40d894e49f330f246c988c905da3662a72d4e52f8159d645d8b272bce5c84b3a81ab16d144f66c988bf16d65c8480795851dfe3aac5338a65149e031c89e557ba45a0ca46bb55a5a1ce6232814d5752d2947668ec88c8a317522483658c590f21ccc42758d3827a0264aa788baaf73081410988daab5b56b44655591a1ce58a2b01c58f2c05361e45f86a7203147e65a58b60a6fb41dcc3c55c38aa2570a9c5ca511d56491c5758af51f3a22d45ae938b26fa5934bb78eee9d7322dc3588eb8a7eb22d446293f526365d1abd0d8c3118d57e657f8b010b9a174c46e52899b9222ec3439633090215248a84f3b919a1ebc79d85590f8647828a7c5532999497692e88cea25741a4988525da0d24c42acbd56731a96186c3088b4a537123427656e78d1e22347e24d9d9b3a233a904d077314936761d89626abab48b4873835523d15f7e9168ea306b2479a72bce57116d5cf645b92c92e7a5f7ac67c10f03223e4a86fc19921bd618680a850f3149630ec6198612622230ac61d8c3116a023446458c3b186026446458c3b1862304c309392b187630c04688c8b187079cc5688cb30c2630cc6788bd2baa555c45c88b70d4e60e46ce88d131920fcc462920921b61e74b734d9db15a232c466955703ce6184c6195d5117222dc35398391b3a1fac461929b119e07a4a8a90490dae2bac756924b14ca3bfc9238af51f3a2cdc92a98cf28c22cfca218a4f2da6565cb0992572062343c4688ce3117a23246399117189e40041d288bb164e48f49c9839917e2558492e8e531fd20a6c89583ef21ae453ca6d88db0a964a24bf88ad917f648ecafc97ef2f41394e45d88c51ca65a826cec8b720ee39e4c5288baabab57544608d9d318662b48fc986103d2361a8fcd1f9013223228fcd557116a22dc45c86a7119623343d788791d9660e473c9077314a22ea765c8cd0dca) (q (ReplayFast.packedGroup 6 0xf3c6e78dd1116a4cd484d935f1af94cd6463873f119e0f0ca1096952d2e0c1445f941f1f1e025c99a84a51c0622f495a88bb2f121a1c4198839105e45448ff8f4d1bee52247c890f32ffa23049ab8ecb20d94cd6a1093351175638645b8fbf117538fe9ab88cca827233c1e692c112424efac6ec8cf079e0f1c1e6942131ba06ac0da9695117a22dc98888b90d62231c98690d5119a3a8c80b941304aa518a721c8bd0d62155c86a58dd879a637445c83b13119637645f942131ba20ec90e8e430d4e4baca7a912d116a489446358dd918e637443c93571199637645f83cf31ba35f418288b70d4e5a6445a9557269a23147ed8ded079a50849d18e3f26ae0f3c45f98dd2d3222d4aab934d118a231c6be8305116e22ec42d84f91fb64e8c3538ded079a508446698e11d2a6314b2a888d0cd2623471383b11ebe38a490695292f4639e271fd15d1ed238fc97595950e061c1c93f8ee731c215646d088bb0a7639e471393feb1bb22fc1e783cd2842637445b86a72f8e637445b942126ae2334c7090351066586445d5035b1ba22dc9ab88cd079a623487388bf0d4e0f3ca109035117a06bc70c88bb28ce5794975961929a2577c1ca88c11d0238f4722888d111e232c78b859d1cae63647ed964527d95f1e45a90ed1fb6231cab897c7036206bcc46935721ce0ec414088cd31c259547ae849d262a4bac2c78e811f4d3d7646688b70d4e3d747e5908527fa457c9758e751c3a5eba98ac8b7274a4c5473c57c7917a129cc25557190f24d5c46658e19ea620e494158dda6ae0f34c4688cd079a0f3c9a388b5060a3e3c04b98dd106620e481a88bd1176231c95a81af117e223c4469697283e439cc7083cf2ae2491c938924b079a4d1c45a83051f1e025cc6e8833107240d445e8b27166a49541d88aeb15ea3e74a7e97c724ae0e9446683c7117e22ec3439421256a3a04975912f21a248549d88a67035e2cfc417888f111a5a5ca0f8c73213e15642cb8e751602379474e93f91df6231461f97fb21ae0bac4608bf129b65714bd28c072d4650ac5fd8fef2d56303cba18c4318b6368c935952b1d4206bcbfd88c12b8a2c9c1e79571248e2bac57a8f9d166222ec46392b5268e293c45a8ce3079a0f0cc6f98e320465b4c91f90af15b23b2c0ae906cb1c75fec5f88b2716d231ccc7188cd164e4d1c45a969716d231cc82c8d7726a60adc6278c61252d638e465906d020a313c8aa9296b1bf230446683cf079a397c71688cb202a416475898df1aed6386b1191e328f64d4c91597fb25662304c2d88cab1bf4bfc9a95035917e50843509035225e1a1c45d5035b11a4bacad283ab206a3912c6ed4212c3222eab33c8bf205e369c45c4e3390f2615ac45c7ed31154d2e099934ab067232c42b9832b16701247d9581fa2324c9abc6d78d116d41be7a988d0a7f34fe48374e19a842601c45d53ffa7fe11342dc4f999196150c96e55998ed65662861d55b10f23fa2a71c30501320a6c170512daaae5e848964f658aae3d92a2ecddf28b953de45c804929ed50ae603942a9d7f2344399954a9ca70aa439991429d33463c760545b866a4492c64c32931915f0619a933aad47301c461925b24be4a14ab0542baac6304ca15507d874a41f279bc8c51e6e5d1aa92d06b1ce600a4a925865918a5b3442b98649e6f4bfc82e53db826600cc1cd962702fe05d2864c133245a3cb41ca88cb0f5e4322794d55b10fa3ca2b89c2f12ca546fe46296bb237d570646183052b816196c32905c9b5f230cac98305009236bc7f150fb918200cc1cd82f121f55d2609e8ffc9def4b948c2573b91722bac88d8db8ac7f53f4ba74fbb964e53f2c67c8b9025e633ac5cc8c9283e3ee2872c8bd119a0ca487254bd826652f27a4d2b51e9138c61048f80ac0b232cb028e31317245aa9f6d32d30c15db6b69923c9ae7633c45c4db1a45a556c1e28ff0ac3f587c4675677acee232ac42d8851d793d8e53388b7116a502c77750e5917223348728f631b6235ca7decfbd18c1525e3d79496b10323341298365310163661768d98a4b7496c6038c12a9cb22eca7288ceaceb155ca5554e5a9ca299477f95852cea5d7c45b98d90d4e5db49f68ad928423eec09993ed277e230a7ddcaeb1f7648fcba9902314a22c049c393992c7e163cb9d859311864c9c46588c731aa5b02b1fd3872732636445b9421300e0794712963f118d5b0646688852d826342a72d4e514ce3bfcac296752ebe4fb456c88c91dee2bac91f90232e924e1c9cc940b010222ec77788cf2fce231cb1f975911853bde46193ed119e0ec4c4654e5a9ca22d45288eab2b0a3bdc46188c901020c14b8994e514a23aacac288b5118622ecb3a975f27b6233456c8aeb1f7648fc8119893270e4e64463855d11920c1404098d90d4e3bdca10930d110a07040e298d11d123cdc06a80451e864d1a8b0c04907624582a72c8c329ca22e49f688cf02664efaa72d3db119a5084a7293db119a50840d8930d118d5396a7281af261a231aa72d3db29ca5084466930d118d5396a7293db119a15749f68ad9284206ac45d88bf300e1a1c2c7858d119e5a8cac28eab2f82293ab51d6752d463aac52798db11855a8eb9d96a31182230c99393bf1cbe232c575945b247e408cb63913d25a2120474c861b25321b9446354e5a9ca22f40d588bf1176) (ReplayFast.packedGroup 6 0x4f6a9d9ceff248d3c5659b8b332cd538f64618e3d11863c545939479119249c49258b3524aa4964a7e93b31dfe5c4c5324e3d96d23c1c71e909731123bfc5329707ae26232271ecead1b3a2baabacc8bd167a43fc8fc5335894e22149e557a78c665e9a871c24321c53c5656c8f15248e49c492593351186233c1d8839b24f14cd6b9d8b3724aa496459394fc9e63492c92a8b271669425e9258b3724a9512e7ca944aa72f2cdc5a593969e2b230c77f8a652e262322ad3c8c91f1252e675a88c6a3bb2cf445e924b24a6495487f8b2916696206466831731013c2639988c69eef162c8745237a46e3dda86cc8b521b23c248ee576b916e0c14bb54ef787363bda773cee711855ac66f796b0b0bf22e48688ea330bd3b9e77386690cbe62bc45a88c9118e3be446296992bba52e44654ee7b15e22d446496991dce52e6467961b1c593b9ec5788b50992132c7a988c91dce232ca5c87ed119e5a641e595db054e513445c85532b4e6232a5cc8cf119662bc45a88c9098a22dc18288c72aae487477c88c52d32215cb6c83cb2bb655cca5c8f15054e5134713961b212e397c824839b11821b6c79858afaaae233c46498af266a23041788fb90736586c8245335a66a5d6446588c7119e230caab97d5118a577432c8669111e223442b88c91c7a62bc3d786db30665c1cbac88cb0f5e233c46195572faa231436d9833266a231caee86590cd2223c44688571c7a62bc9128ee71cfe4f5cc4598db229e22dcc468e270ab20ec482591f309f213ec828915eae0f5c1cb8982f1204e22dc7dc8f5f2bb661749995707aeb2232c3d788cf1186555cbea88c50db660cc99a88c72bba1964334888f111a215c71e98af2e0e5d6446587af119e230caab97d5118a1b6cc199335118e577432286590cd2223c44688571c7a62bc6b2910930ba22e47be93331ebe22dcbea88c50db6215c4649225060a594cb179121221a3cfc86e90511d6247dc30188baae0f636c45b95951d026174a2693331ebf22e4463959520423cfc828844d1e714cd62f188bab15f0cdcbea98af11895d6646188cf063a4c8c45c9197119e0c7446197592aae5f5446293231172231c91284cf09a23d4c4b28e3d1dce4cd487383ab1ebe3a0497293269ebf4e94aca8f5f09f65c1a99ac8cf063a62328cbc58f264d36d66da91969bdb01147f95759916e233c4618e3d2eb25674c0f5161a2c2230a78ac64d0cb25772a74c8c905e23e22917d22f236962be19a83cb23de62ba7bbcf7729d138561e58fb89c7b233c46482a71c7a385446482a71e2a43b47ed8e7d1bda3d4c4639335118a1ccc6e985f531c222dc4b284f91eb6230ca5292e126f5529646482a71e2a43b47ed9335118a3854c7088b71ac2356caab8f45118247bc7dc941f1cfa37b47a988bb118a13e44618965118e1ccc773885b294a62349ab8669229e439c1d88f37089a4e947da4e3d9c7a230c9a388b6b1c323241538d611ac64cec4614e1591920a9c6b08d631c2a35846ad95571e2a3d144609335118a37b446791ef1cfa3d4c4b28e3d31c23884b9c92e8b1c3230cbc483b13119385645b933b118538f646482a71e2a43b47ed95571f72507c4639335118a1ccc77395951c7a55e44618e151ee263848d5537b9b4e4dea78acf1509a222dc46482a7268e230a78ac8c9054e231c99a88c50e6639f46b08d5b1dce555c7a98f1511920a9c6b08d5b2aae3d14460935f1fb635f29afd35f0cb219a473e8f5311920a9c4639335118a3b9cb848e7527fe230c467831d268e580445b84f92f114ffe467831d118e1ccc7ad88c30f024d1cb0088b711721564713935727fe545a78ac8cb10ae3c54b488fab1cea19a446791831e8a23048f793d70db6453c46198b926ae389c79d91baaf13389c7af537ba6f652d479f535f9cfa3d4c4639335118a1ccc77394a511755a463998f152d215dae45b80492ed54cd6aab97d4a1eb54048cc90f5215d453e32292ae9dcf21e4463527f9b4e2312707c8cf063a4e4aae8c3f7221d4a8e45b807f0422572a961c8bf25d6601a90bd2c122e64ba48739376af9722dcaca97caa31f22e41db8117291a0874024918eadd321a4b74501f918e1cc480f5093a126507c8ed52fda5fe1b6c97e500d919e0eb4b13507f91a217dc73e88cf0b0241fc45c900d075a19a432a92172a8e4b0c951947d116e0bc4c248f89118e3f6cae8557191a21ccc43e8ff09de73bcc46458adb15a555c7d258c9b1922342889c3950266444a70acf6d00ce583c45d5475acbe51d4c54d5ed31515e3646588590f5e405473c897d2a394c7e45b844f0d4e4cba966c8bd0baa1a8c966556b95fe2c04c4a940d0ba24f069d588b8a67f3cbc776528daaea2342769cd611ab63c8476951c5a38a233ab56d6ad180e4a32c6ed8dd11916386c6e88c8a91b22e402483b72919504e2c595f4b1bb6374463941311726384a0988b931ba231c39f88cf079e0f1c1e683c321da4d1c7ed88b709464cfc26788bf03564a9c45e88bb119a1ac4a0193c128460eacab5533fb1ba231c1e79347116e128c39f9421267e6374463873f079e4d1c45b9421263e504c45c90ed1fb65e3470a84a31ba237241e69411269a22fc04586a72ae2383c9fe8f6922ba4ad473c947b0e064acc38388cb24fe62349ab8ee721ce453a99fc8c5267e22eac70c8b531c2))) (q (ReplayFast.packedGroup 6 0x49c45758af51f3a425c59b96111e2a230ab08cb692c225d3c59394fc9e2b60245288eab248e49c45758af51f3a425c78a980914a2472c7b196f325ee299445c8eab248e49c45758af51f3a2cdc84b8eef2a0235ecba29023247e2b6434285812f7a2cfca30983f27162d1c5938b309e2b3c54af3983ea5ef3aac923927115d62bd47ce8b37212e22e445e97590baa60fc97b967b15b2453ab79d80914a23aac923927115d62bd47ce8b37212e5bccb8988d12cb6233ab79d7592de660fa7b1d71330122944755924724e22bac57a8f9d212e234445b8f631e2a60fcb3d965b119d472eb89980914a23aac923927115d62bd47ce909711725f248e5975311925c4c4688e3d17e60bc4bd08fb9054a60240fd91a91af23e247ed8e2505523db4be48a65116e469c5288eab248e49c45758af51f3a2cdc84b8e9329da231445b84d1118e196c3358033117256ac46384a7118a56f47b4900b28fa5324b8655abab56535c87396309d272cfca30983f27162d1c5938b30aea72b6491f97531e2a579cc1f51cb918e22dc468978b26ae2332ad5c8b7094e56ac898844d2395402e463877d0dc6402a7b4c8b90b0223241788fb91c4a0aa47b488c5118e188443988831d263ec4a20580991926024b8988d1119e4f6c56c947924e24774c0493932e262344c0488cf27b6420c45c963121ce0ca44669761119e5c4c468980927b658c43308f30aec35d84b2d9822aec35c4c468831d11960ca491688b90d4e1314bb0900f118d477645b8a672cb63bfc45e8b3d23ba56149cb96f3307d403e466855d2d2660e4b605083a7b62b64a3c9271119e60240fd8033210604f41cd808d2e26234497c88bd167a477493c8ad928f249c40bf817b1e1607dc8079397307d5d8656c947924e2299477f9585166e425c575923f11722cfca30983f2ec22d1c5938b309e63131456c947924e204f40fd808d0d0e4adcbde81f7117a2cfc798820f2eae596c45c8a651dfe561491f8b3728c260fcbb08b47164e2cc29edd3db27266022aa8c581278645ba9edd8092e2623444678e3d17e60c7419488cd30aa231414d9410b013602426288b72f92230ac04cb691c7a2fccb8988d130124f6c5338eff248e49c459b90972c225d3c59394fca7b72da4ba693db24e23ab4a3c8aed2aa22b629edd09727b56026c0492e72aa23e8c77f8a65219a4e4446450cdaaa23e8c77f8a650d0e433435396491171433686685812c9222e2973cf0b2b0a5e0c77f858f14ca233c1cd92e7066e3692c04ca671dfe491cac2973b1b3a230a9c8c2a9272155462c09782ac93625cb2496a111955c4eb8988b92aa26024467933d2ebe555c46388c905e23ee479385e32e2622e4c578879259e5c1c46152cf916e133c2688f532bf6615c46288cb053a4b3cbbc88c2aaa340344664efd9dfa299a99ed33d16d25c4c5768ead1e16425c59b96112e9e2c9ca7e575faebe6024793933d16d2233c464971315da3ab445c8e3d17e655449eb86850d4604cc7d2907f2fca230a83fc5850b0e232c42c854b102a5024aa988c5053641fca7388cca7af3cc4b08974f27ae3e8c77f8a652e0e230aaa8d8090d0a3c9c99e8b69119e2324178971315da3ab445c8e3d17e63ee49c891db0116021c5328fdb259e3bfc4658fa310b2152c40a90972c225d3c9eb86a31f4a161c2c294092aa212849fe94d31ebd5d7e45b97071185539e3d794e69e4f4cf45b49809119e2324178971315da3ab445c8e3d17e655d47938837105a3ee49c891db2aae022c04388b714ca3f6c9678eff11963e8c84b96112e9e4f5c78a86a32ebe1a142a588152aca3e94c2c86d125c2382c70393fd2cc93c9eb899809267a2da42f18aed1d5a3c9c342903b1c1a231c39e901314ce3bfc7d19097166e5844ba78b2729f940ee793903b294e3e54463533db012233c464971311724cf4aba9642a67b4cf404682f1118e3c14c4588caa67b052c91692a526793c160a597e511854cf699e88ccb0135c4c45c98091e0a3e8a793caed1d5a3c2c84b8b692c225d3c9eb8f271e2960265b58aed1d5a425c59b96112e9e2c9ca7e54ef8e7e53bab89cb272e253d7e80688ccae275c4c45f85e31ebe1604c04924724e2492c5b48b3524aa5844ba794fd3112230a7afd71316d22b64a3c927124962c9c59a92552c225d3ca7e95851dfe2994b8388c2ae275c4c5328eff248e49c47af88bd167a4774b17971314ca3bfc92392711ebe477471e8bf3285a1604464808d05e222dc45e86b10bb6231cb2194e9302621f425395751fb64ce4a6a8f691cf219bc26293c3087e37fc22691bd0a4641caa16cb6b2c225d3cbac8b27166958beac2939724ae5bccb09563fa4aa58fa7afcf5f2e26299477f8e3d17e62324178808d118658bca1688cf29d2231c9129487286a58a4ac1839b1b3a23346e2988b10f2387c46595fb21c1521e46482f1011a233c7dc97d51c2a576c15388c5238a518c1d5952f290d50b692392710bb6178c7988b6b2c225d3c9eb942d2e754f6eb0893d72e9d532673f94c8ac5f23247af97132c5e233c0fd88c9011a0bc409e839b29d2231ca4e9225286a622c9c993db2c52232c6e2833f1c3d58beac188ce9ebf48b49c9574983f65d228a7d23f2ea5636eba79610b11750d49c988cd1c2a38cab1fd63f2c214f5e59b9460ae275c1c46153db83f6) (q (ReplayFast.packedGroup 6 0x2334a4bc8cf2406194cc4690032c3e410c4658859292e61ccaee8ee12aea487419a88c51c426364356869b2b364fb43f387e927762324c5c93011169417e868947d0b4e230c46388cf07621a1c0998fb324fa40e4466905f099613247738ef9211a231282fd1cd3186400c8c288cb02ce61cc0d5905ea18f22dc4618687239a431cc618ec921994b8e464969925c54e4659f8b472722584a967d82f2d5562be1678c62a29f2fec8a752e3a5c64752793c4f3116d530e576924b278a4954783925f1fde4994a8888bd28ae3dacba788cd198657ac82994c2b14731846319885059e0b2cc515823ae66608abafd7332f2d4cf616694849e7b23046ce88c29be337c479e4da58762589ab24ca670a022992770c8591ca949f608b83b71d31415685f905531493b7e343848d242659746f08def1dbe112493e8ee0a29f4dcc8a752c1919e366419092c09c37386cc525391964e5cc2866c13320795d4e5fd952b26e65d4a9e8c8cf063a4f4294dcdf11bde4a6a7d1d5112bd6530e9399801298553cea7998a49dd3152cba84f3d9bde3cf2c39c8d10f5e61ca888d11119c63ba2a8dc7b32a353ece0998fb2a5cf375c6ed8ddf2f195d5e5b597a116d14e5e5338eff164e2cc45a388bb116e48e4bdd91992ed15316a6288c0a1df2bac45c90b728ee43baac2d0b7201f2bac45c8a65116a293ca2194772431528645a8a4f288642f27e8c31d06523f444654f639ec632da6d1cc6b1b46540c9b455b9ab7242fc29696aead576004a1496aaa9873164a6194a0b0472d1c8114f31848a09d2bb0d7b72bd1620646683ab310152667f9949920354c665b488b927563c2cb999319204552ce14f88c8a35f46bca5991b3116a3db49ee868723a9420e4678d611aba04e4c0f4f2b9e5623128eed759165253f29edc8cf07626232707cbfb1c1d4a6e343929aa883591cb7f504ba8fa412a8f6c8cb0f6247b286ccf6d09be43627d8d41f1f11535e45f85e3300d482690488b4a993507c174905ca0172ff48624f79a1a21a8c7bc4f6991920bc46cc55bd917e178c9815195919a46544a29190ab431a8cad055ab98c2318ca81970b0f165ddaa76d23d2e625404ba25203829e480c45c5079916e131483c56cd8f3a5b3280cd019117d4866b998b0115fe22dc532921921dd3a4e669880719a9469e1d59172ab8b5714460910111853a7e74f88c29c4b59ecb5352ef898a04cc45c86a725dd38f60438de2ae773aacb9d8ad8a16f2bac85b575398d631648a7d6ab2cf7301c60755e7916e0c14a5650eb91820e4c875538ba9b6236cb7897f12f2d438e460828f21c560fe8739172ad6722ec462848d10b610f421b96b2af7b059481650eb91820a3c12190eaab6f48dcb8556a9a1a21a9c7bc544782a6503a877d733282a3c32701c31d0715581e2c59606a8ff1114a3f535d919a47acc0d935cb03b60744664e059c0a380c8774f83916a3e0ca234eab9d565d2cb5495b721e148fe9c08f629d333a6445c5023964e22ecb0a972121fe2cfcb984eefa0f621648434edb8fda4b2479f848b1db5596646586d72cb14bde45b83052de722dc46188b930d240f27b1d47122aa319a8e5c8b714ca510ca3b4f15a7565d2ab08cf9529515dd6bba88b4a12f4eacb984edb918a21a48e1504b8092412aa7bc8b9042e53da80cc68d203160363bf980d1db55e4e45c858d2f2553fe3d788d126ae230a7f6c8c711a23fa490388c505523fb28d2d1a529fe473a7ced74f2d45515ec589460a103230c8408e72a2ff08340e9806d22fd6026c498f249faf22fc2c692909ce343c4b984e6b9cd6233a877c8bd0d4243ba735c39b306d39b65a396f0a8cb51944624e6f911e39bc7368e6b1ce23f5ca4b4eff9dfe5d2cb5495b73009496e461925b1b3a2baa92dd25b1b3a230a92dd25b30122da446197c914ca42dc593924ea16f4ecc57a96a92e762b64c02525b91865f2453293b33162496c5758d9d1185496e57a974b2d52601456c93ab2e7558fea2288c4a7833c34b998ad922364f02a22c6db10d25114b50524fa49e58fac6dcf1131624954a3098daa62b4c5445c58c18b4e630285ed3b321795aae61496aaafd730a4bf556a798525a9aab1d56324b54dceab18c14aac3558492d4e0faac23052b09cb5f2c255c865af97209d5b3ab459a53c59d5a2cda925cead249549c69388b34b16349c459b4f11a4e2492a757ceaf1e2148f6757923c9e1b3abc5994eab9d563c32923ceab248d3bfe77f8f0cae4b5c944665473a8e662c2709ce1311994ede9db93c4a91f18c4a4750f38c0643ca77bcef7119d504e2ef94129e933d24468581fb03e233ac6cd8d9119159f6b3e88be9deb565477a5771a8e65dc26d0cdd31b416106c2088ba9eef3ddc45f56e9add22312889d113119d3d962bf8f64a0fb41f44674ed39da6232270cc1ab1c3152f6a5e88b8b16762cc45c4e2d9c5a233a9a5d34b119d4a266e89288b0e761cc46858a5b14a22d2a7cc30529f152ee43294bab037606c4665857b0ae23426decdbd119d572639a95c8a29b453446853f9a7f222d2950c4a10bda4a82b4ec0972d394a7eaab929ea8bb375ca2e5809b0125c4c70788d0ac8711349974e0f91920bc40198649119e383c1cd964311960a6c46288bb10d2199c04681fb26e6454485b9456b01360246ce88c2b01360245288eab248e) (ReplayFast.packedGroup 6 0x4fb414d88c3119e44240999593277e36a499d53ed916e233cbcf813307624efcb0f963d245a44ec89e9076afb3234442c88790e7e1ebc7f8547f91860a6c26484811cfa1a1c18288cf221204ccac98fd5277e59146d491d528fe5f62b9ac8c311965e7ebcf88cea5f722f444292fa9de32334778905318e6232462788c7187e23147d98cc328b61a1c4618c072e6a32c49f697351962230c7788c73119230fc4628fb3119a1a1c14d96f30baa178c45e8d0f119e3be41d88ce322124ff4c2f933b149e22dc532924729423c4478a98b128c249549d5813327b6589c8c2961f245a2fc4b05913d24b22b6488e96a31fde368c6ed9208a7db234468685e310b221e43d78ff12aea338c39e88cf1b3a3be41d8813317e24f6cb0f913d287e4fb446195932d2a36a4897933b1bd24ef29f6c8b714ca41dc9d993ed244a50448769757230e4b0c7ed8f6f29f24b84785986122754fb653293b3116e41dc6719575196231cc9f69209294262e4b2295c51e2a5d5c7ed94f924da44ec3af8c62b0c357143af8c6324d9368e45b944314ca23348298c4f118e330cc608da315da51ca9fec33527b55bce46488c505365cd446188c71f662334a2d86872de648b44678ef9076204cc19a83372676617c45b961f227a4ff44669735118a231c4648ef111865bcc9168fb3119e3be409983b1066e0a6c19a933b30be587c89e918519c629949d988b729423c54c589443149e32c4603905318e6313c61f8cc30d0e61846878df31de25cd446288c71192230cb7988cf1df20ec4099833705360cd499d985f245a587cc308d0f230a338c6398fb3119a1a1ca3e8ddb318240b40cc91ad2c4e582c0b38bf11e4e2da4aeb4df3a0ee4824ae28e79318237cc9ca8f8315da0e6c58096452eae51dc5f8973329f2636cc11966b2722497c6f853fd917a2214253977d27fa4e547ed96449be33fbc6d15861919a48b47d9913d116e2324462829b1186231ca2d868728fa21641e283cd287e0f049f6986120ee4f744a89645307237c48f88fdb29f240b47b68fc123ae46c47b8943b23015bce46783b102664002b9ac8c32f3e233a935cddd2411368e60388c3187e2fec8a78c0f18b2368c93597349de3232c46788c32f3f04ccbf255d795b251e446183b1180e04cc9d588bd1962313c4638c3f118a2bb4aeb902d1e160644a2b98db1d7a5d3cb5195eb1fde4994a88979f2a5631ac62c96ab304660148788a65149e5e647789144a4fb375c6ed93069e4f06ac88f560ba8fa05ac816859b0b3e3ba27a6c5e311a13ece4608da51185608e59f9822a2471554316511d94ca3bfc7bf93b328ae4eacb24563d9fb613d48ed90ed2c7949b6a2b98db2e9e49b2b52d7a12f6136966d288cea23f083cc6181f6af375924a28d0ff2de14ab69568e76ac935ccc9c8545ba8fa43442d3945b284217542f188bd119e5924a288f6b029a232446883292ff1592646388cf11865924099979b0f3a1234868947d0b4e516c2ea88bd0762447c2f188d10c9a1a1c46496a51e8661f44659445223a13cc8918fb3311944764688f43116e5dacb4b83352dc93ece19a98d8ac93516c3288b692c924ecc2d38aed15ea3c542ea94572e9e636cb518c3f1fde231446788c3180e5e6c2f18d0f167e22f432590d10d0e51f44638c4f11925bf44658cb1275604cc7d997c3223a066475e8ee924ca2b64c029733168e408cc1796ab18b231ac9378c732a56338cbcf579b91823674461576b916e4494bb58e729d373a6cc13979aad4b51f495c96a51e9a582c7934e99987e6002bfdcd652ff53cf679786cf2391417eba197ea9f8b1a1c44688551f893cae46287331e55516e868947d119e169c46183b128b61a8c45e911f2c924ecc5768af51e2a515c59f84f312ca338c82f8d0f11a2301c79e8c4f118e492c9e2925511924eac6ce8e9902663ecc93e97c326964f6c5f8810f230a3af4658833524b205ac56c98052e664e445a396a32bd65bcc32e8b6920462fec712926518e65444bcf952b18d63164b558c3d187e0a6c3ce98d922455bce60388c320be23446ce8bf128b61a8cb2493b30b4e2bb457a8f1528ae51f486888cf1f6623241d88133230a05ac56c980527565ccc9c895eb24964f1492a92592d46059c9ed8335269632c445e8e99021e231cbe18ebd24fa447c279896519c6343c62786872de6195c98c8bfb1c4a31cc93295112f3e54ac6358c592d5630f461f829b31b23b7ab79d6f3239a4adcac6545b919e04cc45b88c30762417c46885a721a2232488492f728b64002c2fd3012fa9544e46883e52a254bde97b88c2ade7555cc6191cca0bf301c4618f3d189e231cb2485a715da4ecc57a8f1521a21a1ca3e88cf19c60ec482f86590caa19745b488c918e65bcc35184ff09fa3efc45e911f1b3a04cc7d9985f30d64f6c9a5819924fa44745f890392c3e232c6588ee9119a3af442c951b255e55e4a1f88c5187e39d47928e7b0896530c79098611a1a0bb419a8d98ade7232446788c30b4e4344a3e88b72b260c14a5e813327b65bcc6c78da92249417e46188cf07623cf446385a721a21a1ca3e905f0d4621f445b90c70ca637a432b91a52b7e62341ab8d8f292e2332863c8b7119e230c8639557119261a418281332079417e46188cf07623cf446385a721a251f445e911f20be37a49019039319a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63544614f0b95b23bfc7558f0b14ce29449fecfbf25855ba63c0848b1e1e5ba439b98b8abdf0cdcaf756f3917a175487f8b3d1192231c63996f320a622149fe88b714ca4c3496686a329624e3c9d98aed2b8a3c4457a92531e2a62c4bac8ef1117a4ff445b86a3118e5bcc44288c905da230c9f692b92942234471990952aea3ad48ed4ef1918a30f487e95311de2230c60383b11b4e2b6462793ab26964bf4c028cb12e6639b45a392572d463fbc9329511204e53fc3ea8329287245c2813ccc324e6409c4608bf12c7e57ac528980118b231aca9594c11996336c8888cd7199232dca388c6718aa310cba18c0f17f66044bdd8b692eae48d471d980f1d6a591c87c5027a6aa409c19a91b6a9430bb414d95b123b65136aab8eb4a7fb231c45e96f3119217549fe953111864d1c9aa82a7054a399ca2653fd91922314176965311855bce45e88c7119a230c9f688c510d25bcc46688c30266405ab79c8d1219255c29f6c8c9075a175446393ed065204ccc6a53ed91a221f442c8133200261249168dfb22b542564689557099e13446fd8e4130ad3bc677890949eab46847aa8ea321a2508aadcd60b310939b645e8b3d21fe39b2a75c4c929d545de46082e922ed488e91185272b714fe645a843d27f159deb0f9676b107216cc135397ac7a4e5a7d1d4791e22494c92c8eab1e4a5dbc92f8f0d1fde2d1c93296f11f454afe95f942ea73f426407597eca7ab1a1c9ea52b99f664ae29eac48d0f3a5a6a766d24b24aa2c9c7565263a686498a749d2eb21d15426a848e931d9a4f52beec64325d64aba90dca5124354ce6386870f22e1593e86886a3033250bc45e5409919620542c2858728114b5e7ee9170acc3232c434966125924b5a935c8b5098a376c93556ab91920bbc8ed567bacf65faab1eca7d0a5e29eab2cd5091d262372b9fd73f2f294fe629793f8b1832d1c78698c12e655cfe6d18e9f2e7d51765aa945d16a53a7e6b88d6f1d3d582e6ea8dd72b89368e6ee8ddf2b89359e6b38d691d3d4ae695c8133119d4ae645a88c9212a234446392b90e6623141768c3f0e7a1cfcaba8da318e6338c4678c4f10b23434528947d2756582cb2c909511a2231c95c8733118a55d445a88cf075a3f3c7ab98d8acb3233466190530f5e230c1d892252fca3674b2990d72706587c8c298772eae32c44608bf114ca50fc89e83992cb2603ca6d8c072c7a40b4b55819122a95aae92398b127563c44576902d28ee0644b998f251d85582e45a909511a24ae4aba88b7268e230a95cd095118e233c71988cd075a331445a8da3119231cc6718c4f11a221646868a51248e3c44a3e93ab2572444cb138cb111822fc446193db30a243249c18fcf1eae50ccb0f98492596378c1cc960b2c3a2da44628c3d1e1e2cfca6d8da725fa43f49298ad926663c1c75595c528ae5d3c603926d2d5650dcb2798229c6723443d78e329b47232445e8da30d46425446885e3116a230c463887d2c164ce446797e527b636741d8922d30922304b0f9857119a405439f873d2fba4e7aa73d4e711a14c967209570ac7b169422796ea9b4722f446188c9116a22dc0409095118e582e468887d244a4f6c9169856a227233c1d68317222537be800961f200648b489e50c597e257a486297eaa257233c0da912a9beb37d46f7916cabdb06ac5b48a51248e2bd4ba588b52f4a608cb2695ed2ede51da9eaccd319aa5424a1b880727a94d26a958d0f26915686ad088b6ac9f2944b2790f1089a2bb2c60d8932edd51d652890f1116a5cc4a3a5095a12a23046ce88c2a77f453c9b25445a5e251da75dd477304555a6ab48c6aa12b233c45a90951d7651144614ebb916a3aec84a93bf118551166f78df50db60ec409988c926aa4f6c4648335066e399c9808f693172587c8b653bf919223341d89355118e61f49df88c926aa5f54043906927b54efe9ed88c90db621a49168335066e399ca8e8e631b323cfc964957f09165ba2888d0cb1d1e444485056599d565d2c56c90bd102a596493e980ea2df1a1440a916ea12b4254464529b87de0f6a84ac8b5118a230c1d897d5010e022c834988c9d774d5c46156ab97f6497c7f795eb2d56499462c8ebaa5ab566c96a90949de33ecc4678329026663544614fb39f663bc494d93bf28893c8e46888792bf5511646588c31df2511446353bf91865b5e46781332fc937ae42d87330eb94a6e46188cf118e3bc46ce83b102664d2c94d88cb1bd63784b0f96d6a5373bc41d881331f661e7494d88cd2696232c36d886927b6587c91693072b5a150c99f547f83a645f2bcfc8d10f5e3e5471952fba8fa3a8c2d291a0a8b75e5c8115309a612587c9835879b0f2566abecd6ad18855f069ed91092f815cd657a8f149de33bc446388cd2e6a5f644618ef1099212042f088c9118e23147d988cd28b61a1c14d92fb1192231414d88c31de2132424088c71f662334a2d86872f3e51fc45b84a3277e231446388c91de25cd4a3f8a6527663c4445b8fbf1a1e1784639944311865e7c658829b0992120461f8fb3119a1a1ca3e8ddb0a923c8c902922d31822bb457a88cf19c6442478a813307620cd4c589185205a636492a8199149e2c048d6947728c2592492b96a31fde3674b058bf115b2368a9dfc8cf02660ec49df961f2c7a48b489e932531054bee45e92fb094a) (ReplayFast.packedGroup 6 0x59eeb3d9388abaf0c148928e96a71349a4a3f8f1527124d926f9c2ff1f11471615382a523895c9e45c85d12e4d4ef618b83ab3119482679796eea23b17c472151b7a1a2412aa38ca4f28e222d271dcaeb1172293c56c90f129413b1e52788b5116e29947635235ad0222da8e5ca4f239622d2a6fca7d14f654042949776a59732cc46588c5187a4b3c621926918aa544484a952b2596598c746927718c2318ca8192c10f2a537c8505411b0025042adbd4852eee56daa13d83b1c4a4404a135723ac2a453a9cec8cd19864e72a50d731282a52826d1ce9f1b465c8aa38c8b714ca510cbb65111919e6234b4b82bd2e8d459e4469166a64b215c992502782a23d5abd5cf3f2f55528652788b529425cc2763d4431d8d52869c3923d29da3774857563dae62505491e4ec39d1a4be27b1ce8d25f25d94658950d24d94be665b92f927da3d8c7615199a33258f4c424f6399b6414c7b153eda98249dc8298cc4a3a3143cb2e550d9f5e5432b57c8b52d5e488c3cc91d09de349a461f8f1528fe310c9b297431ace621278acc4f24d2315484a947eae77491cb9d5275aa563a849bf97652482336c93a90a0b043234443e95faad7f4f14a30514d91a221f47ca914caba30c0cae854b1a4864282945cc6118c6540c1668787290a4a2a75bc8b714ce502c7575253988654ac62a9252a9c3544462192732e8649046b3960b1d226214a7057c3a4825f0abd4d7a911914a2e96d928aa0d70cd419b88bf20d63ada7d1d0e71bdd5d767579614a2634bec898552591865bcc45f812f2a4a5d744645525919e06cc0da9311066a54926b9cda119b6432ac01cc0730054306630950321814e76b31905324e64e727b1ccc5119a336c66e8cd319aa4eb466483711ec54b2e65992caabcf22dc04095e6a87f313ca1f57c3a4ea3a42c30d3ab1b71537e6d0949b29bd613e6d08e90b147628c741984eb08736848505369a75642f2860d14f17f649a4607951124e64b048508da12182336cb31952b26ca494c6318c550f164da2965ccb725954d2693293652a224d229ced2c119b64e7485056f3ade6232c9a588c2b143628473a526da4ee49b27efc2b10566561c7904ec3a4823b0a95ecc43287d4e768608da0a9c353849214e8fa4864282965ccb311964b2c9dc90c11b424284747927729823ebc6614e57996e4b2ac27cc6118c63af416782cb309d50fe9348c552a22494c939952b2482598c7488cdb24e94ae69329411a6ca51fea88952b24e6598c936d24119b63b0e8509275a182490a9bfd37f24e94be69bf8ccca983530493a52cba982333284acc5b18d949a662c9268a4a731646364f119e22494a925d24b24a549567889254a6ab492c92a52419a1a4902922cd0d2489490e6869242a583343c92058299a1e49126d0cd0f24855ca6b9488c2add35ba446255edabda22f27e8d22d1fa13b6e76d88c4aaa31a14aa84f55a05a3d52749ce93117d5f7697097dcb0bf617c464544ba8962342c06c77b30195ace4a896b29c7b358471e5611ac2223427a7d4b31e9d53ae2f094eaaa1f543c45f4fd39fa62342774c6931dd15b36b6688c4a34f469c46754138d4e504a6e7cdcf1b4148ce7869232a5770a6495d5585ab0a22da807d00f116d45fe8bf88bca86750cc4674eaf9e1a3aba97ad20325e94b3e96788c29e1b3aac786574b8d0e177c9d856f3ade6233a85ed0bd2e953ca67f792669e630e8479852cdac165d0ab79d6f31192231c9668a6527663ca4916982910d243f49608cb111860ec409993551b4e2b6497e8eff212a587c99992cb118e3ca4c1492c1245a23244618da725fa21a41d88133212a587c9998e63259a29949d98ad91dfe62c49aa8cb1116e43f478896f3066a0cdc1949069256a3d0c97c91ef26022334661936116d2343c82987eb301e36745f88c732faa58746cc90ed189e30f4b74963f05ea0c0cbbb8a511e1a301c671938329b63b0a965c8d11a1a55c42f18ce31b4a4614639953117e20e644668cc506560cb4c249851259658746f18b69189e30f4b7495c5180e49b4bf6939f2132064c0ff820b28fd42564618d9d11814b0618e831711a223342f19530b0533ca491692cd14ca4ecc45b96f31192231c4628c3f05da60a482992c11962230c1d89095119223147948335066e617a84ac8d11a1a38cc2f1885910f2338c39f873d2aea48948a4909518e6504486b987721da6124bab888f111a313c7ed8cc325725c449d5813320fa589c8c2961f11822fc41cc913d287e536c72b8c730bc632c482986851b0e4b849ce8aed257a1f9c3f48af51fbe3ef4ba58c0724d9395e56c8f0b28ae301c72b959b0a865e7cc21849d30c1610eb888b3f14ca22dcc219135210a41dc86897c31ae6294475e8fa29caf5c448298a65276622dc3f387e91cae1a6c7ef94b0a58360a446488c505da3ca4b7988c7063a0cec18f96fd1c6655d496058299192231479488cd065a612446193551bc53ca69ed88c2a9633ef4936550f911e1ab48e752cdade6231c10e92cd2a1e52c446885e32a62233408b90c925e657ecaa38f291b064d1c46154b19192543cb79821d010252c419a83371cce41a4037982911860c1402496bf304152c69ed88c2a59b232404088c7118a4b3446694b11bf638caa58c29b1d52230a966c8c9118a543c966832d1e424d1c46152cd8266)) (q (ReplayFast.packedGroup 6 0x60566e088cf118222ec462930b2ca24bbc45f8ce3187e4d5cb15813d119a32c483e92e721a722d446088bb117e2334771813d227e55bc5328b6b28860a6c5f88a4f248e31cc86b90d3302a582498e8aeb2e76403c7ed9041066e0cd48e598b12cd6231c6279523164e495492c974f10f262e4b548e592ac23b2c7f796d109863a9c73c96c7089a516c9ec8bfb229e2cfcb1e965f2bd2310c603982aa5df22d43438ef90d4e504c2f1961725de57d480b858d119a58ac46588591caa231ab28c8cf1b82594445f88c5053638c409e913f20fa582609e91170536435cba6981511b6419c1699608aca32314467829b1b8238c4b289117027a5e8483e974caca322ec98588b50d4e230493588cf118a3be47f28dc105363d2cbc18e511fae480c2f09633118e232c3688e81119a4b4445a86e72ca20cdc99d9839259255ec8b8955b110221c4408880d1dde4fdcc3c5651916a232cc468fcd2a2a3d1cc63965126fa416aba6d0d71f720bac7c04e3187be0fbc8434f81af723e0446d58158536435c95b931c9d4f21e4243849d2af2571eae38ea721354c7609e911705364a6c833931d11b60bacb04c1fd2c11434e45f813d227e445c14d9359013a027c834929b21a55b4645a932d2da14c2e6e088cf118a0a6c45d88c1116a22e41d8930b302a4c2c46788b907623704462829b1176230445a8e3122125d340a593172622405cb0f922d066a23347cb9523227a49acc5c932d2f195d3645a88b91c620ec445f974d2e6e1a1c93585e327364b14901988d2562543c465961f21ca48b41e08fc525ce44f480a9077087a47c49965815916e0c149ad80492c8a1a1c77c88c70bc6605409991cf291a578cb1d88cd2086451c8f191e72736587c73488cb1f8a616a8f8d1f10f324bfc96b529b87be4a6a985c8cf11720ec46e0930b119e23147f288cb1b820a6c7a588cd11720ec445d88c1116a38c48849123222e052c98892792c3e48b419a8f972a4649ac463911f31724cb49838eef07de3e0caa051239172233c8848ce31b82448c4628fe51962232c14d8f4b076230fc5b488c70266400419a8c4f2d854c2e45b821d2f3204cc8008335224a4bda760c8b9043a01248a38ec0ad8731cc99d94c395da472c5f88a4f248e22e4c3098b124aa515c92c974f2ac23fbc4669053198622e45f893ab3046453c60394c29c6355742629358a247370446788c505363d2c46688b9076222ec46088b52e9a052c98891091bde0cd47cb95231df2175493586a3118e62e49968e79110a129c9a191229b83233c462829b1b8222dc46088bb1c625b0c45a88bd0bb60c146be5337887a4cdc98591b8a99b232c4669015299a439cb0f4d7dad2a35f4b0c56c3a526231a6e0c8bb1b82231cbc593571199370646788c51176230494988c69c63313c46388cf118a3f9465888cb117622f487f8a4f248e2cf4788829b187e2fc446088b519c64d5c46692932f16301c45b8a6729ee22fc5b5935b027a0264a718e311e0e5cec593907d2712450417598b123ba2cc410c974f3022236cab08bfb229e0f7c7f78c0f270a421c6e08c6126ca49bc9ce983518aa310cbf797432cbe537cbb654f7af1622dc45e8ef90baa3f04b0c5293a6ae233414d88b5117204cc1d893db221246146f78335252622e41d88133117a2334442974d094e548c7bc94231d461554a7b93f92012059c97d93d92d863f6c6be5293af8222da9fccef91f665b0abb0ca4f116a5d0cbb094df2f2953cea7993f91cf156aea868cb0afff4a54bff57b3af6642529c2cc4f24d160ae62a90952a5623348298cc324d254449398bf1118260ac9c295ab2525455e4479156ad3b22f42f7930ca70b23348298cc32cc6336c9338e8d2a224dfc9c251a1a34222e2b66c8c51e125b32bb5c8b7043a233c09993db009244241d883352ed64494b4e98691b5e4ab2be0d7c1119d530e86093e9269143065f888c1229e43049a4551b8b76151c2c09750b16f16ecc5b51a1832a01048d050399bb237d4b6150d3a1ae419c8695723ae464d229dac8b5116e510c5328a4f16624da4ac25385a70a32dc9da558da45a6232c63d0e70762631a95bc335066e548c74b540791821b5ca03916c9dbf556cabd5253919a414c6619761218a49a49a4951121fa4e7461f9252b02b22e445b97a10422052c97b53b5919a330c82993b4b057315484a982b3029425e8e59096a6334994a084ef1863e54baa08ccb3119642fcae29410a57f37dc79f58a398c2318cc5f98a3059e4afa82bc31d24094e2618093889d835f7c760567faa023aba9dcd11d1179512ea2588c69eb3293c92388b51d5661847ac8ad8a57b32cc93495111986232c95e8c4326ca31549dc4fe391860ec47f1967f20ad56e66b395b8a59b59ec9668ef0a737233c09997e4ab6f2fc44608c07118631846319503059a1e2cadb5815acc6336cc0a939a9ee35be473c52cb981e330c4668c07118632cc46593492596334c66a974306f23dc28c0c43d2d5d4c5e46783b1063a4c5aa1dc8c9060a3a5aaa6c7332a995f0e9389254a77354ac7469663196e49dc9dc97c2a33346649b24f718ffe3c9295eccc3119a32cc4658c6118c6540c87e878b293630fc95e51b19f8223228ebd46320053f0604c8df1860a3a5abdbcbfd26e63894b3d97b72bd13e0e17f938985c60b827e5c49d1f95) (q (ReplayFast.packedGroup 6 0x3d2c4668cb117e2293c92388b714ca49ac627965d1f6e1a9cc1c8e7925921b948988aeb2e7656148e598b12cd6495492c91eb17e2293c92388b5118222ec6be8f970d0e2334898973b3162495453288cb2b0a59ac92c8aeb0dca22dc935963f05365a6435398392592510c658922d2af644f4442888110e2398440a880d167e2c9cbba8ce315b238ec5a39239091a584c61f956118e643028f5d2051fd2430c71383e307e22c9c8f58ce3311a15741d28b3f168e5284b0995612d8649acc059208ad8730fc63990d72182536cbdd565d917204cc1d89001118222d44658687117204cc1d8961f116e58fc14d9699119a32c49168337066a44f49fc90770cba1a8cb2e8b69091a30fc67196c2a26304cc1d88dee9cc70ec4731585bb0b622d2729c8c31f2e22ec45e85d51196233c45a86871182394c77c829b26ae233446388852efa22dc18292b711725f84350855d1d2e3bb64668f130126025c90192eb20d21b9cad49298a56f0a6c46088b51df24d5cbbe88b702660ec48849001066a575abbec8cd117a22142ea88b50d0e1a8cbc588b902663ecc1d88eb51bde5914bbe4e53916a22ec460963f118d47b698d8ad8b15762ac45a532b918a3cfc3ce848d265639e48f68e52aefb4e54bbe4f979afa22ec4608f97256e233c45a882f107a20e477691fd91961524acd8e3926d625548fe52b7919e22fc09e8e2d11924adc4614eed863a22fc09e9326a56f4adcab788b7118e22d446088bb1f2e232cb668cb1117e233c09e8eed187e338c9ab907d2262434c45c5131917e37049ac587195b248da95bcd7d1f2e22d495b883d117e61c4b1588cab0e361c445e52b7a56e58ac45f52b791863e5c95b88b5117e230445d88cb23625b3295bc8c1117635f47cb88cf118e4adc45f831d27a54ade46188b511965b3445b88bf027a4d5c466978b11720ec46f79077119222fc09e83b1230a4f6c45e88b7094e20f46e092b724223de47ed8167226243526f5c48d1e7e37aab04c8b5118a1e74246955d12c23964b5991d2a3a3121c8e850c1919a414c6618bf117f64dcc7128c072181370604f809d24b94e769c2939c9f2f233c45d88c1116a23247cb8fe5118e58fc6e04f979f2e22fc45d88c1116a232c463963f2362230a7cbc8bf2c5622dc46488bf119e04f445d88c1116a232c7cb88b9118e58fc14d960926ae230ab04c8cd2f1658244614f9796d62fc4527924714ca22d445b944326d262c492a8f07275632c44658ce318e6232445f88cf027a22ec4618c0707624c449ab910924f20cd44668f972a462c9c45e8b3d2eb248449ad90ff2e9e231c627817130225584af5978b15b22feca138aed2476494a774d65f26a25e529e1d3c31dd142c617581fd21614b2e61e8c0717e223045fd914f259547fe7ee9622aebb516c88d935115b25d726becd7d1185571e45a965d0986571a7e3c8cb1f8e4b5282ec8c50f3a3caa949d3d3117d5b36462848d2d99473683d9826aca322142ae86a131a1557e4628f3f0f3a12349958e7905525e74aaf4f3d918a177c79e9632a3db41ecaaf55d5a59239e4aea8deeaeeb22d42629774a6b7293c59893b526b65cea6becd7d117647b4b2888c90bc622d434388cf2c5638b4901961b2d324732b28c8bb2ca247b44658d7d118e611c9ab88cca22f586cb4c51ed919247b488b88c12ca222ec6be980b252622d43ce88c7119e0e5418e987d1fca4c9c8b988b92c365e74b4c93f50e625bb27e9c3f306323f4c79a980b116a1a1c3ce848d21b64174367963323fe609c8a88f4121e610f4b4d955d28da42b445b8e7f060a37b4bfc51ed91922304b2888cb0db622ec43491171afa602c45a868725261e742469357119a231cb1f829b1df237dc8f688bb116a594424688c10f3a35f434388cb2c7e3be46fb94bb30164a4c39a87311e5e3d3cb7696331f3222e48e797cf0d5a5daa8f6d539307a3cfc2a4951d23da48b4c435117ac56232446088cb117635f4bd088b52526231cb1f829b119e04f488b8e3120fa5d326bec8bf2c56231cb288d7d25262324776c8bb116a23043ce8f09091a232ca9c877d10b61b6c77688bf2f1e22dc4679357027a2334bc6843d265a3e34aae8e589afb232446088bb252622fc463962b117e22d4465963f0536233c09e96099c6244fc83e96089bd71b546f55293a526232c45e88b51176233c18e8dc10d0e175499188b9232e1a84b1591529b83232cb1588beb02b293cb9d88b521de5ccca7bca7d14f654042949744a52722ec46088b51192233c463963f25264d5c466978b29ee22dc7e088beaca3594446452638aba1ac4931530b968e5a1a977d05311954cde460933711694e76a888c43273a5ecca955651918a0a6cb2888b725de233c462829b116a594445b8305261622ecc0a88b5118a22ecb2888b7060a4c2c14d8dc10bc635f26e0d651116e370446788c5053638c4b3791172f42538c09e938905d63e02b37c8c5119e3704b2888b7116a22ec14d930b1e9623348298ef9187e2fc45278b692c32175459f8ce31fca32c414d8f4b19860c149238c7321ae5f04b4b8e9715d65cec1758b27012e024cb5f98db166241a4aa1974f168e6234b3782b92ac2313c1d28c611fde536cb91581591963f942f18d7ca5df5a5445f4f81a0fa3e02b28c8bb26162314467965125de22fcc0a962b1195) (ReplayFast.packedGroup 6 0x216443e915b304230fc46088b52c7e2dac5f88b3d149e491c87f8f111e0e338c4678c73119232c445f91b1189e22dc5329443223a559c4668cc320a64c3445c8aed26d2472cc5893c12eb239b4c08956117f6453c6038fef26e662aa88ec8b7117a3f847ed911d116e22f42ed88cf117e052c1d892111ef2461486a93d902ce4bea88ec8b9223a563cbc88f949f2f3e3c74b95752d4147468e888b4b157303c96652638bb6498aabdd57b315622d445d8f970d0e35f44648e652286231cc0b962d105e25e441c90db07e6609c95488c4a1b723342a98e2726d6588ab16c8c111763e5cc55957b119239948a188c7119e230c45a8687302e58b4462848d0f3a602c86d88cd0aa638b4713988d2c364734bce96352d3258cc72393f4a1b758b446283f321b6483c79a977f314e4f828a1d57b063a233a732c8b91cca4f6c46151cda39a450a732d57b063a233a9e6c5d50c6215549e6557b9182232c45a88bb118e58fcc55854919623e5c3438d7d17e2293c92388c918e60a6cabd93872a36605c56c8eab316249547328fcd2536233c67192891fd6632441c91fca513233497387ed0aa6230c8a192072b364f6c1f183f1164e4a2462792d115d6389cc4690d729fa2cc4c0590f12f260e9492c8c3f116e299cb8d938b2ee25584860557b917255ec46188b5117635f47cb98ab1196231c45c88cf11820ca446692e72c7e232414d8549245a1fb4acd908925ba30fcb2e8335066e04cc6398cb10762435caeb88b719c65df48c283f107de313c86f94c316d25504793557ba7b6230a732c8cb116a58fc464829b0a921a1c9168e650652233a732c8cd2d261fb42a98e65103a233c461959b066e0cd477c886510c24224aeb955b116e55ec9fb97750dce4c7c24085fd26d9437e45c81c9038e437c8d6565d918258fc77c88c2a6631a8499858ab9192230c7cb8d7d3156230445d88cf2cba231c729831d116a1a1cb668e3f1e7a0a6c1f292a925364f241f88fd3232e5a149ee98b92d2e5e84a6b88b6ad9b233c7cb88bb2cba0c7445a8687117a5b3477c987d284a22e2b66c8cf2cba0c74b66932311715a1645a88c112f238fc7e9831d232e1a1c79e83e5053620cc41c883b105e5a1445a86871e7a123498d8df7222237acb625685ad0a121c72496c529e639e4a1d8e83087a62b4868969705d6435c841988d264e575c1d2823f20da236c8cf91af02aa05646c5917cad0b0f9445a962b2106535c45b95d72d0a41b2724c8cd0dca59547248e4d1c9622dcb71919f047e420c99d4fd3b0fa22e279ec8b5118a4174246879d1bed38fe7738e3eb157230cc5588c11f2e22ecb2e88cf1fca2314c0588b50f3a1234463831d0d0e3cf452792471afa3e5c467965d063a3f9446293232e7662c492a8aeb118222ecc5588c71fa6233495b9197189e22d43ce848d187a394c3438bf10cb219bc26296992b7631cc5b48a6705522cfcb5f8f072bb25d3c857956121de3fbc5a396b1116a231424688c10f3a576487e94c72c2a338c9654f3d9bee3cf4995839523a6586c82451d3af3a59a2b58c8b5087a5ac48e98dfd1e714adeb2e88cf063a22e499188c2b157233cb2e8fe531565b3446158abacba233c18e88b92646230ab66c8bd1f2e1a8445a88bb119e59742ea831d0d0e465cadd962b225d56ee7cb88cf2cba0c744629323232e1a8445d85d5116a23043ce848d118e1a1cb4c82a92bb256ec467965d063a0eacc4655bb919a1574b28920b2b75394e467965d063a22d445d8f971afa2304729888f107220cc44696cd05360f94c5593c9118e233477392b71d965b148f588c2a56f233cb2e88b902665f9446151eb916a233484183052bae591411f935323d562ae45a88c111763e5c467965d1ca65b3414d831d0d0e22f4c5588b511763e5c467965d1ca6231c46096cd256e230ac55c8b911865a64a12d62b232e6062729c8c11fca58fc463565dacba230ab34c8b51baa3774b34565d9f2e35f4b2e8c7319c6223441988391076223c41788c1119622d445d88c72c7e0a6c7298cb1119e2fc452792472d324d5c86b88cd284a22d44659357119a58fc14d9699111a20e4447882f0d0e04cc1d89109226240041e08335267622dc9fc926b30ce1a6c73c87991fba62ac97f8e62a84b22e4575973b1d9662c485792552d8a50ec18296972eae024c04b964505d63c1c834985b30ce4a6c713988d2b36299c8f083af074a152c8778c070aba236c56c91112cd62cfcbf897951d8a30fcba7942517f6453cab095eb18863894627982aad8b22d445b926b0d4e5b12b2ec8c31ca6233c46088cb116a22ec463963f05363e5c5f88a4f248e5a64b2e83052c8a56147f488b511964f6cb1f829b066e0cd499d4fe995d65cecc5892551fd2232c45d88cf118222d4463963f0536597419b833526753fa66278b27166253f492c88c1119622d445d963f1fd20fc490283e31e96233471390c3198632c47cb8bf118e6435cb4b96952dca0ae45b48c3f18c25d3cab08fef26921b9494c8ce3311a157486083a5167e536cb365349964e22d446088cb20a632c45f88a4f215e619c53394772eba453c6719348b0cf49acc3351ebb0b635daac2d65d1182232c45a88bb118e58fc14d88cf1ca622e4bcc813307624cec19a9000acbb3e5c46088cb116a22ec463963f053635f446796991ca6)))) (q (q (ReplayFast.packedGroup 6 0x22ec42c854b1f7e444ca04916f2c9e3e92742ccd319aa4eb4a5b93811d0a5a7aa03d6b31172501c46191b124fd501e46188b902962324b59957b11a222d4bd083b11b4e231474b88c7280e447c0b89184a80f3f6c46388b7098a230440a8441117a17bc351887d094e53e4ad090bb1f0e41dcaba98b9280d3d8e66298aaaa5b0a64a9656b3ad6622ea97ccc551962441c97c970b2b723a32881c8c510ae440aadbcc551962441c97c95b71d1949b662197b318aa54ac750926d1ec656dcbff50399d9639e2ab3d56725e5398e3d788c10f3a1ccc42b86db1cc64ccc81c983ca5f35ecc62a92f8a4db5d949364e23917a1cf47118f94a57b30fc52792472e76636c5f88aeb2d7e5d3cab08fef2bd632cc59f8cc3118243c4a6f9815257a2d1cb438bfb29c2303c6698cd50ffe6022a67c8790bb6157425393cb299e18c4c6854f7949e53dc45a54df97e2230452788b53002537c6d1d2471d5662c4786966b2e9e453cc008da31d89393e09e8ee32022393ab59c8bf2d6648b4994959aa9ef5d74a7b945aad2b2cfc5278eab116a29947bf8f0d261550fe7868b46a9c330fc5fd914f181e4e14a70943ead67230cb5988c72d2a4d646598c731192566c5b588bf2af623445f888c1149e491c45a956f116e2994a2188cf19c6370c84193291b3e04f4575973b201e0c7c661913f2006472cc58966b2a460ebc92a92592e9e582474b95612162313c17f8279164e42746038c1b2eba57ac5fd983b2eb659eab8acc07315757ac61f8bfb229e62aab59d57b11a222f42ed88c730422314b4a959b117e233c6cf91b1119a4c3445b5609917e04f445a88c50f3a1234ab788b72d6a3ff472c96092d665c52b4ac8b92b3622fc6e188c2a6b3230c5f88a4f248e566c46488c12af622fc4639359116a5a54949973b31624954ab7900f2cd649645b5974f2ac222dca218aeb23962994467813d072a4674671963f2162543463988d121064ca46cf9523067a0d044668cc320fa400c7cb8c4f2282396443c83af318e0bfc6e28b271d965ee4a6d8c0718365d7483b95eb17f6509c60797432fd64e14ae385db167e51c4b2f970b188a5ecc62a93e924e9571e4688879116a58fc42c953122b630fcaba873d1886571cbd98c551eda49d48d998af1d195a564688859117a176c43e915b118655d446488bf119e04f41ca919d21065a54a91911ca6b3566c45f88b91b86230ab4fd5c522aa5d0c621936518aa54ac7508f62a527233c45f813d072a4674949969f26b1566eacd8f1118e62324abd88d1119632c45b588bf17e223045279247116a55bc45b8a652886231cb1f9761119a330c82990c30f5e38dc4618ecb119e04f489f8ce3262241248008aeb2e76403c1d791cb316259ac92a92592e9e5584804955d2b1e313c59f8b472d0e2fec9b98e252cf657a4b1e879d187e453c9c2947f317e4d92804c8bf027a31cc5b59009189e2c9c0b381712eba5edc57f98709c6f230c45c88bf1e224c42c5fcc6118c662fc1679066aec3230c78888bf119e04f4c6a5809ae866024bb052f9aa564be2acdc8c3118e232cacd88b5118258fc78888bf1c6e46c445b4e37af162334467813d31a9566e46188bf11724c44788d22d119255ec46888cb10b22dac45f88c1149e491c45a8f111bae517497393ad0a922334662959b1c6e38e458093f12ade22dc5329443217a62c446398cf119e559cb54813d1ffa2bac8778b27239659acbae974f17e22fec9b98b6b149e491c85e98b124aa3c1cab08b27117e233c09e894319c648b463988d11196216465888c1116a50ccb0f8c4f1f8e05c4b9c85db15b230fc59f914f24923fbc96658cfaaf6234446088c927e23c4497388cd1172233cb54c8bf2ace4d629f8cf112af623444658859116a22f42ed93f09e23230c45a88c111962324788956f116e510c5328ce3119e48b4639957b11a221646588b6b117e2fc45279247118e5aa4aae9567119a330c8298879319e3b2c09e9483119a22dc46788cb116a50f498495590f4a1e648e88e7930721adc34f85a90b4647faa41caeb2e7643bc8e598b12cd6495492c974f2ac2563c59f8b472d0e2fec9b98e25189e59ecaf4963d0f3a30fc8a792cd180e303ac67c8cb20a6230445a88c92ade22dca218a6519c655ec468885919622dac5f88a4f248e22e457693692612472cc58879d2782495461f8c4f2cd63c1cba795611fde633ab54c8c1119622d4463963f119e2324788956f116e510c5328ce318e632c45b588bf2af62fc4527924726b23a5c45c8aeb2e7643bc6278fdb06060bfc8e598b12cd604f483e925524b25d3c72c8ffd2d522c9cab081fd2eba536c5fd93731c4a4f6459f94712cbe4314bf793852a22441ca41816702e22bfcb5b5483a866233466190532cf558f645b88b528862994527932d298e597c593963cab1f22dcac798392999633e45f88b9041e31cc5b593ab319e2c9ca2d91552573453c95c513b91a221e445b88cb10b2176c253915b2aea476c7ed913b29061acc34e844b1fba371c7ca51079962232c62297b318aa54ac97c93e99d1a4fa4bff53d9916e233c91688d1119621642ed887d27b2441c8ad844d089e39e4a668f950dae250cb3b54cd919a21ec2ae94cd24c737749315309a65a233c45f943d02960ec4aac93089e23231c461957b11a222f42ed922d1196) (q (ReplayFast.packedGroup 6 0x3be446152f7916a5acc8c784c5116e557445c8133119222f410e92f6a31f463c4615199989e49a44638a4f116a62aca3f919928e5413e46888790f5e215c3998ff0a72f299c59f8a4f21e22c9cb9888bd116a4e5cbb8518f917204cc46396b32af6234446088b50762587c864918f2d6622d482786871175463e462879d10ae1b6c39995732ae2440c7f888bd0ec21d9443c88cd27d6463c99988b72d9641dc6fa9132a09f22e41d888c917e2293c92395c115b23aacc58925527562bb487897332cd649640998c4f118e31ccb59957b11a2230482790b3119a330c82988791c4a17bca988c3f272a01248d88b691f4a53ecba790d10d4a22349a5956130d6365467193db1d8232c47f78ebd25714e5646888b70d464e547d24e259172232445e8e252f32575cac993da9c4b2fc452792472b822b6475598b124aa22e49d58aed21e25cccb3592592c92558459f90b3119a414c661957b189e231c63996b3118222d445b8a65288651cc5fd93731c4a4e545b497952bd2338cb85539591a221e486481330762587cc6188bb24d6615c9a590152aea62e49ca50b39f92570445c88c927d632c482783b117e2293c9238ad91d5662c492a93ab15da43c4b99966b24b204cc62788c718e65accabd88d1118222d445b8a65288642cc45b88b911924fac46890c902660ec4b0f88c731863a5c7ed911f117a17bc43e9507094e1a8ca7c95a12176223c446913929aa47ec7b7851320ee20b4b7d9604a1672da47d2974f1d8a4344351956117f64dccc3590b3117a2cfc7128ebd30a25e54a178f6b24ca57a48628197008e544467191851eae441c1cc8f2121ae536c5938ec6a23f22e41d88133223e50c40b39432a09f5704abd88d11172232486483b117e2293c9238ad91d5662c492a93ab15da43c4b99966b24b204cc62788c718e65acc46088b5209e2da4ba795612a360c140248e972bc6024c04b987b196252342f78ce327b650244668cc320a654c461f8fef2d1223442f786552be24522b44d689111e22347608c073155546e5f88a4f248e570456c8eab3162495445c93ab15da43c4b99966b24b255ecb5988c7209e2da4ba7956111a2432409988c10762313c63988b5116e2994a218ec517f64dcc712951b2066338c9a592af1962616c45c88b72af62344b5985ef2696231c35184a710fa587c93d91a12af62344b5988c7116e22e46588a4f15b229949d58b6915da22d4a218ec5248e3aacc5890f12e6659acba78bf117f64dcc92a92592ac238944609033255e30fc8a793852a22338c6278c07181e3a1466294bd17e2293c45a94431d8a2fec60796b32af6234446097431176582c42c926b260d52f66218b272b6d616e4668cc320a6301cc55551b95b2546a760c30511a222d445d98111c663b04aba964530b5523645c88c9118e234409980492bc60ec445e9799291a0874aeb94bd228e3a8c94c95a52b2736a4ac94e85987e313c4638e852599546e5f88a4f14ca22e49d58b6915da22d445b94431d8a2fec59f97952bd2491c75598b121e25cccb35974f26e6495492c95611c4a55eca8d8a4f14ca22e49d58b6915da22d445b94431d8a491c75598b121e25cccb35974f17e22fec9b9925524b255847128b3f2f2a43149c295e92af6234486481330762587c62788c727d632c4a889407180e386c6628e63187e310c67192f8aa37231c46690531986313c671970bacf64d2c6584e1b980e293c53288b5116e510c76292471d5662c487897332cd65d3c5f88bfb26e6495492c95611c4a43149c28cb12a2257a462788c72d6655ec4608e1b2e1622ecb05926b286e546a70dcc4f118e338c883551b99c65edaa03c8c72d6655ec46886550c96452442c88baa09f2344864904f10b222eaae0c8c3118e5704b5994070b0222d4460868d2a36205422088c92af623441828e1b0d4217bc7898e971f162314bd5903f0db64c9475884cb2425386e46396b3280e160445a88c10d1a546c40a84412af6234470d88c52f561e748b38da7207e215c36d87330b7e3ac46fa916d22065d44909872b0a82132cb478e4126c63ce49068ff11dca21dc94088252401386e460957b11a25acca0395c1118e22d4346881508823be47e488cd0f5e21e476588bb0bc621642a58e1b2aa161662d483b10b46451c8f14fc991920c141d59408ab83230c45a88c12af62344b59868d280e546c46388b7098a1a9cc1c97ab205e630c46488151d2e3dbc09e8e792b823f24c6a922d30b222eaae0c8cd0f5e21e476557ab918a1ccc42b97aaa813232474b988d0126025caa35407a80e5accabd88b5118e5024ae0969f1186233446885ef2a62231480288b9026623241d8964f31663a049ed91852bae05ac6c79494b16722e41d881330d1a2344a36918502d662cca4a90d11d463e947b392e0ad3f22f4461964f9172087409983b1316605ac8c255c1a81223344639407116a5acc346957b11a222dc26295c1200a1a8c7d285872f3e22eaae0c8c315da472c45c8a4f248e6184a038b692756608cc5888b5116e510c53293c12cd65d3c5f88bfb26e6495478395611c4a55ec4639409119a414c6618c4f18e65acc6d38c0719c64d2c65898aaa813502445c88c92d66230cae08da7118a45be46483ad2bae051c7ab5409918e501c45c88b52d661a3446084412af6234445b84c50266) (ReplayFast.packedGroup 6 0x3fbc59888bb025e0ec4639957b19c6559c93c8fcf1d2e542c1cc8c4f05fe0c0c84c92f930de5e2cc088cc52e294be66588c3f149e491c59397c317e23c1cab08fef18e622ecabd8aed23965e5c8118bfb229e4e14a8893e3117a2cf487f97bf2cbe5fbc6218c0725f161be45f811730de3ff29f1c92b27c64e32c37c1a9034e24acc37938ca22722d446088bb118e444c65893ab16d2338c468887d0d0e04ccb7383b118e6216461f88c52af650845f88a4f248e3be4b0f8d75219253bc45b8a6522b6510c93586a31eb2129c39e8fa5227262c493d93fd25c249548d08aed15b23c1c7628c071e1a2fecb358c0f2e9e5584af5914f1fde4e147428cc51bde49f480a907730ce4f7489d524da1ce0ec492653bd949e22d445b8a65288648f2bdfcaed212e22e2acbc8cf03c6565a738d3ab1ce14e7661f939ca2c35f041e493da9b5323241828da8ab6f310cadb4da9a7b636a46c995d69b53233c9ed8da922c14afe466922d31a955eeabd88ceab835fc4b985055a0aa22d2abdd57b1185463e93498ab28fe43f49b256b3a7a64ba47d2557baaf62344b59918f117622d434388cb1182570495f97bf0d420e549de9083315a231479688c6b15b23241828e972bae62b42c7919cac070eacb0157bfa31e232c9a588b8a57f22d4abd96b3231e232c45d95c1116e4afc46888b9072a4ef4bdf888f111a231c9b3c8cd0aba21ec45b86a3098a178c2539839266a4f3489c96510c5e4d9c372902b103a3f0abdfc4c50d0e5efca09858d2c6e512a95fc1332fc9570645a96b3231e22ec34388cb2af62304ae092bf2bc63ad479688c6a57f2324ae08305167e22f4abd88d12d66463c45d85e3116a1a1c65988cb18e62fc44608a4f248e231461f92bf16d2403c1ca91cf119a330cb0c888f111a50ec9a58ef92106338c049809715d65cecaeb981f22323c84b5f98db047e4acc901934522e6401c4638c4f2d2e435cba78b2726a609dc34c83af074a21e417595611662306ca6d8c071fde2d1caf59615300262ac9c28cd32f8a488cb57981b1f7a629421e9410ac33231c67188b52af62344b59918f11765704462900f239e23344648305257e178cb0c84cb09923d4c7288a6716d231cc43c96110b163f64a7a8ad9180e616462792bc9e5b233445a88d1119656cc1ca980b091a1e742f186870e663c8c43c922d0f7e1ef47a98f2d200e51b473e94eb2b9205046fb92e5237e23247ef906d057e5a5a8dfcf3d237e48ac2a9876326ba466aaf1c8d11172231c0998da700921cccaf192af2a95473e4658395062e469a807d18f11964d2c45c55c1aaf62344b59918f1176178c45a88cb118222dcae0980b1d6a23349a188c6ab83231c8c788cb116a5acc45b88bb2af62344ae084c50d0e178c3538eb5119a30fc5f8934b15d63b34527973b2d7e4964a218a6528ee403c9c895611fde0e54460926b1f7e60e443c91cf1196234475a8cc3119a4d2c6718c732b7a160409e8c4f20223b3c60390312bd64c628e7cad9239e232c85f8eb5198630fc9a58aeb1d9a5cecb5f92592ac23fbc67188c5196631ccc61813d1d2e313c8018279180e306caf598ab300251cc9c29895270e6214a0851cfb00e543c8e792c3232e4bd4b1b8ffb111a1cf437385530b3a56bc6bb96c5265e21449fb534391a23efc7a98f22a7ef1fc49fb4eb587560c5cc4655c1a31e232c9a588b8a57f232404c8e96adcf214c40896e6a7232cfc5a396f126a24e4291cd239273251caa9cc859116a1a1c3ce8733091a54e4c1392bea31f5accabd88d1116a231c8c795c11d6a233482788c3118a3be49a191b111761a1cb0398190b1a5e7a9a1c8b52d6655ec4638eb5119a413c462918f2b82230c77c88c111a221f43d78ecb0bde1a8445b9839266a4d0c45d4eb5aaf65acc46395c11d6a230c6bac8d107563f24c4688c5245a35d275ad5c1116a463c46388c307562324b5988b7098a55ec468887d0bde1a8446088bb2c0e58fcc46922d30ae1cf47ca93fd089e630c75a8e96a9bf23446bac8572ae13dbe4618cd3286e50341a98f6f1ae957068c788c7149e491cae08ad91d5662c492a8c7311925accabd88d117e2230445a945724b222ec34385e310b258fc67194df116a231c45d88c12c7e48647e488c2a9bf233466190530f5e21e48278fb71c6645247658c3f2f3e55d439e888f111a39ec26584370b1a230c6039427236250ec9718b6927fa3e9404984872e9e299cc2c96c72ac257ac5758fef29be46668cc8cb1223247aaa13c8cd0f5e21e476585e3116a22dcb6293fd318e4b9c09e9002a60f3edcbcf521991865acc45a88b7098a22ec8c786a7118e60e4460926b2af623447df88590bc60eacc46922d062e486466293071c66587c39e813d2585486645a88c12af62344b5995c1118e463c45d88b7098a1a9c1d5988d245a0c5c60388590bc64524446888f196249acc1c9437167e293c56c8eab1efe48645a3944314ca2fc492398b124aa515c92c8c73164e48f4b0995612bd6509c8bdc8b5116e510c5328b3f15b2293c593923d07563aac7bf9219168e22f4b4a97bb24722da4bb48aeb027a083c08b917aa84f509c5f895eb116a5acc26288c72af6338c4608c4f11a22fecc55967b181e1e74399848d2a725d0cc18946f21b9463e46396b32af6234445a918f0992132c97b9325118a))) (q (ReplayFast.packedGroup 6 0x4d9c59f88bd117e3be467186872c2e22344478b6918e632cc61f8bf11182293c923839526963ad48418aeb2e76233466196bf31b65d3cab08fef1d660c14aeb98ad05320c7c6278699164e435c8ed988d16620bac1d783a5180e2d1ca6d96153156460482a4eb391a2233443c88bf116a22ec3439617111a223cabd9421118222dcc0393fd0d4e58dc97a873d0dce3fc48f18eb310a2154c2ce96c527ee4cba9b3c8bf0d0e3be4b0b888d111e1a84c0c9603072a420cc5693669c873f24465934b1171475e5f88a4f248e55ec4628fc91196231c8eb8e43164e5f0c9388dc32e7653f492c8fc115d6472c0d493e71986299445a88b7288643bc6718c4f18e632cc61f88bb027a0e54858981f230a027c1d78e9705fe37146038c1b24be3fbcaaa84c516d63ff4ba7975d03f2453c8c75555987e2fc452792472af623147e488cb118e475c7218b272f8649c46e1973b29fa49640d493e71f820e5409e9185303e027c74b8dc51836301c92f8fef21620ebc83e82ff29b63f6c45d88b512565554a238e7b119a40444688ee310f22bac8e58cc314ca22dca2190ef19c6313c6398cb311824744bcb88cd027a40444688ee310f2330c59388b5288622ec4608a4f2aea3e54c5c85591fb24cb47278ad9299e42a4b638b3f272251cc91d97b6af2f5954a5496c72f2e5bc4af598012dce2dac7fe975d03f2463e84e918eadcf22dc353866d2629390e7e088b711765e2c6cf88cca3af3f244658dc311715ef604f80472a4e5ef47fe54cf919a1ac4a6753e787564f9c8eb4fc9918e23447e488cd0f5e414c66188c1117655eca108859116a390c34388c51df259a4b738bf1149e491c59397c324e249e4b9d94fd24b222e45758c73187e4c1c71988792292338c6e48dcd1cf61634aba8ecb111e509c9a08c072d8e40a4a1d8ad916d24b0cc0c8d7f2e9e299c9cb9561229e3fbc8cc4fc9918e0eac45a8e43118a3be45f88a4f248e2c9cbe1927124f25ceca7e9259117622e45758c7311a230fcabd942119c63ad47e4988d196222dc53291cb245a510c3538c4f3072301c7b78da3116a230445d927911720eac721988d118a3be44688eb51f9248b445b86a730723dbc6038c4f15d6472c6588ce32af6508442c86872cd22fc45279247164e5f0c938973b29fa49645988c73187e079c0f28e972c3e3f6c80a92d925aa4f6466295c50a964e4492f917b1fde453c8c74da396d24ff4817974f1ba6373439e8ad92ac257acbcf98571d5e3fbc6d18cc510fa5a1c8c74e43918e234472188cd0f5e414c6618c3f17e2293c9238b272f8649c493c973b29fa49645b5974f2ac23fbc45a88bf118a3f0445b944315d6472c53288c1117622e409e8b3118e62164abd94211f7e21e4bc58ecb22b6338c83e975d2aea1cf45fd914f21ae4d049c28ad91e2a42c48018c4f075e536c603926d181e5ca278accc3187e2fc452792472f8649c4b9d94fd24b25d3cab08fef116a22dca218a6515d622e446888bb118232c478a8c432bd248dc9cc9351299a597c59f94709c87231c45a88bb24f222e445f8d9f075630fc5f88a4f248e2c9cbe192712e7653f492c8b6b2e9e55847f788c51f8222dca218aeb2396299409e8b3118e6234442c957b2842338c80091852b2e48b474b8c4f1fb6390c6588b6b187e23145f8975d1ffa2fec8a7817102ce4e1456c8aff2a2248dcbf795b69c8722f4721887d094e1ac48ad8fa1089e3e5293cc8bb24f2231c46088b50d0e04cc46896e707622164462957b28423be4b0f97e5200259a4916914925b2223c6d483b1118222d445d92790d0e04ccb0f88d110b255eca1088c72fca400491692d91962231477c918519c6293c9238b272f8649c46398c3f17e20cac8b788b714ca510c9b494fd24b2444c46383b102664004195916f11a22164a10922d2292364c8c28ef903ce077c32e8e971fb6435408b81a9271a51a40b49526a1ab22dc45e90d5317a5c42889cb6922265d3c45e8b3f2ac261447f793ab27060e6462798a32d8a1a9cc1c902f180e44c47b7917b1ec5628e61f8bf1149e491cbe19271116a22dca218a6526d253f492c974f2ac23fbc5988b47118a55ec57698a32f7e5c845fd914f270a54449b2952b1d86315462195e92cbe48dc5a998bb037650ba6d4c8cd226238cc43c90151b52230445a843d11763ecc466922d1df204cc46388b730ea5b149fc907730ce434434d87991fba4ce48f497df237a41847c95279918e0ec445f92790732370c65888bb118222d409793eb119a37bc9c18ce3275623443d79053198630fc5279247164e5f0c5f88b6b1e0e49c44628fc1116e510c532936929fa5d3cab08fef18e62164abd94211f7e21e48ad95750e7a435c93e978b12563dfc5a994db037e0c0c8874f7fa6822b647bf8eaf20462fec8a78f15188657a4b2f9731167e5334603960b2eb549f646893eb119a1ebcabd94211176216445a88bf118a3f0445b83b1118204bcb0f8dc324fa32c467193ab20a6330c61f8a4f248e2c9cbe18bf116d63c1c938944314ca4da4a7e974f2ac23fbc5988c7315da472cbcb902317f6453c78a8c432bd248dc56c854b0d26385cae29743180e303a9a0c54b0d264d0470b93c2a7d7231c45f93eb19624eac61f8a4f248e2c9cbe18bf116d63c1c93888b5118a3f0445b944314ca4da4a7e974f2ac2) (q (ReplayFast.packedGroup 6 0x4752b64c8c510d25b22a0dc329283553de5938a4f15b23aac59894f7117543d6c4990f4acd359a445d57f195fe2c04bf8908eacd32334a9c966911964a744615669acd254e4466929d118559a64669539119e0e6cb34922d2116230ab34d669187a44ac5b488c7116a58fc5f98a4f248e3a6c56c8eab3162495478388cd261623442f186872a72233c46491512af6299c8068aeb21e26054b35974f2ac23fbc65888c510b6123439990fd26863314aa29821111a223c45e8b3f28d62d1cb43914f24ce230c46788c9073650cc09c88d10e6643f46398ce3060a422c1959125189e5b7cb7f8f8926ca1dec177947f1d16426274dd30b11a222d4b3488c50bc642e28a8c8cd2a72403445c5669aa7223349a188c905d25a5c14c829d3017233c1cd92e5286544aea9c94351199370677c88b4a68722d445b930b11a24d0c34385e3119a54e4a1a957aa6872334a9c88b9119e0eb4b13557b919e22d4a9c93b10b1e55ea8bbc8d10e7a1edc7f84ed78bb618c476b530b917e2334a1a95389be723241728df29da7232404e8ed2a38723442ed98529d73113c75c5581ab02470a877d0ef28ee4c2abb3d76722ee5b52a96c23b2a595966aba8f1ea6d34da4b9d4e8b9d165962abdc39b286554e6a9c88c29ce322e45768e70aa732324a9c957b119e4d0c7168141116a22ec6e0962b222e22f495a831d118e2304895980b0d0e12343ce94212c365a64bce8df72cd2454474d83e52315445e09988b924061a1cc0c9117119159a645d88b5091a23043ce86871bee55eca108325054a5e74c1396692abd4d0e46388c1225622ec6e0980b116a1a1c246879d2af65084465963f1df237dc74dc8691d3554e689588c7117623046e0980b2af6508445a9539119e5b5c45c8eb5119a413c9a18f2d116d54e689588c711a222ec4608dc1116a55eca1088cb2c7e3be4a9c4dc1a25622ecabd9421118222d445f8dc1035623444639531116e232418280992b2e3e5c4655597919e367c99488cd2fd348b47915531918e22fc467813d2af637040d5892b225622eca1088c92a620e546cf97e8aa6322fc89588d10e6622ec42d88b5091a23043ce957b2842232c36d95312a7e2334acb98d51ef648b4aac93fb2fae3e32bf4d7e91e4623326e0c8c7117a370445f912b117655eca1088c1116a2324467813d257e58ac80b88cb119a58fc9538fc1116d4afe467813d11a2608477192be9b83233c45f957b1b8206a470188c911720ec445f812f2f7a61ea701c8bf1b8244ac465957b0356508470188b91f9e4f8a701c8cd2a62231a6e0c8b9076222fc0978dc11c06232445c88bf1b824b4c09790169b83234445e88b9225622ecabd9421219260844634e03872a380a969c8bb119644ac43488bf117204bc1d888c12af606d4b0f86db119a56b42a188bd116a1234a1092d30f3a231c6e0925d230a39ec02393e5267e532c8b690651fc622da895c8cf116a22ec89588bf0d0e3f24462957b2842230446388c905364d5c77c93ab224e5df418e83e51c5a420cc469425232e05041d788bd300e44bc95a8f1d116e1aa411f8833107220bc446830526a647acb228ed9233e4dac1ba9684aefb22d489588bf118a3f244648ef911761a1cabd94212756449c14d90d726ae31cc4638ce316d230fc5f888c1149e491c4658cb12efa06c459397c31e0e3e8c099814124062bacb9d9069300e6064b5f988d1f9a22dc5338b3f2e9e0ebc1d29669060a5a5cab0964505d63fbca6d97a517f6453cabe88cb119a22ecabd88c131ba4b9c3d78833266e40e27d1d12b16d22fc452792472af63f2446288bf118e23249ab93ab11965df459397c31e0e06bc65888cd0536435c45a8ef918e6338c45d8687187e5084460907d1f462cfc9da97c1060a5a5caeb8aeb2e7659141758e81066a5afcc4690492a2a3f34ba783af2cd25584a6d8fef2f4a2fec8a7926b2af62c9c45a88bb117e1a1c5b488c528422fc45278d8727fa2b649ce920521e25fbc1ef965f2b82419a935ca672afa232c45d957b1182637499b9014a76b23147e4912b117e231c9d588cb1f462cfc5b48bf1149e491cabd9357164e5f0c7839271196222d477c88bb0d0e50844668c7319c630fc46088b714ca4ed4a21926b0d4e361cb35983915b25394ba7923d17f655848a78fef2a4e4e74bf78ee92cbe2bac89894c6aafb4e7490297ef07be597cb8d976c9f4755ec46493572efa06bc46688b51df20a6c45d86872842230435088850aba3e8c182957d2bae591477683350902389c7e68df725a65b027d1c8cd0aba221435088b730724f34b288fa32d815df646688b511923be414d88bb0d0e55eca1088c1117a5df4bf086a1110a157445b8eed1be14eae45a912b117e23147e488c91df24d5c14d8c73118e338c5b48c3f117655ec5f888c1149e491c45c8aed07624eac099934b27b64584c309185119632c41e68335116e29948e598b128865df4b999255256a59ac7838b27008e5d3ca2d9305205a55848a78bfb167e62ec7f797952bd24e72a93c3cd2a2a4052895c8c71f9255ec45d81ab118a23247e088b722565e2c9ab88cca257231cabd8fc9035622f446488c51f8222dc253813d117622e41d890171b8244ac8c288cd2a4e011c44281691ea9532ea65809502de411a7e4c8c9116a22ec46288d11f92232c46391d71c86) (ReplayFast.packedGroup 6 0x234446388cf2cd254e4952954f1e45634eb3488c711a221e446798d32a614a1e46794f72a724e4c19a833711864a1cb4054f7a9ee230cb14c8cf076258a4a9c541b918a231c45a9077283553de52788b5116e510c532936911762c9c57591cb117253dc88d975f248e49c4a7e979b2f8623146c28bf324b2558479b88cb2a72230c46788c9253a330c63988c7238a2344399885b2cd221e4659978b21fa30f409e9083265258a4771907d1de2548cad783af2a9a574c7f88df31ffa5084b1c8b3f227e07f49e09097213a536c8a7965f1e525e9ca8897f31d1553de79b88cb2a72230c46788c9253a330c63988c7118a471446887331176216cb3488791966440457591cb116e22e4bc58a4f116a510c532936921fa30f49238b2724e22b6409e9083265258a47718ef12a4656bc1d7954d2ba63fc46f98ffd284258e459f8f01227e07f492794f7212e558c84e8ee926e660047949511296254ac6279364a38b233c79b88cb063a5734a9c541ba9b2506a7a5c3291e960eac8e24f37949e491c5939271116a22dca218a6526d253f4be188c7117658fc5f99259118a230c57591cb2cd222e487e8c3d1e6e230cb158cb12cd222ec46388b711725e2c0d59539119e41d4a1a8cc32b9a58a409e8a4f248e2c9c93888b5288629949b494fd2f8658fc5f9925920a6440446290fd187a23246398dbd189e3964603925f1c56610446288bb10d222d424688c7119e1ccc41e83cb21725b72c20d7eb26ca6004af5974f2c72610456c8eaf28a13cde8278b6b2e9e4f04ab0914f1e52231ca9c88b52c7e2fcc8808c3d1e6e5cac60393ae9e6f31cc46288c72a7250d466190fd2fe654ac7508f2d1d1a313c62a5451a8a23c02b6ed6dd1e6d506e79f9580a0eb231ca9c88cf118659a445c88b5116e2314464959120ea506cae6922d2d2622ecbc581ab1b7a4504b158cb12e3a330c5279247164e49c4a218a6526d253f4be1963f17e64964434905322022bac8e590fd091a30f46398c4f180e497cbda8e2b16d65fac26293653072600479f95eb28825eb478094152c915ed64619539119e2314463966920ea506c661905321fa30f45279247164e49c445a88b7288629949b494fd2f8622ecb1f8bf324b2440492f8e2b18e65444939971d11722bac8e5974f2782453c9d793652e5654ac62a97b530523a346b990a0ae3b54e446788c32cd222e446388b5116e2314464959120ea506c45d8869091a1cccaee8ee30bce55ccb4990772e3a426cb6496f9283e557470a95ccae3b231c4628733119e22d4464966920ea22ec4349539091a58a4ae68dbd1e6e0f2cb6e54b1acc65304a585063aa72233c1cd90632e3a4bfca644e8f918a1234aab946d2db25b22745d2731d153bc64678ef12a7160d67f78c5526ca544474698351cae3a3a745d2412a563a2c85054b1a4d24914a584e8f9e5a3a3c6618faf25dd3a3e9bf8e8eaa6354e4467839b11a204f476a975d22b53cb6bb2927724824284921926928be56ac9d0518baa563a2eaa29242a8ff233ca3f95389d1f49049348e8ea8ff4464a9756ff98aa4254a958ea11d1a4dfcbb2984eb03b5e4cc0e56dfa6ca5faa933d52b2a8b598c9345843aa2254acc2155abab5632ca9aad81526a94d0e7569354a78b4f149aa5815b0c24f12775d7352789610eb3194c130855eb6b3488b51fb653e4bd69260a0475d7c8115743989e5d0a74dd3652f6643f474d5743ae865ecc62a8eeaa01b5d5cbd851d5a3aa54e2aa4cb272f8547b65f991ed2f293dc652792472e76515cba798db2ac6558487a91ed17e53ae675c88b6adf359a443c88b52df25bbc2879669116a1234b7c8f3f2042426a99ec2c1187d4946a6d9614a13722d43498fbf2136494473a50f595d6293c878973b1172608c9c38aeb149e43c4b9d88b9167e22d4b43982321ea50faa81cfef1c56453c6308c632a064cf4c114fcb916e143c7e557a7a0165f6276bc8b51dae59a443c87330d26123487c97a71ee25bbcaae909b08761b9caa48f8caaf757e43c996c6a2a342944a98eceaa9355fcaa44f71916a5e9c7b8523facc649dc9608e911b4249a4a2f8cd5275a48fc9d0584fa4d260a4c275669919a59a49ab88c2b08749a4c149842b01b3cfc2e5980ca283434435391409e03491c9b498b128c22cfc780943f261759249a896f0adf322d434996f8af6b31ccbda97649d3730fcb954f71916a1a4c76b8f70afd754ac750927325825fac850512ba742517a6b9d3a11ae5432e66b90caad4f313cb5357ebacc649a46d04d7399ae35cab73c66f2dce22e2924d771246e2ff492452639baa498a851cd5f1ac6428ac41c8bb0bc6620aae8c3b50426574271ec8c91ab638f2c30d24730c25ceab9ad0b727665cd2a2fccdd28bd432e66e90caa48b336c922582999b660a2934ccdb28bd4dce5fe9372a583338c960524199c64902c1dd83b24d15a9eb5392689fdf3fbc9345265b0764992b35d6a724c93c36786966aae675cccb3556adad5a5faaba1d74318895d769169188a51f4a3c46153c1a7825d72971d2e3116959462ea96509ce323241788d98a9db53b47385581a8aa5602aebd5d711914f3644293cc9d6b3ad44674fc19f82232282bd05711a1425e84b9470b18f0eacc63554daa9a2342813d027119d5fee6af97faa7834da49e0508f85825d1a8eac7130e22))))) (q (q (q (ReplayFast.packedGroup 6 0x489443e9852aebf2c9cbaf5771916e502c5338b272ee150d66e18aeb119e50d445e965b14ca230cb15963111825c3c46488cb2faa2314c2a8ad9300a4bf44348c3d216e5afc7668bf124b2414c45c8cb126ae330c59f808d118e313cb1f90fd14a2630498595611c5631ccb749749245a47bca8e97eb2b8a600c9b25749918e2324467808d118658c446088bd2e9250d4b87813d2c56232cbea8dc30356596c45b88c52dd231ccb1f8a5121fa313cc2a8ad9187a2fc48298cb126ae330c5758a65216e5afc0fd81f721a22cfcad48e5f2eda232c43488b70bc63b9c77198c510f24054c31866d2dce257489b57d591920234bea5631ae1e5d246e188b9286a230cb1588cb1f6e232446788bd035607ec046813d03ee4344b2d88b705e258c49c980330736231c91697d5118a3eb443492fd293a232c462886911721604c2a94a3296a45d476d82792c8d5276a4e948920b661b438b870b2e123bd2c36c8c9073600cc178808d22ea09e4a74570fa86a23349ab88c2a86b5d2446885e3118650d4771970f118a3c8c463570f9192233c468813d011a231c9128e3311963a5c71e981f2e1e400aa1ac8c9119e230c45e808d119a0eac0fd813d311a0caca1a941d30d950d646488cd286a2fc46e18aeb1d9a230c4678d9f1196230446897812f0a5d24a5788c9119e0eacc46922d11a2216c09e961f1b3e232c97e93332f0a3fc42f1914b0cde197419594351182409c04682ed23626364bd488c7056a5894a9f9416a95f5a84528973b2d7e49641d5988d245a52bc56c90f1117a04f4a19839920fa5744046885b0bc6452cb0e94db2c3e4bf48b58ff11cba4ccc446888f0cde197465881fb198a2cfc45c98c1261655844638c3d18e6234442d88c9011a370c45c90fd2e06589488194550f2e436462795f9273e2c9c715973129625eecba957819192233c46188cd0756409c45e95d1198a5d2446885e31b862bac7668b3f011a22e44628c3f118e313c91291b1116e299435390b71b3e04f4bc0907d286a6234b5f88cb196250cc5f8922d258e21641cc92591fe231ccb0e97a91d2e223c44694db28023f6ca3e827b226a4cbc6038c1b0eca542492f8c631c5652c4a959365300257acb788b2722c95d2645e88c9119e0234ba44e319c622342754cf211d515cfe53288b7167e5cacb9f97d8ab9b4e1c6dd50cf919e04f486795cca52b30f44629295212a54ac91395771e59422e91687af21162332ae1c8b90b0223342ea86a12b8622e4466855d2a4957de45c88bd0d4223342ae88852b9a564491692992bee384ab3fd6152cfe35ecb0a4f03917216fc7814d7ba04635ec757545fa4d2517c8298cc5274150feb9d8aeb117251dca1f576da16e2c9c8b28aeb278a496445c976d2c265b7cbdd98a92471554621f9550a82b6304b434f0dae663c34c4993872edd35ee6bd9744a87f50fca0a971eaedb2bacc02976d1af653b2c60d8c1270e5c7aa92d3772d8136ee9cc8dbb2d8d5b7eab096de9f7b22e48188fbd103a4dda6e1c8cf1192370c45e96f32b0552c6a8894b09b87370c462952511a2176c4639821245a4c444614dc3919e5bcc4648dc32b0622f26e1c8c71186232404695251bf6370c98888cb245a518ac60ca651dfe630445b546391a221f48e14f33918e59a43998f32a4e354e44618d9d117649c4461946311a24a1c46388b5236222dc7df983f11724a1c4618ed32b1560fe46796692a7248b43d792a51ea6232c9018393307e573aac5d271117659a4a3188d10bb6231c94388c3236222dc99a863124c61ac4a9c88c905d2157443c88b51196562c8e195192aea41dc73c960d2c8549c693888c3250e3b4ea9c88cf1da604f4c0f88cf027a54e446482e91e6149c64619287236254e44618d9d180e54e44619101149e299445a88b728864da49238b2724e2232cbab924f24be53f4ba78b3f22ca2baca3891cb2b16330c8d15757a8c6234494388bb118e59a4a9c8b6b2eae596471951a391864a1ca9c8c4f18e659a4465905319624404a3191a3187e2c9c45d88c72e424b3c7f79511296254ac9b28e9b25165cbaac5d4352a7153de46885e90e7e456ab6fce2b229e5b7aae1c7ed2b85518e46788c9250e54e4bd8809f013a41a49c95037918e59a481b88b4a3474a1c45d88cf2a72232476991a3312e518a8d1d2872a72233c4648ed305d222d445d848d118e59a445b91a30d2653dc46888790e663efcac58ed707260914a908f8d0e96408480e8e7528f639ec88c92bb28fd3b5e45d95391192231c8d188b529ee2344ac588b7250e230c76b8b3f164e58a4a388d8517e6293c923927114ca510c9b494fd2f8649643999669119638cc5b5974f2ac2459445e8c4f2202216c87e848d20c65d9cb0a8e0f24ca597cc695463aff60264a31954ea5774aeca3151a3aa72230c6ce92871186468ca9c8c4f2202293c53288b5116e510c9b49247164e49c4b3488bb29ee234442d88c7119e04f41cd975d2a9a3c8cb1c924f29fa5d3c56c8eaf10f2574c59f93bd2e42558c87e88b915d63ba49b9926531a5468e467813d2a72232476982e92a5e4464798c02d013e3cc48d1827b1d2d634ea9c8c4f220259a44638c7321fa232c65890532a2250d466194b12a564d9482f8c072e5d53dea9c9287119236f4bd85287918a4a1c46888bb10b653dcc6988c8aa9f) (q (ReplayFast.packedGroup 6 0x3cfcab986d905525902c47c8c7311e59a275fcebf24e222fa75fd669118e234443c9539119e22d42f18ebf296649c4bfd88b9119e0ec4b139538a967232c719885922ee2324a59873f05d23ee4b4b98c3116e4b0c45c83b12c4d5feebfd88b711a222d434385e3098a543ca9c88cf072659a44638879224e4ff49d886a7111a1b9c81087bd2c064bd472691e3206e167499757fb9d7e54e4bfd90832bad3afe46885e3116a1a1c6279669118e21e4a9c88cf149e231461e90fd091a3afc8278f232aa2223c44688cb196648b43df87bd119231cc6d2929d254a22dc53395e528da0c1445c8aeb24e25cec661981916d25afcba78f711c56544479e8dd71bb6377c9c38ff924e64904850924324d2598ca9593652bfa2b6487a8c07259d3cf646388c521fa30f49388b691ee238aca8888cf0272293cb9d8aeb2d7e5d3c45a848d11a2216c39996691e7a2fccac0816129b22b6491190f524e6462aafed6bf2e9e233c52788b52bfa05845f990eb229e5d5475d518ba29e49049b2918aab0354e44678393118a231c45a95811e7e37dcabf96d92b3e4492aa8d669118e234443c9539116a2314399885b2aa21a1c2f18ff1245a3694af288b924e24ec2aa8d271117d469e4658cb1275a469a6eccdd9102a5542817c8bf0bc622e4b9d90b714a2299c8178f0aa6e7301c9b992aaa0174dccc00900b2f4e5a9eb5397b32819423e847974705624812affc2212bfd4aae8659285ae5e4a128bad82f259e432ab35cc0726fd5ab660392cea50b417c94296aca8534994a14966aa1974d94a95966324d23684850982924e65444b53942930755f6680597d8a74360a49d090ca9acf586c9e856bd916e22e422696bd265d432e8658d66a98b53148ba88d12aea230446192ab24b6233c1c988c7286a22fc46885e32de622e494e88cd1e4621e4b83922d2c6e1ef43df88b7200e1a9caca970d263e5e4cc6596bd2751496e46788c3118e53148ba88d12aea50d445f88cb1c6623341d58cc5255643f442d88c12202313c92d8bf32de62bac45c8b690736524cc468d7911a2422cab84d79a86630f4196832b117a2cfc90192e5119231ccb8393011af222dc53294d7216e29448d496bf180e057c0ab8b272e9e497caf58ad9282a2bfca3a8e2b30025e9cbb19294a557231495588c5119e231ca62917511a255d4a1a88bf119638cc4668e3d30a545d6a6288c31182233c91f839b0066232417882a7054a4c048ba8ef704f253a2a49c2b129254dfe8a793af26ca5caca958c5526fd54be467831d2c3654ba9bfce8d26fd5f66bec97f2a47f233c19b9070afe75fcca958ea1247e56acb7f537f9d425d949bf960aa81b5444a9591a7a4e6598cb05d2c12c15462e8c590a0a98b233c46094c5234e2324178940d00660e6c8ba88c3286a22fc46885e32fb6231cbf4988ca81b230446482f11f72021c045906900660e6cc4691752fb6230a8d3c8cd1192230417888c30736469cc248fb8ac1749a46b3cda121415056a1a88bf2de62bac56c8a65300a42dc45c8b6928293a46603925ea47f4d94a959663247e49dc62a92c12e563a446b3960b1b42503493454c5a98a233aa0acb3f2829531646188c5118200cca4994c5047638f4bed8ef6ac972324a1a88bf2de622e42c08685230e3ee2c21d8012e565a9cbd99842b0a7614c4604f1f917e3c7cc4b95e52c9548fe91f966319a64fb4c275853a92608ecc055705918e221445c95cf094e5c14797948f2795370e79f851f21b950d6a1a8dc31172614c2ae88c9119e230c04688c7110a498c743863103f604f4a4885d5216a4f34af392a3116e39dca0e965b225243ec46881a9303e4b9a931d43530a6231c4428c4f1b8622e42ae88c9119e230c87f808d15d6498c46892a7060a3f544628c3d21fa591c0fd813d283a4d5cb15965b2ce6330c4658cb1167a5e2ca1190532496299c24f90b71dd63eec92c88c32c56233c9ab813d30a650d46e198552b8623048359392a4b32b64c029259119e5074af79392a4b323045f891212c7e49646dd8a512ebe5dc4b788c732dbd4a9e93188d1286a614c4638885189e232446788c321fe02346e18aeb117222dc532978b094e4a9c85b8eeb1e964f1466181fb027a58acac181f7119632c42ea81c720a65f5499a8c07118a30f431990fd2b8a570c56c98052fd650d446488cf1b8622e4c29978b2b06175409e86b10aba5644ba097272d815fae4608bf12c7e31cc5288f0d24b2497c71597eb26ca6004af596f12466376437295d51fd948ce57588b92d8e603c91955c39196570cc2a95911181498e46398531192230ca1a85db24c6507477194632c56420cc108ea8a8c750d4467813d1b8622e4464808d03f659cc46198531dc60c1491285db0aba232ca3193572cb63f547b38fe7118a6194afb90ceb0cb23048f791212a2a3df430198649d533aa44625263918e2324467808d244a50d4c2988851b8622e42ae88b70d625e2c93194ff291604f4b158ee32b064044a54866d2e49522e45b94ff286a370c45c985324c6231cbc586b11192233c04692250bb622142ae88cb10b21ebca45965528c639e422695831dce19b4905932ea9ff614c46394351192023446192251d6a232ca7f935728c5614e46188cd1d6a231c46688c3286a232404688cb30a604f44675853a02e6354468922d0bb6) (ReplayFast.packedGroup 6 0x4d34c2492f2a5434a8473a56a591963ad446156998f1a1e3cb63567f95b259fab13cebf11755bcea1a96f3117d369645d8ebf91863afc93888be9d7f3afc46788b51192369446596271ace5a62b13c8b50d0e589cb5288cf1d7e232446295391b4a232c18e92712f62449c8cb9783116e0e4c24697f7247e359c99d8e81047a428cbe998169b4b22d475f88c92d4a59a4b138fb71b4a5a6426282a9116e0c147474da5918e22d4b52963f17e6293ca9c88c5119e3afc4648da515d64d549388b691e0e5cecbd89669308e123487e8c3d2c4e31cc3439101248e449ca1085d5117a2cfca2b974f2ac20e6c9ab923f198658dc182933b2bfe358c7408d5f066a0a94b76954322e6481cb4b92e32d563f5c62783a51b7e0b9421a97f114ce38acb8d8ad921ea5e5479997d8ac6f5a9446288692cd2589c7db88b5091a233c34397b1118e22dcb4692911fae58dc97a8f2f2d2655cca0d56a5ac4e233c75f88c918e622d434397b12a72293c92388c72cd23be4b529897201a55b414d9617224e313c45b8a652d1a3c7c2ea85df0bc23faca2192911fae4da47fc922d063a2cfca2b98db1cea330c9018581119632c4ba786e715b20e6c6ce9695230a4bd45759563318e4e64bca903126e54e86b3193a0ac4f54e445c88cf0762589ab53d8012e565a9a9ccc8cf2cd22c049cc85931fa15ec6bd89271117d5ec675f9539116a48fc46497b12d321314152933b116d5ec646397b11d7e54e46ce88b92ada23143c09271119237546ee96691bb6594445e88cf247e22d43438487073654bc46397b11d7e54e46ce88b92ada23143c088c9119e48fc45a8687090e0e6cb34963f10d23edc79f933b060a0cd41529093222e6232a97c8cb063a5fdca9791972f3a5d2c99d830525c608f4851909304ee1c54a4f574b916a1a1c24388b72e963cfa88bd2ff293e09dc8e04f3f918a37746ea8ddb118e22d445b850f28364c7c797556d918e54e445a8ef9312e55b47ed8fcaaf6322d4bd888c5091a3afca9c8d9d117249c445f86871e7e232c88b968d119254bcb4c8df6a22f5ec4a9c8ebf1b3a49c445f88b5119e3cfc46593d1222e22f445c831d232e5fdc34388c5091a2324a97979d2396609c3278ed11c5e5ae28e5c8c9116a5ec4a9c8ebf1b3a49c445f88cf1e7e232ca97969918e62da4527973b15d64f4488b96bf2e9e491cc6d88bd11720c748cb97f719661a1c9ab8cc3247e23142468c3d0736231caaf8bf32ac2472c99d823d302e428a8e5cb69149e5cec57596bf2e9e2cfc45f88b9116a22dc53291cb2886535ca1f8c4f2d0e52cac0bc277293d3cfe45a97b12a723afc6ce9271117e1a1c45c923f118a1234b348fb711923cfcb46933b1d020a94a368df69e7f54e475f8d9d11724d5c467839b118e3cfcc0b963725ea5a4ac0bd7b12a723afc6ce9271116a231445f8f3f118e22e4c0b85492cd223244348687091a233c1cd8fa92c8248b43d891891c4e586c9719091310e37848fa4fa9af6254e475f8d9d24e22da4527973b15d622d446288bf1e7e3ea4b5f974f11724e1c46398172cd2154c63988c926aa58fc5f98f0726ae44047488cc321fa30f446788b723963eb4a6b8e193046453c79491a7063a54bcb1a981ca34f2da4527973b15d622d445f8fa92d7e5d3c8a788c721fa32c4a8891a72a56313c9b24df7ad2e507c6fb533b919254e4467933b2d02586cb45568d918e22d445b84c52d193ccec008c072bd5590646495391b3a22e49ab88cf247e0e6c4639693318e389c8c283352c364ceac0ece2730393cfebd88c73119254e475f8d9d1172293c575935524e22da446388b52c7e2fcc783935722025cec74888bf2cd23edc462886920a6330c87e8c3d1cf23cfcb2086e52ae63f6c1828f330e623cbc62788b714ca472ca368eb91c56510c59f96bf287e5d3cb43966aaf6354e4467839b1d7e231cb3488b51b3a22e446498972f6222dc6de955d2f1622fc34386a72d6654e475f8d9d1172231c4679897116a5ec4aae88b7119236f445f86a730724d5c1cd96691f6e4b24c218c3f1fca480c2c6963725ea38b479796612d26588cb778e6123ca167443888811cb662d27f2c8b5308630fc24688c721fa59a4a9c8ebf1b3a22e446798972f62557445b88c91b7a22fc35398391ff21a1cbc5944315d6472c5328c4f05d20a6c8068c73149e60549ab8cc32e760e6c88092471c323e94c0c8fe5167e5184c6d8cb1287e5d3cb43956323aa4e1c603982f2196417c94291ed275d4756b3492c92a72233c4638e7923ca1b948ea829322f20b04a6e8edf210d5ace465831d2d665bf2c21d6692a723afc6ce88b9118e233cc4b88b52f62557445b88c91b7a22fc35398391ff2510cab68fdb14ca313c8068c7326ae330c527973b0736491cc2192030b0258dc97a8e2d15b25a4c9f78cb12d2a3c04818988f31b6301cb51883322e9610e75f88c92a72233cbd88dbd117e59a46ce88b9118e625c45a955d116e1a9cc1c8ff90d0e5e2ca218aeb23962994627900d18e6293cc0a935719865cec88092471c323e94c0c8fe5167e5184c6d8cb1287e5d3cb43956329664e1c603982f30864ebcb978bf32f2a62dc56c54b3acd222e446388b5116e1a9cc1c8ff9206238aca889273258242846d092692cc654ac9b28c07259d5906462886911923afc46388b51cf2))) (q (ReplayFast.packedGroup 6 0x5a9a805cfc1201538c67e08e30a5833f0496058299f8260a2c41d88311a1388e71188d0ad3b5a7446850579f82415a9dcd3b911a1544e7e095129e573cac4685499a9322342b7ecfc12df963267e098c8a8cb519446850c9a19223427a4cfc11e9136c66d888d0b13f627c4685679acf22342912d22511a14a7e94f88d0b1236244468589b9f82626ab75d6eb11a15e16bc288d0b09b613446854dd9f82537276ecfc11db95aeeb5d88d0ad6b5ad446855e19f825782902cfc1240956cead988d0ab6b56d4468560fac1e2342abcd57911a1550e7e09542a15742ac4684f959f2a23427cfcf9f11a13e967d288d0a40f3f0490355dd8e7a234297ec7bd11a1395641888d09dab3b544684e478e7e23428f0c7af11a13a4e42c88d0a6f322344685821911e2342b4bc97911a15f9e3df88d09ff717d446857e1a98a22ea926d557014222fa7e0cfc1119d568e45b88bd2b46231a7e0cfc12de622ea7e0cfc11f3622fa8f7cde71d493f067e088cd26ae230a773d3b92b293f0646388b91f825a7445b8ee71196589c46488c31ace4d1a773c8b91f36369477388c111863f0445f97c9118e22dcb4e935711993b9e6d28f9b117e22e477388c523de230c7e088bd0d4217bcc2488c726ae6234466924d21ce1574bf08ffa9dcf23246d28fc1117a22e47cd88bf0d420bb414d8ee710765f9cb4b9557116e60849bc88c69dcf36947cd88b91dce4d5c4614ee7917e23347738fc121561ebc45e855d11920a6cc6c82ed0d42612471e969720d222dc7138e9323c2391c3f698209f83230c7e08e551192369497e95dd10ae3c248b688cd0f5e3e6c45f88c7265e5f24b2993472b3a2304a0f9221221a576c1e582a71e865c5c853985d2f3222ec7138e6f308e5a4c4468d671cf260cc7be8eb12d1e414486e86090c0647da997d16d119a23246d288c710f23f0472a92fd2bba215c78487af1f3622fc77388b711765bcca6297031cde611c7d688b923de2234c4686a71d96389cc638e792d7a11348cb92eb265e60cc6e1901eabbb22ec4618e5511923694a6291ef2de622e4784916d119a3e6c45f8fc11cde178c14d82ed0f5e3b9c7ea91db118e22dc7ed88792bba3b2c9d18fad0d4e223471393151aee5f7272ac8c91b4a45b44668fc10f5e3e6c45f8ee7118a0bb414d98d911863f5471e91db118e22dc8348fdb10f239547e088591175395645d96f3298a178c45c86a71d96455c7138fb72d263ffc98a8e790b1a113472a9459111a35de373973d1aed3ffe45b86a7118e21e424e8fff2af24214c5058d99aba357cc6c4fc191923f04b7988ba9f833f04465831d311a22e48b688cd1f3622fc77394ab116e3d1446588c710f243a4b2a86a72c4e439cb5e93a51cf21274c168d672de960b6c16915ea1d320ec42090e89f83232c18e8f9b117e3f0490188cb2fca230a7e0d197117152ae46596271192230c6b39346a2db4d5c46155f9ab3a3d0a8abc879103e455a7a2c839107e43a26adc8c91b4a356c6b080871e89429e462877d214d3eae7d588d0a81f0504a074e938bde12847495667b00a51dc56c966714a161160a0808b280154ce4429533308955ee45b8a6728164da2b4cd6992af61e44afc557bad3255ea938c8bb286a49c2b10cdf522163804b1057cb916e231c25397cb2a0a4d3a890d12122d959d645e8dd32ce93e6eb1394351175596645b88bd094e59648428f9a9ec322f44428f612955596645b88bd094e4214a555379917a17bc9bc57a19c4e38a2b10cdf922d954d61d58f56a8a7234442b94532a694bce74392f311725884bd0943511755886b109626af435e8435098492a723a5cb2c8fc11b823f6cb468f869ea7551cc465821b092608446356219176581eb0388cf2c423d4c45b96072aae50ea7a9d22d099e13447a98e412099581e464960711920bb4b2992f3117258842f791c7106e4a0c7bb8f95118d471eb1091c7094e231a8e3ce8725e622e435088c905da61248e392ed011641128e3c8c9119e48b41769849311a5ec41d58f21119a420c8e35607916e0204a1d504da09a2332b10d2f311725884b0388c905360bb435097e730fe476ca2688c6ac0f2324b10829b05da4bcc45c86a11d0e6124b03962125e622e4743912d119d581e4659607268e5f9c46388b72aae3e54c10c4a72f6144b6464829b05da1a842f79849268e0c74bf388c7116e465caab84a7225a20ecbd8562191920bb45b492f311721a842f798492c42223c44688cf2ca6231c45b84a73042160434295bd2c963d948c384d12aea56547c491531fb6232c8ae957928f623341d5831706ce635c6cb5821a5e62bac46482ed119e594c53290b7278a17bc4639821187e3bac45b8c4f18e622e435098931ada35a47438ad9300a5cccba792571f7a231c46482ed2ca622dc25398491cf642147ed90ed2aea3c848e1908311953ef68a988cb19665c6408283951d6a23346618b270aba4cd460396a3204618bc9678fef2a2249cc92090a1248649a4b31952b26ca3ef4818858f25ea5c9cbc3562191924bcc45c85ef309258848ac928323b222da8acd2f3117245642c5914d118d635ec6b9190a2a761248e196071f294566c2485ef22b21a848a9860b2dee453446356f3ade63afa979d2f32c4d5ec68ed96971fb64bb2979d6f31175612643e88c6a69b233c4649669119a) (q (ReplayFast.packedGroup 6 0x5e94750908eaf4b22ec45b8b692d7e5d3c6618a651ade35aca5b8d711d7a3a7c70c937f2f4a4d44af64ddb9b4a376c0458fb89bb73ee46d288c31d3e35c46b78f9b16d23c6c5f895a715d64d1c53290b7278a3c1c9148c072d7e5d3caf59265189e35ac6398ebd249a021c834954320f6376c4628c3f2a26600465893652a2254ac6ec57cdb1b2617c83497cca11f480c9e88dd89f7336944618c4f1ad635c475e8e9f180e3c6c5f88f9b16d2569c9a38a65216e2bacb5f974f2bd656c461e980126ca35bc9e28f0724524994639952b1d423ee417a8b3f198643b417f8303296e376418e8b2722ca4dfc98792509bb73e6c5b495a71b4a230c9a38a65216e2bacb5f974f1e3622e445f8ddb0b0216342c5919726423cbc8478e909bb7481caad8da511864d1c45b90ed1fb6569c45c8e891f3622fc45d8fb725223eb4b5e93a71bb6154cc0e56bd917222dc3538e272d794e9e45b86a7274e39e4797844f276d3c6e4618da51e36356c04594e91b4a022c1cd961b28020a048c24d5b9e360a946ad8e671cd53c6e4618da51ae235bc78d8d5b05e23ee40459069262608d47355343ad7e5d3c748ce9f1f362da456c947931b6569c57588b917e23a446588c3d18e635ac6b88ebd1ade36949a18b292c7e294462790f11c5654446ec952b26ca453ca0a982301025ba4ba25343967e32c45f88c3d15d622e46398f9b16d24d0c7839561117658fc5288c4f21e238aca888dd92a564594b4393bea2574d5c46155a7ade622ea871c8c10726438a9f9cbf12f4d5a668419144b0c336e4c30969927e55626ac488baa36f5f2446157d1a1fa5f42794d14f1e5149964638c4f24c94fce9f98a50a95b52b466a97190fa2035cae591b71fe545a61829169116d52e646494b92b4e56ae85090ecabe722dc25388c90d42134422790852b4e4284b7a57e3890a5f8a7f7cfef2be63ca2bb2d51126ca54ac6ec526f996254ac9378dd9998623344658cb120a63762b89cda116d23c1cb898bf0a7ab368445f93d5298959f6b7988b91b4222fc35395952cf9489e96093ad24d15cae9d7972b18aa3a34913976526fe49dcad5912b258140be46296f315d6531481798610d9e3c5a877cda116d25bcc57590ef117159d6a959674a663368445f8f4d2de622e445e984926613c5e78b8a50aceb489c7d74f0d9b4222fc7a688c52de62bac45c94c5300a43c45338a511f5a3c5c36792c29d3323346d088bf2de622e43509724b06f233c1ca8e3d223260dac1dd05f1d3559fe53296f315d62b648788da116d222e475f941521fe59fa932d265307643f474c5241857654f27d7ccb3119623346628faf1bb1491661f8c4f1fdd3bf68788efd300960a68b29828ae5b3c948aa972cae4b22e42ae9724b05358549388b68aa8b330caa256a7987e5a9a933d51124cd37669399544a4cf49cc9335545aa8a4b02933d26725814176a6288baaabf5314aaf905ca2434484a9c55cdab9a23126ead4c51baa3762bf1d4c52fc63afa817cda12de640baa1acebf286a22fa921d24330524912960d24325824902be5d7cb11794f069e088ba9dff3bfc7864f97a98a3e5c46856e9add253128e4d1c929893fd67fa94c4a61f4c3c4674dcb9b9659d2a9ad535119d54cea999848a85350a44614d679ace233ab23d6471fc223428a8d15111714176a62905d11a14b0e6d092c2af1b5314bc688d0acfb3684b3e57739b425dca8b6d22d22d95056a0a8ebeacaf5314b2b88d09fab3f546d24e9b9d36231a8e1d8492385601e6d09806aba76124ae958199b426062b81d70329893c666d08f1911a13c5ea628f1711a13c3e78794c4a523368494853039b424c0a942d285118558feb1f94c4b0ab6154a6251dfa3be3692b50d6a129895c4e75f971311a13e76a7e924f1f39589e46588cf11721a848cb8f7315d6589ca058cb3118e231487e9849187a313c56c93d31d6a62341ca8b69119a439cb5d921722b65f9c45d8b271d5a3f0481797051e563c1ca7e8a67270e620cba7980514a2408c91b96a3229e5e9cc1a58d7b1ae464a850d221249a428414c8dab054a23146c088bf2cd2232cb138081118e22dc25386a3119e3dccc46839525be439c97488b92d7a230c1d588cd266a523c45d5669a1420a946c088bf053223144638dab209e2334467988d0756230a6c0c08d2c4d4286b1390a105363604910808d011659a446788bf25ca607c465989129cd59a646793011b02233446192e52a69428646190a12cd2233446793011b024b94a9a50a1a1423c2498096269e1323144638f09209e420c46550a1919e48847cd8da5010222dc85088c3118e129c46293011cfe022c45f924d1b0241a487c8d811f3636940459069010222dc46188bf2212389cc1250f9a21243e4a2486e72a0a487a87cc8b7118643e446388851cfe22fc45c855d1c4e44348cb935711964a64373970d1175487e90f8e74a21b1a8c9bb8e79279a22ea850d0a111855dce45f86852ee542869ab88cca487490c850522185524a32997cfdb1f1145b687391729e1349c445f4da1a86a3afa7e0cb2711765bcc57593429d5b2c9c45d96f315d63ab2a62d4c51d7d490e9218fc11b413b9e77388d0a5e74bcc46853a19f824e828abd15711a1581eb0388d0b0936124468502fa05e2342847cfc1211d432e7e090caa6ff3f049bf56a79f82) (ReplayFast.packedGroup 6 0x5bd46588c07189e63244668cc320a656a47db8ecf15b25fc4c029023305e3584a6e953d04fe40026b0cc3f259e490663990012197432c13f924118c14c864618fd514ca5d4c5758eeb216e0a6c6d288c72dea359cb7e8cb11196301cbd28f9b16d222fc9908e7f1ac2357419b81af1dba550c7189207119a22ec593907b07c60fc482995a929fa3e74c2e8c732b62435c876974f249a3b3c56c96712fe260149b89023305e5794b5e8a65216e2da45938aeb300a408c77594fd2e9e22ec63988b9119a56a44659053198622dc45f86a71962231ca14945d279a4e94c658b3f0f625f3480090712e6230fc6e28bf12cbe306c805542996d2299485b8aeb1dd62c9ca7e974f300a408cc1788bb18e6531446588cd20a6330c73f8cb1189e231c81894292a2249cc73c88bb298a3c9445c88b72522299485b8b69164e2bacc0290231dd653f4ba78c73189e231c45f8ddd1f9659449d392db14a22cfc61f9249251e4b3cb969743274139e673c92c90dae1b94918922ea643617c6d255e5998622e462788c71f3622fcaf2932117e237149d78c1b20be5a9c87e90ca9d9f531445b88b90d4e232c2c0854b1baa4c0c76795ad0bc21b5c3688e751cf253c48425753ade622ea6b3cd6711725bcc45d529d919a232c659929d2a222fc4ba98fae9acf230c9ab8f9b117e230c4638d6721fa488461e8c4f1f822da445d8ead2eb25d3c92b8da5119a5e2c45b97c917e255847158c73117a43fc5938b3d2b4e299c85b91652c2a453c9b2952b1d4217548b48ddb21d948866b388c3118e3e6c45f88bd0d42369414d8fd5116e129cb7a9085244211346e5829b1b4a2214a9988cd06520eaca0195b105824f7c9808d911ead372e6e58f2f269e175445d4d67918623147ea88b7118e0a6c6d288bb2f16636471e88cd20d20eacc4655a7ade622ea910cf9b117e1a846d28f1b2b615e9646397a5118554de7cd88bf11761a144628da5093a122cb81953724423cbc9a396f521095e96bd288cb1b4a569c6b39346ab4f5e9446590832b4e22e4bd288cb063a3e6c45f9587117622dc7138b69164e3ab453290b729fa5d3c92786a707ca30f446283e107ba369462791971ad635bcb8c8aeb18e635c475e8e9f1ace43b4c4e8f6906060bfc5f897f12ac238ac7448dd71e064f54bb78eb515b229446618ec526fd3a266d28c4f1ad635c475e97a51196561c1f28c3d1d5a2c9c7cd8b692b4e299485b924f29fa5d3c18e88bb116e359cc4e8f6917e2558471588bf1d1222e48cb98811c4e594459f91652f161a9c6398e9f298e58548a793652a56438cbd0947d180e61147a48cc32e55438ebd28cb318e636946278d6b1ae23af4465958707ca30f47568b271f362da4ad38a65216e493ca7e974f063a438c45d88b71ace62747b48bf12ac238aca888d6f2e3222fc74488b9232e62047139651167e4594a639615229e4d94a9594c11b32507cb7a978b118a3eb4353907b1fea39e4398849d210a301c73a93af2f125cb4a3e93a1308a3d246614ff39fe65fd480d537f980e4dfab28c8b90d4e4f349bb9650b1032334c4083ab04a60d9445e85d531ad561ebd288cb063a569c45c88bb2b0e57e445b8d6720ae22f4bc597a511960c7445d8f9b117e17541ca8d6f1ad623341d5825306ca366ca0c98d70472050409c9234abf33694afc9346ab0f232c1ca9587020636d278dd24d121252e2bd2d7a50536488478d8f0f11753c6e6d288c31e362304bd282a7054a48a46fc95a711720a6c46286db060a02047d8916315d63a247cd8b69117e5b1c6d98e79204a439c1d58df51c0247e42c0920312de2b649e8910b28f215746dc9342a3f33a24ad388c31e365e9415382a5053623149148da52ca60204b0e88b911821b6c18291631b6640941d283af075639e417a8aeb1f362da445f91452106380479c86a70d42299c45e8b3f216e3baca6d91f911765d3cc2a8e909bf3617419b91449c0338046fc5025af4a48a44618305204a0114733988ca2c7230c18288cd0756094c8b190811b6e46546c690169b67569c45c8da5118648a4b2997a5053623149108f9b117e36cc2c69203280a399cc4698c725a25f8c45d4db3ab4e230cbd2829b118a48a418288b91d125b1c9108db321ce0eac714947d1b5a5d1c14d88c5054a0a9c6d2969930aa22ea714cf9b117e569c46197a5054e0a9414d922928ba3c6c57588b91b4a38a485286a70d422b645338b3f2d3242dc77598052e3e47e4b788e909b67230cbd29229060a40940228e67311936b66d68db31ee937e66fc9120a45322ec4618c4f1ad635c475e97a5053630f46b78f9b16d23c6c5f895a715d6299485b93c51e0e48a47158eeb118a488460388b918e63a7c7448f0f2d8e4d5c6b388cd19626154a888ad91bb66014a9597332ad1376e9ab8d671bb15e96bd2912b11995e96ad388b91b4a230c9a397a526ae36944619347116e43b47ed95a711723a247cd88bf1bb64984ad8924d2b4222ec9e69650a4c33e6c45f8da5118643b47ed95a711724d1c45b8ddb094e421446292610dce5f3445d508f916e129c93090850dce5c32bd2c8b72f1622eabe6cfb72e19376e6b88d6f1f362da478d8bf12b4e2bac6d288c3268e299485b93c51e0e48a46278c07117231cc6b58ebd1d3e5afcba795eb24ca376c0d881af2f9a30f4c0093652a56)))) (q (q (ReplayFast.packedGroup 6 0x2cfc87750179186405c9ab88cca02f405c57588b918e6313c4638fd51ace3e6c5b488bf1b4a586c09c814121da4d1c7ed8a6527663bac85b9255240a0c74194833520d2232c658985f256a4c047389361118a30f44608bf121fa3c1c6ec8a652766231ca2b94fd16523edc8474dd9ae9e558471595111bb254ac9b2907b2eee5ba445d507bb002301caf55205a02e36947ea961b268e299485b88b91f3622fc45b86a721da0bfc1818aeb118e480c6b38b691c4e481483d88bb164e358cb7e91df07ba5fc49039023300a2b64a9b94b522a2557c9878a512889481e7cd8da51faa586c9a388c71ace358cb7e88c5202e481c90291c1068a32cc1a18cd318e643f46278b6914ca42dc5758eeb164e53f4ba78c3d047a2fc48a793652a56493cab18e2b2a2253049ab9544a38336947ea961b21da481c8e0827f3119358e7cd8b69202e36947ea961b268e299485b8aeb1dd62c9ca7e974f1176481c7408d631ace481445c88bf116e43b417f8303028204e463988c72406232c65890531f6e5f347cd88bf118e405c7ea920311763694b0d93471196481c74088b711723edcaca96bd19622da453290b715d63bac59394fd2e9e358c6b392051c4e1a9c8768fdb028204e46398c4f2f4a609422798cb263e2cfc79c8e11206245949ab988d180e3e7414097db04fe54f499e8e2b2a223764a959365259e5854ac4964d2ed243dc9b7918caf9b5f34b19967d118a30fcc038ad9180e3e741f183df14a25fc4b3f982f259e49147a1951128723a0445b8f9b117e232c7db95951faa480c353912f300e29446d29053196241ec62788c716d24bfc11d82bb2b5a2fc463085ff275e4d9499a973f2a563154a608e8d1cae49a49215439a38209fcc46533da67a30f2903cf9b16d2359c7ea961b1b4a4d1c532901715d63bac85b92e502824ad490394392e9e5e9409c930126c252141f78d9905ea617c462920520f622e471388bf116e1a9c8768303118e480c89588bb164e408cc028ad930aa54dca5a91512abe2944a3b930f25e144ae7ea81391b4a617c4628c731ace586c7388bf11f36405c9a38141180e30f48958b6914ca4ecc5758eeb24aa3c1c46390fd1e92330c6279561229e3ca49b2952b2e5550e659394fca2573f546d2961b18365f6cc464f43980e359c7a19069240a313c89594391986432a80bd6f311753f567ea88cd202e230a7eac8c71faa231487e8c3d189e3e6c5b49189066e0c7419488cb196222ec5938ead2de6230cc2a963f18e62944afc973b2cfe493ca7e974f2ac638aca888dd92a564d9460392cea313230c4638fd5118a43f461e8c4f1ace5e947cd8b69117e36948c4901720020ec41d283af11722baca10955718e65874b6a9701117640041d88aeb28423e6c45f84c514a260549aa973b1b4a31cc45c90172312231c7ea88c521fa30f46278d6716d24f44462839530a94f4656c93d107363bf472f8bf1035e3c1cafc8efeae0322dc53395e72e020c149a397c92ca642dc77588bb164e2fc417a94fd249e5d3cab18f291d415b568c48fd5118a5b54a7288bb072a6152b6acf9b117e5084aab91891faa23144638d672f4a2da46d288bb164e5b5445d9189072a397ab6ac8b714ce579ca0583052daa591cb0a95e1072a6152af0cad927a257847575421a0020ec445c8fd5118e359c6d29421116e299caf38081060a42dcb239701236e359cbd28f9b16d222fc6d288bb164e5b54b0a9165167e1a842ea930315b24f44af08eb6a36f2c9c80083b115d650845338eeb216e22dc1828da50102359caf388b9075e0e9480b9189118e3f5446290fd187a313cbd28f9b16d222fca7e924f2e9e558c71588bb236e31cc9a396532c3a2fc417a8ea0abc3232cb508a50ae0322dc1828da50102359c0d793472e02594a750d14f26ca54ac7508dd92bc24f1ca4091151fe639dc02296831e85508645d918920020ec445c8f9b117e1a9ca1083951cbf31cca629001076222e47cd88bf0d4e2bac8738e5f202e46244638fd5118a43f461e8c4f16d2369446598552c7e21a436d8ad914a24dd4ad6839b2e764d54c0a90f129122fc47838eff01020c14afc8fb12c8e46d48e48ea32c413bfe56c8cb114ca3bfcba795611c5654446ec952b26ca453c593967ea84322e480b88c71faa231487e8c3d189e359c7cd8b69284206bc45d8b271d5a3f049818c7329ca57e49e8839b14ca32c45f890b71e0e53f4ba795631e52453cbb24fd5989e231c6b38f9b16d222fc6d282ed05365bf44618c07119632c47ea88b714ca5d4caad88bb164e3ab4b7988b915d642dc7ce98d92b6238f486b987721da1a9ca7e924d20d25d3c9028f4731360f8c1ef9303035e2b64a7297f1300a60bcc649053110a2cfcb98901720fa330ca6d92412cbe4a12c64d8c911855d4e46198c91186405c6b396fd1196414c7cd8b6911863f545329753216e2bac775829b26420cd49028b2729fa5d3c60395151b4a22ecad8924d117222dc45f86a728424c0ca72982f21ae0f8c176987707be5fc456c8d6523b631cc7ce8d5f1ac632c46278cc32bca3864528907d24824bc491b9284b193405c4665515918636946b3829b26420cd490288bb2b6249347cd8b691faa2994ba990b715d63bac59394fd2e9e0bb46b291db30ee435cb7e88cb2a2a3e741ef83e320f6357c6b188bf1172) (q (ReplayFast.packedGroup 6 0x55e4b3c94e71c8e22ec75f96f311721574af996ea9c6b3afc4648081287547767cf88bf23ba230c4638f9f117e3dccc248e35245a22ec80b95fa9c6b232475f8c731c6a5b5c7cf88bf119e0eac46393cb21ce4f3c45c855d3092465c9bb91f32e4a4bf4ae788b701020c14b2997071d2e55fc4608bf111765dec7fa85bb202e589a8eec8cb209e231a9e5d51f118d38d67cf88bf209e231ab6bc8c71f3e22fc467951f1ee6612445d977b2b5e62329e7d3cf2a3e231a9e7cf9f117e3dccc2493cf11965b5c4614f9f9b4222eab77cda11175573e46388b93092573c25396ef1f3e38d49e54eab9d56368445d4dfb9bf63afa755cebf117a612445f88c911863aac45c91dd251a5e1446282ed313242844638e472bba59628eec8bd118622fc8ee88cf1ee661248648ebf117a22fc7b998491d5622e435088c9118660941768ef92142594cad150c9ad6a2312755cebf117e22f48ee88cf1192230cc128f7330923aac45b86a3098a432446282ed1bd2231c45e982523ba230c45f88cf1d564a34a7c90c9118a22dc72395dd1ec24d326f4d0a12b4553e675f88bf1192432446282ed119e3aac45b84c50d4653e426e8fa51bd252e2a7cc8c929f2476a864c8bf119e3dccc24953b21925e148ad50a191923f6c99790a123b5477646188cb23ba4d2c45c51dd9196230c8ee8ebf304a22f446788bf1192230c465984d072a1a847b991690aba5b3c9018139028243b48508f211f12231c46280ad2d3a22dca4c904b22da574c45d56cf9d7e233c46488cb072a5b3cad988c505da3e24043808b303d5b3e75f96cf2db63e228eeceb511993aae75f88bf11923dccc24808128765ad44625825b04a22eab5ad53b2d6a4f3c7f888cd245a0eacc465825919e3afc46188c9304a2314755808128753aaec1288c5187e2da4c268ad928f2294475598b123ba5d3caa492572dc2558c45b96071d7e22dcc1288c5118622fc46488bd2de622e43508dfb1e36231c22793b91f29581e75f88bf117a230cb0396f311724cc46399849118e313cbc59155119a38ac94e83ab2b1a615ac12c8bf117a609475f88c311920204a1d8ebf118622fc464830501025dec45e96f311721a84c268f7330923b547d8915b245a623487383ab1f0a233497f90b50aba4bf4bf3960f1c0a4bac73a860123de6062c12c8b72f0a554ebbd88c32de63dccc24915b2aa648b4c4690e707562334c12906eadc3613456c8a511d562da459396e0b09b61344628da7119654ec45f88bd1ee661244678ed5279e456c466922d311a0eac4614da7919e613445f88c3117623146d388b90b0222f43508f7330925dec9818ed52b5e456c6b290ab25fa5f9c7048e751bce389c7524d659d6a2332c26d84d1d7e232445b88c305da594a6afcebf1abe35946f1584d917e22f47b9984d119a4e3c98688c6a71f22e4b7988bab09b3afc464984d271e0204a1d88c2a71f4e3c45c96f311754e3e75f8a65117a22fc7b99849118e4e3c627989f187e2324c2682ed203229449239549119e2da498693b91186301c97983ab2be638f4bb7936931624774ba78f252a5a3bda792c8bf25e645546398b69309223045f88f071e4a497c71595eb30024d94b3e88bb2cea3a4c8bb567dacfa22eac4fc8c71d7e22fc464984d05da233cc4f88bd117e3dccc248dd31ba23734a2988c31d6a232ac4fc8c31d7e547c45e84a71ee661249c7989f0d462324b298da71172155c77395f32f965ec4850932eb09b2314c2688bf117a22e42c098491ee6612cada8e232ee622ea711c4d1099e514ac26c8bf119e23146d388c2b097230c46288c7119622fc4678da711725a7475a88cca03322fc45e88cf0d463dcc26290191172612c45e88bf0d4661342c38e22b09723146d388c29c473afc26288bd0d4623247b99849118e129c71188c3309656ac74b5265989e4994c1d92669d3732c44658c4f1d3654ac72b96632e5a49dc9134ebf9d7e22eac1ac8bf0d1a16047d253f3a02e31ccb8393f330693ffe80b8fff11a13d4680b8f50ae27405cb89502fa02e40ba773d0171dcd3c3680b8f0cafcf405cbf35331a02e4cc2979d01725e5599e80b966711a1514e80b9452a2af405c8ab5607a02e581ac24d0173091595e80b9656a2ef405c8bb51c3a02e470a711d0171c453e5e80b8f96a9bf405ca6f569da02e5a72983d017260d413e80b904ea773405c9dc514da02e4532a73d01729cd38ce80b8e329e47405c7915499a02e5262a32d01728c9432680b90c89b63405c6d8589fa02e627ab3cd0172cf1489680b9224a53f405c94f5857a02e615a8a4d01722913fc680b8ff0add7405cb755785a02e5e12c26d0173099574e80b95d29e33405c78c56b5a02e5ad2ad9d0172b6556d680b95b4ac1f405cb075579a02e55e2946d01725194f3e80b93cea157405c8554f95a02e3e527cfd0171f3d3eae80b8faa9f4b405c7d255dda02e577297ed01725f9395680b8e54a0df405c837577ba02e5deaadcd017105a234276ad0171da9391e80b8e469ee7405c7b9551fa02e547a8f0d01723c154ee80b953a9d27405c749515ba02e456a9bcd01726f1608680b9820ad2f405cb4b4ffba02e3fea7a6cf4d202f405c4645539805200b4a9c4e9b989e3a6a90dd21b11693a6e74d95b926c9395e72b93ed28be4b0280bd017119d5f46be888c6a1df) (ReplayFast.packedGroup 6 0x465c45c86a716d23c8c65888cb301654d4a198bf11ce60e6478398452a72536ca3e827b1836301c92f95eb238622eaaf5cb3f2d7e5d3caf588bb164e38ccc148cc5275e49946698cd5275a52dc84c880920f23622980c8cd1c6622ea926c8c91d7e233c6af8e3d22324b9462788c705da594c6d088bf2d2e5bbc8cb96f311721a9c92693011cfe54d44668ebd11923afc4668f511cfe493456c88cf117e465cb7988b90d4e3c8c4658e8731264bcc07f905d1d96603cc028bf1297e4a7c45d858d202e5e7ac02cc732de62bac5329735300a3bacb99964927662da4c6d98232ac62cfc79188cb117e23348278c3f232e22e43539503229e49bcbd993652f4e40c4bca983914a13af675e8e2b1f3e42847ff4e2b919a3d4453296f315d65cd49d988bf232e2da479188cb11725afcc6d974f1c5622ec749941522ee405ca7b5177a2ee4b0c5284e2b98e63c8c46588cd209e30fcab18e2b24de4d9460392ce9abf231cb778da1117e3c8c4658d5f117544666d096ef223222ec4648ebf119a0a648ec8e81117e465cb7988b90d4e3c8c4658fb72b2a42149bc982121da231c7ed8e33260e3ffcb9e5085917e3c8c4658d5f118d5cf6b9e90849abf3d347499148a233233c19583ab31195bbe4678f231196478446683ab245a62326d0cda111753c8e4678f23119a0eac18b988c9e473c8cb7788be9e4722ec79188c522323afc46482ed119e3e2471e8d5f25ca60dcc2282812005446675f88c91e4623144678087011644648418f2131b13c8e7a696f31172233c1ca91970d4e3c8c91692fd2fce3c648cb96f311721634b8688c69e333c6480388c731965c32791cf4d1e46231ac65d8cb22ad5bceb7988ba9fff231c7a8849d1ffe4214abc8faaae7b5cf4acc4e979d56232475f8e97196238d446783050102231c8cb88bb164e3ab47e096f3298a36847a68e931f2e5c4c45c8b6914a25ceca7e974f250650ec7c796532e0e4894b7488c5187a55fc17a8bf11c665674b5a95532b9a55844668cc52ab639541d5946b2cae623456c95471e1a360cc119104a507465cb7988b9119e3a4c7a68da125064524983922d119a0eacc464e979d7e232471a83050102231c74b88c5209e3ad44665157918e455c3538f512a3e113c79c980d203a1f5c3ec97929c6b231c8cb88bb2de63d3445c86a71c6a23147d6902f2606134483796a5119940be4648c731d7e22ec6d08b69164e3ab44678e35118e2314a8f902f29fa5d3cbbd970321fa30f4b7988b91f825c4ca628cb311960c140408c4f232e2b64aa98f0d167e4594b4395631c565c1c7d891dd253a2fc4ae6949b229e5cc4ac4965f27e5477675f97071d6a4772837d06f1e4538d64648ebf060a020474b519791763aac4648ebf119e465c71a88cd06560cb445b946b198a6354b798aeb243622e49e088cb1d26299c9d98a512af662c492a9713298a32c491683050102502c463943b1f1e594cb749225118a30f4abf82f52b9a36c48e191452e6643bcb248d832ac6441693380812ca6587488290990f0245fcbf64e359e9a465c91688b71c6a231a9e0c8c711763d344679197062e233491688b71c6b3c8c71a88c4a32f232475f8c73119e299c9d998d514a255ecc589255116e0204a0588bb164e5bcc6d0971329fa22e45758b6924365d3c8cb943b2e0e231461e8bf127826234ab0914f07563fbcbe8926ead5b31cc65896ad1fde544446588c724ce334c66a956b296e4e04ac492491d35465e4648ebf1d563ad466188cd31aa2944abd8a67276662c459394fd117636845b4974f2de62bac90d88b924aa5c4c7a688b7060a0204a05943b1f1e5c1c8cb88c5187a4a345f895612782389c4638e331e4632cca569266b1ab233c75f88c9116e0c140408e9731aa232cae58ebf0996132446297e128ca3fec4638eb521a22332a32cebf118a136426584c928ca5dec45d50d1a0de3c8c45d55cb9d56572c86888b70422087445c983531aa3afc46288cb072a56ccb2980af016205cc9018fa50d0e22eac6acebf119222dc18280811f2e22eaae5d5cb118a232475f88b705da594aae5cebf11923aac45b80812b96233cc6a917300de3fdc0569652a2e73afc46683ab2b3a2484aa39172b1ab23247558ebf116e572c4668081119e0c147c796532a6a63546d580ad289e01bc8a255cbab96232c82788c6ab97232475f8eab11765bcc45c88b70102572c5938fc12e2636845b48ead14ce42dca7e974f25664c9c467977b0d0e3d34af39719060a231c7cb951f1ea23c8c65995af25fa5f9ca1d96532c3a5c1c8cb930f28da30f417a8bf13032558459f9165311a0ebc9289678a64f3ad446652b39d7e232445b88c505da594a933d6ad24cd47766618bf1229e499ab3cc3ab1986499c60392cea4cf31cc7f797d124cd3e7e4648f9f245a59e48ee88c5119e230c9598299053a4b9499352b3919e59e47cf922d23ba2314c6ccebf072a45ccc6c90ed04fe4accc1b4f9f9d7e59e48ee88c51f3e22fc46798491ee63fc494698d911765bcc46188b91c7a44648cb8e271d6a3a627b9cf9f23ba232475f88c505da22fc7b9984911765bcc46188b91c6a22dc46384a7266a18143038dcf229a4284adc95f32af24a828a6d6f3117222fc7b99283229959e64648ebf1196477446282ed1f3e22fc46190a1309238d446388b7094e))) (q (ReplayFast.packedGroup 4 0x5d3ca6f92573046558c45d8f0f286e499a755ceab11923afcb2988c51d2e29944678da11ad235ac9b895e72de62bac9389666aca722ec75588c91d7e0bb4b298e3d118e3684af38e831e46232cb7988b9298a50d4353940f119a47847198f51260e4a34765844f09a25bd470890172f19503ea0788cf07563d4aa07c8c91d7e233c6d0808b281d36866d088bf1e46232c92688c5282a413c46354159b42493445d9415118a3c8c6af965715b251e45b488cb298a1b6cb798aeb2a76233c7a69785117222fcc10937930c2465caa998db2d7e5d3cab18c3d19623314a5b8f231b42493445d9415118a357cb2b8ad928f22da446594c50db65bcc575953b119e3d34bc288b9117e60849bc9861232e554cc6d96bf2e9e558c61e8e9714ca331459f96a114a2540459396aca96f52dc9334f4d917e3d3479188cb2a7645244634d5f9e46233c465922d23c223341d5988ca82b3c8c46788cb282a48b48f088cd07566232a0acf23118a22fc8cb88cb2cae5e1474b96a12aa62944a0a524d9b4222fcb7988b9249a357cb4b96ef1e46232c45d94c51d261a142a58dd5102a4b52926c8c71b4222fc79188cb249a37ec98088c91d5631cc75f82ed119e49347c4961d1bf64cbc7798e3d22324b9483e965314ca5bcc5759735278a231cb778da1117e) (q (ReplayFast.packedGroup 1 0x50d445d5653918e594c462951f187a233c6d098951d063c8c65888cb2de62bac74b904f14ca233466297351dd60eac9e28eab2e6649c4c468b69245a) (ReplayFast.packedGroup 0 0x8c32ca6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004004000000000000000000004000000004004000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004004000000000000000000004000000004004000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004004000000000000000000004000000004004000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 74, 86, 122, 206, 218, 234] 0x40004004000000000000000000004000000004004000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
