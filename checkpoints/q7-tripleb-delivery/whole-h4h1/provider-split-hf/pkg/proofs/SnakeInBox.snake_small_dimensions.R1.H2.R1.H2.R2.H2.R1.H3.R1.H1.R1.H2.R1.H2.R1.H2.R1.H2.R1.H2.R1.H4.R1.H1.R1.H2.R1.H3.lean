import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c629451883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10ae0e264)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f6774ec)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xbcd722e2)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf25dd256)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15e6b5568)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be35c678c7)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11562326a)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x128820)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14d69328a)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13365f4bc)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 40 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 37 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec4f89b)) (leaf 0x1111a5)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x110619268)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xdfdb836e)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x146685508)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc4581300)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12be50278)) (leaf 0x1f63bc768eb))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12e8ac)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x114197) (leaf 0x1656c3298)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x11a804)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11c63126e)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1566a5290)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x123816)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1386694d0)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x105603262)) (leaf 0x1e234467851)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(bitC h 10 1 3 (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613424)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xdd5b324a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x142e7e284)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13b8c6)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x12d82a)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc296)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3cc738e3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11862926c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe75c738c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x14785e)) (leaf 0x3ec3f87c0f71cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x122814)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13666527e)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x17e2844f897) (leaf 0x173ee02a0)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 41 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13583a)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x149e8c288)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc7d8830e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12fe5827a)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfcdf23e2)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb29a)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb7d68236)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x139842)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee5d53a8)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15aeae292)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x124818)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13b66f4dc)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x1328b4)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10c611266)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x141e7c284)) (leaf 0x1ee3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11d88a)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125e44274)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14b8e6)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x116e2626c)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe65c5388)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14f69728c)) (leaf 0x1ee3cc6b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xcdd94242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 29 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc578a7)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11161b268)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x148e8a288)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xc658523e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12de54278)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xfbdf025c)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x14d86a)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb5d64234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e635270)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xecdd2254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149862)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a66d4d8)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x106e06262)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ca2d452825) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615428)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdedb624c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x145683286)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc2d7e23c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x129e4c276)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf85e925a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11a62d26e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1298a2)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e)) (leaf 0x2023e47b8b9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd1d9c244)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1376674cc)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x103e00260)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x1be27c4d81f) (leaf 0x1776e72a2)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 79 [77, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11462126a)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe3dc024e)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14c69128a)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xc9d8c240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13e84c)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x16bed029c)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb9d6c236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12263d272)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf05d9256)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15d6b3294)) (leaf 0x2023fc7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xd8daa248)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13de74282)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x109e0c264)) (leaf 0x3d06c0d51a43104a054)) (.fork (.fork (leaf 0x1422744c821) (leaf 0x184f022aa)) (leaf 0xa213c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x20238440861)) (.fork (leaf 0x1c629c51883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x133836)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x1428d4)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbdd742e6)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125643274)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x12c8a8)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac668cb)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13683c)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe5dc4250)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14685c)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x121892)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x1005f93f0)) (leaf 0x19e32c4784f)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da394568a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x110e1a268)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xe05b9370)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1448d8)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11f80e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12ce52278)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfb5ef25c)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x165ec4298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb4d62234)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1388c0)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12a824)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1576a7290)) (leaf 0x1fe3ec798eb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd45a1246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x105e04406)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10de14426)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12681c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1438d6)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11e80c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x128e4a276)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf75e725a)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd296)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb0d5a2b2)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13783e)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x10e18d) (leaf 0x152e9e28e)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd0d9a244)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x136e664ca)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x1035ff260)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1be2844f81f) (leaf 0x176ee62a2)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 46 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 38 4 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 79 [80, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc5a8b3)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2026a)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1458da)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x120810)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x130e5a27a)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12f8ae)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x14e86c)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb8d6a236)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12163b272)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12b826)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14a864)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd7da8248)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13be704de)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10960b264)) (leaf 0x1aa34c62895)) (.fork (.fork (leaf 0x14227c48821) (leaf 0x15587a)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10ce12422)) (leaf 0x1ee37c6b897))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xdcdb224a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x14267d284)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xbfd782ee)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x126e46274)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xf55e3258)) (leaf 0x38c3986b0c818e30843046)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1616bb296)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11762744c)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15069928c)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xced96242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x134e624c2)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd260)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x14227c4d81f) (leaf 0x172ede2a0)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 29 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 79 [80, 77, 15] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec578ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x111e1c268)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x12789e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14968b288)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc758723e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13d8ca)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xfc5f13e0)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb6d66234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x11f637270)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xeddd4254)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x11318f) (leaf 0x159eac292)) (leaf 0x1f63cc7587b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd5da4346)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13ae6e4da)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10760740c)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0x1822844f89d) (leaf 0x154878)) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(bitC h 6 1 3 (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3545a895)) (.fork (leaf 0x10e1a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1348b8)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdf5b736c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x20220438841) (leaf 0x145e84506)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc357f2fc)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13c848)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xf95eb25a)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2298)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11b62f26e)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe9dcc252)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x148860)) (leaf 0x2023e4748b9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd259d338)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x137e684ce)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x131832)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x13e25c4781f) (leaf 0x152874)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba354668c5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x114e2226a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe45c124e)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xcad8e240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x132e5e27c)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x16ced229c)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbbd702de)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12363f272)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf15db256)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd9dac248)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13ee76282)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054)) (.fork (.fork (leaf 0x1c22844e821) (leaf 0x185703604)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨⟨(up h 80 [78, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xf61cc2d853)) (.fork (leaf 0x15629c51883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x142854)) (leaf 0x1ea3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbd5732e4)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x124e42274)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c828)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668cb)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x115623444)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1288a0)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14d693524)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x121812)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xffdf83ee)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d4568a5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x110619430)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe05b924c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x144858)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc4d82302)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12c651278)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xfadee25c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1656c3584)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb4561234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x138840)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xeb5cf252)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x156ea6290)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x123896)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x140850)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04262)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10de14266)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdd5b3364)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x142e7e4fa)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x128649276)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12d8aa)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63cc758e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x118e2a26c)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1478de)) (leaf 0x1101f7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x122894)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e6627e)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe3fa)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x17e2844f88f) (leaf 0x151872)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a8b3)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11361f26a)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19226444809) (leaf 0x149e8c516)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc8589310)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13065927a)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12f82e)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x1696cb594)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb8569236)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1398c2)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15b6af292)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x124898)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13be70280)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x108e0a264)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x14227c4c821) (leaf 0x181efc2a8)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 80 [79, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10ce12266)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdc5b1360)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x141e7c4f6)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbf57723a)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126645274)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf4de2258)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x160eba296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11762726c)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14fe9828c)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1508f0)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec568ab)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11161b434)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148e8a512)) (leaf 0x1ea3cc5a875)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xc6d8623e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13d84a)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xfbdf03de)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb6565234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11ee36270)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xed5d3254)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x10d18f) (leaf 0x1498e2)) (leaf 0x1f63cc758bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e280)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x107607262)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6)) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3544e895)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x134838)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdf5b724c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x145e84286)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc357f23c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12a64d276)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf8dea25a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb255d2b8)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11ae2e26e)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1546a128e)) (leaf 0x2023e4748d9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xd1d9c336)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x137e6827e)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x103e003fe)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x17e27c4b88f) (leaf 0x1776e75cc)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 46 7 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63cc5d8b3)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114621440)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe3dc037e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14c691520)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xca58d240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e8cc)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122e3e272)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf0dda256)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x15deb4294)) (leaf 0x2023fc7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd95ab248)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13e675282)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3484a054)) (.fork (.fork (leaf 0x1822844e821) (leaf 0x1857032aa)) (leaf 0xf61ac2d84b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1338b6)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x14167b284)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11d80a)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643484)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xf3de0258)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x14b866)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac678cb)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1368bc)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe65c5250)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1468dc)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xcd593242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x130830)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3945a8a5)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x110e1a432)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x148689288)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11f88e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12d653278)) (leaf 0x1de3ac7186b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xfb5ef3dc)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x165ec4586)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb5563234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11de34270)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12a8a4)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd4da2246)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13a66d280)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x106605262)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x3785009f1342584701e) (leaf 0x1538f6)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b452825) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10e615266)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12689c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x144e82286)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12964b276)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xf7de825a)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1378be)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x129822)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x11218d) (leaf 0x15369f28e)) (leaf 0x2023e47b8d9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd159b244)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x13766727e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1035ff3fc)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b8b3)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x113e2043e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14be9028a)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x120890)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13165b27a)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x14e8ec)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x121e3c272)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12b8a6)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14a8e4)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd85a9248)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1418d2)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x10960b414)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x1c22844f821) (leaf 0x1558fa)) (leaf 0xee19c2b847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10d613266)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xdcdb2362)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x14267d4f8)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc05792f0)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b846)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xf5de4258)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x1616bb574)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac728e3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x150e9a28c)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcf597242)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13f84e)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1025fd3f8)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x14227c4b88f) (leaf 0x1736df2a0)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 41 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 79 [80, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x111e1c436)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14968b514)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc758730c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12f65727a)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfcdf225c)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x168eca592)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11b806)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11fe38270)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d5254)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15a6ad292)) (leaf 0x1f63ac5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13b66f280)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x132834)) (leaf 0x1e635469853)) (.fork (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩,⟨⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x10f1a5) (leaf 0x63e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10fe18268)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdfdb824c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x146685286)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xc3d802fe)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13c8c8)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12e82c)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x164ec2582)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb355f2bc)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11be3026e)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1488e0)) (leaf 0x1fa3ec798eb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd2d9e33a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13866927e)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1318b2)) (leaf 0x1c234467851)) (.fork (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3946a8c5)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x114e22442)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe45c1380)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xcb58f240)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13365f27c)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1ba2744d81d) (leaf 0x14f86e)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a844)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf1ddc256)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15e6b5294)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12581a)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13f677282)) (leaf 0x1ee3d4798e3))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094)) (.fork (.fork (leaf 0x15629451883) (leaf 0x15687c)) (leaf 0xba16c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 37 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e326e5c5111b89372629f85430f55371e335866d1a0137162ec85d31a09370e1e287869b7f18646df4dc183fe080467f4dbf8c3a34126dec3c70f0d36ee3c882f500c205826dcc391071a1e1c04b8db7815a02bc6814db58aee1a3c33c4db38bca17a46804db18f2e17dc67085fa9b5f07cc0f88cfe9b5b01540474dab83be07846814da9981e307a6aacd5514f9369e6aa8a7a9b4b355453c4da39aaa29da6d0cd5514e9349e693898e9b3f349c4c64d9d9a4e262a6cdcd271311366669389869a6734cc4c04d979a6625fa6cacd3312f9364e699897a9b2334cc4bc4d259a4a258a6c7cd2512c13636692895e9b1734944ae4d899a4a256a6c3cd4912a5361669888fa9b0734c447c4d819a6223da6bfcd3111e935f669e88d89a6f34dc4644d7b9a6e231a69ccd39117534b669c88b89a8722ac6a18d2d113935e66a188989aef1e142c64d758f0a10d26b9c785086535c63c0841a9adf1e141b44d6d8f020d4a6b5c22f0f3135a60cb857f0f35359e3ce87431acb16243454d638f12019c6b0c249013d357e3c684991032125a6aec1fb19fd356e24d840f08fd356605187889aaf2a3c2c58a909aab29c46868a729aa7259420b89669aa304bc3c64d4f8f12027c61a80a49a9b19bc3388d009a9723444698d29871e1e3a691c39d00d61e42692c9571a162562699c97512ee34be697842d085e1e44076879c9a5f1e3407480eb0f2210c43ce4d2b92ca1f844b34d279306344c4c24d35876e1e4a6a3c943128224543ed89169a8324ac04d892c9a93352449e892b125a34ec6a48d3f1a6224f46a088eb11f624346a48d311a7a24f46a0893f1246249448a8917121223e46a388e89a7723fc3ec89009a8324b449588e10fa2238a6a4cd491a8234c447e8d3f11de34ec46f8d37119e34d46938d2b1a5e34cc6928d23183a306c42f4d239a4621b2692cd2510f534ce69988849a5f34bc4494d2b9a56228a693cd27116534d669a88c09a8334c469f8d3d1a6e34e4488891311fe240447d88eb11da238447188db119222ec6a08d2d1a52226c44e8897111632544444d4191562294453809d1a8135266988d3f1a7a249c4948915122e351448688fb11da351e46c88d10f96234a6a2c917122a23fc3eb89009a87350c4438d071111350e694888a9a830f5c3c44d3191e234444794d3f9a7a34ec46e4d3d9a7a34fc6988d2d1a5222b445788a71136227444b888b1926222269fcd39117934f669b88ca9a7734ec69c8d35117d34ee69b88cc9a7322d468788b69a6f230c68488c49a6b349c69888b09a4f34ac69388a09a5734bc69588909a5f34cc69788829a6734cc69a8c1b1832217269acd2310d534ce69288789a63349c696889e9a4f34ac693888e9a5734bc69588809a5f34bc6988c19182e216a698cd2310d134be69288769a5b349c694888c9a4f34ac693887e9a5734ac6968c17182a2162696cd2310cd34ae69288749a53349c43e8d291a56304c60888549a57348c4314d299a4a21c2693cd271a52305460988569a53348c4324d2790e634963c1886e9a471dfc4304d21801220440054d1f8012203c0054d1d801220340054d1b8012202c0054d19801220140054d1780121fbc0054d15800a1eec0034d13800a1ee40034d11800a1edc0034d0f800a1ed40034d0d80021ecc0014d0b80021ec40014d0980021ebc0014d0780021eb40014d058f0a1e043d34d038f061dfc3d24d018f021e143d14cff8efe1e0c3d04cfd8ef6002a67dc779001533e63ba800a99ef1d740054cf58eb6002a679c759001533c63ab800a99df1bf40054ced8df6002a675c64d001533a6325800a99cf166c0034ce58b32001a671c597000d33862ca800699bf164c0034cdd8b22001a66dc56f000533662b6800299af15ac0014cd58ace002a669c565001533462268006999f112c0034ccd8892001a665c447000d33262228006998f110c0034cc58882001a661c43f000d330621e8006997f10ec0034cbd880a000a65dc403000532e62008002996f0ffc0014cb5875a001a659c3ab000d32c61d48006995f0e9c0034cad874a001a655c3a3000d32a61bf8002994f0dec0034ca586f2001a651c377000d32861ba8006993f0dcc0034c9d86e2001a64dc36f000d326619e8002992f0cec0014c958672000a649c3370005324600383350009323e00383330009323600383310009322e003832f00093226003832d0009321e003832b0009321600183290001320e0018327000132060018325000131fe0018323000131f60018321000131ee001831f000131e6004831d001531de004831b001531d60048319001531ce0048317001531c6188800898df0c140044c6d86060022635c2d9001131a616b800898cf06ac0024c6583520012631c1a7000931860c3800898bf06140044c5d81f2001262dc0f70009316607a800498af03cc0024c5581e20012629c0ef000931460668000989f032c0004c4d80f20012625c0770009312603a8004988f01cc0024c4580e20012621c06f000931060368004987f013c0024c3d809a001261dc04b000930e60248004986f011c0024c35808a0012619c043000930c6002801d000d30be002801b000d30b60028019000d30ae0028017000d30a60028015000d309e0028013000d309600080110005308e000800f00053086000800d0005) (q (ReplayFast.packedGroup 6 0x78c5724f0d9436143c50e4f0b9646187c5924c658f2a072c63281cc9e1312c40a88d051e0f34546814f0594ae34fc52a4f03945228ac50d8a1d141e1fb45034f0195c6176c5724eff8c4a1eaa77ec5010f213bee3cf86a70d521c4277cc5590a453bde37a82cb0f393bd607382869de71e540e987bf039d3bc60c987969ddf1e4417d805f1d8d3bb63c881651d8e0a1c6228e769cf339e41b287889dd71b347594ee98f1e1e7c38a84f709d13b9e09b878c9dcb1c8438e87aa9dc71e6c393872b0f2e064c1394ee18de239ec35c4edf8c36185c3d54edd8f36063c14882769db71e1c04b87bf0125350e17d8ec69bb31e441cd8dd89b0f0b3408082b29a83169c1a285b89a8b115422e8d009a631dc41aa4d3f8f2634fc0c1855d0f1934fe2b087889a7b11b42378d009a930a0c3ce4e9185a63a426c1cd07067d361623484611a0134963ca859f0d961702699c78f09da209c2744d27881a1392695c7891ab21f3c0544ed79dae34ac6938d331b1e25cc6928d851b06352469e8d3f1a62254c4a0895511fe35146a0890111fe250c4a088d111a6022c1de87869a8323644768d41120223fc4a1894111c2238c04c83cb0f11350647d88e911f2243c4918d411271360e6c189091b0e351c48f4d859b0e351c6c28923127635244aa4d2b9d92267276bc9b1135e3b5c4cf8d2b13413b5e6c7896f1b2e367c69ccec91335363e6c78d391a6e24ec76b8d85124934e64a88d37126a24ac496894f12861f744a04d379dae248448f8d451db336044824ed79b02360c4854d819b023b5c76c8d371a723b546a14ed99a96235a76bcec111cd3b5676a8789114a0d944534ed5914a39e44534ed394c6345c5324ed1953a345454f4ecf95563b3c5558aad03721e62767c7950b462ab274ace950f122d4c1258b509d2b2d443238b529d9b3b3474a879b176e1b745da4ecd8f2a3b3474a879b176a1b7c5db4ecd8f162ed41608bb69d2b2ed47358bb69c1b38345ef8e8717b938363cd8e0d17be3a545ee4e0d9c1a1e7a6becbff1a3e3002765cc071a4230226c2cd83121e36147608d3f11d5360e6c18ecb1a9635f2765cec111d1352e468878f11a6352c6ef87869d9326443c984711325355e5488d570f3a06945474ec782c21e42762c78f0e4a3b0e20a84e49b9b1e340a080351b993b064708d2311c53afe56e8aef15e22b8c5728ad70ffa2b3a75ec78d025e314c0994ebb9a0a34446814eb98f3e1c9426287169d6f18d431887aa9d6b1e3c20a878f0e4a15142754eb38d82211c35d4eb189d61e3a757c5ed070a0e02756c3d11b853aae21c86490b1d3aa62ed87949d4f39ec2e34ca78f1a124c6608ca71a093a963cd867b107e19f2751ce9f0a2637ea750c4e30f1d33063c68e691982124a74fc5150a32371274ec1e703ca340a74dcb23164a38ec31687969d331e7c38788490e2d35760fb8d5c9d2f059c3c84e9585d63a1c3cd4e938f3e1d0c332870e9d23068c13f4e8f8cba197c6804e8d88f61e2a745c59f0f3208b43ca4e8988b61e4a743c7330f1d3a161f58d049d0736dc01480909d0314d429985390f0e1e2c01680909cff00b43c54e7d81ca058273dc5a90b56340273cc36700821e3273bc2910526340a73ac78907ca32ac1f04e738bee1e5a738c6770f3539be5cc8693173539b6314862f1a0939ae15f86d50f2937d606a8df49cd312443c64e678f360a4c06a82769ccb1e6c14980d504f1398e3ce819d0522398614487e30505397e689829301aa052c07d4e5d833a08541074e5b87f60ff43d54e59897a12ec3d54e578f26114c26c85249cab1d0c3a3879d1bba1e42729cbe506022f9a725c7930a76392a706cbdd17be383439487969ca31e4c2aa84d70a51393e29d85249c9b169433786ba9c971e4c22783b10ab23812724cdff0e1d391e4e689e29c8b029c3c44e438bfa1e5a720c2430f31380e39d8e029c7f1e346fe87e31b99387e6fd85ba997f1e443c58cbf1c3e142271ecbc91a362f2a71dcb2304222c9271ccb9917361a5434b8d049c6f02a43c44e358e761d046fd4e338f121f340514e318f321ffc1124d2380d2348c3c44e2f95fe2c42716c4510de2167c7094e2b96ba34645af4e298de21b12712cbe91c49389e0fc87989a3b34745f94e259a3a2fc2711c73d0e6e1eaa710c1990afa1e6a663c78b08f6331c23c4e1f999a332423b4e1d88b21dac3604cbf997e1e2a70dc3af070138662088d049c2f131c2034e158de21af2709c6bf10a61af2708c49d09421eaa707cb99052a2e6a706cbdd05de2f7a705c5d11032173a68ecbed1a3a2fba65fccbf198211da704c4db09b234026ffc5f31bfd381e3b2877c9c0b149c41d852c9c071d043d54e0188a21e4c29d855907621dbc2934dff8be234026fec1390f1932c66588cc91a0937ee2ea85d70f5537e62c5879c9bef08943cc4df584ee1fcc13c4df381ce0b2409d4df18b92210c2e34def8af21c8c33b4ded8f261dac22c852a9acf1e746e38d669bd70a143fb82869bd31b4c2288de78de237962cf86bc9bc706c40d68cfe9bc334146e285830b9d377e02c83910f2d315e3cd827304f6315c1488d029bbb1e3407382c91aa1376e3c58349093e12026ecc7910e8e14026ebcd0b099e102c2034dd581ce09fa6e9c79f099e1c9c3884dd1896a12ec6df4dcf8f1a10a42484dcd8266) (ReplayFast.packedGroup 6 0x2e12820cb73170540fe5a08d2ca07b2c84599503b963e2cca81ccb21166140de58f8b30a06b2bfc589503396022c42818cadf15e540be5708af2a05b2b8457a502b9b162b2a6aaca411aa940a65218d54a04f28645165025942e28b2811ca19145d40864f58a00a03f27b45014ed79dae276a80eced713b136064988d989b1f363c6c089069b1f240c48e4da997ee36a26c6cbf51b51365e5fb8bfa9b3f2fd45fd501ba036270a69cd01b13813b5e80d8ed71389366e6cd89a8a037406c69c8d9f1b2e36346c78970a037366c4d650199b3626aa6d4cbf91b5134765f58d1c9c1b2f6c706501797b2383278fcbd71e3d40565ea8f1e9c7b2ecc71e5013976238f276acbaf1da93a565d68ed49af32eac6bc4d2d969e34b26bdcb4d1af538ae5a58e2b1d2a2d5a715ce2b16c53c165688d579d9e2af26c5ca8d1b15364e5458d929b2b2a246ca4ed1950a3672767cda11d9e3b445418d5715253b467688aa09d9f3b3c5574d5594a635526d3ca511b4d36965278da49da7292c6d14da1a02236847698a491e0a2962769ced314cd4046519900f943e4036504900b93e640264f09007939636264db8d919d92268a6ccc9471d813b267668ec91b3236444b489451b113b2676489949d9b24bc6bec903123135fe44b8d7e9d9722546bf4da99b523b2c6be8c049d973b2c6064da99b523b346be8c029d9b3b2c6054e3d9c7a2f1c7668bbc9c7b38f45e84ed59daa2f147668bba9dab38f45e74d799af22f0c7668bb89af338f45e64d2d9a5a3a545ad4d2d9c562d9a6bdcd7b1d2a2d626bdce2b16c9352e6a58e9516a9352e7158b609b17362c6a58d571535352e7688aa89b173b3c55b4d939b26362c6ab8a989b173b445534d939d9e2ad26cacd951b26355c54b4d939da22a926cacecf156536766ce8d951aae2a526caced1154536767678ab09aab35546ce8f0514c136767698a6e9b4f369c6ce8f0514bd36767698a6c9b4b36946ce8f0514b936767698a6a9b47368c6ce8f0514b536767698a689b37366c6ce8d8d12da36526cdcec913313b067608d9b1b26362c4b54ec19d92265a6bfcd7f1d82352c6bd8d2d1af23b52802c4190f1d400e1a68f1d0f0d4006133879d04b619643cd4d6b968e35ac5a24d778c8e092c3c44eab8f2a1e1c0168091011e07243e38e9c9ae734bc34481a51ae63aac6bb4eff96462c9474d8efe9e2708ac7894fff83fa1e627fecd1f0ebe1dda7fdc1e90f313fe63698de49de31c943cd872b0e4e3bc413d4ff79a16095406980ce9dc71c947714eaf9a123aba7facd09075e3aba6fac79b052637d2703cd211c0d3fce6848e1a9fe31d0c3ce87470e9237543c84d5b9ab61e2a7f7c7870786206c6de4fed8f1e13b440e84ea9fd7344c14980dd027a035407d4e339c663912702ce050f253fa6249878c9fcf09fc3ce4fe58a121e427f1c5050f213f86274878e9fbf139c3c74fdd8a0e1e427edc5030f21345e68b85689fb312543c64fd7892e1e327eac4810f153f4e68685709fa319e43cd4fcf8d1a1e727e6c68b0f393f2e68f83129f93024c3c34fc787821e1a7e2c3c30f0d3f0e29487929f8314943c94fbf8bf21e5a6bacd2f1ae93ef66918785073d3eee2fd87969f73343c1be4fb79a32193a7dac5c10f293ece2df87949f6309cc3cd4faf9a16033a7d6cd1904993eae04b87869f53023c3c34fa781221e1a7d2c0950f0d3e8e0e587949f43341c00f4f9f826a1e327cec1c90f293e6e13d879a9f3309c43cd4f9784ee1e6a7cac2750f353e4e140879c9f230a243ce4f8f850e1e727c6c2850f393e2e098878c9f1304743c54f87822e1e2a7c2cd0f00a13e0e089878a9f0304643c54f7f82361e2a7becd0b080d3dee0b187909ef3345c0c44f7782ca1e427bac1d10f293dce0e687949ee319f43cd4f6f88fa1e2a7b6c47f0f153dae2db87949ed311e43c54f678cfe1e6a7b2c5b90f293d8e68f87769ec316f43ca4f5f8e261e7a7aec7170f3d3d6e690877c9eb31c3c3cf4f578a561e4a7aac4e50f1d3d4e33a879a9ea31c643cf4f4f8e2a1e7a7a6c7110f3d3d2e05087889e93027c3c44f479a120e027a2c3e70f113d0e1f187889e8314b43c94f3d8a4e1e4a79fc5230f253b6669083149a770a5c14d87a89e3b00c4017879506a21e2a6c6cd8d1e3a252c4a689431282351c69d8f1d1296351c4a08943129a0fc4496893112363b6447f8d35120134ee3c380b5125624c448d8ed911fe240469bc0850f313c7678e8d37125a24ac69d8d3712563cfc78e8f3d1db224744818d7f1d82352c6bd8d2d1daa35e444a87c1112d3cfe69b892b1e3a1e1c48b891b1e7a3b6269dc915123634ec76c4f3d91fe01fc4804f3b8f26149441685289caf1e4c29d8e569e7304543c54e998f3e1d1426b8e989e6f1e7417d879d01ce3a4279ac089010e33fa799c7870a6a0e346e14f31846637da797c78d021203846a84f2d8f1205f401c809e9e57271c25189c89bdf37bc3cd4df384b233fa61fcc3f187237ca794c0a50f113c9e311862b0f553c9661e8d029e471bac790c6c1108a1ae276aced5115134de69b89349c1b38345f14f1f9c1a2f8278ecd37126d352e6a588d49d833b044724f1b820a041c6ae4f19836a06e437886b89e2f1e44033817d1d8d3c562dd87949e271e5c11682330f2a15e42fe4f11977e1bb45e04f0f95c6))) (q (ReplayFast.packedGroup 6 0x45ee79589a0a2f31e740d182c71fcd3a46748879ca2ef1a7434d8d04a2eb0b5416486bca2e71d14332871aa2e30b5416486c2992b250c05a8940995332a464a8d00a18f431c3c8516f807645b60108fa0a2d71e7c3a390fca2d30fb41f787aaa2cf1e5c6b4838d1ce5459616482b2a2c71e547d98fb5069e457479c4ff3872a3fca703c7411c0d4586378878ca2bb1b748ae515f8f2a1b5478a515d9cd61e6a7fec6cf1ff9456e37883630b8d43c66808d85084643c2664cf5519923f828acd1590c7e08dc3ca51598c761e5a8abce591f71455673b8deaa2a7143c7604c5b9fce3e3c0ce8c5b1a05438e57d8b0f1636438a87dd0fb1f693bde77b85ca9ab71e2c24d840f1ab620547ea51518e7e381a8a7c49b1a0945365d08ba31c1e2e1c5c6514b971a2e728a4c9c7029227228a3c79d01ba0a4c6f551459e5626d4807514385da3f2a8a0cb0916322ca2760c78f1fbe208c7f04d47872a3bf26c7cd8f1a8e3b0289fcf1d06963ea289ececb1e3a35fa89dcac315ad44e64e384b9139144de35b86b31e9944d64e38145139144ce5918219164944c63c58d0320ea44be0138f88a19f176486750f19a9a43c2884d10905ea43f2896c79d1a921fd47c7512b96f62e32894c789224f019c7a45125938e12c44e4512385fa0bcc87e512193e227e288fc66f222d39b65918e6d164944762d68e7299871a7c3508f4c995f32d46578fba9fbb3f746618efc9c0f1bbc703511b8da61aea665c79b0cb615e43658ccaa23306847f351178ae63f4a88ac2d50f19444e3ce8f7b1f1e0a3c73b828d02d21ea2888c1c1037a33fa887c5cb10821732716c6d31c5944364e384a9139143763ce8b891c1e41145c88ba121b9442e53f8e21150144263a182ff0f39441e5a29067168d441653f8d691501436e14790daa20715e434051019436145c50e50ff9b6e3e9a87ecf4f10a63d7a871d03d20c240fc59e90411af6438a879d0f30f3943ee40a8fb29a4b1e542bc8d24a1f3377c1c68fa8a1ef36dc05550f59286250406180c91a0543ce0d08e60a1e334042048f7ca1df2c6c59650ed848a1e22875ca7f21662a02874c03d210931a663487a8a1cf3da46518f6ca1cb208c74650e3a08a2dc486e90e196fe2e445d050df977e0b545e050dda0263a5468e90151b3e38946c650db851a1ea286ccd2f1fcd4326864879ca1af27e450750cfa19e210486ac35b0de21732869c78b0da6434678a883d1ec1433e1ad86f10b9543361c38f46a1970d1468050c9851a0b0c7c750c78a1a0e4c7ee50c587063d1a665ce7119963d9a7f2c791084a142c7f24ca58f2a1b2c2bc8f65194a3ed2861c7970af21cc473950c18f2a0d2c36d8f64a17f1e1c31b834b0f0e0e342a08fc6a17b0e1c7ef50a98a7642a285dc79105f6039c78b4e878e6a3a1c3cb4eb19eaa32bc75850b98bc2177c3d550b78102020c67f50b58a66427c29750b39ad206543cb50b18f22017c7bd8c4b18923e92857c795057200b47d150a19a0242846c150ad85e60bf47ac50ab8dca1b2436150a9889e14ba7c4c78b1f0e1f7c7c450a78f16319483a8f86a14b119c79f4ead8f0e0e147568ff2a1470d0c6c150a188c6117c6804ca7820a33fa66ec5c70b963374653509f88ae114c680509d868a360a84dc25504a633fa84cc6730f3e09a4334879ca12f119437886b89eeb3dcc3f88f7499c73dc46718e70a12b195432b8d00a12714cc848c4590a5d423e34786911a093a26080878b1d12393a800d001049e09843cd908d8e4a3d32694cd290f0d422e69f8fc29d2f1e447bb87d31d2d422622c86cd0d8937ce12b8df2a10f05dc0bf87a8a10b008404180ff1f41420e0aa815319fd42063ca802520e541fe69f8f3ea0fb153c2988fc2a0f705d47e1507981c23eba83bcf830fce3ce283ac13d0282340a839c79503260af47d1507188b21b4c7594e619cc21e72743ce8705de1e6a837c78b005605047c04eeb88b23baa836c79f0e46196c7a6506b8046042c7d0506987723d1a833c23b0c721e5a832c1c5038e33fa831c6610cc634026b4cd690af61e52830cb2d165e38ec58c8b031611417e3c9844f0a663d5a7d5c7871f561f247d3505d8f3a0bec0728fe6a0b7015c7e4505996f22e3a82bcb791715352e5b68b491a9541565938b36a0a72c1c58b505195ce2be2827cecf15a5413655f8ad29da32afc56c4ed39da63b426f1ca21146930865108a3aa013401c505501193ea282a6d1c9f5142136266c489e29d933b244df4da1934a26fa6cecec91371403e4d289b89e0b355c7828ae89aaf3b3c6ab8ad49d9f3b3c8078d9d1b422a1a767cecf1581403e8078da320222932807d00d201e28da806d00b201a288a805d00720162832803d007201227da803cd89200e27926c4cd911b12273a6c8cec91b2226ea764cd991d92269a741cc2b18521e1c03e8e829847308c6108d070076378c00f4ebb83ce17742f181e51d753c26254814b1e11385e3c984630ab20eec2914d0b88be195c6858429081a385a70dc5f30706342426883971c35347e2a18d1f0c6a1b8439787769c1b1be41b64d7d8eaa1082766c7730ea536063b8841c9b1f363c6c04ec19b1e24c47608ecd129136666c78d991afa24ca71ece3d1c19405e71e9016a027404c80b504b972e2e9a824cb95174d411e5cb8ba4a08b2e545d2504396e6) (q (ReplayFast.packedGroup 6 0x3676642866f1cf636746c48fd29aff35fc3cd51a9876246a26b2cd650f39498e0fc8798a3bf14d48ef513d8f26156489e519da33a1e4a8b7c07b22dd447e2d2911ea4c30ad415e8e6b0f161164759507da0fa1e4a834c4c9070e41a2835c1bb20d535066a087949deb1e7417a8ef49b6b36d43cd525f8bba3a742f191589f773eec3cb4d479a8e1e428a8c64122a1434686887949eeb3dd43ca4da1a032368282dd05b0f0d49763c4805b1e513f6e7ed8790a4b71d0c7a852598e4e3d3a92bc7471e9d49562658f4ca4a71c8c3cf525188163d52927c5790f29493659e8d7a9ba71e7c3388dd2a4970d8c7345241a4821e6a924c03d1f41491e3cf85e70e4e4916262916aa487179c3cf5241a11e104c7e8523f881a3df287ed0fd0f3d48f63978f629a6b097412f8cfe9d431e3c7508f549a6f34dc69a8786a18315e4860523b8f123ca43e18e44a47340fc82052379cde1e7291acd91237e391c89a89b2a4671e2479487c51c6d48c6594922fa37a2ce4715522d816e0fc43c4514f893e453a915c4d509a63402667cccf1a0948a66178c2d1286250487a80b70f0e46443c452278aaa1e22912cf3d106e3f02911cf010f29352e57187fd15c9415682a8d4aa4430c3c3cc521f88da199c35c521d8f263cfc40f8f56a43702d41fc87869d0f3a1c3c752198f3a0a4c06f912ca42f130c1cc90c49acb1ba46b24fa59f4a1e1a750c8311d4148560dc85a30f29484e86d80c1018e39da633cc671a0548463c88a051e1a483e5078a24a3171e2c1a5918aa1c71e1c48b90e2a1c33a548dd90e098c73f9c6318f8ea41b008c7d14d3b816202cc69d8db69e0728ac7818a05141d482e50d91ab143948260a6814f0f51475e8eb84170f15481e8dd8b7ea40b1e741648fe6a4071e741648f8ea4030a7c349879c9ad33d243ea8f4aa00b1e6c8028f52a16742cc6b48794a3ff1e4c84f8e4ea3f731fc63d91fb0f2547de8fb879aa3fb00dc7194d298a6a0e347e34ddf9bbe34a28f9c78b057247ca8fdc533213e3f028fcc4cb0e4e1c6a8fbcfd1104a3d9a8facd0f042a340a8f9c02d1e7147c66818db7006e39128f7c7271ea947b63c68f9f0f863b9a8f5c793099614cc79d51e98da61b128f0d1e10f25479e6e687889d8b3b143c751e582fa35428f1cf3b1f8634fc6fe51e18aa6417a8efc7870a6614e43c580271f4d47763c591d71f01476e0338f4a9d8b132c76251d99ab2310c7a451d781ae40143cd51d5959e2bac5768f01157641328e9c4650f1947463a28f58a39f1e24056805d1e5147367d48c471f4d472e4e389c9029605446814e8587d23a128e4c79503260ad47d14c559e7231547c351c7816202cc3d44ecf81b63eba86ecb89208a404c68e90dd17222e8474a90151c4a1db48bf50e39b1e366464a892aa2c30eec22b835f213945666898d049b1342cc3ca4d9d9ad2441c7e9513d87623d0286fd0df13661e1c89e89171b3a1e34723917b1b113c46788915922c22bc457e8aeb21c5366e86f89b50f1a1e2c4d091351b3626f44e850dd9e22437281fd159207d352e8b091591a9535e67888d789c5745647155019a1be4062769d1051da543ae86f910521d63b3c56c4d95a20a3652806d0df21d6403451d4d93a20a364a815d105205534e686f8d38a38b437c6cd4ec9a1d6437c764501ba1be406a6abd0df220a43ac6ab504fa1d6437c882904ea013437c8759008a017437c875900a9e0b43ac86f91051e0a2be28e1d0eb21be36728e0d0eb21be403451a51bfa1be43ac6c44d91a1be43ac6c84d99a1be43ac6cc4d8fa1be43ac6c75007a1be43ac8038a10a0434074810501fa03a407a809cf11202538f67888e3ca02f3c4480b4ed59e223b5274acf111d29410e8b09042a08345848204d7ba2b235ea696d159168634b28ded16116dd46ee8b08b70a3730ecc1da8d009c4318f47b14d699ad238843cb4ed985f20b14123818106163b628dbc3b3076a35328d4c535235146d63c98e170ab2119468083b91e7d46ce0f487969df33be43c951b181ce3dda8d7c7971a02469c2b98e72a35b3c0c4f789f8a357146c28b8d04a3531564232852e9bf306946fc4fa59f4a1ef47e44fbb9f7e20f47dd51a78bd617b468051a58f1201f479451a395c63aec57251a18d5a1acc7e0519f8f2a008c7ba519d89ae37b26efcddf0f1d466e0d981b719fd46663cf84d70e8e3d62856d0ad05f6465e26b8790a32b07a43cc51938ed6425a8c8c94307e225028a0c797160a38ec8a0518f8f220bec0738f7a9ca31e4c26b87931ca2155441585229aff418c6bf8d00a31b1e2c1a0918b8a823da28c4d0eb21be36447238d891e5626d28c3c0e71dcd46163c98f3d1eae0eec704518383d21e6277ecd1d202a38948bf4fdb9fb620c477e4d478aaa13546a351819a7a1ae2883c59d0b4234026b5c69305421e72885c799036a3b2e1168ed7900237da8bec6cb0d8535fe3cd87230aea39c280ed0df203a35fc4d98d5322fa3b5a6bfcd391dad354e89a899ea2c32da484c8b6aa1bf259486f896512ce45846a9878ea2c3035c3c550df8f3640144b34f119e221e745e090df22c143ae8758d7f20063b2a875c78b21d635fc89e8787069e3b2a875c7951d9600cc6bf5105a20a1e5c875910b0f2945665a38b4522b235ac8838794a2b345643c3517f97fa36a28becd9b2035) (ReplayFast.packedGroup 6 0x394c8bf5301a6024b9c91a50dd9ca64372788d29b1ca63c4286fd2e72602437a8c4d30125ce4622828d29b20a1406e98092e7203643aa806d2e72602403281ad29b206938be94d8e2e9d934b9c764504fa5ce4c048275009a5ce4c04804500ba5ce4c0480551c3a5ce470a8e0d2e7260247028dfd2e7260246fa6c7d2e71b1d391e9808e46a00f4c049739006a0434c04810501da60240744f58a029a3b394c68e4e259ca63892999d29b15f54cc698089e8a65f4c044f3532da5362bf2995c05b1ef54ca673c8e329c531194365876b0cb6167c71450c38c6e430a993c64306be171a6e5c79f03f21e62959cd3325653a8e7518dcb1bf54c961d88e8507913f1e6d88fc69f5f034c7d75323804a022461153219a6e3f0a959cfe11fda3a1c959531f804a3e82782d1d71ea9456e321915a98d33e5c6348c6d9f6231b47cb50af8f2a08b48574d57a6024a6c9738d5720a24c147824efd9ca6405c77e531da13219948b2879ca00b475c7e8884f20094c6e17d9204a6334c0497391c31c8e354c8df53178f1a0d8c3788fe8a62b30846d253139a5e39a2988c78b005a319a987d15d0d754c363cf872524a9319e3c580d3057a3ce261dc0d31e7130d661a8c3b1c7d31366268c3d18cd4c2e6d58f74a6131e5415e8f9ca60f0bcc17d91970f3d4c166a58ace9ca7394c982879d17ca1d3c5f34e539ca61e42982cbe505fa2f9a80fd30113d2407a781ca151e0532c669782fd0d0e44b2718c79f0ed619947ae4e1d8da638726e1cdc3102636f2876c7991a6e0ec48768e309943143c0b787909f8f137c7998fc7194232c2981c46b02061e3283cc0d320f14c064ee928913bd46b63c88a07142646b297fc1f90f3d4ba663e836125d14bf605e8f4aa0cf419c3ca52fb9876340a870cb2d21c14be69038b90a41b08d49064f2388ca3c8a97bc79b0d1e3d9a653c107194d4bd682692f39bc63b4a801d00300661e2a978ced5245e452a7ccc1931f314bbe50d816d1439483e0b789ef143a27e490752ed8f1648a487a907501aa3e02975c799048a01f46fb4d91a5ce1e244968c951b214ba673d910e9b334b9c6cc90e2a5cf23fc69b8900a5cb27ec50792b4a5134a243c952e3a37a2b6a870d24d21c14b861868798a5bf16942d38d00a5bb1e6c3658f66a323131c2648d009b3336646c7919112594b6e0158c371f014b663c482fb00ce083c3c48df9033a068c6db92d90b99456610a862922b14b6673c8e4498af1e6c681819118ad4b5e3c985351e754b565718e9d15c94b4e5778ebf15c62b9495b8ac30bba482c93dcda5144a28e292fcae324be2b92819cc211bc636947699265158a40bc75f903298b331646814c4f989e3b1a7a8cf511eb140ce57e9033161a40dc58d9239165a49ec86e52d181a63ec2967ce7900761732966c797071a39aa6d2d01b1b493b4e80d8ed29b4f406c6d35029a03640a26aad01b1aa9355e80d8d56a09f406c8274f05a0363c12965c1a31c1543fe3c38c5521fd39ae3cb87271ce53d4641a8f50a2b34564681515da2ba39ac3ca4ef7858e3bda928c78f071a49427d0c08900723e827d5c787004e3eaa964c0e705154b1e17982fd1eb94b161d885350a5d4b0e6428c810f1a0d8c6c2517f96122c7481e9239208a404c68e917f1c4a405474a8ba11722481c9268b2d20c24b067858b14a24328a47818f0d22414afe0fc87989ad71e2401f8d2aa40348046b58d02a35746ac3c752bd938e12fc4e452bba2021e3a95cc78d06c6156466052b795c6178c57252b5944e27bc8084ccfa1ce333c7b64e6f973a2e7c7378b7720ad3f567ea88151ed94ace7d891d7a3ae1e3a958c78f070e13447aa52af9b123d52902c79d01ce4812956c05b24654aae6c48f56a55314c42a68f56a54f133c2688d00a2972dec8a552a588563df28b9c4c522e54a8e88a82a30d814a869378f589cd739ac160879b0d9a1e2a94fc7930ed6487280dca471b122912821d04320364a744de501ba036275294ec9c7139226d43f589b2a53749bc57b5115a22a1ba43ce50a3876a428a94cc78f09961c9c1c691d70a6a3d5294bc79b082a15e47a9884d1ce14a561f983f51a094a4e1d88788a5231e4c3b5928f88ca4872946c65b0f3536b63c38cff216e36b2945c79d05ea37528b7c10722dd4a26266878ea50f0ee41dd8d00a50b050c09f87a8a5070e147a352818f1e1c9c2628ec0a4ff1e241218d4ea4fb1e7474882d30346201c7c952518f1e1c9c2a084cf24a149ee9269206a4f307a43cc5277934236843c589d113a644d44d9900e9b0b1e346c28e68a1231dac2aa83b1212149d63b58d3d0aaa49ce1d8852ea4e32ca45958f0b162a414a937c1fd0f3149b62fa8e709e1f2bac78791d4995b1c8c93350238aaa3cfa813d0272046286c50e8a13140e1fb45024fc59f8a32b47e3526b9c0a3cf4934d2210f3d499e3cf8f4d10723d426c5c3b9077635326cacd371f8146ee1af910ea227444c3c84eed9dda1e7281fd03f237534b669691baa08334b48204da59b4a365269ccd3913a9410e80d89d6a37746ec8215105a3762e02715ce2b164e2cea6c9cd93220a362c56652659b262b228decd93158d38ae71591bc9af72cfc6bd4fd39c761e5c73684af09563bfa88ac6f7222936266c4878f0a9205d43c34d898f1615143c74c5b98b61e72920cc892481)))) (q (q (ReplayFast.packedGroup 6 0x7dc26591151b163aec9e68eab1f8130863c4892d00fa090c64a93011842019c96c8cd91d9930863c3807d0f2a08b43c7879f09962f4c55d89ef0f2228149088f0d202228fc6108da71b4a46f45618adb1d7e2b5c816932d206a3a0458a80ad1d3a087c5728f109d033a047d28ecd1bbe3ba266ccd3f23494b663c480ad189a3a7496c4f11966a3c42766ce811ead4f363c58d95216e36249e64cf38f3e1e3c9e2865b21321e2c3cd82bd1cce132c39390fd0cca19bc8918dd3071a14d48db929925663d546648edd1ae233cc20f8ecd219a14bc7748cfd0ea143363c58465260634f43c6906f219a340c69184fb1942422c8c74ebb8f1a4ae41b193611d7633642e653e59a7e3d5a755c795057a3e746c48e81239a3aac61e90eb1a061a1473153e39b6e48ea9f0c3b11df14f7e83a8f80a7bb1e7c6a693c49e1f2bac78791a31da644046f153db9bbe3e929ecd09904a24f129ebd0751c7d4f569de8a24a76f32d42ff52d39712281c3cd8e0f16ee2c545d489f9235a283c51e8da7237a2b6c969932d206a2c3458d903d24724da486e9333240e2bac9268ad7165a2b0c6d28a39276e28929e9c78d136a44d46ab4f9583d21e62765cecb0f3138963af86cf0a8e3882892d10d224a39b29cfd03716364e7a87cc22d005a16cc2da90f91ce54b0e3c685632585483e7238d15241e472a9c6c94312824e3487a4f1f9c7a35e468e8f1f1b2e38946d453698f362ddc70793689f371e6c7cd87df1f294f469e593cf9a7a408a9e6c0fd26213f2e15d82e7046205cc7e5502389824a1c81153cb872a41a29e4cf0115d53d067a08fc2a78f14d49158f41905e3d029e2c79f0ed649526c2cd01192e36129e1cdfb0b954f06393879ea77f07e43cf538fa71e1e229decf0d140d4eee68a9294a6c74d8c3c453b5a76a1e7433287930ed61e3c92a81f90f314ee650d8a1d268f05b49a353b794362874880816d23e94ed63cf81f90f3141e607e9078a76705f47a44d6980ce05f46b453ad940e289495a93ad24154ec650d8a1d241605bc0b68f06996f32dc7aa53afa20a2e426b7ce791add40ce5718ae5256e40ca9d6d1251c8d47564d0878b0f1a26d489a93849a974ccc6a591d4a7572b5c9c953a9a74e01f491353a79a6e3cfa9d2cd371e7d45f63b591150cb6167c8be52c3884e4b0a9d1cb23164a084c10b87a898a7314c89653a1818a484a9cfcb2d2472493490390dca73b28f46d3522b898214d47e14ff39fe634f4915855524394d563ca802d26a94e6e4e8932ea7174e2c7d153998d7a213c35c528da2ba0af494686c0995b1e7c32d8caca72f017410c820ea72b3c244e45387a42a4e1a9c9caeb26654e463cf872709a23d329c7c17d1ac53b2e0d78ecaa71b344c94a538b83aa3e729c4d1c724754e1e9aa8798a70b403c723538383f21e6290ad2150f3148265918b252682085c10992089fe713547f9538189ae4a7a9bfce4713f54df62ac924aa6f7391c808537996462c948999158a0a33c7c71252f5a5ea41429bbcde31da6413492f9050a2b318bc8ac537595d64ccc58452dd8af24b729b9c9c71392472c688933aa6e31e4c947c553251d4da658a8b0f26d14dbe58c9230a6db28e46d2536b9c8e27ec5075369963640f48309239249a41149038b9117423a5477e4f2d80ce3cb29b2c08700c63d2276bced70f314d9e6e5878705564d9c6e587870f2a0aa466e9364a6cf1e2c8578798a5e32bac9269333240e2c245c88b1917422ca49788efc99bb1e6403e910a9ceb1dac32d9088a6cb4d4c3c987951b961e1c3cc93650f3239d4116876b05921e3415582a91aee37dc69b91eb0f1d39d6164878d058e1e241b1855908ca0aa488a910b1a6e4d0c73a84d909b633729b2c1f90f3d438e1ad8fe8a4e32c2c58c927121c62ca2751c05d247541ae01c807b20d5360e9438d0106be360a8f4c6650ed611648f4507982a641e274fce9f1d4545ce39391729847008c611536380ce35a29a9d35303f21e629b0d2871df14d7e680935d872e41a277cc5591df220cc79e535b8cca1dac3a191f8a6b3413482853578c3a3eea9aac795045a3e8a9a9c79f0f3a1e4c332876b24aa1e3a9a8c79f0e8a32bc87e534f9ad21e2292ac79f0e4e4952761c78f0e623b0a9a6ca1b194228729a5c7930ed611642658fc098d3089c1188c68a1732b8c85c8ae4a3d3167c8f4509189ae424279dc7930ed63cea782cf9b1f2e3a1c782533d93664cf43c64d27871a1cc46934d659aca1e7299ed1c326794d2676a8efca1870e3486153479942340a9a2c7930ed64b5a9a1c7930ed63be29a0d1331a064cfe591821516494cf6723917b26013d6e3228f5aa3eb2c8c592913323ea39b27f9c3851fe54bde3cd857725ed4cee25484b11a094ce650d8a249acb1d346b24cdd9cf63372893c243224d4cde6888d04a66b1ac435a8f4c995f1c9c3c74db19b6232bc68251af8c6e46ba827d04f20a1372e6e58792a1d7173440b85d0a46b130c7f950338bba3412871ce3b160539be3ce8b87171a39ba80ad0151c49372e15182a71b964a6487190330bde46dc3b5878f0996389c7a650e39d0e1c8c7d850338f1e14d46e584cb0ed640cc2f685eb1a7a3f02819c53509961c9c3b58fc10f3207e489b529b85f638c43ce4e539ca64a6c3ce8e0f1752368c8088a2520654b9e97390e2a2ff) (q (ReplayFast.packedGroup 6 0xd84851535787164d5a99cd26515b533261c68535199133366668d049cb7250c72d89409b1b368c9ea50af8f2a06d48574d9f9b3e3632991c799264637029d6d3ad26714476908936ca52b250c94a89409b73129425387aa9a531e1c31b83431a51349e3c784c70a6a349a967cd8f1b3224b448b913d8a6a44f287ccd8f201d394e56d92b395de4cc29c4c02d045a3ea28fac4c1258944069c98c21256e413490592f2a06b2ae481a51bb8b0a447a75dc59f222a3c8433786711a9a456c75d91ba997b2c74596515b8f1a15648ad83630b0a39a465e93609bc700d473b4f0f80ce48ea81aced11e024e4a6c9c4cb236e4d1295ac4c1251d4cae650932b0f21483e0b890da9b771e440be8dbaa75b281c3c893ad241e4ad29cad395138d4cee4e3933b13913f1e3cb84dd1f8d424629d9090a05340a46c94d559aaa364a815d0292055365e6aa902a9a3b34746cb4d9f9a3a367a996d32d20694cce9968b0ea6634cb45864d399a724cc2821d0432661369e51f8da6a65f274c99750f185fa1e743a783010f21408e8118792a6c34d843c952a7a54e43c29b4c1f90f3136966d28792a7c34f843c9522ba4561e4a9b2d3650f114e1e2cf9386a78f4f1c3c94ef99df21e4a8f4c6e923d14b6e96d878aa41b48343ca531ba6361e72974cc7b25d1490664692409b3b320c6ce5141849e040415b9164a5d74bac3cc4f9d9f3a1e4a83cc25f20f13f2e1838fca9e833d043c95235870648d2611c07b1845430e8618796a00b40143cd4dc39b861e1a951d15d254537ae6f5879ca2c316848b0511f8bd6447a6b8d1d71ae149c693891409da7009c0578141006a3e12866d0cd1da54c9e993935ea5cf11946d24cf38f12471c8d251fd8f1202bc8fe53bb928625049dd90f4a5a739e405a8e32a44f01f49138f409b3736247e0531f836e4c7a9e8c79d0856359280fc0ff01fa33fa8e0d1c11da54bae0d7822d10064baa98fc0ff263d49de518936c9a6b080469a4f779d8e31147bb4d359b8234d483c53cd83f21e626d2c55309823cfa9ead3d525c940368068da49a5334a43c353c789824f1a7b5c79b0d9615e47384fb39f6621147b54e479c8e368a8bed01126e6391a866c9ef238131ae05a8d2aa717481c5bd8b91171a2e845ce8f1f9d2a3c7a9dac78b162a1e3c4f793b50f261e649c58c6b219a1e7c5e993c522fa1c9c2659123213219943cd8b77100207a458193cd05860b447318f0124ee4e2c9da93cd05a63c04567879903d22c0c3c990cd0f3e45f43cd8e0f0f1e4f143328b8916ee19c433790990ed6132c5e989a1238a410c80f933113de27f48138b150f162ea459a8a31236a4f446aa8d9b0f22281c99791ad147a369c6c990311c5e4b4c55c82bd19e6399c97391d525ca404451c8da524ca2b6c577932d161a4da458d9333207a3c3c91c8ad721ba2b149038ed3249a378c596910123e949de3c4807d146249dc73382931fd60aec7cd8e6118de08249c4527793424714821901f266227f4813892d1b1e49dc99789f91e0640a451e8da71b261e246db923b2566019c10391d50f2228145918f0d166a394a9e6c79903d220049da938b0f2643343cf917d0f361e3c9e290990ed6132c3938c6b0f1644543c68465279a1e2403e90f91bf209f40ce82090b3e1af48ae8e671f2e36dc0698f291c8a357469f92cf00423d5c6dc911ca1f326848e29043203e4cc44f789fd204e44549da8793271631ac866879f0f1e4f148be8799100207a40fd81f7279a24b46c79277265e27e47819029146228f46d38d930f12325403e878d08ca26cc58184cb0e4e43f433886650cde448c3b58bd30f1643e459a8a310f123254496878d08ca26cc58184cb0e4e448c3b58f0d0aa63cfc90e891721be3afc502806709fe083c7348fd71b0a39e464f83871c6645647dd50f98f22281c033820f21f21e24033807d0f3619c433290990e4e4454167921924661e249cb8e5d23e148ce7dd8ddf070e0e3496f8d4d0d7a341c8ae8cff01a63e5c1488db724663e940bc8c68a1f32b3c780859f20621af436786c9166a4b4c55c8cf321f216d42d9891721be36247218ebf1eae33c43128a1d0ab64f226dccd891b714f2666987aaa2b302b405791589d7f4714821933113fa3c0c51e8da71b46289451c8da524ca407c81390291b262e245bb879b162a2ea48088de31da62b1475f8add265a40b481a936926664f24780901b224a394a9e6c78d0ce219bc3c784cb0ed646d275dc59f1a7a360c2d89174a19b07e43cc52b3825a04ac695511d8b5e44727c0cf7f0f7a3e02636cd9b265d466e93b932e98432bb49994c6ba7161e643c9878f0f0e0e3429a863718d607e43cc4c6b8f3e4f1439384cb236e3d547f081e91f8d3e761d8855524554e2e3cc879327161dac0fc879ea7172aec3ca87990f264ed44d091c52086407c99889ef13fa409c3c7878b222a2ea49c581f90f314e2e3cf93c51ba61c9c26591230cde199484c865b21fa2e243cd8b771c1e0af47338cf30f0e245c973822d005a4d5493b938b1f3a48549978acf18d627e47819029205630843c5802d0f360af4733878f08ca4c0c69e878d1a120e1c1688e6323364c440698d8902e205cc6368f8125661ea40919075219a08f411083b9239d308661087950f16196c3cd82bd0f0e4d5490a822d005a3e749c590991cce) (ReplayFast.packedGroup 6 0x3cbe3c682cd007e3cba8a1c2392285451680c878d136a26f48a2512193f246b450a9120a64736249448fc09b0739ec6c14c47a712311c65752dda5ba1e6a62fce7906c6317a7b8c78b0f0e1e5401691cd214d3ac68eb8d891e3a11cc79c53d59b3240644de939b13f6401c9ea878ea7ef099413190b6a6371e740d0826326353bf65d08e951df93b0e3b58d3d2449356e3c5844f1ab54c96645834726494c5680593149d471e240568ea2a7db281c8e053b38f1201849d94f819f021e2a7d0ccff20ca3e828a4c789125a32548e1516b957245aa77ed0171dfa40549108d9e9ed742641288f6aa397271c4e491cb0f163cac3c6914927d94bc669183df1e9147463cf84d723a147263ca822923913a6626b8f58a5f73e2462a92faa30b167c374926d8b12190c2e351438576450a86dc7891cee436c01a817b01723562762c799037e43b2702cd371c09338e6978df91fcd386670c81bf0f31386670c8ce31d8a1e7c3c7926d213249543cc91851d3149b6762879f0f1e132c2998e1924da3d0c2f585ed213e3f04762879f0f1e38649368f430bda17ac84f8727099614cc69b8cf11eae1e2469f803f1ac64bc43c8526d9d8a1e7c3c7853324da4d2a94bce7703363e428c2c5eb0bda39c684f8cf0a4db49b43c38ec50f3e1e3c70c926f236e4952936d26d1e6e1e42936c7991a6e1e74762879f0f1e14cc6718e1924da3b143cf878f0a6638641dc88211ce217ac84f91849ce3362c92a526d8f1249bc01f824524b20bf47558e631b6e356469f919c9d33095c74c4d438f22039c6a150a98ab242a2952cdc725493b160fc87989c3f1e542cf8e1e98bf317c6a84ee99a7e3ba2671c79b0d9a1e6c3c78ce30f3e132c2998ec50e62105470c865b24da3d32671c4590f36338c366826b21321e6c3c78731082a39c42ba92972322341c76152978f361e3c3989099082a09843ce92970f2a09ac9fb87890a663ac47b8810126453b0e6e0879899c71e6c3668ce327ee1e2401f879b0f1e10542998ec325121304264879102fa3db43c882cd0ca21e7494591b101ce4b640cd8f9e9edb3db46229095231a44943c34c458f2205f401f82cd0f3a3bd494591b101ce4b640cf819b188a31746dd92ea9f3f31147cf52eba036340c0a4813a9d871e3c299879b1d860e343c3838727ee1e2470c879925d60c341228d950f2a15e47988d4099c71e6c36687990f361e3c39884151ce215e43ca857519c63a949fb87890a660c346c38ccf1d6246448c692eb0f0d4fde3c785330f361cc420a93f725624fe422b84530d9a35fa9fcc78f27ee386467853f78f3207e43cf4f71a1ce3dc2763c0631d8d4fd67048f4ca7e738bc81b4f9f820241d409d4f638a7a3d8a70cce190f313cbe0be8f2e9c3307e43b5879e9edf127c7b74e598c363962860c7950c6e43043ca52f7871a3b0a7b8c79b211e3dc497b8e1898bf317c7cf538f8f361b6c20a8dee9d331e2401f9099049e09643ce8f351d324e3c3c852978f361b6c94b4f438f3e132c3938e429e8b3d144108f42a7e314ec9f752738a7649ca72ac7471caa05f43c852578f3e135c92b52038f3a039c90153efa3723f029f6c1471a053d8e31a8f629cb3185c6df83491cb149663cf84cb24b13d8e3b0871f1ec54fae69f92aaa7cb4f947a453e98a760ec470253e79c1e2e729afc17d1bb936ce6d9935ea037042c80d50fba1f61e52774cd2f09123542788c4b71dbd3a763c8817d25b145168a28e819aa64e6a66cc54b1ead3a3e06e92029cb339647464d419a823a3a96cc79105ea039c76351b18f220bd48d84d878572361a8a2cda12736451499752ad8f1202b49564eab8f3a0374149912ca24b1e241249362a7172c549389061245e35ec9c5501b821233fa9e4c03f048a176c0ee4cf1899614cc8f84d8d93de27e46c6878ea44348843b5879e9c873d3c4288f4c98d31e24056925ca3e33f044108f569cbb28946d352339fd6340a8acd0990d71327e6c78d99125a3e7448b4e53a37a394a806c5ed24e934a63c383b51a5138c61d893c6995f00b41168fa6a77b389c3c78791277a1e443c7879f0e4e1e4c26b8caf05921e743a28e30a77b491c3cc81fd27694bc63cf84d70e8a38c2972c787122e364286fcc29184e30ac898535195de4cb29b3d2f31e1a1e3a7b2c78f20123d926e5cf0115753d9678692f2a55f3e248ee92aea49f493c7b2516b959e3c049ac5353a3724f1a657d26f0f3232bc0fc879e995f4f3465793530f2245ac26b8792a25f36fc2578edea6a74ed415493530f264ed4897879f0f1a1e4426b8dcb08ca0aac3b587870f324ea49b3876b09ae1e649d4910aa6cf4d9c1158ed6a6cf2c0c3c893b5225e1e7c3b5878d08ca135c6e58787058e4d9c404878b054638a43cd8caf24ce19bc3388799275226848e289b3137a245c6cc900f265e281482189ff142644847078e6716ee4d445c48f01055a0aac2a98acf058a2f4c58a8ab913424714821901d136626f448b8d99201e4cbc4ff9027205640c471787870f1a11945188f57236a4e746c48789125a46f459a8ed7192a2b6c11890df15de48249729331206e4db458d923915862cb48228ad725e14b3631b92cc9b531d8429b8f569a3b34746d44e4580ba3912967d2cf0f253326664878ea25f07e43cc52098f164d04904912ea62b4c549de900c9d7f))) (q (ReplayFast.packedGroup 6 0x4e4c8808ae499f727bc3c78a0f1b46281c64fcc9f23a93dee9a68f7a9ce339c43c952dd836a1e6277ecb91208e3bf29afc78d021600e49af54159bea505461791b0a2870c248a152018f3a340c731819d0f363e44391865b24024b726b1c5591a7e154c6b187909bab1ba4378879d0f1a06846ea4fed83d21e62860d0c109961e4a860c7950b3e1e5420a90c10c6a18c47f6872524de33ec2bc84150cb61a0467b8ced19aa334c6f64ced8f5633b473a87929fdb1e4c2998feca1831c949378795218233e467d8579082a196c3408ca5249e43ec6728cf519a234141c593b699eb15e439284150cb61a049378cf51bbe1e1c8bb8eb519d63c4c3cc4eb59d6a44fa8bbc5790e4a105432d868119ca49bc67a838b1a0a1a648bb908f1a3e33bc3d5853f0f2637b43b593c52112152c2a691150f223dac3c64cfb8cb61d9438d8cfb21121e4a67cc7930a6611643b58d949a3f347c67c8ffc99eb33bc2ff84ef19ea33ac6e44f7b9e1a482c3c88d0f25de340a621cc431897312c7bd5139a2724cdc8e54f25a39a3c947ba4f978f36034c12a8f96a833196ca0c53ef8f261dac9f74c6f8f1e1c9c1c68fe098c331846378c710f513a7e0f68f4c9a671e3c6998e9f0e5a1b6471054198e4a4feaa0bc22b23613ebe0e381c51f5e4192a0acdf51f35504e6a6879ea8231e7412782c9228e1e247318e8f1b6e3e1601a8d2a9f5f038c7d74c3f828200d40578027187e3e127d7ccff1be63ebaa07c13d01aa047aa06c1f925414b2e6fc92caa2ab1e741279154a22f441c88b540ba7f2468aa04c6650dd21ae2a03cc7f18f6460633286e92301496e3a1925b106a3d62880d3932202177457150e183b607647a4509d88ae427295bd03d24724114581879722fe404c9c98d1d256e405473690e09f371e6c6818e771f353da63c5909f1ed1446e3b58d4d2235501626585352115500e3378d4d06be428a6e7c78d06c61bcc6e74ead8bda3ab2801c79b056e37d28d8c7871b6e46c468151878f1a0b248c34d878f2a361c7da51c98f2a06d48e44dbd9b7a370c8018794a1031e540dd90809f031e2c06a813d1f0150063cf91a724a94ffe3cf8dff1d2541763ce81a320b94c060809164a67b366499e5189a3124c043c552a59aba1e6294acc8f191a325494a8788a7ab0d2c29d83c8a14334041ae90a09d773aec3c94d399a72271c82191c51342267c3f489c89adb1e548018d6ca2b7456c3c94fab85263eaa9e1c48d2785396672c878aa01b135c8064ff39fe61e4a7e3c4e11f8d4c5698a878ea4eb135c93a5163a1f6458a6c1cd3d1b0546fe8df93d498fb31f49524fa1a0363e82737d1bf1cdd3b0e7618792a64b322499253f1a7e21e4a72ace550f194d4e9a98792a7fb07e43cc52279a6e489a8d4c4cb235135166428d44a14731ec851535fa6be1e32622cc450f1133c66788792a1530ec48544caf995e1e1a9f4d3e90f253afe2318ebea27b44f43c95389a7121e1a9abd3570f2d36a66d48792a59b4b343cb4d939b261e4a8fac55523e94b9e9738792a56b4ad43c9528d85724a329adc5e726b54fee3cf8f5d10963d3279ecf3d0f25450e0b99142a5e334fc9784f638dc23d8a7a2cf450f1148969128792a1d307048744d7fa44236528f8d1f10f2545be0e1916e9c4b1c8471253a5a4424e929aec5e926b935e66bc9144a4b7496c3cf4e4998fe32143cf87431c9130ae6158c2723954fe66188c2d2395416e3c984cb0a6a47c27b5c79d1ed63bd28a9cddf0e4e13148a94f99805a41da771ce870e4e3b8c3cb88071f313cb679687889bab4454374879d05f63752787cf0f0f114e863c4817d24fd31063ce82fb1cc54e163c380ad00a63e92954d2a90f25313e0ce80df1b6d49fe3c4806724fd4c3632d930ca0ef41dc3c55035a06a1e52628cc51189d3a6674c879ea67b4cf49c253f5a7ea1e7a62ccee7186e3162721ce430f3d46a63b591a8a68b1e4c2659344a6932e745e99348a41f1e747c887e51f193eae3c382911b6e3eac0b9920ea787153424593c2a317156c8a84d458f163514369918a9f7317647dc4e8d897e3a32624cc4918823dea7cdc1911f353f162d88dc50b5e3f128f3c1010f154a3e3c9928f1a7a487469f855523cd484e90993a1017e39da7d5cfab20b639da9c0d3810f254ac63c5918b8816462a667c789048a00fc8ec4d8790263d82851c5a71a7a428a752c3610de237c275ccf5d1d723a1c62b4e319c621e4a8c8c7930a6a46448f84c379dce30dc6a84d419b6e05ac8e34f3d9e7a20cc79f4ee99dd23e2e3f38f8aa28b45148cd52eba0c61e7a6ddcdaf0f3131769108792a237116488d5125963a40f491c90452026347480a8e9517422e44903924d1c762cb28cbcd3f02fa1e4c8cb921ca31b1e4c1d892d69af34e6c795919aa70b26cc3c6878b133e3cac9c2506fa0de340a9f3c30d0f314a5e3ce92971a054e2e3c984cb20bd412e58a9061249a2e243ce8b77240e2e443cd904b1c1e4e2a737d3d526d941468288e6f20b24f9c6bc5095a08a4e2a7aacddf1ea93a3e3ce8d031cee3a3a917cb2b245d31160be92aca3df47bc3c74f9f8f1a41d468180dd23d94b6673c85c6a363015c7d2528b8f360adc968d2d10f3539163c480ad1c89429608090a50f193db63c985310a963f0a78fc7910aaa3f6a737cb8716fa2e347378ba31e3d) (q (ReplayFast.packedGroup 6 0x3b9e7738c6c9eb71da47ad50a398fe428a6a2cc811a893afe2d08ebea35732248d54d799462366480c90430f1224b4a118c951af250a4a1f8d5509824e74a189319231247844d051458f1224b464a9006a3ab50cc8ea879ea87f50a4a1f51d583f21e62a17c38d27a947ee1da91fa9ed31e2c2998f68a63326d43c68789125a325498c54338f2650cca1789b51a7247548a2942913fe28c46aa939d13de44828eacd8f1f1624b2a19d42f233550de63689b51a7250dca18943323a9466e3c9876b193d4c363b5930c993f26d469c8c6d285228c46aa939d286e327ca184d69848635a290bc5f3242d50bea178abb0f2628c4265919b089e14cc9679019208638743c984cb2336113ca21913d0f321e2403e91eb2442442a8f5d4430f26466c22784cb227a1e249679019208628c482f91e123d650b41da83b31aaa4e74a1b913f091235346eb8df727ce50047ca87969c3b3e2c6f68553285a35549ce94371af244fca11848d122e364c70e54438f26132c8cd844f259e40648218a31122e510c3c994410f2648848cd844f0a661564702910aa88351043c4544399e24784a11942d1af250fa6fbc79900fa20046fb54418f3201f4910910aa33726848e290430f26132c5188465259e466ca1489ff1aaa4e744f791209e27409c789543f9aaa50dc9ce543d8b3e464aa1dd39d1aa93c4e7898d54a873426432d8edca86f27fc8d6542fa85e26848e29043285a28c46cb542fa85e410c69c9019136a363c6cc892d122e392c9e6879ea497492c3c654359b1e4062a19cd8f1b3224b48fa8916a86327fc4fd8f029dd71dac32d8eeaa85f28c4a168d969e0f039c93e542ba85628a295ec791140a3c3487d4c2ba69a30ac95e8f0698fb13046408453081631f2779c18f1de550b680e902713de27f2a15ca07142550a680e89ff204d503e15e940ea84f37fc8cc5425a8021e5a8e8c76b0cca4742a11c789125a325476451e78f2615547184e199c32479a94dd0f1253550866c491f09b9f1e3422f8dce996f1e3c82d838d0a6a32daa0fceef20e9373e3c685591b9d4d9e91c904a9fef038c7fb51ef8f1e0e348f7500ba0164d9a8b5d16b0f293f265678ad71a95419e4a183f712814d2e299934a9fab3f543c54edb8f0e3b6c8338fc8a7671e2412293b29c1b0e847068d6e9dd31e3469f8d2f1dd14fb62a99380994f0adc65382b29bef1e6411681b51bed4d9e9b393eca83b0b846fb53b38f1200fc9d94fb39f661e52828c1f90f3138f60fc8798a29b1e6c5bb8b7b229a3a5471e90511a39506e7c08db69c4307e43cc4c719a7e3ff27cccd8923ae11d47cc53bba7ce48847a152bb8f2611bc82d4f8b88b21dac67851e58f1a0b4c07391e502fa00fc7c54d8d936a34e480e8c6d13fe409c48b8d9923aa27ec781939d205240c49968aef15b649946c6936ca3834bcc8e092bb27754cde89a878c9a97352c9c9504d83f21e7a7afd0f105e63d7a61ccc39187a38ca928c78f0f3e4944a0051ed8f1a4a1408091ec98434e4c6109305209947963c6803f05a64792876c79321da14d47e04dc9836a0c34159525f8f3a037c1498d489f333e643c5521b92862504914921b24bd3ff63c48f6b84863ca28d5cc912355312e5918625164949763c4925d00b6312a844c79f0bce4962677d31f19fd35467c58d509dfb481c77e4e7d8f220bd473e531d82024c7415b865b0f353b1e87887471d8d347e3ca802d057208b40da8c64a27f1e344d98f2b24ed3c4e890939c99d743c416e8f58a6fb4df43c6521182fa48426f1c78905220a4c6db82431a56473c6f1533da67a40428fbd1f70f153ad623286eb0d8945de0b68c6ea17b1e3c26490bca76f0af422c878aa05f1e740cd8291241d40b6816902f260a2b6a668c1f90f31403e6cc900e9e4b00fc122934e9dcf26848e2919b1dce4b3a8f2c78d01ce47929d6d3ad26d93b9e24384831366272493bc9bd2735484690892769d9f09547674c5b986e316c7734fa79f4e3194792523b8f1641dc7c1814b262d34ee3c48d3b24753c8e3b586651e4533d6232879299cb05e467952fb9f4e473497d4f55a3be3d547d2501b8f1e01f480d87931a6e1e243c68ce5099611949a1501b8f2634dc672878f203614cc9a5501b81024c6c3ce824f20361e2c15b822304424592672c1f90f3d3a663cf876b1d3143ee5098a28a49f2b3c78093aa99971c8c6654ca5938e272425684b30f55492e378924aa2734af489c4dfd81b237f279cc38d079139d67428e749b7b1e2c6e18dbd0f2a4a3479c4d47a1e234bc0af8d469ecf07a40fc81fd0f2e1e7c3b58caca3ef00ac0a08f86a4b7496c3cf5005a00a47dc7b3915d20ed39d629a8e74a4171ab435991f49d2f1dac3cf530fa1320a94987531593de4c527adc74b0abe1b9c7ad5419a8321e7a62ccc591d2d4eee97793ba9e0f4bbc783920a99f31c7439c90fca497492c3c64e758712370a97ec789006a4bf2619c78d02823e246198e3e9d9f03447674cd39d0e0ba49fd50738f2a08d40169072a5631e2c22992b09e23371c92d4dd19ba23c427d4d3b51f21471e0738eec9a7734ec14c829d238d3f464e489c7143628749a6851b1e11393e3c984591c9d446688c879c9ed310547b4508fa166064c3cd908f0ca63f4273fc7871b1214cc73f8fa899ab037c7c74ced9ef64bca67bcad72203) (ReplayFast.packedGroup 6 0x37f29efc5ed1e8544e64f7937aa437448c731510195761e544968789133e1e2c9c9910115c62b9490d900903ca177489c521f8dd2487a7d1c795057a31947d1818d19fe034c9ef50818f361e540c990811be535ae7e48efca78f1e2497893c69c831e2469b8e4127c93dfe90a86e90d714a0e69e851d250538de3c4805b015a38da929c6e924a5379615e915d1bca1e52929d2530f39502e80892f315761e549ac940b1aad474e88a82c723a53ece8c68559122e417c4d08d989e2f26cc3c68f1323863c5a8afd26f0e354d369ac92ef269a4b52869d0f90ab224b2611ca0f26d93bf65c4902d22fe2c6c71d9039165a48e49268efca7d74fac69553638f12090c9b153c984861e6287bcf0b162a2c6267dca310f1a1e2c89a8c6d26fe33ec9b6527d83ea1e62748c78b056e3e02a08cf4f1c8643c4a084dab8f3a094473151d385a6474c35c52bf8ed64afc3cf4f398a6a3ce298cce7926313d7e29b85311c69449e8938788a7c71e2412193e29ab71e2c2998d5a9f1b1e3c26591ee9ceb39d43c34e09a5e630ac8664d0d958a3b4279ac557245530f60fc8798a11b42343cf52c985924b22911c799216e442a6e4c2b91b914b5696a92229c7b1e540da9072a14b1e7c2f89198a1534d44982932c9d130ec4744878d0ab242a4852878aa09b366489f89a09eeb08b47ba520d832606dc9064f1393663c4a945cb89224a45fa998d2b326624c169828ad6a3fb1e2412291fca5eb404497a4d4f8f12019c6a74df399fe37cc9454ef38f2a077c77952cfa59e41343cc52cf8f261e740d1824f259e38f473b82fb1e0e1e34163905d187a1e4c3ce824f05f645e46978f070f1a1564232924a987b1e24124803700ce30f40df8798987b11940ee81e1187a30e43ca8f4b1a7e1e6480d8f350f0e343494f8ebf1c1138f63ce82fb1e0e1e343cc8e3d1f1a3d7c0fc879e9f1b1e6482687990f3a1e243c982fb1e0e1e3471e8241058e093c82e8d5d011200ec6b18e450f0e4a7c265878e9c7b11943c94f5f8f261e7417d8f070f1a0d8c12791791a5e156473486a70ed63d7c3c78e3d24de495278bd37f22f636827afc79703d21e62929d1150de21e340be80e7006a3542656cd4d232549266408c8309b64fc27c2c789015e3e128e8c1f90f3e19940f4879703fa1e4c9e2878ea22307e43cf91110f3a19940f4879703fa1e4c9e2878ea2231e4c16981a303d21e5c0fc879f03fa00fc124911123a249243cf876b0cb632b4179930724a63d7a656ccad20da4a2478b52498f3649247c691d1222207a43cb81f90f3e07f401f9249213219946d593071d2136ae0fc879f0ed60b4c84c8665236e3cdc3c893ed1c9e36aa7c6d0990cca1e1c8a38f8d24fa01f4148820b21ed49269e2878e9b5735443c551d1a22207e43cf876b03d21e5c0fe817d0f223d9c8e8879b24fa43c492c878ea2230b4c0d181e90f2e07e43cf81fb03ee039c07187912222357479a84d71b5634fc092812124924f2498f8c230f161e1c29d8deca79334fc3b5803f0f2a4f242cf90d30f0e18dc94c9197069e1164236915f1f663dfc2b98d8923723f0a6d5c1fb01c6444401f80e70f22357468381a305a609240ee80dd03f21e7c3b581e90f2e07f40fb8dab1ad61e549e4859f1f424a647f94fa18f0e4214869878b1f4239446c590709ad7092401f81fd03f21e7c0d180e701ba07ec0fb80e31e6a0b4c88881dd0f2235746d587951ad61e4426b8d2f0ed6476402e85550156376462680ad041e1e1c8568d47280535ae8e881e90f2e35ac6b08c3d0416480484c81e90f2e07e40fe93c50f1d3fce3ca863709ae1dac2aa83b11fe642449c08f410ae61e2c9818d8922c536ae79a803f263e36ac3c591d91f161e3a869c795210a3c748694f3fa51234fc79f4d999b324e6c997929d201d51063c984651df137060db8dc0a2ff2c0c3cb8b8922fd35466a8878ca6db27bc9b6878e9bef37e42e7536da4f64db47868a0726f5375e3c582bd255d50b60db8dc0a3d713048f04f7580523dd2746c3491d193d769cd8d531b1d496e6ff925a9c473b947118f5ca8874dec6a99010a3b71e240be91da9c3b07a43cb52cf8f3a0b1c90751038db6440a7dfc7970e623efa74ec79121063a72784cf091abd4c6601f8e68a25f186c6dc912e9cfb054c73e4f698f161b6c7b4514f9e4e453aa18d04323593da61a28f689ac300fc6b04f079e0e1e726aac4651e7d46be8d787969b1f363c9cd932f253a43e2789d435137a4cbc89f89a121f14cde6d0937f13423cac99b899ea0434084789543b9b46410c81392bd287550fe6d19043204e46b4a1d4f559eaa1e3a65bccb70f253b26a1a8ec8a6632bc4998533395e24cca996caf1265940b65779332a4cb499481650a1a4ca2b728ded1bd2059369e5138da6a6db289c9b64d399a7227f298acd3913fd407669c901ca087410c4ff4da3a08640728c4d1891b4540468c490109b4346244fd4d999b32368280ccd992031363e6c78da0a787156c9e151bfa37e4c527d7c1011f5d40362f5900c9f8f137c7e34f119e221e7a619cc330f15445e64291169dc73b8c3cd5287a50e42828fdd1fb0f254bde97b878ea5370bdc94d53ed88ca4fb2a14c1f70f313c9679287889cff14d473f530da61a1e7a8e8d1d10f3d3fde07e8ff6a6974d2c3c94f8b9f161e4a7a8cf510f3d))))) (q (q (q (ReplayFast.packedGroup 6 0x48fe26585eb0bda469c69e923ea2cb4acc6e59330a7ef0ae40da910b27ee459270fd3cd1c3d50663cf84cb283134ee7f382091a75387e937930c9d033a046cc4ed1957240d47689332a6ef26d448b8787201e4f4c9bd9229252a4dda8e0c917201e1e1c9bd91c0a77f1e540168235032641cc3fc9308a81b41fca0386b89b930b241308dc8992f38345074c999932325c2974f559eaa340a9eac3870bd23eea6e4c1011b91501e73c9115091e35426b4cd690f11487e3cf86650ed6487ca039400992711b4a004e479c8e4db2a15c789048644a28c0c79f1d26167c2f991809c83308458453df937a3d72a0cc76b283139d66478e74a3031e7c3b586651c9246027dec4cb0f3d32ae65587970f3a496c29a8e791f7a1e7c265876b0cca1c9c8b993df1e9a1e442f58d3d258a3902894c78902fa44a295bcac316362b5c95b4c23940e308a7dec1f90f3138366d08d5326fd3dd63ca81af03c23dd29ffd2211f854f463ce879f0cca4f449ff4cab83d21e6264ecc9d079e32ac7068fbca7634ec4a154cbba2723c3472e5139a6fe44e292dd34f09961e7c0fc879898fb1e7c6e38c7d24b5359e3ce879f1e22359c65d8dfe9be711b49ff4c25984a36ea9fed39326653c5631985d51e29507e69b8fc09efb13cc7be4da79a9a509a755ceab252d44e65038a0f2272369a978d2f1218930ae93d8c2b26d94ee69dc92f2a6632b0c9984db386be36ca611d37f184546ce9bf8e46a6d3040c8f8534fa69e1e649b481fd26194d3e9a791b30f314d3e9a7848b07b60f4c410941f27fa48843cc8e791be6324c9ea940d03f21e62a06c79f1e8631ac2f5846d2321500e9798ac51f914f56410838d0c6e4f543c585550f2234fc3ce80e71aa24454164940303f21e7a9a7c799269e07e43cf534f9cf21e649fe934f281a1e241218d3f22e61e441119128a69f1e649a78799277e07a43cb534f83f21e7aa06c1e90f2d4efe9df878b0f3a1e643c48243283e1e6c2458d3f0a6a39e41c68727281a147c64c846d0206469c71f93d92246398c9a79074a81b14d49fe92211cf239043c8922527fa488473c85351c821e4439391b722be13dc63753bfa83e14d43cc879d27fa488469f8e7908b239043c8854b0aae4efca0686d30696389431b8e1f217d50360f487969e0f1e7417d8f06a83f1e64a0f940d06be122c1ed879527fa1e6473c91d11e721e6c910866524c23fd494c91d908da34f48d394010b0e367416f82db1f613ce60f48796a83f07e43cf51d18aaa1e6c3cc8d3f1f1647443c8879d01ce1e2c17d92211fea35348ec846d0206500471f82e31b56507a8ecd22120b550363cc940d03f21e7a86dc7891cee02ec86d540d8f2a4ff49108799281a1e643c4824327fa34fc73c8223225150363c893bf0f3a19943a2940ca77f4efc3cc879b03ee39e469f878904864d949fe848b23b23ce49a551d98f160af498f901f2532426c71f8edd20ea088c8ec53bf8f2e07a43cc4f398e4e0e3491091b722be13dc7604fef81ce0b4c6a851d183d21e5a720c78900ce39047e05249a492446a9fec79927fa07a43cb51738ed649bc8b953fda7fa47443cc53fd871a1e642458d3f1cf21e749fe86371fde20841e9855507b63ce49ea879119261e2c0738d51222a0b24a0193be9fdf1e647f792a527fa326c398838d0a6a1dac32d915f19fa18dc6998d249fdf07e43cf54038b3e0e343b58ff50e4e500c35c846d03d246ba952ce791a7e1e649fe8c9b0d964a9485f878b0f12167c7f78799263e1e742458d3f1cf21dac32d91711aa2038c6ae4fef83f21e7a952c7991a7e1e241218d3722523d9c3c84c9b8f32326c73c85351a7e122c3cc838d27fa1e6c952878b0f3a3fbc8ed878904864d9431b876b0e4e3ccc9168d2b0f3a0bcc6d590751e9638fa695cd2b244e02249128d292136040c2368e3f234e486c83a4d2b9a7e1e241218d2b25e202d47578d290bde4f728edc78904864d943ce879101ce0bec9b180672252476c6e192fd0112310c73b909b21e6398c9eb4c9b83f21e7a7a5c103244948b63c4805d245a3d2a799c7990f12090c73c8f331e7201f49e68c9325e207f475793dca7af407c9eb4fef9fde34fc3cc8789048634dc89487910a4214d439391b722be13dc6374fef9c4e1e7a9a7c05d269e3d2c9168dc2a54b1e649fe8d3f1cf2388485f4e1f8e4e46dc8af873b1c3d4ff69fe87990a6a388469392a50ed6196c7e08c9903f25002952c1f90f3d30d67c5879ea7fb1e543ce8799091634fc29a8e790f3607dc9fe82bd186a15543c482431c424c7c9b2909b254a407c0698e3f1dba41d402e934f1e9648b47f78c93193635bc1b58d311ada4afc7274c35a7fa39e424587950f361e6469f8791186a20841e983db06b20d7c83c87991d3a4bfa83cd2ff0f361e5429a876b25323fd43938d4d20f23fbc6b683571afa1dac8f78cc9196e35c283cc2bd0f3200b411690771b3602342368ed7280241e4a164c358f3a1e4417d80e703ee1e24121931f26ca476c67f909b203e310c61a8dfd1882340a9fec78b1c424d2c9fe879e9c430ed41d98e211ffe4f7274ece790f321e740fb8e9d08b21dac82d4e9d8f221e241218067225234dc044934b1d3a1e7a998d0a126614ac69588d009be718dc79c4c6b8f3e469c7a150bf86961e2431b90bf1e7201f46354dfd827a) (q (ReplayFast.packedGroup 6 0x44408693891dba454c9194ff9933e3fe46188e6326a20bcc5e98efd27262b5c56292f313de40427fcc79d0f36383c5bb8b89159e1e447868a0517522c548e58d031eca344c8a38ac51f9244548548ad726663fe458d903b2472502c84a4f558f3a1e6c39387870f121e6403e82431d46132c0fd91dca69f04a49a7521f8e4e245c80c8787284624b47ae9043257a28c49ce87890f3201f41218ea3045a50cc64a879d159e1e44265876b243e1e647b38790a43f1e6c90f853308b24abc8f0919d19b23e144da85572292383488e926526722cd498790991eaa2b3c48b90190f0e508c4968f5d20864af49ce8789192a4524706911d267250cc932879d0f362ddc3c88f0d140a2ea458a8d13228e445416882c31ff22aec56190a915ae44043cd8787005a0af4732940f1fd6454c63080b31f4944064cf910126662c6c81d92392816412a7aacd031cc649bc891521f8f3a1e6c3c3878900fa090c75181fb23b9502e4f7940aa61f2cd422c879d0f36383c5bb8acf0f221dac5d48b1522be41c4759873b15761b4485c8ac326a22b5c9c98efd279a2f4a9a7d1471a053bbe6e5904e99b314c466c53db89961dac9ed8eef269e14d41d88fc2a7574eac77e4eefa7b61dac777845919e13bbe3cc8eef03d21e5a777ceef261e1e543cc859f03f2487a987d30f0f2e07a43cc530f89964f6c3b5930f284211bc23687991dde19940fc9400a61f4c3c7aa8798a61f1e2c3cc8eef0ed64c3c9ed84cb18aa03f49b485370a6219943b584cb0e4e457c39e87871cf21e2c7bf9085005a0d7c1ac86e91d665024790928d270e41dc7cc90b31b5a42dc3cd8db5248240143638d050d060e2c793923f1f7d42de3c3802d045a063406a90b71f4d315648b9019134236648218eef0ed645cc8d68a070e4e1e64332930f1efe4f6c3c3878b005a50cc116913517522c541b183590dd250244da8f21251a2cd42e185c5270e403c55d907718aa47dc8538f7118ca2b94567913923ae4d0487a8d1100fa40c49718e39211e24ac5188cfb26a22c0c8669165158640dc9ac8fc91636414c938906120aa38ac6bd8b7d1a5a44145c990471c3e4532987c799261e3d560f48796a61f1e64236876b08de3bbc0fc8c6a9ddf4f6c3b58eef08b233c2777ceef1c3e1e6a6d6c787045a062c6d64eef8f323bbc0f487969ddf49bc3c587991dde03fc07e8d5c9ddf1e7477782fb01ce4f6462093db06be0d8c265876b0f161e1c98794210f323d5497d91310f2a167c83f879d0b3e0bec07393d921920d7c265876b0aaa4f2c6a693dd23f23acc79090ab1f961b3c88a94071eae3bd462f817f0a620a3c3d48d191c0541fe83f83b9216141fe26593db0ed61e2c3c394210e4e1e6473c907f281a35446248c431a9a4ed4834838721660f6c9d38fa51db608ac73953218f3a06741488f929ddf49bc9ed87990f224f2c858c1f906be4f72987c79927b611b423791a7261e0ee40fc93dca61f1e74265872708de11b48d3912327b2398c3c581030f0e4f6c73c876b261e1e4407390b11b1241ec84591e307b641d48348eef05ca4f72858c78b226a245c80c89a11b32410c23289b5201e4dfc781930f22721e447838acf27b61e643ce810308de11b48d384cb0e4e448c9ec8e6321622ae49718da3204e40a48de87951e024d441ac8a07166a1e1c3b58ba9162a437c9bc90372642196c6a68b7720d248e41ee8c9d1256250c8df8ac315ae4e4c8168b1b209639f48b553218f3211bc23691a70ed607e492a4e7d94624332858c79101ce132c39391230f161e1c73c876b045a07dc01692fb1b1241ec84591e307b641d4834805f21624f7473e90b6a61f11bc23691a70f324f6c9e581f927b94bee0fb93118f161e1c116802d057a4c4485b92faa7b749bc9ed4cef83ee33ba8eec78b03ee4c7c15e901f19fe426c8ee80d31db945763ce8f8122ba4c3c8ba9146a7b71e649ed81e90f2d4f6e9ed879909964d3c3b58535264232641c68e790f12090c89487911c4207e49e38f4727b940ce081929ea35728748d58a1a986330c461792d4990f321c6449032991f323c64890329853309c61492d4a7b71e643c38e791ad21e449ed9173232a1e5a9edc7870f321e2403e8e79048635a43c8876b0996387c3cd879d27b614cc22c93e5255e378c9f5879d09961c9c9ec9123041239829f5d1950f2d4f6e73c87870f32387c3cd878b27b64d948ca8796a7b74f6c3ce87870f321e2403e8e79048639143b584cb1c3e1e6c39393d92246398c9f5878b0f0e1e643c4807d1cf2090c7228e1f0f361e74265872722464f6473190751ad228143c88f0d122e4064a118e81208643ec6d1902713424b9489a8c95125a36845078cbb20522c545bb8485136a38fc804921124ca28c49798ac5214242a49db8ab9206a3b4458d903d20c2410459a89ef27a54fae7aa91311b6e4faa9edd1950f2d4abe69f919ca6cb1e743c4807d09961c9c9ec91231cc64d9480f90f31bc6049c0929118a6cb1e24121807d00c64d949f18127228d3d563c58f81228e44546f251dd8f1641d43c3807d045a00b415e91dd1f02506c7aa53b78f161e1c03e822d276e00b4957941b27b54f4e4d0878b0ed62ea43c88a051e1a45cc9e9904aa2071b6c881879c9bdf1e5c6df93d4a207440c6f78295049e480a7a7c79d0f3e3d3c80090f118c5) (ReplayFast.packedGroup 6 0x17b469e905aa87f132ca0d939f076250ec3b5853521161e2c9b48797071a1c9c3ce93d9188250fc3379275231e332463793471a1e05040138db11bae18dc3ca543f8ed6498c92a52758a6a4f2c93a539fa4de4e7a834c78b28761e7417d80e709961dac9ec9069188241d4a1f86710cde360c69e8f1d28423e2480f8dd5223243cc6f293b504da41daa1fc7990ed607e492a539fa8364e7ca1d879d0f2e4f646208799162a07e43ce89171c1e1e2c89a89a113de2cd4a1f539fa8361e5c3cc87270ed6499c9e593cea87f47146cc9043235a28c49ce943f140e2c0c3cb8acf09961dac5d48bd324aa41b46e9866f16ee46d44da900f26f6308c9329339273e38bc8b28b23164a45fc3148f7b280535063ce82fb01ce43246208db71a820b448a3541b8f161e5ca1d879d01ce132c3b5878902fa019c3cc941b0a6a3cb429a87970e4e132c3b58f6722be13f46374f2da31e31bc0b78f2d010e022469b8d5d213603f46208c51268d506e3cc943b0f2e1e1c93791a498a341d401a91e29e5b1e743c4817d00ce463c12182fb24fe3cb49a38d5d18a231028d2c78900fa1e740be8de300ce090c8d2878b05f6039c9ec9365188243246f5941b27c60b4415d8feb02d633ca88dd0a3223549f693e8e9ea87750ec0f48798a8771e443b587970e4e1e64a1d8f5522221e62a1dc7892796499c9e7c76b0ce219bc9e74f558f223d548b9879703da1e447aa87450cca1dac26592a09eab132c3b58f552876116494f86710cde4fc294fd43b0f223d5494f879703d21e6294fd29f071a4a0294fc76b09961c9c8af845909ee4a7aa1dcf550a6a1e44265943b0ce2196c337919b0aaa46a493a8383246a0e5438187091e3e3f746ba84371b0235c4750539f8f3a1e6c7078b77159e2ea49cf519b8f223d54a1d8f671c7626848e2892d1b1e410c95e879d0cb61e6c7078b77236e19bc338878b226a14d4567876b17522c5451892b523364d4c761939d136a43e49bf911d24ca4ce475783830a6a132c3868705218a13d47f04eaf97a63abc58291651c5e2c6c81b8b2d208243749038b3524993d9e8db866f0ce21e5c757c53509964d4c7618eaf09ea31baa1dd43b0f2e07a43cc539fa4ca4ce48b28e2f273d50ee3c887990ed61c9c9334f559eaa1e5c0f487989eab3d543b5943b08b233c2933c1f903fa499a9e5c5ed279550ee3c58799287603fc07e8d5ca8771e643c8943b1ece1e6aa1dc917203226846cc9043257a28c49ce943b0f1644d47aa87990f2215545678a0509961dac5d48b15166a4d3c5bb93db12563e042cf8f012062419c61791332452368488e933926a240dc91c92fb1eaa3acc3c852fba8423cf497d83b907762ae46568ac3136a2b5c7b2939322d63b44825506794621e447aa8b35269e4f6c4958f811e02167c5bb879d1c1e245c80c89a11b32410c95e939d0f1644d439385550f0e2b3c50284cb0ed62ea458a90671f023c045bb8917203226846cc9043257a4e743c591350e4e3d543c3879d159e1e447868a0509961dac5d48b1508da119423791a7136a36349e593dd2246403c69e8d4d1b564dfc88b8581223a4e3499c8f65158a3f2456b9333163627bc81d904f26cd419ea108da919b23cf48ae83b90776362c8988cad258e457c85589b51b1a36ac7018bd320ce39bc7b293391ad5412e58d904a9ad72b146b54f8196ee245c80c89a11b32410c95e939d28761e2c7aa87990f0e2b3c3c88f0d140a132c3b58ba9162a1e5455d802d03ee0af48de92e313de3e044fc911d158642a456b8efd1852323c6189341271a4c4481b9011284248e467b846526662c6c9e94efd96ee1e7470789a1122e1e1c58a939326663bf458d8bd320760bcc91c8dab20964bb497a53db8f321c9c2aa87870f3a4f6c265876b048647742cf93851d6647c46d48cd91e7a362c1ec83cd258e457c8558e070e763d7c7018eb70b9e3edc6fc93969d671e64236846f234e4f2c0fc93dca70b167c39385550f3a132c3b5938528423cf48ae8d8b22624b1c75986b91b5649bc66153858f3211b423791a7279607e49ee51dd8f0e01f43c5872709961dac3ca822d005a47740569385239a3b34677907b08da11bc7fb8d8b05ca50028eec79503f647729a7c7911ece1e627aacf550f2e07a43cc53658f1201f41218ea30e4e1e74265912327b24d947318035269d3d563ce8f550f36383c5bb87870f121e6403e82431d462b3c3c88f0d140a245c80c8da3204a508c4968f5d20864af490f8ab920561e5478090310b3e3254265876b17522c54518939d25c64d44830853308b24abc8f086d320e23e144da917521323832830d21f0f2a3c0456787911e1a281448b90191b4640943c39423125a3d7482192bd157240ac8188a31273a4b8c9a8879d1eaa1e6c7078b770f1232545c4876b17522c544d08da1223a2b0c56b939326662c6c81d906120822cd484a916b25e627bc8084e0da292451c59a8e0d240244741798ac317a64eaa7aac7991ece1e426a5cac515ae352a90fc799243e07a43cb521f922e40643c39423125a3d7482192bd14624e743c4879900fa090c7519433192a1e7456787911e1a2814265876b17522c54393921f1eaa1e647b387909eab1e6c5bb8e0f1eaa14cc22c92af23c2467466c8f85136a155c8a48b351c1a44749329339261e42647fc879b021e))) (q (ReplayFast.packedGroup 6 0x394a891d12303d21e5a891d123187a3e2c61e876b0f1245cca0d918f19ba3a8a836cc3d24de132c0fc906c9d471e648918795187a3a8c36d90c09d471e6c82887890486463c03e8ea32246506c61e87270a661e4426592af24de50428b9d1230f2230f4a0d922127ce45cc9e58e5119e239c41dd84530cde50028b9d173283630f49f392211d5a0b24265918f0f1241ac93793bb20024964878879906160c24121807d1aba038c69d8deaa2e7448c3ca91730db6430461e5173a24630f47c587990f12090c8c7807d1d46506c3cd8c3d27ce488489187270a661e4426592af24de5042891cc3d0ed6448ca0d878b1d5a463c8b9810127ed45ce3cc917303d21e5a8b9c791187a45cc39393cb279e499a8b9cc3d099633143ca941b1d5a1e248c78c3d099645cc393824300fa3a8c3cd81f924de3a42891c799224607a43cb5123987a448c3c893cb0e4e1e6491093cf24cd448ea0d8c3d27ce48848b9878b02023ab4265918f0f12448c016906b0f3206d4116824300fa460c751926f03f61e5c3938cc50f363a447d15123a8364f9c8918789231e1e6403e941b0486460c61e87970e4e1e547568ea327ce48848b984cb24de3a42891c79b24de4c32748c78b02023a4412782c9224644dca0892011a7e4aac86f53f7a7ee1e628b9d173232a1e5a8b9cc3d22e61e42756cead232a1e5a756c791187a45cc3ce4cb79586493a6eece7906c637727d9cfb318d943ae2ed90ea9ceb0c343cc4c3d8f3207e43cf50c38aae37ea8c7d18f21863e2c8c78c3d0f2e1e1c86183b1099614d473a8637196e3ab47a04cb7a31e30f43cb87270f0e0e3486184cb1a5246bc3b58cb69ceb506c3c58c3d0f2e1e1c86183b11cea463c26587990a6a1e543b58dc9192530f60f48798a1871e1c8618797231e30f43cd94250a6a132c97b50c383d21e62a12d18f0ed6506c3c58c3d0f361e6473a918f0f0e50943cb90c3076a0ecc8318d2709961e6c39287970f0e0e3429a91af081a1392693c7951b92349ca0050c38f2e463c61e87991cea132c3c385352836430c3ca8dc919273f048d0846f1925430e3c387970f36430c6948d27234d50960f48798987b463c3b58c3d231e132c3c391fb284a3e547138797236e4942a12cc3d2696463a61ece7528361e648c787870f1630f46e49425236e3e543cb926f278950968c787990ed6506c26587870a6a509261ed18f1cea1e643c5876b28361e2412182c909961e1c29a8c3d2526463c3cc8787222246dc9d0876b0e4e499a9d0c1e90f2d4a4e3c882fb01ce4a4c0fc94251a6e4e8492e9154a84b3f048d0846f08da07a4a1251118f0e463c3cc876b2836132c29a8fc1234211bc236911103f21e62888d40103d21e5a61ece750f32506c3c487950b3e463c3c38e250ed6040412782430592132c3748665187a34dc8289111231e19943b584cb0e8a4a82888c79105f6039c888929328563c3c9d08c431cf239dc9648df9033a17347cf85d70baa119494892a90ab6388a61ed18f0f321dac26587870a6a3f04237846d187a31ac0f487969ceb463c3b587991cea3f343ce4e7583d21e5a79ac7671e69463e3cc81f90f3d4d1e9a3918e991b1e1c1d88c8d1ce940b68169305266530be6178c2d184e1e1c03e94169b733a6c6258db8a6b307e43cc539988ca1bc49cc51c1936a2b3c8e0935918622b3c9ac9377191e3dea70ac4651c2950ee676916a9b7336e47e9541ba8361e7c0fc8798a80b2b3c99c9164a52705f49499404a837506c0f48798a8371e5ca0d87990ed63f32a0dd41b2876132c3b58f071e6e1e6c84c872524fa506ca1d8f070f36132c3b587970f3233160fc81fd20d93f360fc81fd1e853f3e2e68fcf1f9a33147e2541ba83607a43cc541ba8361e5c3b5926324de3d0a898d2150b3e41ca9f1c78900fa4f8a8aed15d22613d7635286af0b8d506ea0d81e90f31506e3cb941b1eba49bc7754f5da4de116426585331eba19c433793ee9ebb1e643b581f924a93baea0d84590ed633c4a1d941b1dd61e6c3cb879d27b231043c384590a66132c3b5878900ce3d74369859f22ea1e648a38d9527c53d7648b9019125a1e1ca118f5d20861e2464a943b00ce506c775879b0f2e1e749ec8c411c1e2ddc22c853316062e2456784cb0ed62ea458a8795157650cc972943b0f12019c0be941b1dd61e6c3cb879d27b231043c384590a66132c3b5802d0f324d946ca93e31ffa3faca0781731a814b964cf92e51b423c0c3cc81f71b2a35a49f182430072344c9fc9147025a04a44da914519764b8c8de8e2f166a46fc116941d21063b3c6e051bf97a646fc8b292b6a83749bca0d879b261a07e43cc541ba876506c9cf91a90f2e50fc7ce878b0a6a1dac26593690762422c02f92991a463fd42f58d3d20b54a663cb878b253214d4a1d879d05f6039c26593d91882316c83a93b51c7e42cc9668795057a4b6c68191771fd53e7626583b10ed614d4845878b26d21e5c94c91a9071a1c9c3ce82fb01ce3e742f585ed201a34f46a1918f264633246378c33268e34549908e85222a36f27cec76b0f2e1e749ec8c4109960ec429a908b0f164da43cb929901ce3e748c78c6f1f1a32849a38fc720ea18dc8f18795057a4b6aa1fc76b2836132c9cf8797287650fc691806500be3fd483485eb1a7a416aa1fd41b273e1dac3cb943f0bd6) (q (ReplayFast.packedGroup 6 0x30f43ce8e1f0f364f64878866f240a2ea42658d3d284236cc6c58e7b2246281c89a8acf1c1e2f4c59a879916ee28c47c593e128823aec6c689a1208646b44da879515764e74807822d25c635a474189ef158624ac9bd91c119ee2c2c816928a9fe330f47558e1d279a1e7c8ab85e70ed6374c92a879d1c3e1e6c9ec908921e219bc902935d1b1634f46d98e7b1fe2387c3cd8c4b057a245c80c8c3d1d5638749e6879f22ae179c3b58dd324aa1e749ec908921e219bc902935d1b063c742658d3d28424f746838d8b0e7e1ce48918a07226a2b3c5e98b350f3228c47c593e1288241f48f889a120ee410c8d689b50a6e403c4f780d3273a42e46b4937b1b5e36345819405159e1e6c3ce8e0f16ee2ea48bf8d4b18824ee27f8c7951d77455c39f87390c86132c83e91f11d7614dc7f88dfb1bed48168ab935d1cf61a9c9028df9264d387670e8798a76738743cc4d698ed6362ca208f8b19f5312e75593cd0f3e1dac2658c4b0f153aae9e6879f0ed6132c8ab8eab0e8619949504eab987a1e240be879900fa387c3cd879d01ce3aac6b491fd276631141698f2521d239dc84d8f8f205e05649194d699ad230bc3c48eab1da63aa461e9253006a1e7461f814102fa4f343cf84cb1c3e1e6c8ab879723be44c429a910f0ed640cc71f8465232646dc29751df8f1230bc057879900fa1e5c11591df160a30f401a8e33048e08fc3ce8eab187e2ea46148acf226a463c70f879b1c1e2e244969435279a1e7c3b584cb17a62cd45bb89171f4a3eaca118e811bbe50c45188d79273a40c4717924f0f2a2ae47298d911fda4492887d25b221d3aa60f38ea89fdb308c7f6524f8f2e1e6c15e931f0326493c7824c2f987a1e74073878902fa1e6403e93cd0f3e1dac2658e1f0f36455c617824f05923d3c3c48eab0f3230bc8c78c3d279a1e7c3b584cb1c3e505470f879b228638f43cf8e250a6a1e74127900322620adc16487891db2039c0be807d0ed6132c8ab934727f6334c38e8c5718d2016c6bb823f22260bc48f693c325213d3e3cb90890bce1c9c8788ff11e9e4cd477d8df91c6e3a3aa0ac79d0f36093c801879904560adc16480e700fa50548d88e8724de3d3a617cd69185d4fbe8db85350cde455c2f3876b09964fbc7e1928324b618343088f5c9ad3463c9e6879f22ae179c3ce8e1f0f364f643b58dd3211230f426587991ad24692617ceab226a463c3ce8e1f0f36383c5c4892d279a1e7c3b584cb17a62cd45bb8797160a44c46178c991c3e3aac3cc879d0f121e6c98f924f1d56387c61e879b0f2e1e7415e87991bea4f8a64cc79519321e547808ab917522b3ca1a876b14624c6c92489b5193e2684636903121f250c4717913918464e6a927c79703e6426a617cb050f2e2ea456791350f3a1e6c7078b89125a50d46d18789166a1e645bb891728463a048219431204e30bc3ca8ab91e0236448159031227238bc72991251612493c5618a31184536466c89149134238b44da4c2f8f361e743cb8c2f1cee064c15e931f1f2e36ba71bcc691c6e35dc96c4eaba31e1e2c3ce87990f1201f461e93cd0f3e1dac2658e1f0f36455c75581e90f313aae3cb90890bce374c9ec8d6923fa31147554d698e4e1e74073878902fa1e6403e879b1ad2378c62086130c1e3e1473c8deb1d8244541c38ea69d571e743cf876b22ae42249ec90f11d55463e8ab93cd248e1e5c0f48798987b455c9e68791248e1e640f48796a2e744f448b53e1934231b46cc846527c2245a91ec7630a6e1b3c91e53e38f12019c62093e2a4931164924531b9b26464a755c79d05a63aaa980c2b720ca4c029cdce531fda4492764cec92735312e299845923e1416e3b5905aa83738bc81c4e31934231b46c78d990aa624b47188916999b11bc6ff4cb78f2a2ae465b4df18c8637c2873cfd521ce333261fc10102fa30fa891c79f0e8e42227f6cac3249e2c229a3d1b7234145462ab9150993314d4851925b19313e163c887891f0a019c9a351578f32455c7f68796a2af455c891941b18964c6c8b982fb187a132c8c787272036426412782650f361054937910320021e549109222a037455c61e901b2182480c8c7941b1d4641b280dcf8b0f11430661e915724061e5436d90c0a407312c891917328360bec9019157187a463c3cd901b1f164aba8abcc3d0ed61e648ab81e90f2d455e3cc9157187a132c66253258a6a4c928abcc3d0ed61e6c8b98c4b2246506c17d824f24061e2c0808c3d0996463c3cc901b255e455c3938dc9187a506c8c784cb22e6312c89182fb0f36093c73187992406406c95791570e4e1e2c9028df90202039c2cf911f27ce45040e3926f1a6a07ec10d9255226e374c7d78d8b20b650848118f3f22ba31246218fa49b931e548578dc904da47cca10926f226d4f9e3cc8f070b3e0bec127920320364abc9028df927ce0c2c18492132192089c11e926f040a3eb477d90eaa1930c2c17d824f24060c24909878b051e039c8648e630202421c94287a9282205c47bc8cf502d24572a08c101210e4a148c352af8f1205f46f14ea3a4423372625cc3d0ed6312c3cc915783d21e5a625cfcd0f314b2612782fb033a0a449645325871a18dc9924e9b9d36312c9bc83490bb2455a8b9c79d187a45cc3cb87990ed63f328b9c1e90f31448e89187989ca72ae43ca8acf1e02) (ReplayFast.packedGroup 6 0x1e2c6a2909325be496c88d520b8f26498c3cf876b0f2a498c3c9878f24161e643c38ebf0f3e132c29a81e90f2e1c9c1c692d7076646bc64284e5197249bc9fa520ba4c61e7c3c9876b0f1a1e4c90592630f1e455c64687870f3e1d1c26591b7254132363c6879324161e1c1da83b30f1e455c64692630f3e132c7f387431b8e4a827f3c78d21761e72905d2630f261e7c3b5879524c61e4c3c7878d22ae482c3ce8fe70f0e32ac6b3879f0e8619947ac4d678f3a16243cf87430f0e14d42cf86650dd2428c6b38fcf0d89482e3c6920b020231643c7879322ae3234931879f09961e1c29a879b0f2a093c164876b1fee4ffc9358fc123424f446668d3f1be637fc3c88dcd19d6471a7fbd2630f3e1e4c90587990f1a31643cd8ff7049e32343c7915709961e1c29a9301244a1e7c3c6915702fa039c7638f7703e61e5a912c791199b1e7c3b58ccd2449482e931879f0f261dac931878f0f261e348ab920b0f0e42d43cf91b71d3142d63c992630f1e482c3c691570f3e1e543c3878b0696132c90b90b50da617c42ce90a519ae495c78a8d870bae3cd47b68ee4a4171e543c5879324c61e7c90591e90f39482e3c690bb191b498c3cf87930f1e1e1c3c48c8d241646a43c6520b8f121e7c8ab8e1b0ed6482c7744c8d8f1e1e4c3c4878724c61e7c8d4879324c61e7c3b58c8d0f2a3f9c3c387890f1a31643c7879322ae498c8a0921524da1e443cf84cb0a6a0ec43c6908b0202455c70d879b0592093c0738ddd186e46148518d4d1dda43c47a885f11a7a4642936c79d19561ba493651418f1a498c3cf8c590f1e1e1c3c991571c361e541d88fe7099614d43cd914127fe47c492d8d3d0d5616146f85141a2ae45043ce8cab0b121ba46f84c8d8f2a3f9c3c3878918b21e3c3c992630f3e32343cd876b0f221e7c265853507621e348458e890f2a1e2c8b0834b22ae190c70d92730f1a455c3c8879f08a637fc788879d05924b22939d27324b63a343c586d3230e167c6634e8da3d21e72663ccc71d1a37827f3d2630f3e1e4c3b5878f0f261e1c9318fe71caa1e7c26593709cab1e6472a8fe724c61e4c62c878f0f0e1e6c70c879721223b148765091a4c61e4c3cf876b0f2a498c3c98c590f1e1e1c29a8e551c321e343cc81bf0f2e1e6c7f390910f160d2c3cf91570e8e0b3426591fb1aae0c2c184922b1a6e0ecc63e879d049e3cbc7a48d3f232e431c229909f0da63da466b8cdb1ec232fc6e24ec5876634dc0df878d1d8a1e7c3b58101056e455c3a39091007e0b3426591b7055e42949478d3d232e3af46678eb91ac943b63c6879f0ed61e1c29a915709964894666c79f0e8e46846664ec58f3e1dac8ab8747099614d476290ed263a33327a4c79d007e09146678f491ab2436c0d1820d1f2148ae3cf84cb23f61e541a5878d22ae485c9158e5723fe3da46ff8cd719b6495c36987210e3a430c7b04d5788b243b272acfe724c61e7c3c9878f0f0e1e643c4909123521e32848c3b10a6a1e7c265855527fe06fc8ab9091242e1e2c3b5931d1dd342947744fe78f2631643c792630f3e3f9c3b587990f221e6c7e692ce9c331e7c3c691571c3200fc2f38e550ed649627f3c79703d21e6262ccc590f261e3c8ab92630f3e1e54714878c9d6b1b2c75a4c598f26498ca0c878e9d331e7c3a3926f1d313dde3cf85e70ed64962666c79f1d324f44666535fa14637ca797cf2f26be36ba964c78d05f6039c9648f7718b14dce95993311862323c9b98c22a5633684507509d984644ea7f2c5531fc9346e9798fd12199391e7238f2b1fa2268468d50b58f1642d42cf925b0da64274958526b8a6a0ed423790a324b649aa9c0ca0f27593ba669e91f4a46f48dc5ba4f5989b617cc7ac53d18ed613642368fc0a187152c8614d65a7da135c6b293d11dd211bc9c05229a4524622614cb1918524dd27c9cf93100e3f9a8d1c55b0a9a3bfa98ccd3f263145f6618917ca733167c9cc5165959e4e749719165256649ec8d591a2a6fb4df44964d4b9a962c229a4cba126913bbe5678eef1aad48de7079236a09b406482651ada62a46b29a4d207269138765818e5298971e7c3a38dff1ea1483690687949d571e244968c9523114916922879e9b33405468e4d1ba31249ea9d1d3a31a363bfa6a9cd531b313a565d48e949c3f2e8476a4e598f16396436b8ede9ba31e7c39c9088a08f34fc7ab51fd8f1201f48fe5199a13209448cc50419c7640e465e9041208d354e6a992769d932c6464393749b1f363c6a98ec89cb31e2c72c840f1ba23f529d9d0151b3d30f65bd8c3ca6b72b3c8188dcb2379411e822924d20264be468e8ba11d2a405282bd057173d481e9039046987b481c5c95269963a2cba81dcb1b2075409e58d8b2e9b47368c813501da03a409a809cbd32025405e5e99016a02b2f4c80a4de99bd238b49344df3905e37ca7b4d4270f3d44be30b912ea7c34f843c9505ba0b61e4a66cc4c119b13cd679a87929f673ecc3c94f159e2a1e529ead3d50f2d379615b8de49fdf3fbc3c64e8d9d1a1e2a63dcc7b1ed135e66bc87929dc71c9477150079b42401a718ce310f2547ae8f58792a7db4fb43c95189a31236866cc8da0a79b455c9e6879f187a4d6c9d94c3d987a387c3cd8f07279a1e7c7558c4b1c3a1dac8ab90890bce374c92a935d27de3fc461489172032)))) (q (q (ReplayFast.packedGroup 6 0x2c548d6939d25c64acc7179027252b48e484ed24d1855409e58a90ef204e44cc99f8b1923964272615c79d1712383c90351b38c0e2c52914d27b245246cc93d4ef3a42a3bca87bca070f2226cc3c5899f21ee43e461551b3a3664a548c44c8fa6ea323c6a54c29962a2c0c3cb90ef204e30a49bc50098f1224b464a9008989f1e7473b824f22aa313c9075319a6321e22764cb03266244ec581879721de409c7648e6c9ecb4934877902722664cfc58c91cb1eca3432872c78b0692127c8728f6ea52f486494b4f6f9ede1e2a8e1d04d13661e348e192b0a52b4a549ca517b925a3c4c4d9878d22924ac6958917b26d53dbe1a48f6ea633391498c91ce98634dd46188d0ca1ef3c4c4d9878d0f16267c79590f926d532f665e90f724d14b7e96f8eb4987b30f482c903a9c13281c3c88e09269a4e4a81dd03b2092405c76a8d1ca5df4e749774d4b9a964dd48be92f2a31b1e4c265918c9dab405476a8b9d246e415a8a5d14b1c3d4bbea0292ef22c939065818d4aa46f48dc5bb501d9a7240727e6d31520394db680c9314a017402c6a551b3a3664db27cac78f0f26455c3cc8f9503f21e627cac79f0ed63e547e68796a76748e49d95059970e41647079348a7234e443cf4d0d9a1a390284ed09d26e940e681c92c12659481e97c920720253a56652862b2675352e5678d4aa027404c74a8d98a76743bc822924d20264be474a93b2986330c46478ceca5731bc495c512f9b7e12ac8974d0f9a1e4d029c9d3931b96391a64bcd8f192d42de3ca80d304de42da80cd0191aa641329efcf13286a4f7a80bcba3202d3b565d18ed49e072e8480b4e9597423a5281dcb7d171941665bd9058a1432b1485050139752404a9a8d35120754cb6996903a9c5f38bc81d5037a6a240da81cd32d207136866d08f02a6ff4dfc7814c2198424cca723cc2116154e4e9c98b0aa66f4cdc7235139a2721e4a75ac6511d69510ea21933c99b333643c94c7b98fe31ea99bcd8f266d4d6e814935aa2af1e640fc878f0f0e1e4c3cf91571a7a3fec3cb85e71b264f1267cccf90f3d34f68ab87930f3e1dac3c384cb1a7a1e2c7fd87970bce4f148db8e4e9a7b455c3c9879f0ed61e1c29a84cb1a7a1e648ab879328321e74668879b0f1a1e7c3b592790f0e132c98f909b184a46dc9fd4c258f3a039c93c817d19a24c7c61291570f2650643cd82bd0f3e1dac3c3853509964d2c9e88fc108de040c6ff921727f642646a68df51a120e0c67f80d31dc650e4884932b1fc1426e8ab879328321e74668878d24f24c7c3cd8193057a426c3c84d3d8f2e179c84493c5236e19bc7e08d3d0c2a43129fdc2bd0f3e4fec77180d31b75485e3cf92171a9a312a93cd2790f0e1e243c991570f3e1e5c2f38e1b0ed64aec9ee534d959e43349a68eeea1371e6c93781f31b5e491484d8e8725a13c5e78b91c32701455e3c391570f3e1e3c3c9876b24c61e7c26587271b2649bc7a65439a87241ba8a7c49d0942453a9c8c5ed2721363e6c7904ca4c73e543cb51578f261e348ab878ea11b1e7c32d926f2119334666887930f2a1e3c9318d2903d21e62931c79903f2498a89ccd932879498e3ca878f0f26455c3c3878d1d7e498c3cb9139076649bc9ee51398f1e1e1c3cf879322ae1e3429a913925123cea931c1e90f314bbe977927a9faf36e477f85511fad482e58a8e3b21dd44e63ca878f0f2644e490592630f0e1e7c8ab878d1b2650f289cd2630f3e482c3ca87870f1e1e4c89c8d93287944e6931879f0f261e3c26587870a6a1dac3ca878d2272369c3c392630f26482c3c7913923ea24b43cf876b22462c1482391510e8e3c3448a90190f1a26d46a990431b4650643cd84cb0f2a46043ce8e0f1712167c6948b77166a38945d48ab927f6429483890ab1eb21c743c589a11cb634f489a9007286e397481591bd1ca638bc8208b09196e28c473751398f1a1e3c931920b0f261e7c265876b0f2a411c8c0879d166a1e1c29a9139236e496c3c6878724c61e4c905878f208e1e7c59a91390ed6132c337879523021e7469e8e1b21761e2292dc52f24b6428c6a68e1b21761e2289ccacf0f2a3c0455c891520321e344da8d532086368c8d6902b20621e3c931920b0f2650643cd879f09961dac8c0879d1c1e2e246948b7717524fec83887270f1626845829135201e38bc89c8e5320822c2467d8cb6a08f1e1c3c792630f3e411c6c9926324161e4c3ca879f287a411e3ca92630f26482c3c787990f0e411c3c6879924c61e7c90587950f0e1e3c3c984cb0ed61e448458245007e35148f2879d195619949af86e91e41422e3c8878d0f1e498c905879328321e6c3cf87950f0e389426585350ed61e241d88e1b2116446c78386651a9a1e747f790a29e0f4fec38e8f071d2639247ad86090c1634f479092c50dc6496c8b48f449a531e7c265876b0f0e1e5c393838d1a5242242f393fb1f7635348db86052189411e3c6879f099614d43b591f50f12091401f8da70f3e1e348fa87891a8a1d1c26585350ed64fec7ac90a51a7a411ca0f93e51e42348c88a8d511a5e05747f18fdb09c2496c85184f11efa509a6d3d1b70ce219bc90b8d011a7a428c92d852ea3eb1e7c3b591f51c3611b42378da69a8b132c29a876b0f16351422c86d31c9a507c8dc911b212617cc9784fef9cf23fba88dc4cb0ed6) (q (ReplayFast.packedGroup 6 0x4d663c9935926aa07e43cc53558f3e1dac9378f430f2e07a43cc5359a6b21e4c9e6878d08ca1e543ce93550f3e132c3b5926f261a1e6c3cc93ed0f321e4c9aa879f24de4c343cd876b09961e749ac93cd0f1a11940d181e905f61e5c9e28dd327b219bc92f93610f124ab4687930aa55b1e643c993cd0f1a4d543cf876b08ca49bc0f487971ba64f1433793610f1201f4986879b0f3a4f649ac82fb1eea132c3c585331bda4ab46b181db252d4fb63c8855327da47ac9d48f570f16362401682bd277e311c3cb925927b243c46294d0f815a343a9aac1f90f314d669ac87950f264f343c693550f121e64116855921fe323c01686f108ca1e7c265876b24de4a348c68cf12686385ca1093a7261a0ee46c58cad0f363c647d39386a6ab43fc6478793279a1e3423293550f3e1dac937930d0f364754a048f4322621e5a8eac79326aa1e7c937930d16ee1e6c6478795279a1e34378876b08ca4a3426590ff23aa2aec4d98a310f3a1e64116807d26da1e743c993550f3e49bc986879b0ed6132c87f8c8f279a1e3437884650f2a08b403e90270f264d543cf926f261a1e6c3ce8e0f17122ddc3b58c9521fe1e5464793cd0f1a11948ea8abb136628c48b3807d0f2a08b43c993550f3e49bc986879b191e4f343c686f10ed6119494690ff005a44c48398193241a36bc84b9159043a4c240698d9322b63b747338c392361459e3cb8b0322ce4f149238dd31e16245c59a866f140e41349b091ad229245ec9ce92ef237a506c91c9207249a32f44f78c30a04f07a417d879722ce4f146e9925927b2245c59a866f26c2409c2a991eb09fe3b347348d5f015e02b473c8e7726c63ea40ad81571cbd4db63c88a051e1a154c9f691eb1b4a3b3448b89a1015e02b49b68e77257a4e748de91c9261a1e6c3cf876b248a466477851c9962a07a43cb8b03278a362c59a8e2e9cbf397c6db50278f264f344d9878d26aa1e7c3b5926f0f2e374c23293c50cde4d848a4904d261a2ddc3cd8c9521fe323c567879523aa2aec5188a07235a45ec9ce93ad237a409a618ca07159e435c9d6913b18614d560fc8798a2cf323c3c993cd0f1a1bc42328795251a364c8b38f1926a943fe87f8793279a1e348e487910aa6130464784650f2a1e2489e8799215e06d49ac879f0ed649bc9c5930d216e1e6a87fc793279a1e348e487910aa613043ca8c8f08ca43fc0fc8798a1ff1e7c3b5938b27da3d5c6c48799045a43fa8e4cc8f0f2a1e4c9ac879f09961dac937930d23921e4c9ac879f24de4c343cd876b09964dec3ca8c8f005a4f343c684650ab21e6482d942125ba4e9c1168fa7215d47263c491c91e86390c3cb8e8703de07ac11a9080a3931e4c9ac879f24de4c343cd879d049e1dac265937b0f2a323c15c802d279a1e3423291c90f2e49646e9925521e2364c337936127f234dc3cc8cdd045a347c0da880121fe0aa47b98c391b1233546818c691ead4fe68e487930f2a4dec9ac879f279a1e34937876b0f2e49546c98465191e132c9fc8d9b0f3243fe3ca82b9005a347c03e8f1b21fd47263c9935924de4c343cd8795191e00b48e48798a2cf1e5c3938793279a1e348b39344a6f7323c3ca87930a664dec3cb8f8b03f21e627c5c79f09961dac7c58ded24de4d2c393908d25363d0c92a87891a7e34dc3cd909900ce442c3cc82a91a3e3ff466a8db6a6f707a43cc4c8f8f16323c7c5879903f21e7a647c793279a26cc4cf91c50f1a1e2c7959277262a2b3c3ca91d5157628c43c4892d192a43e49bf939d237a4b8c647937b0f3e132c3b5926f211a3d0c92a91eb0f362ddc6c98a0721ee1e6459a8917227643346109039247239043c993cd0f1a4dec3cf878b24de323c3b592550f3247ac3c89099099642343cd872721fa43c49a58d370a6637b469f8f4324fe4dec647879f0e4e49bc3c984cb266a1e2c3b593cd0f1a1e648f58791269634dc2998ded1a7e43f437891270c1e184c96c527f962a49fc9a092f89c8330ac92681e91c8232f297cc79326f61e7c2658c8f0f161dac8468b77279a1e349379255166a267c3c48c95136647ac5038f2b125a28c46c98917219a2b3c55d91c524ee4c5487c937f273a4b8c87b913b18421e548ea91bd207248e4804879b1e861e747078b8921de493497c9349225648c458c89ef1c114dee0fc8798991f1e5c0f48798a55b1e4c9e6878d271633c49565167877e459a9a0cb232682081492f4c319862323c7e8937aa3134934905d20b231148ee3c9876b232619bc8da50b78f2a1e2c016822d275250847d3c795057a3e9c85b923a9b3f367c62e8d1ca55b34fc9564d0f8f121e543c9822d048a01f49858ecd18d334fc6345189a2762c548c453f9845a1e62813d02727f22b3c9718b03162a44eca029039247230ac92690ef1a1e30a2959d3f325664272623c795188e4c2e3ca822d005a06bc9854fd78d923f5a7e9c78d1cda3f4c8714fd78f1a3f5c414878d1fae36e42128fe906b639b29d9d3f32765313e0568c4e99ab1e741498cd4a45f48bc9609230a45f48c49178b23164a4cfc82986292875314e629879c9f531e740c7819d1f51314e06a829318a63e0a717c789192a24b44d9917b24f64cc471792391eca30aa84ed23921de4272813d2e316062c544d9878d204e308c9b98c87227638bc6149294a3133b246448c28a04f) (ReplayFast.packedGroup 6 0x1e343c891571fc94cd67ca91830f2e4ebc58a8e4b17122ae46728b35192a4cd473691b4a2931e4c9e689b30f1a3e5480791491342113c9b051b5a3061e5c9e087931f7a2c0c51893591e024f344d9878d1f2a2b3c7148e971e264f146e990fd1b2640dc3cd8b77236a455c48b8e0f229235e450391ad206245ec9ce93f3275a48e489d8ec926dd4cd68c18ce5275e4d643cb8793266a4f047de93cd0f1a322c1ad85d90de2119474b93c51ba643f481b86a321aa455c6b990d119463f6299ac79727821e4c7de9334a75f4ebc9abd35923061e5c9e093571b8a1e4c9e6878d0de2167c86792e91bde4f729d7d1830f2e4f043c98fbd279a1e349ac93af2112374463b86f10b3e119491e91bb255237ec97492a727aa180430185d0a75f3a5c3c94e4b8f26460c3cb8e971e8549de9e689b30f1a40649ef9277122e24b48e28e4b134133968c187970f261e746728e971e8533968c18ce50f2d4dbe9ba924d26de411682293af1c5240545bb914aa1a71e2c4cf844f21a547ae9e691eb0f193c4e3c98fbd279a3c4c7d98c35125934de3c98fbd279a1e342328f951a6e01f49a18788a61b4c343c94c738f3207a43cb4c4f815e313a63acc7518e631e2a17d3590c6e50ba95cc78d08ca4ae291ec635247944e69ac91390f3d43de9e690f69f674f347d94d799af23e5280ad01520a23c0a99bd3370f1d396672c9358a3a70b1c8e9523ba4761e7a6f7cdef26b14e3e9ac938f0f3d43968729358992f325c8e153d5a7aa4d629c5d38b0f3d4d5e9ab93589b27364c3cf4d5b9ab64d6263dcc7b26b150ce7ca94330f3d405680a8d9ea6b34d647ca5015a0a24052869d0d30f3d47a68f4879e9997332c3cf5157a2ae1e7a6aacd550f3d3c8e791879ea87b50f43cf51afa35e1e7a8c5d18b0f3d3d8e7b1879ea37746ec3cf5343a6861e7a714ce290f3d39ae735879e9b17362c3cf5193a3261e7a953d2a70f3d384e709879e9c5b38b43cf4e4b9c961e7a6f6cded0f3d40de337879e99cb17bc3cf4c778e7e1e7a779c73d0f3d4a8e392879ea58f1d9c3cf50f98ce21e7a869c79321a643e28f4cf9523d24d643c7530785e64c1ca0992c6a3a73e5488a91d325463c8477951798f1a0d8c37892b91b8a45e263ccc7918ee33926a7cd3f0ab2353a6c7c789125a32546c752e38f2a3c045678ab9162a4b8c81b93511c76387299dd33b1d2a189c6524e95a6763a52673cce719c23d4a943c79d05a640ba865d0cb250d332e665879aa79b4f347ca53fd96ee1e6c9718b1527f9455e3a29157257a1e349e6878ea7fb44ec9fe932d247246246154d558f261dac6aa533b8c42188c99d52bd8f1e1e4c95e876b23d543e680790f9122e4fa449652bd8f2611943a291570f1e4d642cf88390f1e27bc3a29157279a4af44d9901d14624e748148f0d0f26154c69c8c5d243a245c7d989a1201e1e2c6718cad125a48a493287990e8e090c7ab8d891b524d6466c8e351b4a4e9459a9267162a1d0439d90f11c521bc43cd8b771bce31743c586f10e8a455c3c793591c521e6c6f287990486362441c8553274a4f3493390f10ff6460c15782a905621e5c39391791cf20d84722916d1c064e443518c671b121e2c3c793cd0aa63c747588f87217a143427c8f0898cf43440168c671ab9380e933926f27b9379ea1e8de70ce219bc38486ff0d92380c0f4879716063adc6ef83872712361455c84ff1c5d3ade8ab93cd1e1a4d6458a879d0f2e2c0c7dd8eb70c4a33a473992cb0b66083c55c80671c5f28147175179a2f239a2656c7930aa61e3c41c8da90e8a455c9ac8c5d19b238d46d293cd0f3a43c41b18e1707720f64656878f0e8a455c2cf9358995b32b49658ef724960abc86c4ce38f1e34e462e8da50e8a455c9ac879310721e2470b83b919c61e241b187930aa61e3c41c8da90e8a455c9ac8d3918ba336471a93cd21e2167c378924b055e0aa48bc4ce38b3e32b28bccd2f22f2338a69cc78f1a721e243c988390e8a455c9e692670ed64b9c3788e171b164b0ca0091950f2d48a64d092290f1534e67ff8a3113de1d148ab878f279a26cc69c8e3122424e743c9876b0f161bc49ac8e290f3637943ce8e0f1072154c7ab8d891b52336471a9021256a245c5bb92e728521d1c8ca87970f32308c4d08b351e1a499c58a8b890e824f146c58eab24f649949988e15036a1a8c8688f1d1e3538563788b030f2e38547eb93b2a57b26cc69c8793257a448427f8f131dce4df278dc78b03f63c6c61d9064a6634654581879900fa50149988ecb157150a63c7874522ae1d1c8ca87970e4e2c0c3cc824300fa1e2c61187930aa620e46d489a1166a27bc9e689b31a72407478693591462499c58a8b890f3a1d04a148ed71e6217bc1168ab91b2e1dac71492e7256a1bc471893c51ba633647ab879b16ee245c890866f1b1638d47078de5273a3aac8de927b26623bfc84c81fb0f163c6c3518ca721a23ed47588ca921663f7c27e93bc9dff385471793b30d923bfc5024c238e8a455c2cf9358a4cf1e6438387010e16499a671c5cd19c639a29e6d3cd0f2543de3c5899f238a44fc3c68793089e3cac4d98a3121ee308c4969173201d3e263c5802702a23e2277fc7890f264f343c68eff234636e47e985310a223fa49698d169f673c4c7d9892c9fab1e2c7ea8e110c4e453a805d00b1979))) (q (ReplayFast.packedGroup 6 0x39163c493830f3a0bec74b8f950f1e4f349ac8d5b0f1a167c0d184650de245643cc807d1c8a4c640ed90d89e473ef43c75383a7061e349e6878ea7074e0c3c98f2326b21e3a970c78d1bd34f343c74d5b9ab637a49708de923061e5c6ad87932802460c3cb8d5b27aa1e4c6f4926f277550063ce926f27754f569ea879b2802460c3cb8d5b0f263ef473a87891bd231747ca82a91a420aa43c98fbd0f1231749e6878d1f2a14cc82f91eb1afe34fc3c8879900ce313c7b54d218f162cd4690926f24b21e648ab807d045a1e440338c4f18e23b32690cab90f264d648c18797247a356c6f482a9279a1e343788b891a424f543cd9089162a3ef462e940125523e5473a8789192a49bc92c93c90f32455c184830b00fa1e440338c4f18ea38cc7fe93a31cf234fc66091b49a4337a49ea879b049e422458a94010f263ef47ca8e750f1232546ad8c5d279a1e34690855b258e48747ab93a50f16362459a924321e2455c779879117120ac4154879919aa313c184824324124ae46578ab924de46d2921d1830f2e356c62e879324de49629ead359279a1e4c714878ca113460c3cb93c10f26356c62e90890c0e4f54309860f24864f343c693591d4a4f72a00d3cd0f2611943c64e75a6b24f346ad8de90f2639d43c68e290f26356c9ac8de923061e5c73a8fbd279a1e342ac8c5d27163e54a00845f284232046e7879d0f36093c70b93c10b3e0ac4154931724964c1c8bc8f891a5e34448aa5401a3064f343cb8d5b1bd21e4c73a8c5d0f1a3ef470b94011b1651026cbca311b2e50cc55c4dcfa79a1e343c98fbd1c2e373c6354de9a79a356c62e87930f1a11946f48ef920a24f343c693591b1650f26f4d3cd13664d643c68d5b1bd226847908917201e1e2c5188f950f1224b464a939913de4cda9ccc7931ab631749e6878d26b24e643cd8e011e461e74707859f08ca1bc435e86c923162c5459a8b89146237a44d08f950f12325479089171366460c3cb9019262a24b46d0939d1e022b3c6bc903116ee2c0c99c940525664d44899933f2472472c90389ef2016493287ec79327823ef43c8915724de43f2700cd5b10061e62790d3591ab631743c993cd0f1a11943788f211b2607e43cc501998ba4f344d9878d20324f7c48b892d1c024f826adcd5b03f21e626adc793279a1e346ad846526b2167c378918314623c044d98f95159e3ef47169193227238a474b8f131c261e2c4d0903721f2245c8a493150d9248ec3c4892d1af232548188da1273a462c69b93311cde27bc7e84d37962a28c49e689b30f263a5c78993151f2a32546d0939d0f3234dc3c693591e461e743cd8e0f166a1b245bb8b891f7a1e5c91e846516064ff49d98ab9234608b42d985b51ffe3d5c73f8ddf1cd54ff63ce879b1c1e2ddc5c48b1527fa4ecc7379133267e472a7e8cfd12451462e3c993cd0f1a11947de8e972552460c3cb93c126b248f43789243231633e46fd92e91dbe4f549ee4d5b9ab61e4c7de93cd0f1a4cd43c4855923061e5c93793c51b163552992c793264a4d626adc1f90f314cd69379359279a1e343c993351ab6460c3cb8f63071a245c4d9878b133e28c47958e271f2a32549758c7b22c224b4737935723894bae8c187971ec60e1c3c98e2727b947168e287989ec74cd43c58e27258e460c3cb93590f263d8c9e08fbd279a1e349758ddb0816441c48b8ebf235d441e9759359266a1e2c8c187931c4e3ef43cb93c11ec64b1c6ed840b220e10547dd90cb266a1e4c9ac93cd0f1a1e2c2278cb30da64392659c79926b24f343c68793266a356c6598dc50f163cac4cf8f95192a460c3cb8a31136636fc68291c519be39bc70583d51259432e8c187970f26389c97590cb18fe4f72865d2eb26b2441c8c187971c4e4f047dd93350f164b1c3c98f63279a1e347958d5b133e3e5464a8a311366432c6808799125a31ec1b083451cde47146df912f1f71376e9ac8fbb0f261e2c29993cd0f1a113c6ad87971bb613bc7ea86311b614bae9ac91830f2e389c9e08fbb266a1e2c96387931ec63ef429993cd0f1a113c7ca8c8119061e6403e92eb1bda34fc2a985590a9a1e4487b8e590486019c79480b52372245c8e24ded9c4e1e4c99a878b1f7a14cc6f651b98f2646e4a1751c5a3062c0c51893cd266a1e2c4cf91c5227e1e3479589b3262a1e4c71390d326fe4e74a028acf26722cd45bb8f9500fa4b1c9c78fcd26b61e5c9ac8f631f7a14cc64a8f01162a33741219351157248e4905913b249a4dd458c8ded1a7e154c2ac8791140e24b40338d4f26c640248668f291cf248bc8b580b520a63a6c82a8e9718794b1e3c993cd0f1a4b1c2ad938aa5d74d649e6878d1c521e4a9c7c79727821e4c7de878b0a664f343c6844f26b21e6c9c78c7b0af249bc36d841525d60e1c7df84ef19ce32d487353359c4e49bc7ca8cdd26693c5e51893cd13663c5c3c653358f32460c3cb879327924f343c68f9500fa4cd46448d131fca4ebc99f93791b6e353c95c53afa75e4d647808acf14622ae49e689b30f1a4cd488692771f9a365c8188ce51c96460c3cb87931cda46b49ce92e31606394c50391ab162a2e2459a90ef249a40fc4f790d724f644ec9ba8ccb1632383c9189044a5731e4c9e6878d0de2119495c9329198139b68c1879727821e4c7de915721f93f963c98fbd279a) (q (ReplayFast.packedGroup 5 0x1e4c82687991f2a373c9678f230f3a3dd473b93df279a1e3423291e90ab2068c17d83630de2492c98991591a5e095490a859f1d163e4c6ae81d7233d3dd682687991f2a373c96793df279a1e3423291e91eea50f464290f926c21e3a989d04d0f3a0bec3c693131a91373e3c9878f1b9e460c3cb4dcfa3d24f7c6e753cda79a1e3a8f4c78f1f2a47a47a18c730f12342c3ce826523064e3c8b78fbc9a174f343c691e90f36342c9ac8f432132460c3cb8e9727224b7a8f4c7991f2a31cc7a1824f04b21e248f4916f1ab947a63ce91e90f153ef66ae87989e874f7c7a1878f1f7a31cc8c1938f24de3e543c4916f0f364a8c721879d058e1e64826905d1ab93d0e9ef904d0f1e31cc8c1879724de3d0c9674c7398e63cf45814c7398e64e0c986879b0f3a49bc9e293d90f1d4f168269383261a1e6c3ce93c505f648629e2cf3d1f2a1e6482693c527063c8c986879b23fa340c817878f0f1234fc03e928700c24382943cf950f3241349e293831e4631cc986879b23fa340c943878d0ab6154c4d9879d25c24f7c8e992d51cee2ddc9378d93122e4d6492c923d21e244b407291211f2a363c4969435286228c49ce90431b46365c5038789192a3c5c93293c11c5a26829e0c799146231cc9e09359267e3eec59a8c7323664cec95990cd21413eee7dd83872826341c0fb8cfea24338b43c54f3d83d21e629e2c7991f2a413459a93830f3a3c8c8fe8c73261a1e6c73b8b770f1249bc97093df125a50d46c989171b1e410c6d18c950f1e27bc9e693591b2e4f049e28f3d24b244848288dd2a2434f64890878d136628c481b90f122ae32c48a4938b273a486494b8a07192e510c3c589a11a064b5488a93ad1a364cfc6c2926521420e1c641904d0f323e548fe82031f35320e5818fbb23664aca989c6f126254c36937930d0f1d364e3c78c73279a1e349378d92a3a741348e9902e9b274f148288d92990b321464190371dc141363c787930f22455c63993df24de496274bd0511d2d38b68288e2ca3d341448f4530da0a24c326cbd0511b2d373e8288dcea7bf414474b50f9a0a243e281bd051206d50f6828943c9c534144714538fa0a24e3a8abd05122ad4ace82892b2a72341449c8538ba0a24e2a92cd05124b13d0e8288f429c87414472153c5a0a24f12a09d05128254f0682893c0a54741449514fbda0a23ef2890d3cd136631cc89093df209a24b448b91e7264a4ec278bca071e2d4b8623292e09f273e4c3ce4e2da79a4d64716878c9e473c8c0fc87989e473c8c639931921fa1e3a98cd3191c8a48ec6f4878ca6334d643c7523b8b3e48ec87c943c9c8b1e2472282430f31) (ReplayFast.packedGroup 0 0x3c78d5b209a1e6c9e6878d0f2638a49ac878ea09b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004008000000000000000000000000000008800000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004008000000000000000000000000000008800000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000000000000000000000000008800000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 83, 87, 207, 218, 235] 0x80004008000000000000000000000000000008800000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
