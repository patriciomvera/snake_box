import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xed5d3254)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x148e8a288)) (leaf 0x70060))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13683c)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x130830)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0x10817b) (leaf 0x17aeee2a4)) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0x12ce52278)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xf6de625a)) (leaf 0x1d2364648c5)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x14a864)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x122e3e272)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1822844c821) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x133836)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1922a44c889) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13766727e)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x17a2d452895) (leaf 0xe1dbc24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 47 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 38 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xf1ddc3b6)) (leaf 0x20230458841)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1478de)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d633270)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x106605408)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x1021c430841) (leaf 0x158900)) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xe214424811) (leaf 0x13165b4b4)) (leaf 0x110a1f)) (.fork (leaf 0x1822c454831) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xfb5ef25c)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14e86c)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13b8c6)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1ca2a452885) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x110619268)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1622844888f) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13f6774ec)) (leaf 0x2023e4788c1)) (.fork (leaf 0x1722dc54899) (leaf 0xe75c738c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 18 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 46 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 64 [56, 48, 32] (by decide)),(pinD h 63 1 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 40 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xefdd8256)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x14d69328a)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1378be)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422644b895) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x131832)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x1558fa)) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x12f65727a)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622bc5588f) (leaf 0xdb5af35c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xf8dea3d2)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x14c868)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x125643484)) (leaf 0x1161ed)) (.fork (leaf 0x16a2a4528a3) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10d613424)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13a2344280d) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13ae6e4da)) (leaf 0x2023fc788e1)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0xe55c3250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 44 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 33 4 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xf4de2258)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x1488e0)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f63746c)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x108e0a412)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x2bf)) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x13466127c)) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2d4598a3) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12f82e)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0xf21a42c839) (leaf 0x1706d95b0)) (leaf 0x1021fc3886f))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x129e4c496)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a453827) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x113e2026a)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1438d6)) (leaf 0x5a034)) (.fork (leaf 0x1f22e45a899) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 47 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(start h 7 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 37 6 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 60 [52, 44, 28] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 42 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xee5d53a8)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1458da)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x117e2826c)) (leaf 0x1d639c71863)) (.fork (leaf 0x16e25c49817) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1025fd260)) (leaf 0x1151d1)) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0x154878)) (leaf 0x1fa3d45e8b5))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12de54278)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3543a85d0ae1582ac4502a) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf7de83ce)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x14b866)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x124641274)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c629c528a3) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x10c611420)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x113189) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x1408d0)) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x17e2dc59897) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 85 [86, 87, 93, 69, 117, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 20 4 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xf35df258)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x153ea053e)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x11e635468)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b626c4581b) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x10760740c)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x14621441803) (leaf 0x2b7)) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x13365f27c)) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1131b1) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xfc5f125c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14f86e)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x128e4a492)) (leaf 0x1e234458871)) (.fork (leaf 0x16e2a4538a3) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1358ba)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1a62cc4a893) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x141e7c284)) (leaf 0x4c018)) (.fork (leaf 0x1f23045c8b5) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 46 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [69, 109, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(start h 3 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 37 4 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 41 5 (by decide))⟩,(filled h 11 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xf0dda3b2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x14fe9828c)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11b62f26e)) (leaf 0x1d239c648a9)) (.fork (leaf 0x1422644a889) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x105603404)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x15787e)) (leaf 0x2023f4708dd))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x1306594b0)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e22c4568a9) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x12e8ac)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14d86a)) (leaf 0xe21a428849))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x126645488)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15a2a452825) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10e615428)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11518d) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13be704de)) (leaf 0x2023f4788e1)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xe65c5388))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 18 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 45 5 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 33 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 39 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xf5de4258)) (leaf 0x1d2324638c5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x157ea8290)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x120e3a272)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1422744c821) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x109e0c416)) (leaf 0x1f236464859)) (.fork (leaf 0x15226444885) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x13f84e)) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2cc51893) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xfedf625e)) (leaf 0x1a233464891)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x151872)) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13c8c8)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x114e2226a)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1c619c31823) (leaf 0x146685286)) (leaf 0x43)) (.fork (leaf 0x1f22e44c839) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 42 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 92 [76, 124, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xeddd43a6)) (leaf 0x1822f45683d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x149e8c288)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x116e2626c)) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1015fb260)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x1538f6)) (leaf 0x1f23a45c8a9))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12d653278)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762ac5182b) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xf75e73cc)) (leaf 0x1d2364688c9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15e6b5294)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13a844)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3403005089e13826048020) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x10be10266)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1922a444809) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13866927e)) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 17 5 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 43 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 38 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x12c828)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15369f53c)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11de34466)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x106e0640a)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x2b3)) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xe218428811) (leaf 0x13e8cc)) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xfbdf025c)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x16c6d129c)) (leaf 0x1f23643c859))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x128649490)) (leaf 0x1e23b4688b1)) (.fork (leaf 0x15a29442825) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11161b268)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a22c44888f) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1428d4)) (leaf 0x118201)) (.fork (leaf 0x1722dc4c839) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 46 5 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(start h 1 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(bitC h 63 1 5 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0xf05d93b0)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x1468dc)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11a62d26e)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b895) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x104e02262)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x1021fc38841) (leaf 0x15687c)) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0xe21842884f) (leaf 0x12fe584ae)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1de2c45788f) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xf95eb3d4)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1656c3298)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x125e44486)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a29451885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x10de14426)) (leaf 0x1fa3746685d)) (.fork (leaf 0x15a2744680d) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13b66f4dc)) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xe5dc4386))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 33 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 39 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf55e3258)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1576a7290)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11fe3846e)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17e2844f88f) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x10960b414)) (leaf 0x1c23644c859)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x134e6227c)) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2d459833) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xfddf425e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x173ee02a0)) (leaf 0x16a2944a885))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12a64d498)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1d22c4548a7) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x11462126a)) (leaf 0x1c2364688a1)) (.fork (leaf 0x16a2644a885) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x1c619c32863) (leaf 0x145683286)) (leaf 0x5d03a)) (.fork (leaf 0x1f22e454899) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 37 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 42 5 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x12b826)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14c69128a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x118e2a26c)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1035ff260)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x181efc2a8)) (leaf 0x2023f4608bd))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13d84a)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1131ab) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xf85e93d0)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x161ebc296)) (leaf 0xe21b41882d))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x124e42482)) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1c62cc51883) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x10ce12422)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x15623c4688b) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13a66d280)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 44 5 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 29 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [94, 96, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 33 3 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xf3de03be)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1546a1540)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x11ee3646a)) (leaf 0x1f23a464869)) (.fork (leaf 0x1422744d88d) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x108609264)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x2bb)) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x133e6027c)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1171b1) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xfcdf225c)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x16fed829e)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x12964b494)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x16e2a453887) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11361f26a)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x16a2644a893) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x142e7e284)) (leaf 0x54028)) (.fork (leaf 0x1722d454899) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(start h 5 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 41 7 (by decide))⟩,(filled h 19 (by decide))⟩,⟨(up h 92 [90, 84, 76] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xf15db3b4)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x150e9a28c)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11c63126e)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x105e04406)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x18c7112ae)) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x130e5a4b2)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456831) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xfadee25c)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x168eca29a)) (leaf 0xe21b42884d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x126e4648a)) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10f617268)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x15e23c4580f) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13e6754e8)) (leaf 0x2023f4708c1)) (.fork (leaf 0x1722dc5a8a9) (leaf 0xe6dc638a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 45 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(inc h 62 7 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 33 7 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 40 5 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12d82a)) (leaf 0x1d2344648c7)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x15aeae55a)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x121e3c272)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1c22844e821) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x10ae0e264)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13222442809) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x13666527e)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x17a2d4598a5) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xffdf825e)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x152874)) (leaf 0x1722dc4c897))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12c651278)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x108133) (leaf 0x11562326a)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xda19431825) (leaf 0x1448d8)) (leaf 0x64048)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 38 3 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xeddd4254)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x14968b288)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11662526c)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x16e2644b887) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1308b0)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x153876)) (leaf 0x1e23a4588a9))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12ce524a2)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762b45582b) (leaf 0xd95ab354))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xf75e725a)) (leaf 0x1d232462849)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x14a8e4)) (leaf 0x820f41081d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12363f272)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x340380600a113c27048020) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1338b6)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15226444809) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0x1b21842c819) (leaf 0x137e6827e)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ea2f45a895) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 29 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 38 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xf25dd3b8)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x15369f28e)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11de34270)) (leaf 0x1d2394648a9)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x106e06262)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x18ff182b0)) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0x13e84c)) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e22c454891) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xfb5ef3dc)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14e8ec)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x128649276)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x16a2b452825) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x110e1a268)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1a22844888f) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xfe1842f857) (leaf 0x142854)) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x1f22e45b899) (leaf 0xe7dc8250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 18 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 46 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 63 7 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0xf05d9256)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x14685c)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x119e2c26e)) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1318b2)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1857032aa)) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x12fe5827a)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1622bc5388f) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xf95eb25a)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x14c8e8)) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x125e44274)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15229451885) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x10de14266)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x15a2344280d) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13b66f280)) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 39 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xf4de23c2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x156ea6290)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11fe38270)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14227c4b88f) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10960b264)) (leaf 0x1f23846c859)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x63e)) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1346614c0)) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16e2d459893) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x12f8ae)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x1508f0)) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0xce15c23807) (leaf 0x12a64d276)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1622a4538a5) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x113e2043e)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x13a2644a815) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x144e82286)) (leaf 0x5b036)) (.fork (leaf 0x1722d44c839) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(finish h)⟩,(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 37 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 3] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 42 4 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xeedd63aa)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x14be9028a)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x11862926c)) (leaf 0x1ce38c51863)) (.fork (leaf 0x16e25c43817) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x102dfe260)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1548f8)) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12de544a6)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x10f1ab) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf85e925a)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x14b8e6)) (leaf 0x820e418829))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x124e42274)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1c62cc538a3) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10ce12266)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x139e6c280)) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2cc53897) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 39 3 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xf3de0258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1546a128e)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11ee36270)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1422744d895) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x132834)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x2b9)) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xba15429845) (leaf 0x13365f4bc)) (leaf 0x1fa3b46e8bd)) (.fork (leaf 0x1161b1) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x14f8ee)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12964b276)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e2bc548a7) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x112e1e26a)) (leaf 0x116a2b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x14267d284)) (leaf 0x4e01c)) (.fork (leaf 0x1822e45a839) (leaf 0xe8dca252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 46 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(start h 4 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 37 4 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 28 2 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 41 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xf15db256)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x15069928c)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11be3026e)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c895) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x105e04262)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x1578fe)) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0x130e5a27a)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622b454831) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xfa5ed25c)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14d8ea)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x126e46274)) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16a2a452885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1348b8)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x11e22c4380f) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x13de744e6)) (leaf 0x2023f4788c1)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 45 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(pinD h 62 1 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 40 4 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xf5de43c6)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x157ea854e)) (leaf 0x820e410819))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12163b272)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844e821) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x10a60d264)) (leaf 0x1b23244c859)) (.fork (leaf 0x19226444885) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x13f8ce)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2cc51893) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xff5f725e)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1776e72a2)) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12be50278)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x114e22442)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a25442815) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xd219431825) (leaf 0x144858)) (leaf 0xc3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0xec5d1254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 19 7 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 43 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xee5d5254)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14585a)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11762726c)) (leaf 0x1d639471863)) (.fork (leaf 0x16e2644b817) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x101dfc260)) (leaf 0x3a03c0688ce19832048050)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x17e6f52a6)) (leaf 0x1fa3b45e8ad))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12d6534a4)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1d62ec5582b) (leaf 0xd9dac356))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xf7de825a)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x15eeb6294)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x13a8c4)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1141a1) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x10c611266)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x1b216424819) (leaf 0x140850)) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x17e2dc598a7) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 23 3 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x12c8a8)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x153ea028e)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11e635270)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x107607262)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x2b5)) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x132e5e27c)) (leaf 0x2023f4768bd)) (.fork (leaf 0x1101b1) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xfbdf03de)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x105177) (leaf 0x16ced229c)) (leaf 0x1fe37c3f85f))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x128e4a276)) (leaf 0x1e23a468871)) (.fork (leaf 0x1ca2d452885) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x111e1c268)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1a625c4a893) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x14167b284)) (leaf 0x42004)) (.fork (leaf 0x1822e45a899) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 46 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(start h 2 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 37 3 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 41 4 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x14f69728c)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11ae2e26e)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c897) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x105603262)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x188f0a2ac)) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x13065927a)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1e22c4578a9) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12e82c)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x105175) (leaf 0x165ec4298)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x126645274)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10e615266)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x13be70280)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 45 4 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 39 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xf55e33c4)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1576a754c)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x139842)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844e899) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x109e0c264)) (leaf 0x1f236464899)) (.fork (leaf 0x12e23c44887) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x134e624c2)) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1762d459833) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x173ee05be)) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13c848)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1d22c4548a5) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x114621440)) (leaf 0x1c234450861)) (.fork (leaf 0x13225442815) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x145e84286)) (leaf 0x60040)) (.fork (leaf 0x1722a44c839) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 37 7 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 92 [84, 76, 28] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x12b8a6)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14ce9228a)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0x13783e)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x115197) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x103e00260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x15587a)) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13d8ca)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1622b44682d) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xf8dea25a)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1626bd296)) (leaf 0x1021c420831))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x125643274)) (leaf 0x1131ed)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10d613266)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x15626c4788b) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13ae6e280)) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 44 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 33 4 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 39 5 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xf45e1258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x148860)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11f637270)) (leaf 0x1f23a454869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x108e0a264)) (leaf 0x1c236464859)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x2bd)) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x133e604be)) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfcdf23e2)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x1706d929e)) (leaf 0x1f23a43c869))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x129e4c276)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x11361f43c)) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a25449885) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x143856)) (leaf 0x5602c)) (.fork (leaf 0x1f22e45a8a9) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 47 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(start h 6 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 37 5 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 42 0 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xf1ddc256)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14785e)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1388c0)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x106605262)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x158880)) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x13165b27a)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1e2304588a9) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xfadee3da)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1696cb29a)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13b846)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16a2a452825) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10fe18268)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x14224447889) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13ee764ea)) (leaf 0x2023e4788e1)) (.fork (leaf 0x1f22e45b8b5) (leaf 0xe75c7250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 46 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 63 0 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 21 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 40 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x12d8aa)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x15b6af55c)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12263d272)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c230450899) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x10ae0e41a)) (leaf 0x1be36c698cb)) (.fork (leaf 0x15222442809) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x136e6627e)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x17a2d459895) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1005f925e)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x10617b) (leaf 0x1528f4)) (leaf 0x1c236450899))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12c6514a0)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x115623444)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16e2644b893) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xca18c22825) (leaf 0x148689288)) (leaf 0x6604c)) (.fork (leaf 0x1fa2f45d83d) (leaf 0xecdd23a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 38 4 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 43 4 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 94 [93, 126, 30] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dae5b58734979b2dac3994ab995721c925e5cab90e452e365c68714974b2e943814bc9974a1c025b0cb610de12f1e5b086ee97272e4c3634bc597261b125c4cb890d692f0e5c486b297832a9434f4bbf8c0609f25dec60304c92eee3018254977317e40b24bb78c0603ea599cb33098a2d625dac60109f213ec599869716b12ece2b6858c9763181c1f8856d0b112b560f68ad503e12ebe2fe847b090a17fc0ac8174975b03ac06f4ba7847609045ad4b6993722da44dd4b6790e22d9c4394ab783de18025cccb950f3a2e6455b4b9597222e545d34b99972a2e643b44b9197562e443a34b9597222e543a54bab8e7e1d045d4cba90bd60bcc17d85e900b6179a5d4c05f00b2179c17b85e8974f1d943be877f17161d7a5c8cb9116d61cda5c8cb9115721c9a5c8cb8d17221c5a5c6cba5171a1c125d2c6fd0dfe2e7e5cf85eb05a20b542f380470bdd2e7e021804b0bce0b4c2f74b9b972e2e6c3fa4b978fce2db43f44b9b97362e645ca87e30f9a1f3c5d18b970f021d9c3b487550eae1d2439f874100da0c442f44b9796ca2e6c5c68b9115722e545b587e317461f943e48ba10f6a1e6c5cb87050e2e2e7c39387370e952e8e3e787cd0ede18f43b84ba18f9e1f343d186450f492e7e5c68b9115722dac3e787cd0f361e743c4878b0efa1d945cb87050e2e1c9c39b87470e7e1d04042832b0bd52e5e3c587890f9e1f3437e86ff010e0cb42f54b9b96ca2e6c3e54b658f7a2d943df4b9b97362e545cc87b90f761e8c3d28b970e921da455b879b173b1e24320878a956f2adc3c04b978f4a1e8c39f86370e812e665ca8b990e9d2e565ca8b6b0e712e565ca8ab90e512e565c88b950e312e6e5c68b9a97232e345c88706971b2e345b086f2971b2e345c98b890dba1b7c36a86d70d8e1acc356861d0d5d2e6e5cd8b91172a2e645b58ab90f422adc3c0879f0f161e2438387190e521ce43a787690e921d2c39f87410e6e1c9c38b87050dfa1bfc045832f0bd52ade5cc8b8d16c22e445ca8ab916d62e2c55b8b8f0e9a1b743b386f30f061c1c3b187190e921ca439c4b9997322dac39d4b9997322ae43954b99972a2e6438d4b9597222e543854b9197222d8437a4b91971a2e443714b8d97262e343644b938d822d7c3614b8f8ee22e3c3b74b9b97362dac55c8b99172a2d845c887850f0e1dbc3b88b8b0ece2adc3a6873b0e561c6c38586f50dc22e3e36a86230dad2ade3b8876f0e7e18d43a04b8b8ee21dbc3aa86390ead2e6e5cd8b9517322dac55c8b61171a1dac3b687550eae2e2c37a870b0e361cac39d874d0e9e1cfc3a087390e521c6438386f3156e1b2436e86d50dae01bc18985e8956f1b0455b86c297172e445c686e10dc61b5c3648b010d852e6e5cd8b6b15722e645ca8b6117222e345c487510ea61cfc39d872b0e361c2438586fd0dea1b8437186d50d96004435686b2972b2d845ca86f696c31bac5b086ec97372dac5cd873c96d71cbc5b5873097372ae45cd872c95731c7c5b1872097372e645cd871c97332e645ca870d0e1e1bf437b86eb15721bb25cdcb9b17321c425cdcb9b17161bea5cdcb9b171e1ba25cdcb9b17261b4a5cdcb9b172e1afa5cdcab1155e1aaa5cccb8b172a1be25c5cb8f17161b9a5c7cb93171e1b425c9cb9717261af25cbcaaf155a1aa25cacb8b17221b925c5cb8f17161b3a5c7cb93171e1aea5c9caad15561a9a5c8cb8b171a1b325c5cb8f17161ae25c7caab15521a925c6cb8b17121ada5c5caa9154e1a8a5c4caa7154a1a825c3ca7b0c0629e25bdcb7b12852e165bd894097072dec49f4b8196f624f25bfcb7b12752df649c8b7b8bf224da5bcc0090cda002a5bbc0090cd6002a5bac0090cd2002a5b9c0050cc6001a5b8c0050cc2001a5b7c0050cbe001a5b6c0090c8e002a5b5c0050c66001a5b4c0010c5e000a5b3c0010c5a000a5b2c0010c56000a5b1c0010c52000a5b0c0010c4a000a5afc0010c42000a5aec6050bf6185a5adc6030bf218525acc5fb0c0a184a5abc5f90c0618425aac53500152d4e299800a96a314c40054b4f8a26002a5a6c51100152d2e287800a9693002c2858008968f002c2848008968b002c28380089687002c2828008968313040034b3f897e001a59ec4bd000d2cee24c80069673125c0034b37892a001a59ac493000d2cce2478006966312340034b2f8916001a596c46f00052cae236800296530e540014b278726000a592c39100052c8e1a6800a96430d2c0054b1f8692002a58ec33500052c6e199800296330bac0034b1785d2001a58ac2e7000d2c4e172800296230b8c0014b0f85c2000a586c2df00052c2e00182dd00012c2600182db00012c1e1678002960b0b340014b038596000a580c2b700052bfe112800895fb088c0044afb8442002257cc21f00112bde103800895eb08140044af384060022578c20100112bbe0ff800895db07f40044aeb83f60022574c00903f2002a573c00903ee002a572c00903ea002a571c1cf00092b860e6800495bf072c0024add8392001256dc1b500092b660d9800495af06c40024ad5835e0012569c1ab00092b460d48004959f063c0004acd831a0002565c18b00012b260748000958f02c40044ac5815e0022561c0ad00112b0604d8000957f014c0024abd80a2001255dc04f00092ae601c8000956f00740004ab58036) (ReplayFast.packedGroup 6 0x33740724d09842e086c303852d0bf9341e2ff84690d1e119a682c1d103aa2d5a681c0830c19340615685e699ff16b43044cfd82ee186c5ff4cfb96c22e9267cc5c10c1533de14d81bf03d933d64a28437128d33ce4af896102d605c43064cf1825a04a42f784050bed33be0ec86090d1216b2676c2ff060a2d62675c0e10c9a039a674c5c30c15339e2bb8c52963f03c458f85f699cb0e1c06c85f499c7182c2de868b0b85338623485fe99bf16f43054cc7864217a2666cccd198d33762f7861f01c5336e0ef81e316ad33662f983d90cfa0f4266bc03f016a037a66ac5ed058214ac1bd4cd380f601fc5ab4cd18c0e12c4615858a999f113422b860e999b050c20585f4999717fc59e8b3f08d533260a081450bee331e20685f2998b01240484cc3893e129c5ac4cc18c0213f459a84f8996b32d42c385f2997f17ac02080929837134460d4cbd81962d6a648cc910be532ee65d827b0c1532ee2cb8608997307cc3004cb78b1a181a65acc2b04c2181a659c0990bd532c619385e8995f16243034cad81de03cc2f783570bd932ae09085f49953152407785ee975b17bc05b8bac994f17bc2f580950222038a652c5ff032e328e0ac81849943181c2928588993f02442f54b438bde08bc06f4b4996922d0c1218c990c152ece30383ef176532760ba85fc993715542a98b5c9933155c2ac8b5c987b0da461e4c9788fe12041244c9583320922649c0bb06be17b2648c3af0be9323e6378250987f17cc61f83d8991b181c2b685d50b11322e25c8c89838e17f263fcc7f13e9321e63f89f298fb31f45264c8598fe27da641cc7f13f1320663e8a4e98ff27bc5b889f098fb29245bb8a4a98f704f42f9813d026e05042fa83af07ad316e62d8a0c98f3316c5054c7798b6283a63acc5b142131ce50f81e7144131c6534824314d531be11e823716b531b626b860898d314ac2978c690bf931ae08785f707d617c2634c19918cf05ec2fe4c6588ea13e2631c5fd02f219640be4c6182f217f262fc371019217ca62ec4c7099a2d6262dca0716e6282262cc5ed0572315e1a9838098ab15cc2f84c13870a304a629c58b0c0d314626f8b58963f03b41d085ec987716fc3054b37875215741a34c0b87fa17c2621cba905ea0bc40488c2f807e179a5a3c19f03d92d162e784b10b1531165ba853f1889311e30585bb16821702618c1370c1604c42f98579027230c42b685c70296311c5a28b470a4217b4617810b0b1530be5a3851f0bfa067c29085ed0c16171c2f985790382102420185eb185e02942f484b11886302c55b4b47968e029420485ea968f182c2f985790b8e15b42c685910cca04342f484b70962310c2fe85950b7e138c0cf8ab69817165427185be986b00a415f85e69873126c61c4c45886a14325a2c601168a182c2e3856d0be615e4622858b096230d42f44c458c02182c2e3856d0be615e46228c0b0b2131165a2860b0b8e15b42f98579096230d42f44c0b8a42042c2f64c47986204e409881370296182c2e3856d0be615e46238147021617b4605866f0a4e14ac62285fd0b2617045a885571896094412586010cba17fc26785ac9817182c2f985790bda302c2e3856d0b222d1c5ae85930b822d4459b8c3b0c012cde30585c70be615e42c985c10aa6155c62485fd096e04342f44b478c16171c2b685f30af216442f68b4706de2cdc1ec83b3163e15542ac8c390c0231242fe84b7186a17a2624c213189130e630585c7094630e258fc5f30c1615e45a385c70ada16442dd85c11682310c61a85e8969f152c11885fe966f182c2f98b37166a0f4c5a785ba989f029c19c85ea988f052c30585c70ada17cc2bc858b0b1a311c62780ef080e17ba627c60b0b8e17cc2bc85c116961a4c2fe856d189e17b4084821d0bd212c43008c4b16ba0ec41ec83d7163e0c541e24c4f8c16171c2f985790b821a4c2fe856d0a5e31145a88c4b18761802626c4d916b1312e2a985571893067c1254c478be615e42b685c70b1616542c98c43186a17a2622cc0b0a2e2d72621c5f3095212845ac83b305fe0f5a620c4090bd530fe6058c3d86de2d7261dc60b0b5a13b42df4c3996b2136461bc5950b7d30d6084810d0bda16346058c338a2e14845ae4c3187d20f7c2fb81310be530be08485f6985b12040d38600985716042bd85f304c6182a614c2c106f5309e27d8600984b17bc06080de984717bc0728c2181a2035c5ad4c1f8bde022c08880e6983b2ea41e24c1b8bd6134c2678095183301242ff4c178bd20bfc1768324982b0a343054c13870e034c5ae8b7716b530460dd81b716ad303e17a831e981b0a2c3054c0b8be60da41d883d8981311fc5d781b90bf9301e08085f2980b17842ef8c038bee3006052860097ff05fc2fe4bfd8c02181c25885cf0b1615dc30082ed05f22ccc5ac84d909fd2fee08585f697f32a8c5594b6996d227125fbcb6913852fd65b489c097e72da44df4bf196d226f25b3cb6710fd2fbe5b3887c97db2d9c43d4beb96ce21e25f4cb6710ed2f9e5b3887497372e6c4054b97972e1fca5f2cb970fe12f8e5cb87ee97c32e5c3f64bdf972e1faa5b2cb650f912f765b287c697b72d943e24bd996ca1f0a5ebcb650f812e665cc87b697ab2e643da4b95972a1e625e9cb950f2d2e465c8876097a32e443af4bab97561d125e7cbab0e85)) (q (ReplayFast.packedGroup 6 0x2e3a5e5cbcb0ee5357e3bb8bcb97961d6267dcbcb0eb92e4e5c98cfa97f32a7c5fc4c5595422fe25e2c69b17892e1e34e8bc49a3334645c38c549ac7358c6af4d359a6a34c26b1cd631ac134d669a8d329ac7358c6404d359a6a31f26b1ca3f1ac534d651e8d349ad335a46b24d6b9ad6359a69ccd391a6d360e6c18d809ad335a463a4d6b9ad631da69ccd3918b5360e6c18c789ad335a45024d6b9ad6280a69ccd391401360e6c189fe9ad335a46414d6b9ad6321269ccd3918fd360e6c18c869ad327846b44d6b93be35aa69cc9dd1a71360e4ed8d8296fb24845be4d719ae2356a6b9cd731ad935d66ba8d6e9b17362c6c34ccd999a34ea6c2cd8511d636226c6c8c51b192d9e5b38d5c97df2fbc6be4bed97da35fa5f5cbeb1b212fa65f48d929a7f34fc42d8be697bf1f445ef4bd78f4e2f5a5c6cb8d17552f2e5e58bce971b2e345b54bcb97962f325c6cb8d15712f2e5e5871317921b645e34bc5978a2f043584d2f997634ba6fbc1c11a8e17f2678ccf10bea0ffc3044c6b98d617a41f285f307f2181c1fb81070bd92ff633c8bfc98af00cc62b4ad595aa180260fc63f183d30662a18c1899af335c2f74b45968a181a5d7c47f175d37d65cf82d699d733ac2f74b5f96be007a6f9c1250be937c608f85f49bdf061c2ff4ded82ee17f26f5c0cd0bd937a61e985f29bcf163c3034de5878a17c26f1c3db0be537861ec85f29bbf0f542f94ddd8a0218026edc4fd0c01376628186009baf13fc3004bbd98562ef26eacb7309852de65bc85369ba72db41a74dd1823a17d26e7c46b0bfd37365ba850c9b970abc2f34b6396c601326e4c0e50bdd371e07385ee9b8b037c2f74dc384ee181a6e0c37d0bd936fe1c085ec9b7b0dec2f64dbb86fe17b26dcc2b50bcd36de15985e69b6b02542f54db380ee17a26d8c31f0bd136be04b85ea9b5b07b43004b6f96de06b26d5c1890bfd36a604985ea9b4f13e43004da5864a17a26d1c0190bcd368600b85e69827036c6094d9f8bde03bc11680de95d717bc6a280df01ae03445758b5a9b3b00d415e85e89b3711fc2b54d998a4614645ae4cb596de1242615cc2b1969365e5bb82089b2b066c0f64b9397261b6a69fcd3f1109364e69f88869b2334fc4444d3d9a7a237a6c7cd3d11c1363669e88dc999b33344824d8b999a241a6c4cccd120534ee69d89149b0f34ec48b4d859a76244a69ccd3913d1360e69c89e69a6f34dc50c4d819a6e285a69acd35148934ce6998a549a6334c452e4d7f9a7e222a6becd3f111935ee69e88e29af334f44724d779a7a239a6bacccd121135ce666890a9ae333344864d6f9a7624626b6cd3b123535ae69c89ea9ad334e44f64d679a6e286a6b2cd371439358e69a8a469ac334cc52b4d5f9a62297a6aecd3f111d356e69d891c9a3f347c5494b97972e201a62acc551501346668c8a869ab32e5c4044b9b9736208a614c5ed07da30a2615c25d1856181a6abc5ef01aa00ec6754c57804e00dc62b85e69aab181c25883e30b1530662f785450a82306406f4d53854a0a8c3074d418c02172c6a04d498b8e35226a8c35b06ae179c2f7803f1849353e1ad85e69a9b0d9c1aa8b5c9a97029404f8601095a17a26a3c4af1a8e18026a4c10d020604242f885f30bda15e45d94d478976070c2f44d4581c617ba5a3c601014a2d1a6a1cc3d0701350626c84fc97ab0ec41e24b99880e17c25e1c49d18b931161b08c4497130d741a88c9a96cb0ac42f34ba3827e105c2f94b618be62d7461e83bb07b12e96053833d0bd52e862f4832306422ea46278677193d300e2ec85db18052e3e5c7877897372e6c5cbcb9717422e445d58b6b15722e345d28b6117261b6c36b8ba30bda2d942f3802d0da92d965d08b9117562dac55c8b8d174a2d845c986db0dae2d942f482bd0da92e8e5d08b9117562dac55c8b8d174a2d845c986db0dae1b545b282c30bd12d965d08b9117562dac55c8b8d174a2d845c986db0daa2d943ef87cd17a201c43aa4ba197422e545b287df17461de25d0cb650fc22f743ef8ba10f612e3e5c78b8b17a21dea5c7cb8f17261b6c5b08ba5171a2ae45b58bab17161d6a5c9cb9317122f0434e869b17861ab430c86ae96cb2d945cc8bd30f161e245ea87a30c821e9269fcd3f0bda220407a88829a7f34fc2f788830736220269fc881163e220a69ec5f11a7a17a41f988da9a7b31ac46d4ccd8c1233342fa83ff1201333667889009a7734ec2fa8ccd0bee244409c890e9a7734ec30589110822243a666c911199a243a69dc9111992243a69cc9e316de279269bcd370bfe34e43008609099e285269bcd370bd628540ee8a129a7334dc2f58a1503b2284a69bca1518da284a69aca4116ea290a699ca531a122942698ca5916f2296a68fc609151e2a4468f8d2f8b3e17d268fca9119762a3a62aca7d0c12315453f4d1995062a1468c8cb5996a182a68ccd191a3e181a568cc6f18292b562f58095012218c40f681f115aa2b445708b569a5b30ac2bc8c0c9a57251421589469a5315e46294d278bee02ac0ab4d2587ae17ca691c1570bed34861da80f90be5347e541825d1509347605a80bf18dd346e54d8a9c9a332a0c6158a849a2f048c2fa4d15864617a2689c10b0bed34460b6860c9a1f1d54183875695e3093457882489a1b20341b8880e9a170db43074cdd8bde) (ReplayFast.packedGroup 6 0x17dc2f486090be639d473d860b0af2314c65b85210a2e03bc2f8840907fa17ac2fa809f1862353c69182a10c02128c24d8c5d189a2d646ed859519fe33a45a88b5d076230746d78c9f010201246ea845d0bfd39f6011860c9cf717bc2f486091cf317dc31d8e6b0be204dc1fe85f49a9f17ac2f883b3183a327c01f85e706b60bbc6f24e6b9cd617da60ecc1d00ae353a583cb0701b20e2273bc5390a7a30f273ac6070c1215b42f84e73845e17fa738cde916323782737c94502b6251a736c83f01b220f2735c0ef052a348a685c36b1a152c7e1ce8b1f0bdd310e62182f10bd5324e64985f09cd312c43004cfd99fa17f2651c5ff0332328a733c20d0332093a732c56f0996398e2198cb49cc318046268e449cbf18046268dd69cbb01d41618db095af319c56b8c9c976b2cec5da4e5b88a22de2617c2f105ea30bc2f54e598daa367436b4e57912234844494e4f93a626645f389cf1c9e35a45e68a351b06287c2748a209cab29ac5d38a689ca7263c4c68e49089e183a722ce450c01394640780c7101934460b48d109c9f27544e78d69179a28d46c18d6b143e28844e684e71b26183c72489929c9b0bd415d8db0989b13746264cbd80d601a45ab4c5f98be32f25b6cb6d1931328e2ff80451945392e3c580810f1139264c7845b1319391e4b0816f12bd39166eb8695184d328e65185fe9b7311846ea4b658bce2d943398db89c87082c1088b5a99f317b42948c28969b2d3467c4e3b943e38ec5104e4194d632645344e3d973e012401f8e3c9c7f32bc5a68c529c7b340421485fe9943181c25b8ca09c7713942718b589c73263c22a898c9c6b25c44b68e091c6938de2ba8cb69c6b26144c0899b132e2eac719cbe713a6273c7068d83146a2f32718c19b15a933de300819f19ed38be01585e69b3b00b46ce85e69c5b015402e8b569c57309c59c8bb49c5333c42038d44971b071425986069a63325c5c7c1a30bf92fc65f889ca9a6725ec4ca4c7d92f6264269bc94b12c52f2e5e589689703252c4b44d859b0a2e025becd8516f9363e4578d8e9b1b22bc6c64d3f9a7e225a6c0cd3f1139359e6b38842990720ac4214c859ace21226b6c82b109136263fe881297c71ff440c4bd797ae2f8a5efcbd717bd36466c88bcb979636246b68c85190631e663c8d811a6e359e6b38d659aca31f46998b8f1a612e4e5c98b8c97a32e4c5e84b9197262e42707cb931c1d36465c98d9097972e4c5e54d89972636226b6cb931ad932165c98c8499072e4c6414c79972631e26c0cb931b0134de5c98d369acf2e4c6b34d659726359263ecb9318f934ce5c98d329a632e4c6984cfb972633ea6afcb931abd2e3e5c98b8e9c4f10642f24e2589d61222711c4eb05b13886275830e9c3f15741c64e1d8aba0b2270dc55d075138662ae854e9c2f16841c54e15848a0312709c24502cd38461348266972b09a412b4b9197222e52707cb910f252f465e88e0e99f733ec3c74d5f9abe1e3a5c6cb8d0f1d383e5c68794971f2e345c74d1f9a3e2a5a68cca6f1a312ae65388ab8978329bc55c4d639ac6299a5e6cbcd14cd35a66b48bc096d72dac5e04e0d9ad228aa705cb6b14552da64d08b68979f26845e74e09933e2f3a703c975131138164b989889c0725d44c54b7b96f625726b8cb7b12b535fe6bf895a9aef35dc6b84d3b9aee34ea6adcd5b1a75380645488bc9bff229c45e4dfd914e22fa5b3c85316cd358642a8b6698b7215462d4b9b973620ea5eecb9b10712f4e5e98bdc972b2e546b04cfb99f61dd25c6cb8d0ee9357e5c68d5e9bf72a6454e4bc58d5a2f126fcc6af17892e1e3568b8697931abc5c34d359a6a29926b5cd6b17912f066b58a2c9b0735ac5134d399a72360a5e3cd3914452f2669c8a289b07360c5124b8d971a1d6a5c8cb8d172133ee5c68cfa9a3f2a3468f4d1994ee346255cca751a31358e51d8d62979b28e46b14d6993b235a25b5c9d71ad12da64db8b68979f26d45b44bf793662fda5d5c9b117ed2fd64d78bf497cf26b45fa4bf393562fca6c9c9a917e52fc64d38bf09b2336444b24bcb979625326c8cbcb12912dee49a8b7a9aff24cc5bd4b8592622e126bec92f17092e0e4968b829abb24ac5c14b8192522e025bfc927170136266c48b7e96fb248c5bf4bcb97962df26c4cbcb124935c647f8d709a7723f46b84d7391f635ca6c3c8f91ae535d647b8d749adf23d46ba4d8b91e6362a666c8f11b1535b66b68ccc9b0b23b46664bcb979636126b6cbcb11dd35de46c8d769ab7235c6bb4d7991aa35e2643c8d31af135ee4688d7a98ff233c6bd4d8f919a363a69ec8cb1b1d32166428d3c9b1b231c69e4bcb97963632642c8c917972f2c4564c8391622f2e5e5889498f32f2c44c4b6790da2d9a62dc86f16cd2fbe4358bee98ef21a45f74bed90ce2fb263ac86517d92fae4318bea97d321845f54d819b022fa269fc85d17d12f2e5e58d3e9b03217c5e5cbcb108134de4228bcb979620a26b3c82d17972f2c4084d65902a2f2e5e587fa98fb2f2c3ff4be58fba2f92640c7db17c92f8e3ec8be297c31f5c5f14d339a662f825efc7d317c12f2e5e58bde9a672f2c3ea4bdd8f662f726b0c7b117b92f6e3d78bda97b31eb45ed4d319a622f625ebc7a917b12f2e5e58bd69a631eac5e5cbcb0f192e3e5e5879097232e445c74bd197a2))) (q (q (ReplayFast.packedGroup 6 0x15e460a4ead88a6112c3074eab8baa18225c6c35718493aa62f480b70be239342f34b3f974a027c6074b3b931e11644c64b63834200945b14ce19bba338459d8b3f16b1303e2f482b9181d2f4e05980b916b52e762128cb49737364c5f98ca3957a31f2739ce7319452f765cb8bdd104e20945cd880d0c92203a5c8ce8717221e943d18b9d17a52af64d18abd13493a9e4fd8ea70bfa27f47548b8d0c013aa64fd8df713f93a9e4fd8d4713f93a965318b4f14c12e5e5cb8e599cb2179c75285ed0ff202f43fb4e599cb217bc3fc83650fed3a963fb8c8b0ff139663fb8c930ff13a1e36b8e870bfa39642f682c50da93a1e36b8e870bd200dc36a4e878dae1b5472c82c30bd92e6e40f8b9a97a7383c5e94e6f9cde3a1c2fe4c198bda306473b8c931b75304e7368c130be93a8e2bc8d549d4335ac6b18a35146e28c46a78bc6997b1d5465e8756969f2d3c3044e9f928a05844a34e9d8d0e182274dc19f0346369a568cad10c1536862f381591b413a662a286089d2f18040cb81d71b592bf63008df71b292bc65788afd049936560eb8d949747084c0cf8248963b093432c82509a6334c41244e718c1639c458e4cb7996e1a4c6294cc999922e8a698c6011a62369a741c5f70bd204347414acf8bde08a406b8d44956b089c5ad4e7d8c02376c3488dd69cf72bc4126821115f93a3644d8e8c961306641178248992b084c64a4e17939230b44e34b6d96da2e9a710c9610cae257a577c94502c6251a609c83f182620f270aca1f144207ac0f48b56976f1d540328756957b263c32d898c988b14746224c35989a376a562c0d5007a3512743c945085e251a61fc51b085a37326f6cded0caa31825dcc5ff0bce10dc5dc4cab87fa1822569c4071b8e0ff420485f5022232ca6a1cd430bd9394e28a851d16b92d866268cde95bf2dc46694d4387ba350a5c3cb8705522f12645cc9306b217ba57ecafd16b536be65986271b5d39e62f68dbf1b7a147461e4b679b7e1a0c6dd4cc598da133c2688cc50bfd30760e981db16ad3a4e2cd85931d0139d609b860a9d0717dc2f481090c1217c42fb85e91d06027c20485ea9d0717c43048e83081217aa6acc35d06a22d72741c91f0be218241fe88e9115617d472b840710b217bc73688250f9a17a42f68e8308121e945c88c811ab2392c7078bd917c220144108835109e31dc45188bb0bee39d474986070ada0fbc60e81031182321c6c38d7d0be6343440d8831109631d444f88b718fe35bc6ae895917ba2d9c6ff8d3b16f631b45448c55152a39e4077860b1bf6348c2bc8d491a3e0a846298d090a4e14ac28b85210c0228bc645849b14e617f44bc84a31a9e381c6e48cff169e2b7c5308d5116c213d427887f9082a104c4e48ce310022d4440b8c3d16ba20bc1d888471bca377c5f48b1511362d644598b731a7a33345bf8955166e36fc62b8b0d160236cc1a28067068e38642a68e5315a601845ab4ad393f625e456981db128a32744d1894f048e38d45348bc0966f2c3c1d28b37068937262f985f10b26165461e8b5d16b20d441d88de5162a377a56fc5f70be2101c2f780ef1a460a8430084a3093617b42f48e790c1635242908517020617cc2bc83fd0bea10241f78c6d0b4a2d3c6a88adf1b92371406c8627007e023c2ff85e7195614ec1da8c3d16ba30fc7438dd3082a104c5ac8d4108fa11cc6a94adf8bda17dc2f780ef0be22d3c6a88d2305421804251849b0bd2322c3058d490a56149c68481030be615b41f78c1d0bea31b456f83b5158a379461a8db3157a2edc07e8e1515de00fc66e811919652bbe2fe85f10bce030c1778aef16b232740d18d40986b180425185ed0bee17a43058d490a5617f424d85210a2e149c08185f30af217bc2fa83ef00e630d401385e705de2d646268c391a82338c20a841316a22cac61e8b5d1b7e377c58983a51aa60eac1d38dd31c42385c06c830d16120e2256fc5fd0bea17a468b8cab01a2033c06a80dd15be01e403d8e7b1cfa36cc55a860d03422d8a55ac063156a2d5c5698c629cfb00c473e4e7b8bfa064c1278e7b159e2bbc5ff4e9188ee3a4260ec5f5011a30746908caa9d2b1d5418487569d1722cc7454e938c12181c2fb85f118620ff42fa4c6d98da134c26a85eb1d231804747c1d70bfd3a36459894f1d1734f4744cccd16fd3a0e74186d49c672e044c1899d175634dc4bf89991c65379e6f38606965b25ac4c04ce98afa32da6a7ca1f09c22882743c3bb1d0d2c766268c3a9ceb39d430484070be1379e62986851bcd2e8e5d1860a9ceb17dc2f481091ce93a1e1538dd29ceb17b42f485f71cea02a42f786070c1203bc63585f10ada3a1c6918e6b02060a8430585f30c0235242bc8b610a56145c2908c53163a104c20785fd1916126c25184f109e617d420485f30c1617c42f685e90c1217ac6a78b590b2a33fc674823316a2354461e8b5d076230746ef8daf193e02045cf803f009237542ff8b2d08c2114c7448db30616183c5878b0d1b7d3a262f38c3518ae36dc5878d529d0f181c30485f10bee30c41fe85f496c3181c30585f30af2314c65b8c3909e2145c2908c3b0b262d8273acc6b1ce93a1650f8a2103c207945ab4e83986a1b5a73ac5f70bd2042473a4e818c1639fe09b85f49ceb39d42fb81030bd139ee11f823916b539d62f685ef0c0e) (ReplayFast.packedGroup 6 0x3adc40b882f109a2fbc70088c11a46268c539844712ee10fc4a3843b12c212dc5458bf914622a5430485f1123e271c42c8c75114a22ec6438d771afe381470483fd0bea23a47258e571cda04dc6c38b93113e211c3058dfb1afa2f7c45b8be91a3e255c6c48c7f113625bc6418d6f1166261469f8d5d1a7a266c6c68953199a2eac5be896b16fe274c69b8951170226044bf8c7d1a66265c5f88bf317ea27444e68d691ad63a9c69c8ab9946a2ae45198d349c37138c70d4e998c1210242f84ecb9d9603bc30485f1080e17ba56fcadf16b13b2e7638c970c1217a42f883ed1ac230b41608ecb1d322d3c1248d09042a35446ca8dba9aa30d5c6a8812f0bdd3656052810504e217cc6ca85ff0a76151c61e4e998aca150c74c85ef025e35446898cf89d972fe47638a31192e02943e68c811d6a2e5c54a86090bd217c44558d61123e30b43b78ecb19160d5c1ad835d06a217bc42c85e7025e00fc5c68d231a26371c08288250be6230441a8d0d1a1e2f7440d8bd11062214463b8e011636392c72b81151cda30c409b80d101b22e4c45188e910962a2c3058dfb17b622ec6ad8c751a3e2f84643889f1d6e361c45b88171afa31fc4178b7b1ade211c6ae8be912b2226c4598d3d199a2dfc4aa89711c062bec7488ec295f739042f7812f007e371c57d80a5185a271c539822f1b3e2f042ff89a316b634ac5bb820b129e2d74125896d1d263264579898716f2257c5e7845912ce26344c1899b132e2eac5f389d3139e35a45e68a351b06287c51081e103ca38b45694b1b8c1217c41fe85f49d97325c6b08ecb163633246788d2698e329cc6388bc0963735842f485f107da182464b8ec71d962c6c1608d1505f20bd417685e7014a30b458885f5024e348c08281370be6182c5d085ff0d1e36fc65a85930b2a30f45ac85851bd132d62f985e907da0b0468a82ed05f20bc45d484071d860efc2f78cef1a4a378c61785850b6230f46598b590102386a6dfc5230ae2373270dc4c908a237525d0c1d700822e82588c5f107fa182258dcb1b020a17ca58dcb1b06222c4405285f107da30b4160830519e21024344840707fa3b0c6918d13068637942fa8c6d1d22075c0828137068e0ec41e583cf0bfe182c70d8dbb1b7e1a3c1d285230a32366465a8b29164a372472d8cec9d972fe47638a31192e02943e68c811d6a2e5c54a86090bd217c41f688ab1ac2247c61689c705821dbc6d88cc7181e2ea417882f90bce1e9476585ef10b204bc75f8c2f1a46344c6368e9103aa075c6598e7b020a209453985ff134608b42f988c1106a34ac23c8d0d1a1e0c0c1808ced17ba206c5e8883117b221445f08c771d6e380440b882f109a31d445288bb190e35dc6bf8d0b1616392422983291a0e1e2c5818b05179220fc6b38c8518f22fac6c08d8d114222e44598c7f1a7a35cc6ba8d8b1afa35745bf895712a6253c4b8896d1c06261c704899b17561f346408eb5103620c45e88bd917c23adc40b882f109a31d46428d6717d622846c088b918fe22cc69e8d751aba254c63c8d8d1b162dfc4a7896d17520ff41df8ad30bea23a444980b5186204dc5e58e591caa2a2c3058dfb130625fc68f8e4f1781342e69580a50f9a320475a8b97104a20d4686881b1062214463b884d18ea229445d8bdd1c02321c6bb8d7f08e211e4539812f17522fe45188a95185a271c685860f1d9236ec6df8b29107e34242958449087a29ac423824b151625dc4b08be91c0a228445b8c7f1ae635f44ab83fd077e2b4c2fa88e9112634740408cd300f635bc44d860b1bf606dc7428d5d1166165468f8ab712a634f45e081e5199a37545bf8455129e263471a4ecb8be2101c3044ec99a16183c5928dbe98bf317c4064ec7992e02942f485f107da0b04256847509ee3b1c2ff8db1181e075c5d485e7008233c464f4c978c1217a42f883ed0c0212b475d829d0be2182464b80ef080e17ba75dc6070a56323264bc5f10c0211d42ff8c97045e17bc2038608992f180423a85ff08fe17a425686090be20fb46168c971a12323467884071d7617ba763c5e905e20cdc6d84ec5981617d2761c409080e3afc2f74ec19a4603dc3258dbc9d7f17ac1608ad5188638f275ec4650a9639ec6a88d009c7b00fc2f3835b1c793a1e7438cb29d7701245614eb9987a36ea73dccd71cf635126b0c609080617c25f2c6070ada3a826c8c1d7193d3a1e0ea8cd29d2311fc7484ea18c0e14ac25b8cae9d4b092c124822b18dd2b0e5a18d45158639ea5dacb15176a309a64ec44903463272726ce4d0bd13a9e7538ea51d4138ce7528ea71c6538d67528ea71c69393e7528ea71c9d35ae7538d6a9a733a9c69c4e599cb23a1c6c84c799cb23a1c63c4d659cb23a1c6b24b9197222f925eecbdd1ac1316e5ee8c5a97273a1c5c94bd19d0e2f4267dce8719f5357e7438d5e990b3a1c72c8c8497c739645f14c8197223202707ce871c1d2dae7538b6a979739647438bca9ad33a9c6b44e0d9d4e38326b1cea51ac5362672c8d88979b3a945e64d359d4a34d2705cea71c15360e7538d82978f3a9c5e34d679d0e39646b34eb79cb2200275ace5910052e5e5cb88209d672e5c40f4e8f88fe120c23b8e8f1b5939ee73d824898cb18042678c6495fb352c25b84ad0c0e0a7457e4ddd8c0211d46ee4eb19a12159c6984eaf9856)) (q (ReplayFast.packedGroup 6 0x2b5402e8e2d15c2307c03e819d0c1a2b64007801316bd2c2e2f68e770c11370608585ed021a2c1464b8cc70be217a46f485ef058204142f9865318d637045858d0b176a392460c8b1116aa2e2629485e9058215ac30480ef1712100c1fe8e811cb539266788de90bde17b429482c107820be46218cf919da075c1cf86090bfe39246df8b0319dd2ed62f482ff060a17b464b85f11bd217bc1608601095a2ed41888c1916220d7461e8d9b16ab2d3c0778d509b3714a46cd860916aa317467f4b0b821617b40868b05192e17a42f88c6b058237a4304841f19e217bc1fe8b0b0b9217d430581371cd5370608285f3021a17a418183010be2042c6f485ed190a2c146788cc70bde14a4160865318d637046dd8b1f073e0e5c1d18c9307820ef472d8d511c7a05246648b4f1b8e336466785f507fa18226c0ce211911333e1ae83510bde04dc06c81110c1636d42c18b8918da2d7466786010ba233fc2c98608999f075c2ff8609199e164c5bc4c79826e37ec54a8d1e990b17c420486089acf25dc71a4b058be217ac2048608959733c46e08dbb163e0ef45658d22983317b416085f119f22d9c588c3731621342e69c8d0a99b701fc66d8b5704b63032724c5ed1cee392460c4b038bda16645928c3d1a46392658f8dc0998f17c434486089a9734e46a58cc6961734e46018d0b814a352c5da4e5b825e348c6e4cd391a9636c2592c59d0b2a3a02594c235184137a62f6852907320d5c6144c659a7202946a58c649d4f32d45c089d31306389c4cb899317ce364c7534cb5939230b44e34ba18c0217f425583ef1d76182273ace751a452c461e58de49a4f18042ea8dd8991717ac093809d00f236d2649cc93191617ba644c96717ce260c4cb4d479a8e322274cc5e907ce3a62761c6811bc9324609d8135192138be7178da0980b180469c8c0508f6369a734c09f014a39a42f44acb9992378a55dc6071d562b6e2588cae996f32dc3034ce98c0e145c6744ae195c22b6c55d4ad595aa2b2c65c4e91881217c25c7c2f9173930b66168b8e968717bc0248b429bef37dc25a86009d4b3a94637865d04a12c6e2f780ef168536562f48ced1b492bee6108dc6989f25e471089769a7334e462785e89d1333246914eb58bd212841828da4956b11ec14a80ef034631bc1258b1d041a2ad2758ceb11b4d2e5e5cb88369d6f2e5c41a4eb39d6620d25ebcbd71d6d2e465c88eb49903320475a4c8b86c617c2636cc6d0c1134e605085eb067602a42fb4c4f8682313c2fb4ad399e22b4a63ec1050bed32766848c9c9d7b3af43034e6f821639ba562cac50bdd39962518e649b7f0d746df4e9d9d3a33fa6d7cdaf0bd52e1e5c385e69a2f348468b4d0388623732560c5fd156e33f456c8ac102d205b46818b5696cf2d9c2f64e2792fa25fc71389789d1b2fa47468e3497470a6c5d14dbf8a8e109c6df4c5189b63142695caef1a5617fa58fcb1f01ee17da70dcbc7146d3a8e75186069beb0924338824e9c4f25dc7108d369c6318042f580491c61385e6388e17139e3b2a711cbf71d96273c683cbe717ea2af44c94b27833e2ada5f8cad919f93af62bb84a118a538062ca8b5895772aec5ab4af58bd20fd46d84af795ee2bd460a4e998bd21804256833f176931ce704899b1756274c4cb8be7139e35a44c98d93139a35ac6b18a35146e28bc6398bc69d4f273c4e68d691d4d34d669a8a6c97c32f8475b4d13907e0e0c41e4ecb93a635a46c18eca9d1f126c2518b589cdf181c08081090be63a8c2f44aef95de39bc2f34dad9ad63b2e51a8bcc9d8f31343054bb59b622ed46634e579122224c72b83b70be92e963e78ba50f992f962f98de30d16377a6b0c5d50542180264bc5e90be20fb43048c971ac20a7c14c860717ca171c3054d61992e029430485e90be20fb46b08ec70c0e2f942e3860b1d9604bc7358c3107fa17d2765c6090be2101c2f74ec78c1217c476384070bdd3b1e64b8c2d1d8e02947658d471b5a075c2ff84790c123a3c55b843f088a17a425b85f107da3584160812f01de344c08285f31d32380417a82ed185e179c6618ebd17e202945d48cb31a46075c2ff8c6d078236f46dd8dbf164e30f41d28e9308a20eac1d68cef1a0e388c7138df50bc60ca470d4ebd8a922d3c73d4e01992e02947658d471d1e03bc0978c2d1d8e36b40eb85ff087e18242f885e9058238f470085491d7938062f482c10be238f44558c97014a1f346408eb5172e3b2c6a38e8f01de35840978d13104a20d408285f31a1a206c418885118b61dbc6878bd11d321e945ec8be11d6e205c417884d17de38044608d23185a3b1c6d681d70bfe1824636844712ee10fc4a3843b12c2111425b8a31123e31f46838bf110b231d445288bb190e35dc6bf8e051a72322c1ad835d06a235446758d9f0bce304c4238be9114222dc63f8d731afa255c4b780ef15162fe454a83fd077a17d44748893026e034406c8d6f1136182c6fd8d5d1166347c4a98d3d1d122bea69cc5f107da0b046dd8dbf187a114466183b30d1237925f8c4070be131f67658d611a2611142f485f107da0b0463e8357071e36f263ecc97185a3b1c0528ecb1a8e36b40eb85ff08be263c45587cd19023ad45cb8e8f01de35840978d13104a20d408285f31a1a206c418885118b61dbc2f48d0f17a23a643d28bd917c2) (ReplayFast.packedGroup 6 0x31dc45188bb18b637fc6438d771b0e35c45c289571c0e2fe43e68d2317c204dc40b8dfb105e347c4238e8d1781321666e81131a45330e30485f11986101c2f74cc3998632142f8810d0bd2352c30085cb1d49352e09780a503ae310a752c5f10ca604342f48cc7190a0bd42f38cc30c16101c117812f01de010458d8cd7017e3a941058aeb181617d275cca1f18a228826b9c357160a08bc2f74cc399e2330a6cccd990bd9330e2f88c85078217c466183fd0be9330e635810b021a194c08285f3198e321466185ed0be2395c45588251a1a3acc3b785e91a1e2f4417887a517b22e4440d883110a2316c6ff82f905da325c53988c11a56392c5c98bd7102e20bc4268bed17de229444f88bb116e321c63f8d771ae635c475c8137181623a46b785a71a9602942018d229a9734ac41285ed1a1a3acc3b785e91a1e2f445ec8b91103620c44288e4b17262f5c40b882f109a2fbc5f688a51176321c72b889f116e31fc6b98b8512ae04dc62d8dff1aee35c454a89a30bfe0b045fc8601145e12b45d285dd0baa172c34c8bdf123e348c5458d1b1b12357469c8d4b1a3e35b44a98ddd19da25c47108c511c72380c5e7899b143e2eac70b8be7132e332c6708c290872110c4b089771659338630085ff1bba314450f8a2f1346395c67084070bde32d46388d2b1cda0e3c641885917d634fc44d8d8d116634f46ba8d8b1aba2dfc4a9894f12e238844b68e03179e266c71a8bab12ee360470b4eb9952a17b42f882f10f4a17cc6868bf9118234ac3058dfb0b9a172c2e3891f0c022a2c6be80a51a3e255c3e68d2317be362475c4dc983a207542f7803f196601ec0888cd318223374675822d044e02d45ad820b04be370a75cc8251ada18044d185ff0be20bd42f382f905e20bb45d48e57115634ac60588e91ade35744a989711c42380c5e784070bde216401f8e6d18862fa45698cb31906075444d80b5017e34fc66988b31caa36345b88d3d17822df45ac8ccd1c722dfc4cd894f175625b47534d999b323ae2661c5f101de101c2f74c858be2321407785ef080e1822642c60918d6042c08681050ca6331c6428cc30846247c46085f1104a17b42f98d0d0bd20b046e487cd1d120ebc474876f1a1e2f442fa8e4b17262f6c5f08817105e2fe40938d23026e37ec30583b1076629cc6188a8b0d122e625f6cc7517da215c73688469c4325c44c2898712ee38844b54b998b9628c43008d2b115617c472b8eb30f9a320440d883110a221345f788a31176321c6c38d7d12ae316c6ff8d5b1afe2e642f78859066216a47368c750f4a2a54423889f17be347c5f488b71b12226c63f8c83116635bc69f8d3d1aba3634666895316fa2dfc4b8894f1c0625b45c089871306389c4ce899916d22fdc71d81d71c6138ee65a85ff134636fc5f38e41139e2f047658e3b094e2e72744ccc30846247c2f88e57115620942f685f31a1a3acc2f482c11b921f34640881b1062214462d8dff14e61dbc6878bd1118234ac67883311a461e945ec8be1102e20bc4268bef114622ec6438d771afe3a2468a8ec30d121822761ccb505fe33c42f88e5705822fe44558d2b1d8637942f7885919260d441ae8d511c7a31d45a1822d0c122a54675889f0bfe268c60985a907fa168c45b8b8f108e17d44748c7f19da2fa461881371842034406c8d871ade38e444d8a8b0c1637ec5bb820b1caa35f46ae88b30b9638ec68f8b5d1782255c4a98d3d0c0228c42288971199a2de47018b7f1896253c6b34e89996a108c48f8d2b115617c472b85f31a1a3acc3e68c81103620c44288d0f17a20cc43d28bd917c2205c417884d17de228c45d8c5b1bfe23046438d771afe33c46918e8905822fe425684b7062e2bf43008a31151634946f185ff1346373c7618de50bde2164649835b06ba354471e8c750bce30f4116860919d6227c7498c1307fa2b4c67288b7108e17d4474805500ba31fc5f48e4b026e31e40688d871d0a35bc44d8b930c1639546be8d5d11662f7c2d78bc112ae254c69e8d8916f225c46668c8308b2380c5bf8d3f131a38244a78d8d12da38d45be898712ee38847194dcf8d121822661c5ed0bd20b046e48c970be632c46d882ff095a2bf46618dcf0c121a242f84e8988363a226e7cb730bfe18042f885f30bda18245cc8dbf099217bc0978e3d1b9e324c1ad835119d6367c2f383bd083e0ff42d18d230bea33245698ac9026e04d46ab8c2101b238b43058b770416097c5ae845116f216bc64c8de104960dc40ca81a51b2e05cc3064dcf8bfe17c42f68de507620f2c6dd84411b3211446e74c858b4e1822582ccad1aa1331e0858105021a194c6358cc7160a32146e085e90bda0b042f88d4b1bd22b2c2f78cf90c16107c678860907fa17d409b8e6a99f317243044acb8bda17a41608d4b192e33c42f88de90bde17cc56583bf07820bb417c8c4319f22d9c58f839f1a4633246928b0b1cee1822585cc6d0bd22c2c30084ad1bb22ce45ac8b4119fd2c2e0eb8cef0c1217fc7498dbf18792b2e2f685e90582352c64b8cf10be237a42f785290be63454658841d15962c2c6488373171132462f6837106d212b43008df70be237a42f782c11c7a14a467c8de51d822c7c1d783b3079a0f1c64885f5198631ec0998b73188e182c64d8dcd187e109c2f385ff03ae327c6da8ebf1972)))) (q (q (q (ReplayFast.packedGroup 6 0x254c4b889850806247c5bf894f12da26044ce840710b234fc6c68b7d170225f44cc8bf713a6316c6ff8d5b16f6381c5b4803f19162a2c6978a9517f205340a480a31b2a046c66e8dc715f22bb405a8b5b1c8e083c69b8d3317ea273c6b48dad1d5233fa6d6ccb517f2300c2e58b090c16346c4d18d1f1b2631c44e68dac9b2b32d469c8609168617ac01f8e9f181617d454a85f11b522ea402e80551bca0ecc1da8df301aa033c6798d371a662fd44e78d9519fe300c2e5860b1a36385468f8ecb18e136562f484cd098e2f0c6ca4ca999aa181c08685e9160a17c43048403080e2d0c2f5803f181617d46458cc30bfa2d3c2d385ab195234e40a680a31b8a38a405f80d50236033c6108da9041e3444009801518ce31846168df71b4d32a660585f5168636d408b80ef1a452c163048b430bd600fc60585f50be202946da811701de3aea5a3ccd50c0e18245a185eb198617f430081bf168d309666a8607021617b43048cc30be230945828ca9081217aa654c5fd0c0206fc2f8835b0bce1824697803f014a3a5c2ff8cf719de2d3c6548b8c960b309466a86070be2330c2fe86091a5e042c58285ec967717f40ac820f1a2233f4630819100421832582c35b0bce1824754840919fe17ac5a78b04984b32d466185fd19aa181c08585ed0be20d6c2f38e9f1cae22ac41281050be63434759835710b22f746ff835d06a2324c086876f0bd2343c5e888c11516182454a897917f210241fe868d0bd61e942fa88e9123e00fc5ec8e6d1c96356c5c8884f1726206c63b8bd71062228c40b884b117620bc63a8c87108e227c6c38be9116e35f444d8c7f16f622cc6b78d3d1aba33344ac8b7f1c0e25544b88985184a253c2ec85cb12da182c68d8981195a367c6758d1f0bfe268c6108c7116ee391c5ae8967167625f46394c258be20ff42fa860101de33ac0898eba996f347c7658bc099ab18246978cc30bfa31ac2f88cd50bda192c0858101021217cc65b8c251d56174c2e386010c16067c10c824b050e3aea612c5e90c1217c461285e70cea10241fe84030bd617d46188ebb1a46180469c8e691576305c75a8e3f1a1231746a68cff0a722d3c6984c258c12102420383fd0782100c2f585f5007e30c46128ebb1a462d3c3008d391cd233fc60b8eb518b932de08485e9020217cc085864b0c1231ac2f88ec5196e35545d48c2f05ea179c05b802b1b4217fc2038ebb1ada2eb26aac5e9168617ac2f88de508063aec69186011a7239a46aa8da5879e369266ac60918d617c47628cd50bce3a442f58d050c0203bc2018d231cd22cfa592cd090a4e2c22682c6091d8a17c40778eba99ab182476285f101de33543008ebb8812100c75d85ea99ab17c466185fd0c1234bc7628cb701de335405a80bf1a0a149c30f8b25169e150457f85ff194a075c6204b258c1231ac67f8409080617ac6918d390c7639a46578591020a17cc60b857f18b92bfe2f88cc30bfa18246978ec5196e03bc66a80b5017e34142938b4f0a86337457f8b5b0b5618242fe8c6b08120ff420185eb0bea348c06780d51a7239a404e80a31a2232bc6d3827304ea30b467e4d058c12102420384030bd6348c69c8e69014a18047548cff1b4e2d3c6168af119b93aa663684cf1ce533560778609196e3b142f88409080e100c2f58cad1a4600fc2ff80a51b8a35b63008b4f099e33fa65bcec501de32da762c5f118623b1265bcc01168617aa656c0451635330e2f88cc30bea0ff43044cc3998e181c63585f11976330c2f484b7195a18246188cb7168617ac6b68cd50806101c69185ef1a723aa2600c5d50bae180475dc0a51a45335630384b70bda33542958ea105823aec2108c011d812d0e20485f0996f17c466386070c1230c46498d6d081217aa6b6c609198e181c2f484b718d635b46918d39014a180475d85d50bda32dc63281010bfe17cc5a1857f182e317474e4d6d88061822656ccc70c0e31ac58f864b195a3352661ccc31ada03bc2f74d6d8c12101c2f84cc3998e181c31d85f10c1230c42018d22998f31ac085810d020a194c2f988c1198e330c6b686089d3331c468f4d6d8bda17a416085f1081217ac64b8d0b19e2100c20385ef01de348c1fe88e90bea1a2454a8d6d17520bb417c8c43185e32cc636807b02223a647148d05169e2dc467f8b2516b135b65fc85ef01de348c09b8dfb0be230c45458d1f1a56247c4558e5710b220942f68d0d1d6639b44278c77114622ec6438d871afa255c3b785e91a1e2f443d28bd91722206c418884b0bd6392c5c98bd7102e20bc5f6889f116e31fc6b78d5d12a638843e68bdf1b1235b45f4889b116634f46668b7f129e25b46418d3f1b1a2df45c08983133a389c4cc8bf717ba37fc6ad8d7f12e2380c5b4860b14e60b0471e8d731bca0ec46cc85231b7e30a46dd85ff16222bf468a4d9997f217bc0778d23026e37ec68f860b1cda216453985ed1a1a20946958d991c822f04753822f158635c46538c9503021804517818312ee26346a789a51aed3a9e2ff89a316763a9a6b9c5ef19260d441ae8d7319d6367c72085ff134630845e08b771d4e2cec5ae4ec784b22b4274cc5e90c023a642568d231bb204dc7634cc38be2330c2f584090c1135c6117819b158535de65a8b91103620c44258c75113e22dc63f8d6f123e35744a98eb310a2) (ReplayFast.packedGroup 6 0x37fa6fece5718b637f25ebce5711352e46695894e99eb32d44e64b97972e213a640cc81103939465cb885095bf395c44f4bb19cae228a700cd2b12a5302e69589569bd732d44e74c2f996a274a6b0cd610c12176c2e48c03185e101c2f74c2f9cd6182a6b0cd61185e17bc20386089ac335846f582f1175218246058c6d193e029420185f699b7180423d8ba9191230d46368d39193d35863008d610bb218226b0cdeb0c0218242678c0b8c1234bc2a083c319fd37ae5d482ed05f20bc433c8eb71bd6302c6b08c2f0bde101c3044d618bee029464f8cb318da07546b086090b92174c3038cdb07fa17d2605cdeb0c0217643044deb9d6e17dc33c82f905da37ac0528c0b1c02348c58f864b0c0e17b429386790c122ec418e83c11b79380670086089817302c61785ef080e1822605cdeb1d6e17dc052865305e20be41768ba9193e32cc0ea86090a8233bc6558cdb181617d2655c6091956165456f85f49bd73adc300847b0c12150426782ed05f21804644860b0c120f0c2038cff0bde330469c8e6a95ef2bdc6f54c358c0211ec61a8b33093a3982700cd61053e0a6426486071c02182a66dc60b00f6336a743ce87193d2d063aa8b929983376c6608b4116b13ade20186089c0315b475e8b589ac30a7c14c86090c0e182c2a08d610ada33fc75e8e009913313461a831b1bb138d66288c0c986b18042e88c34984b18042f38c4d1cc2309c2ff8baf181205640de8c249d9732d44b8896d130e266c5d58b691d9638d44e78c4f1911344e712855097bb18045178d4f1c45317e62f880e9c4732d47114d758bde01246a24b9b9a662e6a5e8cc811686395c6958cb5103620c44258c75113e22dc63f8bd117b22f8440b882f108e2fa444d88b31a7a35d46ae89530bea23a47258ccd17262dfc5ef894f1b1225b464189811a7e26746c68b6916fa2e044be8e239332388a65ecd0f197a17ca577c667051d37b66f685fc98b72e5c62d8aef0bea2f74689885895df2e5c62d8bdd1cda215a5cbcc81172e206c57785f31d6e39444124aef99022e5c40d8eb71a1a209a72bce570be134ae69585fd15de33d42ff4c5b909e316a640cc8116871f3c69c87cc9d3f12745ac4cf599ea3a7c2f34c259b462afc5ab4eb39a72397a661ccb5198625e42fe8c6b0be2395c4558bf90c122a546978cd50c0e2a2c085810d020a17b441285e90ede17cc4608d0d1a1e3acc5e88c2518162d0c2fa88e90bd61e947368e4b17b2213c5c98b9118b62f5c40d8dff102e20c46ad882f10962fb44238bef114a227c45d88b7190e31fc6c38d6f170a2dec65485e705ea0ae420384031bca216448f83b317d2357444d89591166381c69e8ccd16fe25544b889851cee34e40a680a50f9e303c6588601145e2f7c25283cf07960f246768bc31b123ae45b38dbb1906342469f8b091b1a17fc4d18b7d19ea38e45e789511702266c71a896d12fa2eac4c089991326274c5f38e0d139e36b47388cff18e22d3c68f8b1d0512346a73bccc30c12335430381050be631ac6128c0b021617d408685e9168617ac2f88ca90bce100c17a8de50bfa39dc30386091a5e17f407782131a4604dc30585c90b962c243008cf7037e07545d18c49033e2b7457c822d156e2efc140827f1c262e547088bb917762ffc6e18ad915e62ef273bc3b1076617a42f682b905ea182469780ef1a46332408b81371cee084c58485ff183633fc5a785470a762c7461e8b5d16922d346dd4c1b98da306c67b4e778bda18245b383cd079639dc61d8d1519fe2cf459a8b2f16b132a63048c0b0bea34bc2f88ca918da2fac56b8e9d19fe100c5a780ef19092b5e661860919aa181c60585f5168617c45f58ca915ba101c20185eb007e17f407782131a46044c08b81371b8e32cc3058013002a38b42e58ad7033e18025f5ccb5195231b466189790c12335430381050be631ac6128c0b11d22304455810b104a17b46868eb30bea39b4427810d0ede17a46878bd116861e945ec8b91103620c44258bef0bd6392c5c98bd7102e20bc5f688a51176321c6c385f11cae316c6ff8d5b113e22dc63f8d6f170a2dec2fe8e9f12ae381c4238a8b1a5e2a545fc8d3902a60534052809d01461f3c48f8601145e2f7c6ae8d8912a6320c4b88beb130a226c4598d3d199a2dfc4a7896d130226745b48b3b1806172c3058d1b042609e468f8b0918e2268c5d589d3080e216469f8d8d16fa2e044be899917ce273c6b48ecb1b5a287c5108d33050a13bc69b8e59163a303c7238df9179208b40068b5a967732d451786010c122d0c2f5803f0bfa3a7c60588e90bea2a544bc85f11cae22ac5fc8e9d19fe21645a78d3f1b8a38a466b8d8d017e03540678b7d184233cc5c08d3712fa34cc4cc8bf517ee273c59d8a73163a395468e860b1bf6353c65b4b3b8bfa344410785ed0a8239dc2ff8b6702b22cec0178df718ce30b46d34ca98c122d0c2f5803f181617d42f88403195236d408b80ef1a4532a665a8ca918d63354303810b021a17a408285f3184a2d1c5828a2f198625e43048c0b11d2230445588250bda343475985f51cda213c3b78d0f17a22d0c3d28bd91722206c418884b17de17ac7258b9317ae205c4178bed114a22ec6438d870be2395c44f88b718fe35bc5c285fd1d3e255c4238ba517be36246418beb113622cc69e8ccd1706)) (q (ReplayFast.packedGroup 6 0x180425883c10806101c1fe85ef0bea042c2f685270b223b046a58e2b1856179c2ff85fd02b230b42e98041192a364430084b10ada042c2f685270b2232fc14e85fd020a09cc1368275198617cc5b78bff15b234b2760cd39063209bc7604c2b988617fc6368ad31ce6174c5d482f105ea179c0208cf105da0be433c8c951b221804258856d080e17bc08585ed0a4e16446158dd71cbe3144305829319aa30326a5c6010a4a11fc71585909a2f345c2fa4c95880617da739cc430bfe39cc14e8407192a17ba6c8c0a51b2139ce20185f695a72b4c14e8e7299e718242638cf29ce7182417a85e718862b4c20385ef198e17f47398ad319e20f0462185ff0806101c2f78c950216331c2fe8d4b0c0217641fe85f510b2247c1e18a8b134a0bc43d282f50bce19e417c82ed18da074c0ed8cbd1a163b1c6698b71020a330c5ac85f31b5639e429c859919fd3b1e17682f90cf20bd42f382f10f4a310c4d28a8b15a633c41e083c307fa100c48f84070bde21642ff8d4b192a042c66381db03a632f46858c6d0c0217640208ba9196634e47638cc11b4e33fc18e853d0a722b8a763c2f50bce310c2ff804105e22ea46788cb31a720bb417c86790f4a26945458ad307820f0c1fe8403123e101c2f788591a9632540858cc703b6074c65e8d0b18da18042ec8ec71d66397c6de849d0ac62d64679c59519fd3b1e2f785f50bce0104305814d19863b1a685cc6d11d222ac62d85f51cda2e5c63b8bb1117634ec6bf8e4b1c1e2f645a18c81104a20c44258c7515be22dc6bc8d871afa302c4bc8e070bfa17b430085d9163e342c082810d198634e404e80a3011217cc460876f1be2343463f8b9301aa033c40b8d6f17be33cc4178d5d1b1225bc4238e01190626145f4896b1a7e2f3c5eb8981116a36346c7899d1b1636145c88b3b0ad2330264ac22f01de325466385fc9d670c7418c8e5e9b5336a46598c6d1d652b8e6a181050be536ae2f381590c0201045d4831d063200bc72f8dd71b46182c6288abf181a096c60e4d0b963e0e7c6914c97813e325c1608d0a96df06f45b74c278c0231342f385ff008234e43218c27197e30b423f82150bfa05640158dab15c63092569c5f70806182274fcb9112da3a7a745cbd71d162e4271ac0790c192bc669e8af0957333d46c18bc715712b6656c8cd29a3b17bc05a80d119d53a7e4c38d1b9702260c6958e23933a2da47114cd79c822f02692cd250be5336e2f7803f19b6335a6c9cd9319e93a6674c8d1a98cb35747004c7197d22f5a647cb9317bd2b46568825916b5335e66b8c8e95e3333463ecb7f17213b1e763822d19b53b1e7558ae91d8d3aae6108d45016a33aa6a2cc2116b6089c6a24bfb990634fa765c98f1d952eb6303829d0bed336e05f8dc4988718242018c430c02336c5d685d517f6181a5d6c609080e17bc1fe85f519e2100c2fb80ef05ea179c01f8cdb016e371c0688bad045a2d3c6218601099e3aac1e1867919fe31f46978cc917f633467378cd115a1336e66d8c431d562fe43048601099e0be41768eb9145e100c2fb84070bde03bc1fe85f510b222ac1e18cf105e21e9417a85e70cf217b45788c7119fe31f46978cc91a4634e46328cc11d3e17f4616860b1a3a181c66884b11c69310e30484030bee101c2f780ef05ea179c01f83fd0bea0f0c1df8cf10cf20bc417c82ed175202941508ebb188632cc5698ec51992194409b813318da07440ea811100f602d405f86070c1633746088cc71b922c745a782270bfa09ac67f8b5b033e2d8c2e58ac09a3b17bc01f82131a3a39ea74fc6010b2a3a7c7304c71923e23a42fa8e6d172e31dc5d888bb1c96383c5ec8b4319022094418884b18ea2b7c45b8d791b0e35f460585ed18b634ec6bf85f7152a18242ea85cb0c0e2a2c3058d1b026e39ac68f809f020a331c638876f0be623044bc8d0f1a1a31fc7038bd11ade26146ae8e0112e131f675586090c02133c66d84030bee101c2f780ef07fa17d41e183bf19e20bd42f3867905f20bb467f8d2f18fa181c6688c310962348c69c8bfd1c6b38d47224c7d8c02133c2fb85ef01de00fc63e8b1d0c1604dc7358d3918ca33042fe8c2d042637d468ec24b045a347411e8afa963b17cc2ca8d2495e3180420185f7080e17bc077803f07fa17d46788b4f0b4e16947148dc519ae035c05f8af116b630b458e8d1d174e182c6648c4d1a463a8669c8dda963b2c7412885fd04163a825d3c0bf1a3a2e9c5b0860a9d57182430084cf05ea179c20385ef007e0ff42fa84030bee0f0c678867905e20be41768ba9053a0a54303860b1d5612c45fe8c4d1d7a34e46ec8b59196616540408cff08ba375266dccf119b534965ac8ced1a49336e66d8ba905ea0bb417c82f11ac230d405285e70c12150420383fd0bde17d401f8c43026e32cc0ea860b0b9232ac6774c358bee100c3044cdb8c02336c2ec860899b7180423d8d610cf20be417683bf19b617bc20083fb0bee17d46648131026e17cc3058c89186a2ccc1888d258b0a349266dcd6105ea179c17882f905da00fc66d8eb70c1539fe303852715753ade3048eb707fa39fc2fb4d2b9a56389a5a1cb4317c1395e72b8b431a5639626b2cb431ac92f7e5a18bde9a6f34ac69b4cb5996a2daa5c0cd2b1701382e65a8e0a9aff34ac6bf4d3f9cae34fa62dcc5b1cae) (ReplayFast.packedGroup 6 0x213445d8c75190e22dc6c38c7f196235bc63289711c0633ec4238c71116634f46668c7d12da261c68d8b7d1b1a34fc6418e731aca203407f87549c5b04ac01f8e2c959f17bc0958049159e2f4c6e34e0b8bde37141168e0a96b702d405f8b5a95f717bc0958afa9b8f17bc09580491b8e2ca46e24e2d9c5a074403f8db49c5b00fc7168e8699eb17bc3038cf50bee04bc0778ec499eb100c2f84aeb8bde01245758b089d1f17dc6918c3107fa17d2762cec50bed358e30383b31ac63a3a762cec51a45358e2bf83b316b134ae68c8d1e97f309646fd8a951a3d2b46116822715a13a6674c8bf89bf737ec5fc4c55984237425fccbf9175a31525e6cd3317992b6e2958ada97032e046954e999d32182a5f9c19904a52b6e30383f515b52f365fa8bcd146a35ac651cd9319462fca705c5ef184233aa70dce1b1c1532d665a8d629c17382c6b14bcd996a2f325f9cbf319e92e5e5cb8c769ca3394463b4c81990220ca5f1cc8110612f7e5ef8be297ef2fdc6174bf597ea37aa63bcc77176131d663a8ade986730cc3034eab9d5617ba6a2cd450bdd2b461488ad0992f0fb464b4c01975a300275dccf11d752c7e58f86089a3b34742f74c15821617da577caef1829397669c8e5c985b30b42434c0b969e153268acd150bd13a8e14e8ea29ccb0bf47324e9f916620bc74f4d7d98b62e5c63b8bb1117634ec6bf8c811062212c63a8adf116e35e46c38d7d181631fc6b78d5d1c0225c47018985179e2b9c7238c5f12d6205c4c0882f133a2f74423897d17d23a2c4b34e7f8c0e0fd473f4ced8bd234546d884a519d938864c28e2112f12d4e4d28b531d9530de30582ff19da313461b4af59a72027c57a4bab975630ba658cd7d1815388e4be8e229a2b345433f8cb09d472eb414a82a10c163a8c3004c05980a18025c5ce73190533ee67d8b8b1abd34a61ef8d28979f2f3c5b48abd1335341e6838e5717353a3e7478c52975b0a5c5d6860a9d3f211c6384b7f92e22dfc7018e9e962f2c5c62185f097b3383c5ec8b43102e2f8c4068bdf01fe2d0258bcb170c0e194c71b4b1f8b2614e467f4e379c6e17c26efc53b0a8e2d7271bc5f70806182258bcb170be130ce5ae8c331c6d2c5e33d8b171bbe0a843004ddf9bbe2c7c3048e2f175a36dc58b85e9013e049c2b68ec107de05546a4810d02063a0c68485270a5614841bb837506f217cc69782830bfa15e41508de7162a101c5988d47093630e46268e8f0bde2b4c20a841319c633cc59b8b51169e376c6198c2d16562c4c12783a516da0eac71284871aa6009c0af8c9c9bbf2c5c6ef82a10c01377e58b829d1d8238bc5d683ef0c1215b46ef85f30af22ae44bc8b1b123e2c5c6db81271d0634bc1fe88e9118222ac7258e0f0f4a2f645a18c811a1a205c4198e51080e216463b8bb11176321c6c38d7d181617bc736884b18ea2b7c45b8c7f1ade35747008971130a316c6ad8d7f1c0e2ea466285e9013e32841df83c118aa0a0c6fd8d4f152a1dc45448bb31bce347c29385211662351c539864f0542364451788251d2a2dcc61c4e958be634344608b151d2a0da45e88cd696e717cc20984151a1233a45a785fd0bd22ea46738c4d16e6338c5a88b5d187a350c5f28c57160236cc033806116ae2c346a08c2d193a093c0ae8b6c961b2d3c2f78b0d068a0d1c70e8e191c3e0b1c2a682ab1d5a374c5838dd49637100c3044ddf962e040c2f44b178c12100c2fb4ab98a5612ac2c84db78bea18241fe85f099cf181c5ac8e8f19cd354e2f3846308ca11cc6a98db6973737ac5cd8ab8975b18242e685c7175938be3058e2f052a17da58acb15162e377a569cc5d1d522b4a717c5f108061822760cec10be1331630485f70bd23a0c04f8d2f198a33fa6c4cbd9168530162678c04991f323c6c44ca1825e3312760cc430bd217b43048d91880604242fb4ad385de179a68ec03f1a392fee5be8bfb1b192f9e5f38dea9ce72f7c6c44c4397520bd417886790bce310c2ff80411ce6181c67883c315a617dc6c8860109623b042ef8ca1195e17f429385ed1c5e02dc2f784070c113b06739860717520bc462185ff05ea179c0208cf115a617dc6c8860109620f0c33c82f905da3b0465786090bfe181c0208cf11b221804760840707fa17bc58d85f5045e03bc05b80b5017e38a45628d450bda033c5d08b2502b2066473382951bde2b34579860b18d236a401280211c693b062ea860895a7100c3044e738c120bb45d482f1188617fc17a85e7008239cc6788d910c020be433c8ad31d82397c3058c4d077e0f0464a8cc907fa327c2fa8131163a349466f84c719123acc2af85611b79397e09b85f507fa182264fcba90bfe179c0208d910c02327c69c8e5f18da2f0c6134e5f8c0231346448e5f1cfa08546fb85fd00562eba64fc6010bce01045d48c9f1b5e31b4644847f042a17f40ac802b1b46302455f8c1c992b3b045698e7319920bd42f38c430bfe010433c82f105f20bb45d4829d19e20efc64a8d910c1618046268609080e0ff42f78cad0bea03bc11780b5017e04c45678e4316b62c74128824119bd3b067398ad305ea179c62182f1175217fc0208cf11b22180464a860b0b96182264ac1370bea0ff43044e738bee100c3044ad38c122b4c17a85e7188617fc020867905e20bb45d4856d19e239cc2e98c951b22))) (q (q (ReplayFast.packedGroup 6 0x22ec687835b1a1a0ae45ea8be3037e3a5c6438b931bca212c2ff89a31b0e39cc5ef8d2118ea32c45fd8ccd116e31f463f8b811ade3194710896d189e26744cc8bab01de33dc75d8c6d03aa04dc3058dfb1a3e2d9c5398ba3045a356c5e08e551c8210d468080d1173e33ac6e88ac700f62f147428d069ab717d47368b971bfa23a46ad8d7f1176321c6c38cb11c0e392c7078d8917c6212c63a88b718fe35bc6328e21179e2e4c7398bfb17a22f347428d3700f6391c62a4b678be217b41ad868916ce3114601836f163e2d72731c6071a2604342fb4be78c0e344c2fb810d0bd12dfe3038d130bee2dfc08685e896ff344c2fb8607053a39742f780ef182a179c62f85f10d12388c2fa8cf1188631ac082810b198e04345bf85f30bda17f41ad82b904262c246f28d150bfe0f3c1e484cf17ce34e433f8d23026e182c2e58e63186d2f9e3038d130bee331c2fe82131cba17bc0778c5f0be21a2460a85e716fe0a7458489a31156388c48f8859020a23040858825021a1dbc2fa8e4b0be6343c5c984090f4a17b46868e7317f623a47368e0f1b122f7c6668c7d17022f8c4258c75116e31fc6b78c6512da313c4cc8be7172e22ec6438d87196238844ce8bab12f237f46ad8d7f1c0e2f3c1ad8c6b0572310c68a8de5079636ec1e483cf076617fc5ea8a951516303c67684a51c723ae44c98d831b262f1c51b8cb51d32172c2ca84d919e617145a58dde96ff042c2f885ed06b631ac082810d0be617a462182b916ce37941e58d14982b344c48f8e5d10b217bc71185f51cda2e5c6fe88e90bee305409888c11ab635fc2f9860716fe382c077829d180631bc6fd860b19e2317c68e803f1b3e39546a28e4716ee2a2c2f884090f4a392c7078d890d1231ac0858cc7021a052445585ed104a25e45f885e90ede22ec6868be31c0a3aa46a78c431a1e321c4258bd51726361c63a8e7317be32c445b8bfb199a25bc63f8d3718fa26146b78b81179e3194699896d194626044ce899917ee2fd46c18bc7146e32d45b18b4f045e2a546798b1f0bfe347c6ac8b5d1ca634646f28d031a6a0ecc5ac8a3316e238b45174b639a26247c72e88590bde388c2fa8e6d172e37f447485f7182a04c44608d5b1afe2dfc6788c5f1a3a00fc0778d9f1a8a391c3038cc712f2381445588bb190e361c658896f130a2f3c2f884090f4a042c41285ed1c96383c6c4810d0ede17cc2f48d0f17262f7c6668c7d17c6212c63a88b718fe35bc632896d130226746868e7317f62e044cc8bf71c160a746018c6f0c162fc46a78d371a662fd46c18ca3178e28dc65a814916c604cc09a8dfb1caa2a2c7148dc501aa04446888cb30026005463181bf145e28cc69a8a951a5530563038b7f1c16344c2fb8e5d0bde03bc14e8c0318de37ec3058e230bea33c462f8d1d007e367c72a8d451c8e2a2c2f884090f4a392c7078d8910b239b45cb8dfd11d2247c75d8c150c0228bc2f68825020a331c08688ab1a9e2f8c2f988c112f217a43b788bb1096343c6868d5b190e31d45c98d7f1b0e22dc7398bdf1c0a32c463f8bfb199a25bc6b78d3718fa26146328b8117a225b46998981194626744cc8bf717ea360c5e38a35146634d468c8a951a3d31be71185f519e2397462f8d1d0bde00fc68985f701de367c6a2829d0be21a2409b8ebb0c02330c7548c6f04b22bbc2ff822f17e5367e2f780bf1b3d300e62f8e230bea344c2fb8cf10b92300c73a4e0b96fe181c62f85f10d12102471185f51cba17bc68985f719e203bc68e829d0426331c6618bf11c16172c305813715a2336a5f8c213053a18040528e2d033e06fc5f88b269c17181c5bf82131cba17bc68985f7053a03bc58489a31156388c48f8859020a230408588250bda17cc6868c5f0be210243d2810d0ede17d472585e91a1e2e4c7398bfb11d239b47078d8917be333463e8b81198e25e45f1884b18ea22dc63f8d6f18ca25b44c08999172e22ec6438d87196238844ce8bab1bfa356c6bf8e07179e33c43448cc30bfe3474539803f15163aa470580bf1d5639547238d371ad62f045fc8aef1bf62a5468f4aef9a2617dc72e85ef01de17c471185f519e204dc7358c6f156a3aec69c8aef1bb5382e72e85ef1d52388c2fa8cf118be347468985f701de29cc01f85f10d12382c6cf8dc5152a391c72a8b4f1a6e33fc6b58e991782347c6fd81371cd62ad42db8ebb1d4135ae2f88e230bea344c2fb8bcd1ad628bc30581371d752dfe3038d130bee331c2fe4c978be2027c64b85e898bf17ac20485f0976f23a42fa8e6d172e22ec7078d8917c6212c63a88b71af2361c65887710bd237f469d8d7f0be6230c5db8c5f18fe2e4c6b78bdf1ce631946668bfb16fd2fce1098bf296cf0f8415c8b6697bf2f7c74f8d8e9c470ff42f84e5d880e17c26cecd9d1cba17b2593c1bf164d34a62b784a31a512bc64b588b313022bc44b78967130a388a627c9831302313c4b34d7b9c1e36245f1884b18ea205c417884718e222e463f8d7b118222d469f8bb7191d2fee2fa88e91cda2fea6b5cbe71a662f346c98a311ad6353c70d4e2192e238825eac35117a9323e6478c829a27100c2f84eab8bde02fc7554c2d8ab6155c6168d131815363e69e8d8f118634fc6868b8a9b4b36946294e0b8bde04ac7054c5b98b6356c6bf8e0f17b23624640882f1ca2) (ReplayFast.packedGroup 5 0x2dd469c80a5013e39a40a681510c0232347588c051cfe17fc56785ec9d63305468985f719e2317c71185f50be230c4600860118d639742f7822d1b3e3ac42f384cf1c9a17fc57585fc96eb310c6108ce91512344c48f8e2311d2397442c85ef0bea39b45cb8dfd115622ec69d8d7f16ea31ac62f85f10bee305461884090f4a392c7078d890d1233c467a8bad029e2f543b78d2914e63a8c1168e6b054217cc461860b1bf618045178a9502022f646438ebd168a15d42588abb1a9e347c2f68825190220bc6c3852b1aa2212c4238cb112f2379463a8c711c0e22dc4598c7f1a7a35bc6668c6518fa367c2f382b91a2a303c5908b1916ba390462e8593178233fc29d8b529643344c2fb81010bda179c15c88250c02353c60a84b1145e29cc6218c6b18be17c420487a50d12388c2fa8e4b1cba17bc73688e910b2247c59083b9164631745c38c5918b62d945e08a6b161e29a42dc85b31a4e30b467f4d9f8bde00fc6cf4d299886308472e8c5f19ea33a42f886891a2617dc69485f3020217b473f82a10c0134a662f85f10d12310c6108ce91cba33d46898ea30bed33a62f48bd59a2617dc08485ed18d6317c2f886891886040c2f98bd516ea397404f8cf5175a33a45ae814f1c4617d460a8c310bde33c41168e6b0542354430586011bca164c6948d6319e613645a88ce29887317c2f88d130bee39746218b170bd2027c0868cf49843344c2fb8c210c020a8468985f718be180405285f1182a39742f78cf101de3a3a610ce5d0bde344c2fb80ef1c4617d472e85ef1842324c67585e7182a17546358c5f0be2344c2fb8c310d1233c457d8dc7184617fc5a784cf1976345c6f88de5010e0d6c69185ed02023a0c75185f2997717c43448e230bea32ec67f4c9399d630542ea8c6b1c4617d42f88d130bee30c43448e5d0bde33c46498de51a2e330c65d814f02a209bc6908b4f19fe133c11785fe9be739fc2f44d2198be388c2fa8cf10be2344c2fb8c15186234846f980811a2e32ec2f385d518d61a2472e85ef1c5235d45cf808b0bfe32847328cff0a8e14ec735860b1cde17b461983b9164631346738db91b9533ae6358e230bea17c468985f7182a30c43448e5d0bde33c46758c9316b6379468b8cc315f2053c66e4ceb9cba17bc62f803f19e233aa6d2cd391a2617dc62f809f182a39a42f885e907e2310c64986891bca029430085d51b4a301a60acc150bce2a2c3038c5f0be210243d28e230bea392c7078d890d12397442c85ef1cda2e5c4748d13123e17dc6788a9516fe180451880a5053e2f9c6218e630ede31ac082810b198e22ac66185f3118217b441285fd12f2)) (q (ReplayFast.packedGroup 4 0x17b46f6852715e63abc2c84e6b982a17c468985f71cba17bc6788e6b01de3a3a735cd130be21a242fb8e6b0bda040408485f31d4617a2735cc151cda149c1378e230bea17c468985f718621a2472e85ef19e239ac150860b0c0235246f94e6d9a26247c71188e91cba21642f785f51cda2e5c6fe88ab117634ec6bf8c2115d22b9c5728c5f0be217dc60a8c3108121e947258e0f1b121a246788a7301de39546008c971a4639ac13782a10c1637ec5448601145e2a547378d4f1a3e17b44128bc117c6212c63a88b71af2361c6588adb0bd21dc45db81031a923434460852b102e35ec2fe8979105e35bc7238e07108e31946388af095b70a843008ae51d462b6c2f988c30bfa25e46be4c97982a344c2fb8cf118be388c2fa85f1186239742f780ef180230845748ae518d61a24052809f02a218042f48cc3192e17b40858cd0992f344c2fb8c5f014a18040a88c151cd2027c69c8cf11c4617d42f88c311cba17bc0778c0118422ba45728c6b0d12325c60785fd0bce08347548b091b4e375c6988e9b0bfe2ad45a7824b0c1633fc57985b519fa09d46f34c219886305462f85f11cba17bc68985f719e23084674810b0ca604342f685e901de367c74785e71cd20ae457a4ce9988630846358c1518be17c43448e230bea397468985f719d2) (q (ReplayFast.packedGroup 1 0x39b42e98e6b1a72029404f8e69029a05446028db10c0217a466185ff1b3a331c6578e7f1a1217b46d28e6f15ed331e6358105021609cc13a8cc70be6) (ReplayFast.packedGroup 0 0x18246788d131cba388c2fb85ef0bea317c2f88689182a30c46358c431842))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000000000010020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000010020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000000000010020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 124, 189] 0x200000000000000010020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
