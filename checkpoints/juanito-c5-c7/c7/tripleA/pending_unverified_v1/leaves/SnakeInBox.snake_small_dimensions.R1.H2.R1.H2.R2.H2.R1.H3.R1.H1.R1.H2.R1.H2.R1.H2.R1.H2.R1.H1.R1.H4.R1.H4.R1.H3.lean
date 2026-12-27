import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xf3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xed5d3254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xc157b2f4)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x1368bc)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1422744c895)) (.fork (leaf 0x1c23045089d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x130830)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd8daa248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12d6534a4)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1422741081d)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x12d8aa)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xced96242)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x14621441803) (leaf 0x12363f272)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb65652c8)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x10be10266)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12781e)) (leaf 0x1822f45683d)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x140850)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 35 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 1 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1422644a819) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xf1ddc256)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc7d8830e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021f438861) (leaf 0x11d633270)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x119882)) (.fork (leaf 0x1c629c51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x106605408)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x132e5e27c)) (leaf 0x1fa3ec7a8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfadee3da)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xd45a1246)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x128e4a492)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbb56f2dc)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11161b268)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xe75c738c)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x14267d284)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 24 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 37 3 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 3 2 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1b22844c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12b8a6)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1378be)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1121a1) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x131832)) (leaf 0x1181d9))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xdadae24a)) (leaf 0x1722a44c839)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x13065927a)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea25a)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd1d9c336)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x14a25442805) (leaf 0x126645274)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb8d6a2d2)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1e22043886d) (leaf 0x10de14426)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x128820)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13de744e6)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 66 [74, 82, 2] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 2 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1322540c815)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf45e13c0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcb58f240)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x11fe38270)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11a804)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x108e0a412)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1d638c35863)) (.fork (leaf 0x1be2844f88f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12f82e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd65a5246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19226444885) (leaf 0x13c8c8)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x11d80a)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x113e2043e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xea5cd252)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1ae2644b887) (leaf 0x144858)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xee5d5254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc257d23c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1fe2043f86f) (leaf 0x117e2826c)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c236450899)) (.fork (leaf 0x1822844c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1025fd260)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xd9dac248)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x19a24446885) (leaf 0x13d8ca)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x15229c14827)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf7de825a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd0599244)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x124e42274)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb7567236)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10ce12422)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x13ae6e280)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 63 [64, 55, 127] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 9 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 39 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x15e23c1780f)) (.fork (leaf 0x1b22844c819) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf35df258)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc958b240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x11ee36270)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10760740c)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12689c)) (leaf 0x1822f45d83d)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x133e604be)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1021f43085d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xfc5f125c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x129e4c496)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc5712e0)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x112e1e26a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x1298a2)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x144e82286)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 28 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11221404805)) (.fork (leaf 0x1b22644b819) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf0dda256)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc5d84306)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1021fc38841) (leaf 0x11b62f26e)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1c62cc528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105603404)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x13165b27a)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xc216428849)) (.fork (leaf 0x17a2744a81d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12e82c)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x127e48276)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11c808)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10f617268)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xe5dc4386)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0x111195) (leaf 0x142854)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 6 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 34 2 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 3 0 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(bitC h 9 1 2 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102109) (leaf 0x14226410819)) (.fork (leaf 0x13a26c4988b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf55e33c4)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xccd92242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x12163b272)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb45612c0)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe05b924c)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x136e6627e)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x15229444885)) (.fork (leaf 0x1c23045089f) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xfedf625e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd75a7248)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12c6514a0)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xbf57723a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x10117b) (leaf 0x114e22442)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x12a8a4)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1ae2644b817) (leaf 0x14968b288)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 0 (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 19 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 11 2 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 35 4 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 4 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 75 [76, 107, 11] (by decide)),(inc h 43 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x7e07c)) (.fork (leaf 0x114197) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xeddd4254)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x11e88c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1722dc4c897)) (.fork (leaf 0x1822844c891) (leaf 0x153876))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1015fb260)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xd95ab248)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x19a23445885) (leaf 0x12de544a6)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1c628c31823)) (.fork (leaf 0x17626c4981b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf75e725a)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x122814)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x14a25442883) (leaf 0x13a8c4)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11b806)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x10c611420)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe1dbc24e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x13225442815) (leaf 0x139e6c280)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 61 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 70 [69, 66, 102] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 66 [65, 74, 82] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(inc h 39 3 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x12223c0880f)) (.fork (leaf 0x1b22644a819) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf25dd3b8)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x120810)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x2022043e871) (leaf 0x11de34466)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1c62ac51883) (leaf 0x2b7))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x106e0640a)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0xdd5b3364)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x13365f4bc)) (leaf 0x1fa3ec768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1b634c2d853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfbdf025c)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x12964b494)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xbbd702de)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13583a)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x18a15424845) (leaf 0xe7dc838e)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x143856)) (leaf 0x2023e4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 18 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 64 [62, 56, 128] (by decide)),(prev h 31 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 98] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0x10a20c02803)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf05d9256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x11a62d26e)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1c629c528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x104e02262)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdb5af35c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x130e5a27a)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf95eb25a)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x13b846)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb9d6c2d6)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x10e615428)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0xe55c3250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x10e195) (leaf 0x13ee764ea)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 2 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(bitC h 9 1 0 (by decide)),(prev h 40 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13225c0c817)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf4de23c2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121812)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x139842)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb3d60234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x10960b414)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x13f8ce)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1021fc3886f)) (.fork (leaf 0x1822844f89d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xfddf425e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x124818)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x15222442809) (leaf 0x12be5049e)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbe57523a)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x114621440)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0xeb5cf252)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(prev h 35 3 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 4 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13225c4a819) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xeedd63aa)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc357f2fc)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x118e2a26c)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1822f45089d)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260)) (leaf 0x1111d9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12581a)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x12fe5827a)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xe21b41882d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf85e925a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd159b244)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x125643274)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xb8569236)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10d613424)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe3dc024e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x13be70280)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 33 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(inc h 39 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1a624c29813)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf3de03be)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xca58d240)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x11f637270)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x15229451885) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x108609264)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x1346614c0)) (leaf 0x1fa3d46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ca38c32863)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xfcdf225c)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xd5da4246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15222443885) (leaf 0x12a64d498)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbd5732e4)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x11361f43c)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xe95cb252)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x13e2644b817) (leaf 0x145e84286)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(prev h 34 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 79, 11] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x11e21c07807)) (.fork (leaf 0x1722844c895) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf15db256)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xc6d8630a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x11c63126e)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x158900))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x105e04406)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x14224447889) (leaf 0x13e84c)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfa5ed25c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x123896)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x128649490)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbad6e238)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x110619268)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe6dc6250)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x115195) (leaf 0x14167b284)) (leaf 0x2023fc708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 6 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(bitC h 9 1 4 (by decide)),(inc h 41 4 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4981b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf5de43c6)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcdd94242)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x12263d272)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xb55632c4)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x133836)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe0dba24c)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x19a31446885)) (.fork (leaf 0x1422744c821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xffdf825e)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd85a9248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x12ce524a2)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc057923a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x10817b) (leaf 0x115623444)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xecdd2254)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x14585a)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 1 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 35 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 4 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x7c078)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xed5d33a4)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11e80c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x11662526c)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1722d44c895)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1308b0)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd8daa352)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x12de54278)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c228430821)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf6de625a)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcf597242)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x114a27) (leaf 0x13a844)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb6d662ca)) (leaf 0x3483905a0ac14a28842024)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x10c611266)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12789e)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1aa2644a885) (leaf 0x1408d0)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(filled h 59 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 17 4 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 20 2 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(conC h 9 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 1 7 (by decide))⟩,(low h 82 [81, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xba1340e80d)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf1ddc3b6)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xc8589310)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x11de34270)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb0559232)) (.fork (leaf 0x1c62cc558a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x106e06262)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdd5b324a)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x13365f27c)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xfb5ef25c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd45a1340)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x12964b276)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbbd70238)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0x111e1c268)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xe7dc8250)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x13225c49887) (leaf 0x142e7e284)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(inc h 37 4 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 10 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 75 [76, 73, 67] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1422644b819) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xefdd8256)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc458123c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x119e2c26e)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1141a1) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x1318b2)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdb5af24a)) (leaf 0x1f22e44c839)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1306594b0)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x820f41c835)) (.fork (leaf 0x1422744681d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf8dea3d2)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd259d244)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x126e46274)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb956b2d4)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10e615266)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3283505a09c13025449014) (leaf 0x13e6754e8)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 18 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 5 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 33 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 2 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 26 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(prev h 40 5 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13a2540e815)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcbd90240)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x11fe3846e)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11a884)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdf5b736c)) (leaf 0x17a2ec4e83d)) (.fork (.fork (leaf 0x13225449885) (leaf 0x13f84e)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1021f43886d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12f8ae)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd65a5348)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x12be50278)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11d88a)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x11462126a)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xeadce252)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x13225c43817) (leaf 0x1448d8)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1b22644b895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xee5d53a8)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc2d7e23c)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x11862926c)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f23645c899)) (.fork (leaf 0x1c230450891) (leaf 0x154878))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe260)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0xd9dac356)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12f65727a)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1422744d88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf7de83ce)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd0d9a244)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x124e42482)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb7d68236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10d613266)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe35bf24e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 3 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19e23c2780f)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf3de0258)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc9d8c240)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x11ee3646a)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1328b4)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde5b524c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x13466127c)) (leaf 0x1fa3d4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1021fc3085f)) (.fork (leaf 0x14227c4d88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xfc5f13e0)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x13222443885) (leaf 0x12a64d276)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbcd722e2)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x11361f26a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xe8dca252)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286)) (leaf 0x4c018))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(prev h 31 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 13 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 37 6 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 34 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x5a09406805)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf0dda3b2)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc6585308)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x11be3026e)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x105e04262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1422444788d) (leaf 0x13165b4b4)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe21a428849)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12e8ac)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x123816)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x128649276)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11c888)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xe65c5250)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0x114195) (leaf 0x1428d4)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 6 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 80] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 3 1 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(bitC h 9 1 3 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf5de4258)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcd593242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x11621441803) (leaf 0x121e3c272)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xb4d622c2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x10ae0e264)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0xe05b9370)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13766727e)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x19231444885)) (.fork (leaf 0x1822844e899) (leaf 0x151872))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xff5f725e)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd7da8248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12ce52278)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xbfd7823a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x10317b) (leaf 0x11562326a)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xec5d1254)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x149e8c288)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 1 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 62, 94] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 17 2 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x7f07e)) (.fork (leaf 0x1422644b895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xeddd43a6)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc1d7c23c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x11762726c)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822e450899)) (.fork (leaf 0x1c230450899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea19431845) (leaf 0x101dfc260)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xd95ab354)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13d84a)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x720d414825)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xf75e73cc)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x122894)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x18a29442883) (leaf 0x124641274)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11b886)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x10c16f) (leaf 0x10ce12266)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe25bd24e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d280)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(filled h 62 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 17 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 20 3 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 66 [65, 82, 98] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12c828)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x120890)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x11e635270)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb155b2b4)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b9))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x107607262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12681c)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x133e6027c)) (leaf 0x2023f4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1021e430859)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd4da2342)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x129e4c276)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbc571238)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1358ba)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x129822)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x13225c49817) (leaf 0x1438d6)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 37 5 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 3 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x9211404805)) (.fork (leaf 0x13225c44819) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf05d93b0)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc4d82302)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021fc38861) (leaf 0x11ae2e26e)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a2334648c5)) (.fork (leaf 0x1c62ac528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xdbdb024a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x130e5a4b2)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19231c24847)) (.fork (leaf 0x1ba2844e81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf95eb3d4)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd2d9e244)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x13b8c6)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xba56d2d8)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x1348b8)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0xe5dc4250)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x10f195) (leaf 0x13f6774ec)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 2 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 15 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(bitC h 9 1 1 (by decide)),(prev h 40 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x16e25c1b817)) (.fork (leaf 0x13e2744d893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf55e3258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x121892)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x120e3a272)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb4561234)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x109e0c264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdfdb836e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x13666527e)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x13225444885)) (.fork (leaf 0x1822844f899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xfe5f525e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x124898)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x12c651278)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xbed7623a)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x114e2226a)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12a824)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x16e2644b817) (leaf 0x148e8a288)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(inc h 38 3 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 4 2 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 75 [76, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422644b889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b826)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc3d8023c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x13783e)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1101a1) (leaf 0x15587a))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x103e00260)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12589a)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x12fe584ae)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1021c420831)) (.fork (leaf 0x1422744a81d) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf85e93d0)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd1d9c244)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x125e44274)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb85692d0)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x10de14266)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe45c124e)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x13be704de)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 20 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 33 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 2 3 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x720d40c815)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcad8e240)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1021c430841) (leaf 0x11f63746c)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb355f2bc)) (.fork (leaf 0x15a29451885) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x108e0a264)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdedb636a)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x134e6227c)) (leaf 0x1fa3b45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce38c33863)) (.fork (leaf 0x17e2844f88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfcdf23e2)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x15226444885) (leaf 0x13c848)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbdd742e6)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x113e2026a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe9dcc252)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x146685286)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 64 [56, 48, 32] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 13 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 28 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(inc h 42 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1322240c809)) (.fork (leaf 0x1b22844c895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214424811) (leaf 0xf15db3b4)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xc758730c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1021f43c871) (leaf 0x138840)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x119802)) (.fork (leaf 0x1c62cc538a3) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x106605262)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x13e8cc)) (leaf 0x1fa3ec7a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1021c430851)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfadee25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd3da0246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x128e4a276)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xbb56f238)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x110e1a268)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe75c7250)) (leaf 0x1822f45c8a1)) (.fork (.fork (leaf 0x117195) (leaf 0x141e7c284)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 18 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xc21741081d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d82a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xce595242)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x12621441803) (leaf 0x122e3e272)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb5d642c6)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1338b6)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe0dba372)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x13866927e)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844e891) (leaf 0x152874))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1005f925e)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd85a9350)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12d653278)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc0d7a2f2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x10c17b) (leaf 0x13683c)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xecdd23a2)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16e25c43817) (leaf 0x1458da)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 1 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 11 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 44 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1faa702c96b1302260c6f589649bd337a46f1893c9bd337a465b892c9bd337946f4891c9bcb380c6f2890a9c07240c4828dfd9bfa1fb41c883990fd201443f74dfd809a01543f483950fdd37ce6fd8df313e937ee4f38dc513d137ce6f98df11bda278c4e889d31c0237ec4c2896d12de256c4ae894f128a251c04684070fd537ee6fb8df31bca37a465b8ded1bc6278c70089e5139a37fc4dc899f1bf6242c48e8dfd125a24f44a84e0193a627444ba883912ed37fe4e989d1134e21044d44dfd9bca37a465b8de313a627444cf89a1131a263c4c0896b1bf6242c48e892d127a25344a28947015211243f64dfb931e26344e989d112062414055844b0fd937ce6fb8df3139d37de4e08dbd138537ce6f98ded1be226f44df89a7135237dc4a7896f196a267c6fcc98d107a263a65accb5130937de4d489a7128a20cc4a34df19bda37c44aa4ded9bda378c49f4ded9bda32dc4974ded9bd237b448f4df39bca37ca6f4cde51bd224326f2cde51bce23e26f2cde51bea378447188e511b2236c46588b7116220644594df39be637a46f68df11bc632dc4d28cb5130a268c4c7898d121a247c497893f12aa25bc4a78951128a251c49e892d123a242c4818905015e11343f64cb59be237946f38de91bda32dc6f18deb196a37bc4a988e312da23e44c3890d12d2247c4a7892f127d37c66f88de3128137c66f88cb7126137c66f68df1124137b66f48ded122137a66f48de711f537a66f28de911d137966fa8de5119937d64628db7118d37be4bb8def12e937ce6f98de3196e37c46f68de71bd226244c5897512ee37ac4b68cb512a625044988921122223ec4738def91b2207c46d4cb592ee25d44a28831128d37ae4bb897512b620d44ae4df39be637b46f88de3196e379c6f2897112e6256c4ae8deb11f6244449089311282254c4aa8945128e24fc497891f121a23e465a88cd11c6236446d808f08121faa65ac8c5196a231a6f5cde91bca239c47488db119a34144634df39be6378c65b8df11bda379c6f48de51bc2255c4ac8945128224c4490890f1222240c47d88e711d223644678017116222da6f6cde71bda23f26f3c8f11b7223ca6f9cde31be6250a6f1c9351b8624da6f9ccb71be624ca65bc9251b76249a6f9cdf11be6248a6f8cdf11bda244c48a890311fa23c465b88f29be737cc6f889169be737cc6f189009be737cc6f388ee9be737cc6f588d69be737cc6f788c29be732b465588ae9be3378c6f688fe9bc7379c6f188ec9bcf37ac6f388d49bd737bc6f588c09bdf32ac65488ac9bdb378c6f488ea9bc7379c6f188d29bcf37ac6f388be9bd732a465388aa9bd3378c6f288d09bc7379c6f188bc9bcf329c65288a89bcb378c6f088ba9bc7329465188a69bc3328c65088a49bbf31f43ff8c7a9ba7374c5a04ddd9ba62cfa6edcdd3167937666e98b3a9baf374c59c4dd5966e374e3fb8b349ba30024438800a9b9f0024437800a9b9b0024436800a9b97001443280069b93001443180069b8f001443080069b8b0024422800a9b87001441680069b83000441580029b7f000441480029b7b000441380029b77000441280029b73000441080029b6f000440e80029b6b20043fc88129b671ffc3fb88109b631fe4400880e9b5f1fdc3ff880c9b5b1c8c0054dab8e42002a6d4c71f0015369e38e800a9b4b1c6c0054da38e32002a6d0c7170015367e38a800a9b3b1c4c0054d9b8e22002a6ccc6fd0015365e37d800a9b2b1be40054d938dee002a6c8c6f50015363e379800a9b1b1bc40054d8b8dda002a6c4c00b0dd600226c3c00b0dd200226c2c00b0dce00226c1c69f000d360634e80069aff1a6c0034d7d8d32001a6bdc697000d35e634a80069aef1a4c0034d758cda001a6b9c66b000d35c633480069adf199c0034d6d8cca001a6b5c663000d35a633080069acf197c0034d658cb6001a6b1c659000d358632b80069abf19540034d5d8ca6001a6adc651000d356632780069aaf001c32680049aab001c32580049aa7001c32480049aa318ec0014d4f8c72000a6a6c6370005352e28f80029a9314740014d478a36000a6a2c4a70015350e252800a9a83128c0054d3f8942002a69ec49f001534ee24e800a9a73126c0054d378932002a69ac497001534ce24a800a9a6311cc0014d2f88e2000a696c46f000534ae23680029a5311ac0014d27875e001a692c3ad000d348e1d580069a430ea40034d1f874e001a68ec3a5000d346e1d180069a330e840034d17873e000a68ac39d0005344e1cd80029a230dfc0014d0f86fa000a686c3670005342e1b280029a130d8c0014d0786c2000a682c35f0005340e15380089a030a940044cff8546002267ec295001133ee149800899f30a440044cf7851e002267ac28d001133ce144800899e30a1c0044cef850a0022676c0090506002a675c0090502002a674c00904fe002a673c24d00093396125800499c708e40024ce1846e001266fc23500093376119800499b708bc0024cd9845a001266bc22b000933560028229000d334e0028227000d33460028225000d333e0028223000d333610a80009997084c0004cc9826e0002663c0e70011331606680009987017c0024cc180ba001265fc05b000932f602b8000997701040004cb9807e000265bc03d000132d60118000996700840004cb1803e) (q (ReplayFast.packedGroup 6 0x3bd475f8bf5181e3b9c60d8c0d1856306461b8c29188230d47798c3f18b23ba46308c5518d2317c6388c6718de31e27cdcb430bf22d127cccb5516ae07c40fe88089f2f08747c84f958ffa37f402486310bde1fa27c9c5bf064220127c8c269047609f27c6c7ed1e9a3e327c7c7ed047e3dc47c6cdaf00c203127c5c1ad034a1fbc2e087f49f13096412d880511261ee27c3cf4f0fd53da67b48f609f0b1fcc0a6809903413e0e3f68f0b018601bc7a64f819b4e36ac19787f50bb60c5c7af4f7f87ca3d8e1fa8db09eef3ddc7b187ec9efb1d743e84f77864236ac36e86e31b423d946d68f770fde3d9c7be832f0fe93df636e86e10fde3de40db84551086121c3f58063017e095c7b08f690fd203bc7bdc12d109a04d27bccdfd00a63d827bbcdab0dba1b8c6d083211eca20142df832f0fe93dd60258f7380d63c2a7b8c23b047e3d327b7c7cf100d3db63ad8eb49ed7050429987f49ed31ff443e86349ecf143408887f29ec712047b14f658f6620127b1c32f0fe93d8631787fc9ebf1f244034f5d9e1601ac3f44f5b885a1faa79fc5ed111a179a7a3cf471e7d3d66259837309e53d5e3da88049eab1fbc40d812e9ea7171c2e587f3028e1fc27a8c7f10ad622142b14f4f86ee1c2c2794f4d8132027c6d74f4b900619fc744877e9c431fd471080d90bd616043f54d559b863554057809f046236ba7a4c60b0c2a202a7a3c1c90b921fca7a2c7fd1aee35f431a4f438fea16042dc847b0bd53d060e081cb0fea3cfe2e687f09e7b014c05f4f3b900a1e2c3e98e869e731f8439987b09e6f029476b8dae9e6b1684799c5c70bd53cc63f981ab03393cbe3f4835d10f60d52791cf230ed21fc2796c20f0ff93cae0818db29e53119c3f64f278fd60ddc341842a9c3b387417a88069c3b1e343cb880505e61fca65fccbf102e3872792c78110053c8e74482e7100532fe3f48cbf1986006a790c0c90fd93c7e21987ea9e3b1de44014f1b90061d6470c4f198962144278bc19d0fe53c5607780f30fd23c4e1b784f29e23201c3ed875d0b961f32787c7fd04323c360f0820e99ff1fbc0958135198e33fc6d94f0b817e1fb2784c7ef056604aa70cc8030b0e3862783c8070f16171c3eb87cc9e0b07fc3fd4f038fda119443f84669e031d0c3a08db49dff1d243a58db49d2f131c74b4efd8a4214a44054efb8fd20e3c2f783529df31a1477bc2490ff5384e40187d91c253bae7758bea9deb3bac5f44ee99dd23122779cee918953bc67758bec9ddf3bac5f74eed9dd23132775cbe51b922f9a774cc451b9e311a754c5031d513afe75f8c029dcf3afc6004ee59d7e3012771cebf180d3b866e6828a9dbf0af415b8db29dbb171c2f64edb8b361fca76cc6bb0d72201413087fc9daf110405387f29dab1fd423d85e49da71fec101885b04093b462d185c50bd93b3e3ab82df10093b363fa87db1d97172c2f64e1790061f7c70b4ec9860a2012763c4d301fa1fc2762c47b0b861792761c10f055604b2760c6a30d5636c275fcbfd1b962ffa75ec36f1d7712b427d4eb9890e16242f24eb78b7e169c3f7810f0fe539ce2848e729d6b1dfc4014eb38fd2019c07780189d630bac38787789d5f2014356873b0f613ab63a986b10cb9352e40387cd0f96352c6a8880a9d571f2c4034ea989fe36d2753c77d113a1de2750cdcd0e5e3a826bfc8070f8e35fc3e64ea599f236ca751c02d06ea1fa274ac66f1d293a862fb86ee9d2b201c3e986751d293a7e39e82b50ff93a76070847d0fd93a6e6b88db09d331af46d84e9789a236d274acdb10d7a3a4e3c487ca9d231c04747c7071b693a360de81c91c3d3a2e1ad87e89d131d943af87f105d2201a743c8050eaa1eda742c7b710093a0e25a84a91b693a062c4837709ea13cc69984b51b6939fe3f780f7025539f61788797100d39ee3f781331cf304240878db29cef201c40287870fae1f346cd87b69ceb014c3fe4e738a1a042c6da8dcf1b6539c61e0842a9cdf1fc426385370ad539b63fa8e210bc939ae06f80e31cd317943fa4e67840e1fea732cc9f195d37066e08bbe9cc737045de4e619b822eea72fcdc1177139766e08bb69c17382c53f4e5b9c1629f272cce0b14f5395e7058a789cab382c53b4e539c1629d26f9cdf3141937ee6fd89f29ca337ec4f84e4f9bf627ba726cdfb13d9392e6fd89ea9bef37dc4e64e499bee272a723cdf7139139166fb89c69c8737dc4e24df19be226ea720cdf1137137b66f6899c9c7f37b44cd4de99bd2259a71ecde912c93826704894a9c7738244a44de39bc624ea71ccde3127132de65b892a9c6f32dc4944de59bca246a701ce03121138d670189069bcf379c47b4e339bce23d26facdf5119538c66fa88c89bc3378445c4e2f9bc222da716cca1114538ae3fc85fa9c5320042a34e2790021512712c7ff05ed388e3fb800c9c43122406d87ea9c3f17b43fa4e1d803a1fa270dc8030b0638663aa87809c2f1d543bc4e15900615f4709c75d0ef5384626484d51b69383e3c587b29c1b0aec1608db29b832ecc6e08bb49c1729c46df8a72996b2a440a78a929be337b44d08df11969381603e807f0fe236bc2008dc71b6137b66f48ded1c0937c66f68df112dd37a67048de9129937b66f48ded12a138264a289471c0f381c3f683bf079a1fac03487e89c0f01b403287e9078a) (ReplayFast.packedGroup 6 0x288c7018997146e37944d88a51196e391c5348de313b6396c7048e4f151a25845008aa312f6287c55c899314662b3c4d68a4d15c239145328af713ae39645858e4d15162c6c4fe8a9f165a286c55b8ddd145e2b2c5a88a4915be2db45318af31706395c5848b9915122c645d78a9b165237045598ddb179a2b1c5a78add16d22bbc5bf8b07172a2c5c5d58b271cc637645e58b4d17ae2d945f18b7b1dde2e445fd8ba71dc639846098bc917aa2f847788bf91dca30446128c311aaa2d7c5bb8b8d1746397c5e38bd317be3bac5fb8ebf181e30846168c3918863bb462b8c6118d231c47cf8c769aab2d545ab8f9903fa03fc04481789adf1fcc0a387ed01c6369c7bb8f971f0620143f78f67162236ac6b7875702fe05f43f58d550ef63c547ce8169015e06826aac76d062e3dc63e688069adf1fcc0a387ed0fde038c6d08f771f2e3e0c0238dfd043a1fa43fe88051ece34bc6d68dab1ba21ee475a87791aee1ac46b78f9d1b62067c0d0809f1e9a3dc40be827d10d63ac438488071c4a1b3c17c800f0072355431881e51e0a399c1ba8cb102fe00da6aac7e91a2e188c32086450686124c24683b306de0d6c690817f085d3ba66fe87fd0bde3e5431686050c061eb41948f1c9f3b36ac6488c95193a39943f981c71932326c64b8c93100e3c8c6428d6f0fda1fbc0718da71b423ddc7cb8f830086011c0e281c31f3237f410e8bc10ffa1fa47cd8b9d196a20146048f67147e296c4e889a915ae2a0c5738c2718ca31b46d68b8916e23e741358c1504fa219c11f8f711f1e090c122880319162f644c680c51b961fac4ba8bf31e2232347038abf191239746d88ecf1906377c0be8a2706de3ba42174ecf98fe3b3c6404e5d8bea3ab2774caff155639046fb89df1bf637cc71f89b51c9227747288a0b144a28ec52a8a6d1c162a3c5538abb15a62b8c57d8b0d163a2cc46e98b5316d62e0c5cc8baf1b822f344588e2f1bea236c46f8de71c06379465b8de31c1237a44be89971362391c4ed8e4f140e288c51b8a5114d2396c5468aa315722b3c5708af716162c6c5968ddd16a22d9c5bf8b951756398c5e58bd717c63bbc5fd8ee31826308c61887e91b0a30f41f38d2112b60d744b080f312f627dc4c98a01135a287c7228a3313ae29347268a651cb22a2c54f8ab715962b7c5798b0916322ca46ed8b4f16c62dec5c88ba71cc22f245ea8be11de22fe47728c11183e30b461c8ee918863bb27cecc91192a327473281c71932326c64b8c931ade201c79187ed0fde3e5c7c18043008e07140e18f99028e37f410e87e9196a302451f8a5b150626a46138c651f3a371c037823f018a09f405086cb131e36c40be8e5d1aaa05fc0b481e50fd603cc1d9836f06a539765558a8314b628fc4e88e411bee277c6fd8df31c7e26d472489dd1ca2282c5128a27147629545368e0b151e2a9c55d8bf11b8e2f6c5b888071e4632145e088b11c5e37d43fe87e91f362e743f78ad715fe31b46e88c5b1b0a30f417182db1902200c6458f11191a2afc6448c831bbe2b4c5718afb161a2c745988dd316a62dac5c18b99175e37045e6817f02d6057c0b687eb12ea283c4fb895b06de28845028e3d11b628dc50e897d11be294451989971bce29a452689b11c06396c5328e471bca2a3472c89db196e2a8c5458e4f1bc62ae454f8a011c122b3c55b8a1912c22b845658a2f12f62bdc56f8a4913262c2c5798a63135a2c6c5848e571c8a2cb458c8a8913ae37745948a9b1c9a2d446ed8ab313fa2d9c5a78ac7142a2dfc5b18add14562e545bd8aef148a2eac5c88b0714be398c5d38b171caa2f2c7308b27150e2f5c5e48dd9152e2f8c5ea8b4d155e3bbc5f08b5f15862fec7788b7715b63b8c5fc8b8d15d6304c7728ba3160a304472f8b15184a2f1c5918c3117a6375c5ef8b491dd62d6c5fb8b731d7e2e2c6078ba1184239746168bc518722f446218bdd1dda3bd45fa8ee7181a30746158c3718823bcc62c8c6118d231c463b8f9f98ea0b4416b81329f3b1fb47c18043008e070c0e2880916e2324464a8c9d1cca071c64c8c9b192e324c6428f99178222c47178df50ffa1fa47cd8b9d196a30244e889a9184e31946368bd91e9a3e344c680c504ce018c60a827d10ce09144018c8b1e22323464481631c8237dc4ef8dfb1be638fc4da8e4913ba39445058a25157e2fcc4ba87eb1c0e2aac56b8aff1b0a30f463f8c831bbe05f4513836f1476236c2178a5511be02145368de712b6382c7018e3d151e37944be8aa7196e265c55d8de313622b4c7048e4715c625844ed8afb12f6393c5868993140e2c744d68a231662391451b8dd313ae29445a98e4d14d22dac5018e5b1706287c5468b9914662a8c5d78a4d157237045328acf179a39645708a8b15ee2a7c5858ab716362b2c5968adf1bba2bcc5a88b0916ce2c645bf8b29172a376c5d58b4f1cc62d8c5e58b7b17ae2e445f18ba71dde39845fd8bc91dc62f546098be118463bc46188bf91dca304460f8c2d1872310c776815d1dd32aac57f8dd118b6361461e89f713fa05ac50d8a0f145e28545248a2b14c6291472b8a5f1512395454d8a8715662a5c5638aaf15ba2b0c5778adb160e2bac58b8b05164e2c546ec8b23169a375c5af8b4916ee2d6c5c68b7317462e2c72f8ba1178e39745e98bc517be2f447758bdd17ee))) (q (ReplayFast.packedGroup 6 0x28c6d74de786de05fc3f54e03828e053c3f8857b0eba37fe74b856a9bdf37bc4be4df39be637ee6fd8dff1bd238246f18cb71bca380c6f38df511be236c46c8df706f21faa6fbcdff1bd238246f18cb71bca380c6f38df511be23646fb89df13a238f4048895a9bff37fc6f68df713be38044be4dff9bee278472489df1bfe26d26f7cdef1bd638f44bf4def9bde37d446f8de71c06379465b8de31c1237ac4b04df59bea378471688a1113e38bc4588815116537de6fb8df11c7e263c4c68e41134e20f44d44d119a221fbc5418527150134465408f6b150534b669687eb0b222b5a696c19115ad351e6a388051a5a1fbc57f81bb1601351e6a387f315fe16d45804d2d95fe2c046a385af0fe5351e57f8f8b16013b9e77387f31a8e1fd458881bf161d3b9e7738807162217545874d4796223d1c5874ee796223d045874d4997b2371c5ed4f959f2a1fb4605825b18113e566058ed918113e8e61d8dcd18793ed66288f9d189d3f1662d8dd118b93ede7db87f31f8a20146488e7d191d3f166478c911f6e3d9e3ca87f29f6f324470e8c8e9f6331fc7d8880305ba32027d8cc7f19023ec43ab88049f6732146438fb31e473c8c4034fb39f663edc4014dab908e05a27acc70b1eb1368612c825b1ec93e4e3f680e31f2636846d38dab0fde3d9c7e283211eca096c7da8fa30ffa3e546a48ee7030e05fc3fa87f1062e3c42773cd170c7a1fac7738d471a5a34bc18b8f5e9dcf1fa41b88f650c4e201435285ef1d0a358474583b31dce36c26a3cd471eca20143528e851ac21fa4688880b066236c4773c317065e201c3fa875b0bba3dc27cac59303221faa6a4cdab1f2636843f483211eca1fb407187ef1ece096c7438fb51f461ff440286a51d0a1d5c6b0870b06e635240768f951c0e018c3f58683085e3dfc0be87f09f2b05a4428818d03161fc43f58f951efe3b9c3bd4d498fd20dcc3858f930fda038c3f78fc51a2e36ac6d083211d0e201474287571eca096c7da8f671f461ff42f7863d0c4e369c27a84f301e635246968d2f062e3d7a773c7631dcd36b61d98db09a9335243f483730e161fb47da8da71b5636b47458e0702d221443f883291f2a1dec2ac83171f113e5634187eb030e0c5c76688069b5b3444684880a9f471fbc3f68053056602fc7bd812f1f46018c0798f6b0fd6163c7a74fc58fde1fb47e28257056636846d687ed0fde3e547b380e31f6a3e8c05f8f7b025e018c079884f1ed61fac3fa85891e9d3f166d08dad0fda1fbc7ca8f6701c61fa47c98dab0ffa3da42f7825b0642201474287530d4a3ed405f8f7b1c0e018c0798329065e1fac3fa83710d061c2c2c4842f06ae1dec6ba8fc39a4236c27e0c5251e9d3efe5a185f116893ed60d481b31f69337e3f88ce119be05e27dec5690fe13c663f785251e313eee6e58db09f7314ec0a887f09f6f32141728c869f6b1fcc28187ee9f6732147448c869f6331fc16f8c809f5f201435a8f649f5b067c3f94fab885e1faa7d4c18b0fd53e9e3f88e07080e05a42b48541029e1fca7b1c7e906ba10bc6908f629f4b07e44044f939f260cbc3fa85a7064220127d1c7ef027a03b40994fa18fe21dbc20885689f133e244034ee79b620ecc2174ef58fde03bc02481349f3f256c1fb895c9aab283c2698a109b0b133c4054f558fde3d540994f9580a63e527cec29d0542200c38687fa9f270cbc7c94f8d8ffa18bc44b862c9adf093c12a8dae9f0f0d4c3f44f779c0e018c03587eb0fd20fbc1b5842e9f131d747b84f818f7220127c9c7f31f1636846d587f5111a17842ef85db0fda3e4c7c08f891eed32d610088171ccd3ba66f38e029eef1fcc3f68da104b236ac402825b0f721fbc7b38da71eee3ba418b88071d9e0ca44014ecf8eae1d743b687f1028e05f40b4817f1e2a1faa774cda71b560c5c7b84f7784b6096440287b90fde02ec05880630fd63ddc7bd87f301da055c78a81a103321db442a8f709eef0ca44014f818fea3e4c3f78f67111a1fb407185df0bc21fcc7c58f811eee3dcc77480531e163e0c0318f970fd61fec7bd80ed01e63d3c19488029ee71fb40248f729dd31fd43f9888d0bc2177c3f680e31f260c8440287ef1ece36846d38dad1b563ba43fd8ecf0652200a767c7ef0fda3e2c76787f1065232d46fe8f7b1f0e3c2a65ac7fd0fd217bc31687ad0e161de4341817f0fd53e1e03180ed01e63e1a767c3171e213ba63fa8da71b563ba43f88ecf062e3c42767c32910053ba66d68da11eee1fd42f085df111a1fb40718f930fde1fcc7c58f810bb60c8440287e90b763e5c7c18ee91d9e06044014ecf86523b3c3f9814716e21fb43f780e31b4e36847bb8f971f06011c021821d178222c47178df50ffa1fa47cd8b9d196a2aac64a8c091ece274458889a9163e1fd45738c9d1cca309c6328c6d1b5a2e246d58c911ba2322c6b7824517e209f4435826704da201c64c8f111f1a1f3464d8cd31b8e01bc7448f9d0ee6325c5ed80c502fa32140cf8c9301423894646898f05f632240088c830116377c0bf8aff15ae2afc5418a5b147e289c7208df713be37ec6f98e3f136a39244ee8e511416289451d8a5514da382c5478aa715762b4c5718afb161a2c745988dd316a631443f78dd118b6361461e87eb12ea0dbc2088f1511b613d44ae89f711be38f45028de712fa) (q (ReplayFast.packedGroup 6 0x3ba27dbcc8d1f6d3ece63b8fb29ffb30cc7fe4e3b98623ff2801cbcf200538265e690029b832ec46e04e53975e3702731cbad1cc540a65d58e629cc32ea47305027974e398272fcba51cbd40665d18e5ea02f405c5ba4ff79fee2d7280bcff716b138de71b8b4a9fef38dc5a34dd39666374a80fcb311ba537765978ddc9dcf2cb46ee4ddb9656376a6ebcb291bb537665938dd8a03b40746eb4dd59646375a71bce371ba9407671b8b24a0172bf4805500995f6402a806caf92019401e57b900ca01f2bd48074ff595e6403a810caf12041351e57790209dd73bac6a3501b95d6351a71bce3720353bae71b8aeca0232b548084ef195a64042809cad120253bbe5679012a02b2b3480a4ebf95964052812cac9204934b656390249dcb3b946965023958634b271bce3720453b965628e379c6e2ab2771cab11c6f38dc54a4f959c6e2a62705ca6d1c1540065378e0a9cb729ac72d4fff94d2396a72cca671cb139565328e589caf298c72b4ef39de63952688ca5f1ca938de71b8d109de7298471bce3714853bb65238e379c6e28a27daca2d1c6f38dc5094ffb942e38de71b89fa9c9b38dc4ff4e5193ba3942727c9db1c9d3f167e28e4c9c97275c7264e379c6e392a7e2ce3713b139264db8e489ff326d47244e479366391a722c9b11c8d3ec67d88e449c8726b47224e379c6e390a7d8c9af1c6f38dc4c84def9c6e26526f4cde91bdd38f671e8dee9c6f25e471b895e9dd338dc4b14df59bea3ba2815d02b1dd1399664e8e649c63227c7184ddf914238c27d9cfb31bbe3ec27fecffd1ff13e8e7d18fc49ffb3ff47fd4fa39f463ed27fecffd1dd93e8e7d18ef29ffb30e47fe4fa3986e3e8a801d0031ffd401680290009a9335247ca5003a0063b8a802d0051dc935266a48ebea007400c5fd5005a00a2fe26a4cd4917ed400e8018eeea00b40147784d499a923baa801cbd7200540165ea90049a932f4c6a44dd596423752805d00b1fe940368069006a01f403c8045021a04240726a3cd471dcd406e80d8ae9203d408e56090229c17382c7fb4e5b9cb6405a72cce592031395e72b90269cab39548144d119a2229747294e4b93aa392a721c9ab1c8537966f28e089c6f38dc71d4de59bca378a71bce371c7137966f28cb69c6f38dc48c8e3511ba38ca718ce311c5a22d27b3ce1d1ecd426e1228fe50ff542663ab82df10093e2e7c587f30b6a20142d987ed0b5206c43fa5097832216443f54ecf8ee23b3a7b1cf630fd53e9e20e8fa69f1f08ec7c74d698b7635a275dc0331d753e864458fa09ebb0e5c7ae4feb8e663faa6f0cde110093c560768f149e6b3cd43fa4e5d9b8e3972710c0df1c413ce62df8f389da33b443fa4eb99d721fd2761cec30fdd3ab66e38eaca12b381c1e850939c0e0f4a848ce07079d3dee7bd87ee9e7f3cfc3fa508f83421fca846c19b0fe5422e0bc87f0a11317ac3fa50878a2a1fba842c5130fdd420e2f487f4a103179c3fa507f8b2e1fca83ec5990fe541ee10087faa0f31f1c40350778aca1fc283ac77b100541ce3c18802a0e316743f9506f8ada1fc2836c56b0fe141ae2b387f0a0d311843f650678f6220126dccdb90701419631987fca0c7372c35050618c5a1ff282fcdd10e49381603a8e049b6f36dc1b44dbd9b7a033a82ec30d100d416e6e686ee9b7736ec02c505982661fba82bc1310fdd415609a87eea0a704ac3f74ea79d4e200a828c5170fdd413e22f87eca09b0d743f4504b86b21fa2824c0c30fd9411e04a87eaa08b10ac3f55043818a1fb2820c0c70fd940fe10887fca07b371c118503b81821fb281cc4310fd540de00c87e8a06b181c3fd4fd39b4e3f4a739c1131ce540ce0a485410fe140c63ac877a9cfb387473e87f29e47371c32e4fd39b2a3f4a744ce891e4540be6e782969b7f36fc09c502d9b7218441c04df59bea2382815cdf511bd34466888a84a053344454350279a222a22696cd2d15b540966968adca04734b456c4d479a8e2c12810cd47160d407e6a38b029dcf3b9c58a501d9dce2c5a80dcee7162535266a48bde9f2b3e546074fa39f4631027dacfb518a53f167e28c5ea033344454550179a222a3280acd2d15bd404e6968ae0a02334b4571500f9a8e2c22806cd471615402e6a38b0ca0133b9c58c50079dce2c6a802cd4917c1400e6a48be2a0033e546084fff9f2a304a7fecfa318853fee7da8c569ff33f146304ff79a222a3a7facee716393ede7db8c929bf737ec5044fb19f62320a7d9cfb3191137ce6f98a249fe7141c2808db49fe31ce439b8e750fdd3a261728e8910053fbe3f7810d00863dea75dc02b006a3aec3f44fed900619fc2be877e9fd71fbc39a87311cea04aa7f4c3390666202a6b4c7ed036e16fc2d387ef1dea1fcc077804902d206540644e7f897212c43f487ef009239fa6b3c8071ace35a43e54fe789ea34cc2794fe58d0e091c3f54fe38e1214c42794f5d8fda37f41c98f5c9fc30dbc3f44fdf9e4a1d744034fdd9bfa0124231888108c13f6e6ca8d3f1b693f6609787ee9faf34946d84fd589e613ec3808fd39a7636d27e8c7770eea13ca7e7c7310ff93f366d38db49f97201c17787f29f93347476d4fc7887610fc6d84ea1897a3a82720c0ef0fd137c61ab87e89c5f1fc46da8e970a8615aa6f0c6ad0faa3d926f5c5110fdd380642f827c9bef) (ReplayFast.packedGroup 6 0x45e28c0d1730d5a1abc79e87fc99e7094412e8dae9da712ec2558db499af01d46d74cb380f232cc6d78cd71da544ee018913aa2871fec10b82d9228633346798e66a2ff174c3ae906ca2fb0a6416c517b92b60fec4ae516d956645b28bccd2d1a8d45de3c585ab1ead45d654f8ab6a2e73b6435b87ed04ae1ff26dcc3371b7144f64038787227945c63c587871c061fca8b7ce111ba23b1a8b6cd2d1a8e3762839d073100537266e48db0a2d710046d851698ec23c928b3c8050b5a1e2c7425165982a1b1460b516380fe36ba8aec70120e93aa6754853f20e13be677c824322ba41d28b0ce991d5541ce75a888f20e5457e39587391b69457638587faa2b73eec6d75149a29220128acc3371b61455e2bd8e9722714556384857b226a44e28a9c3b7079636c28a8c7890f0e3a5c83690771a4635ac6d8514f9006201c3f8875d1d6a3c9474a86d70e021c1c7558e2f8f0e38ba74dcd811d35453660a8c1704ce09a46d7514b8eb63aaa8a4c5b10f163d5a8a3c80710061d6c6b38eb4a28b37f41c78f090ff9450e15f82b91b65450689f84431e2d44fe7e387f31b62051c21e8f16a27b366c7c4513b804e202289cc4f910f213d2759c7e9005607840278eb2a26f1fcc0a581091f5944d6393872d1d2d44ce15987fca24f10dc8935131898e3c02897d0771a4641b2896c8070d821d147b74e298fe6053c714512b9686078c5a251299482044451f51278872202a892c1e1009e40da71ac70b1c69347668e9124a247448c3f54d8589963612892cd191f79448e0c387f4a2431fc43b18d7120ed447e6f087fc9ed714b47b587eea23b1fb47a69042a2373b7c7068f10a233077c77051178a1a14246da511583ba40f265accb50ff5362e2798fe71b1543ee3fe821b21f5444e14c821b05b13f860318fe0a2230ee4827510f83b239a2886c7ed0b4a3f1c794510b97122e1c883861307c20fac6d8510998da3834635510797122e1c87a860d1015341e3f4836b1e3e341c8735105942203ec50751038fd237f40298f870bf21ff27d2c1ef1f493a6635f8e98a203021c0408dae9e5716342598fc49d8f3b1c79550ff8b1a3f1425684bd1e0137166e28efea1fb33dc66682c2a1f71ff40278f0ca1f3200c38090751b3213e27f0ce0700d63f8482250f7931e02844c650f5971218645c350f396ae07ec5aa4f0d9e1a1ff2878cd2121cd43be4288168a1db12cc25b87e900d605a269bcd371a6a41c26c5cd8b1e0134ce69b8d3320d934e669c8e8a9d37347c74d50eb9a7a41da874cfe921cf1fa46f8887d209943963ae8fbca19337f486450e38dfe1c146da50e19c0e01ac7c34dad878636b286bd0d71005437e367880a9de7305486a8c169f2b31b477f8c6a9b1f3c746c78eb49c671cec3dd4e35843a1fea86ac6cd21a93f161b78fe29beb3fec6fa8e451c9e28047e28e4b145e3ec472b8e351ca2281450e8a351bf639245118a371c1629447ff8e331f2a293472a8ef2a1431b1c7af4ef3954a2a847798ab9156e2acc8049013202a409480f90071fea351c7168ee71bae37645a88b4f169a2d9c5b18b5f16fe2dec5bb8e53172e2e4c85050db86220c9c86d8806a1bb079c77050db8b8e1f6c70f50d99dba1fca86bc7590dfe41d286ac6cb1b61434e1f18db0a1a32e243098b86a1972da45b2909f2195433e3ac8f24a19b1d643c250cb96fe2dec5ca8b91214340a48138bcb1792428471c8c2d1c753f2e2e285cb1f9543262879052a18f0e2c4055017a02e2e3a862cb73171d430e5b98b8aa0472d245ad4e379c6e2d826eacb4916c13bae7758dd4a037406c6ea5025955e4092771cee32045379655790229a23344454b4ef39de62a727dacfb51489428e5158a449f6328ac5254e4d93fa2852725c9fd1435390e7218e4aa02f405c7fbcff71c6f38dc80ed01d1dd73bac772cee51dc73b8c7cacf951de73bcc776cfb51dd93b3e3aa8ece9f6b3ed47fdcffb1f8a39326b4c5c31ad13f167e28def1f613ce679c88049beb37d4851502ba056379271ed02b1c7937a68158de8a18340ac8515017a056405a7fbd02b1fed38de8158e36a03b40ac80e4eeba0563baa772d02b1dc93b8e8158ee29f2b40ac7ca4ef3a0563bca776d02b1dd93ed68158fb49ff740ac7fd4e4da05639327e2d02b1f893ec68158fb09dd340ac7744defa05637ba85fc5d70d2142f636983dca1771b4c32350b98e9a191285bc74d0bf942d63a684d8a1671d3426250b18ed61a32857c76b07b142b63cd854aa1571e6c1eb50a9839a0bfa853c1cd058d429616280129bdb1e642a44de99bd237b2851cde9132d38f671e90a29dd33ba44c94de59bca264a851cde5133137be6f28dee9f6f3edc64b4fb398e63eca65bcc711f653ff67fe8c689c7738ec6345003a00632da850d003184538267048c229b832e6c6e04e539736394a84fcb991ca542765b68b829c5b2dac5c1500b96da2e126e9cdd316a5407e80f8b52a02340448055009a0224022778cef1201138ce5548aba9ff32a9c55d4e0b94ae382a800ca57200137ce6f98a3c9c9337cc51d4e3f9c7e39226f6cded1ff138d671f8ff89dd33ba44bd4de59bca25ea6f1cc99193538c64588e309bbf22c46ef4fa39f46319a802d0051bc532de8028c249c73401460f4d499a92306a6f1cd49184137966f289609bd337946f44ee99bca)))) (q (q (ReplayFast.packedGroup 6 0x1f7c2df91d90ea61d443aa852521b233747a085cb0b8e3d4c3f887f32406471c6d08f651eba1a946f585191ee605f43f490e106de1db47ea8da71ede3e5c3668dc31f0636b403791032079471e23d87ed0fe61d548ec92030b7e1f7c44390d90ea21cec7b387871f5a47ec0c091c721de047c8438fd51fe73fcc21390f8a38f01ac8e387e91d22438266ec8050b7e1f7c0eb8e1ea40f14949034dc384d2370a872d0e50fe1370e13390d51b8636ba7c1c7ed03523e0a838c7f30f1641c2880c753100e1fc47d0875d1f56440475552098f1236c2903d207091211ec3f684870ff6095c10c827d10d6201c44388050fbe16fc86c92091eea1fa4870836f1f3a0cbc70f8f410b8e3d4c3f987010e0e13ec76690510fe23e0c66e8cdf1cce077c8b750519bfa014c8288dea9eeb3dd43f65209900a16fc23d87ed0912121c3fd8257043209f443591fb100d43660d781a921b1481e25a84a9090e122423d87ed0ff6095c10c827d10d6201c258888724020cbc3f688050fbe16fc70f85c71ea61fcc90191d90e024816402915f1b6a1e1c7425203835243b2900c8050fbe16fc19783291c3e171c7a987f3035248048ec90eca403201479287590f7a457c7424d9788f60ee48224cc1998236ba6c9cd931b2e3dc28ffca2f1462289c8828e4ca3fb1fac2c79044a3f7425c0c6818502fa200c76687f0a2cf1f5c8b351f98fda45cc8c38f731bd547de5e48bc72006473a79bc98f131a467479b87f2a3c3256c03a895c9c9f393c8f04ea99d521fca8fac1eb0fd145d65208505147d467e803900d15ce3afc8cf91749c772f2c8018e391c7547ce1de8db09d533aa46da512b8cde19d46d851a1a34244ac3f45005a006401471dcc2d1c753f36403878b22c134668228d191eb536466c88fcd1ebd3e8e3f58f5b11023eaa7d9cc2d1f6630ac7d151f18996133c7a48e96a3df1a943079062a3db3b1c5074fbb87ce3eea8f5c8030eaa479a8f4c2571e1544063c48f7e9f770fe47dd9100a3cf200c38586831e3947961598e9f23c71ff435a90669ca3413c68f8f289a0305ec0c281890fe213d42ae9074998f331c6804e0b8e1638d47824df58fd6090c01590469daf1fd42c58e689e27163c7894ffd8fea16948444d5f8f163aaa8e7d1cf1abe3ff28cad1951dad432e6af91cf219546268c491cf232a357c6fa5005a39e40127fbd189232a3fda80ed189232a4072772d189232a3b92776d19523123bb27fdd189232a3fea724ce491c1540067249000a05746548154e3da32a38f2774d1951dd137be8ca8dee9c9746247254de99bd23942860d1952181405e8c49195202d38de8c491951c6d400e8e790029c9b46247264e3b9abe38ea7d1cd5f1f4538268e78e089c73473c71c4d49a39e35227dad19523123ed2771d189232a3b8a775d19523123baa8f0d1891401477e8c48a049bf737ec5114fcf84ae3f3c6bd51dd8b163f8a6bdc25b04b2419a68fcd1f1af636c28edc0ef0a4a1fba7dec58d2066051c7a987f10eba3dfc7de51d9a1320b744014f419e82201c2e585c70fe23a343f951d78b0e1fc43ae8e6e9e6b1fd42bf8f34a2ef20143aa9176a3ab1844304880aa3a71c1c7ea4e3f8fd6163c71f4ea5900e1d7483c4d019a023a928e8c7e50fb21fd418c88069c7f1fac1dc836f208937e66fe839720a537ce0f485f10ff5430e5c48617170d36ee10f80291b75437614d90dc9ce31fac1b78e709cbf406472f8e05218543ee6588ccd101144ce89990faa067053c81987f29c9337ec7248a271be6283c4248a109bd346546f489a9134e37e471f4e05973a38145cf51cf97e2426c5f94d5f98ca3a7c6314dfb9bf646264fb918913f1465646d91950ff60dec46c519591b646543f5803511b1465646d837911b137ce5108df29c7f430471f512ba25646543fd4d639ac6357c7c351cd86ee4112870c36f21c14146395889122be3a0c82850e1896613ca69cce071a7243828ccd12923321fca6ccc8030b1e3f9c27a8d991e4946fe29891bea2cb1d6c83a4fed8eba3fb27fed0051ffa30b46178c2722ca35228e5cde70fd13a7e1588e9f10093c3678687fca3932d0c0f48b44a38f381c03587e906de3af48e2cd3f21cd3c360258f0ca0a334ec8284e4180a60dbc72083770ff60dbc3f4806b23870de41b787e903c240da8e0c4ad1f8946fe3998feb0fde162478a51bd9d2241d28ddc98f088a2632692d07d1a4a41c28dcc807225e45828dbc33d1b6146d679288991d6946ce74b853f20d946c62bd8e12a35f097c79e51ad8fde04240749054a35712f42fb905aa34f1c1c8d351a998da31ac6e2cdc51c19469e2bd875d0ea21e128d2d0e70ff9468e5ab885716a946865a181eb1689467e548903315253b5e860898f131a110c76b519d931e11044c6519b942245bc5075199948239cc51f4d999b3236d276bc9771c7a3b5c4ad4e05971221745c3516b8fe215ec3ae9077225e45aa750c7031d413b5e4bb87eb1c7a43044ae898d1dae38128cbcddf067e38c28cacb430be62d128c9ce231c6146465c48b87041608244044d919ebe3644755518f94223844507518d96ae07dc5aa51879bfa45cc8c35177a2ee2012707c8050b5a383a702c3fb1c09462e6ef83411c61460e7a69182a31303cc25b87eea30f117478551859e1620f406551839e42208c82151799566) (q (ReplayFast.packedGroup 6 0x438e40286a30f123d928c1c7ef027a03b47844cf38fda3e0c679825d00c2460a76dc78b0b8e3b6a74ecd6f1f053f067e08e9d0fd5481e40387f121ca1d7474d8eaa9bf33dac6fc838f23b61fa26d5c755064220126d1cda31d553cbe3b684e520d937ee6fd8a38a3bf37ec51b4de99bd2477a7acc4c101f21fa28b9d17304c620127e0c0db0fda120c07287f49d3b122474e87f49d9f06ac7674cb380e632ca683cd070fd5382e7ce8e0aa3d716148f55167a2ce201278ccf191005365e6cb87ea9a7301ac69c51c18b1a47028bfd17f0fe146be0dc91aea20701248815145871a45127e2c58d1f8947be3c791eea19303cc864518ba3161fa27dccfb91f59480e3989066a0472ddc5bc902316e143b61c7904e9f7f46847df87fc99df38b4865511da23a1fb267fccff19de414a7b5cf6b028a1fd27bac8030e16162c78e4fbd8fea121c2c68e6899bb121c82250998fea15d42e590889fdb3fb44014fc9952240cc54951838fda06a48c1505d900e21d482e4d7990ea0b62743ce871af2419a820d0410fd9408e5b791a3204544760d4911ca1b3436418b88069bd737f40298deaa1b311ec3f68489100a43643f98fc921321d4c3a8875519ba3ef47ba90ed1ea6480a876c1a91c0643b27bac7ed100a06a43ef85bf0e561e1c6d08f650d4a1ff47ba84b30fd13ef623d87ed03523ef48764cdda1b21fcc23d87ed100a3f243aa81a90ea6426466e8683110e1f7c2df8fc11eb21cac3c38f651e5e3ef46d58e0700c601ac3f483711f563dfc0be87f09e5f16fc4438fc11e5e17748fd4f2f9aee1e1c3ef817d0fe21d7418b8eaa9eb320143ef85bf1eb21e2479787fd0e763bf63528f649e5f20147ac8cdd110e3f0486c87f308f63f2424484770b7e3cbc77e85dd23f53bf640287ed0d063f0412b81a91eea1fa41c18dfd1e163bf40be87f09dfb1e243ef85bf0eba3ddc18b832f1d56387c3638efc9e5f11ec24487ed04ae06a47ba87510d06221c3ef8f2f1ea640cc0a390e50fe2481c3ae8f511a7e438c6da8e151b2a0c546bf4f2f88f612243f682570eaa3dd43f48371110e3f043a890990d0611dc24287df1b56381c0318f2f240a14842ee83170652435c6da8d451fd21b1c0be9100a40b16fc8fd4f5999ba221c7e090d90fe611ec3f688051f921d540d4875321321a0c7de8dab1c0e018c03587e906e23eac7bf817d0fe13f262928fc8a1d71fc43ae90eb21c93f2640285bf0fbe3f24742878720ce11ec3f68d7b21b21fcc66e8683110e12247ac87fd240a433474087e921c634d40d49084a40b1ac43c38d791ece1f7c2df847b0fda35ec34188871f8248143c290e30fe611ec3f6888709121f7c2df81a91f7a3d7428c8deb23f234ec6a08d431ee63eb49038f411d1a41ba902c75d0f7a1fc40c18e1e9eb320142df87f31eb247ec7e04f59900a16fc3ef8e850f0e1fb46bd8683219a3d643f44e818f0e1a0c3ef85bf0f0a1d648fd8e80a19b12bc25f90cd24093f2686c87f319ba1a0c23d87ed110e122440287df0e763f243fe82570a4a361c25787e91eb306a47ba4d878b7e47ec7e050d999ba1a0c23d8887091220143ef85bf0f16171c86c8e850e721cac7e48d871eb234dc7548fc102fa1fc27acc8050b7e1f7c3c58e850e761ff47ab91730fda06a47ba87e90a4a47ec7ac4fc98e56457c866d0e32199436666e847b110e149486c4d1b9a363f2286cc8050b7e1f7c3f6875521b2171c70f90990d061c2c1bb8d0123f63f02680d0ed2066214468090e499bb221c244847b100a1fec66e86890482090c11d823f062e201c78685251faa41443f687f31e9a14943ef85bf21321d4c3aa91c721b235bc6d7911d2092372c703806b1bfa3ef43f490ed06de3d8c8fc87f11d1a423a828c525100a1f7c2df85c7065e387a6fbc09b1bed3f5640287df0b7e3a1475a91671ece1ef43ae87f10fda1fcc7a68e1f1d1a068c0a38f16a10f1ef475a4f0d862e201c3fd8cdd0476216423d87ed110e1224402873b0ffa095c29285bf0e761cfc3f68f0d0fd21ff43958739210e43841b784b30e023a4427d8fd520a234f47c187f30b8e41c2843c5bf23f5383e7318e3b179239868138e611c0a2e327b9c7ed03663dca8e3c7ed035201848e34cdd862e33728e3c7ed029a02647908dfd238d481e203840f209942167ae8f7321094106820883b1e1533763fd821d19ba20143ef8807240e1ff439d8489090e11ec3f688870b7e09f48b98da11af6383c7b387870f1247643a987510eaa1fcc0d48fbd210e1fa41c98ff30a4a47ea7f9c52521da0dbc7ea8518a10f11ec3f687f303521d543a891d9110e1f7c2df806b1b5605a40eb82ed23b603e40778e1f210e3d047ea8ff31f59337690387fd0ff611ec443848919ba149474151d399b636ba78cc75b0ce63ad2741c8050fbe16fc39d87ed1af6201c8b387f303523d7474290671af21ac47de8f671d0601ac3f48f191e82074c70f4f198fda1fcc0d485bf1f5a12cc8fccdeb10961462741c7ed100a459c3f981a90b7e1f7c7428f671af63c2c74191f91f5a048c78c51f98fbe3d040e78e1e9d0720142df91fb0fda20148b387f3035216fc3ef8e850f0e419c741851923f21fa4870836f23a53a0e40285bf0fbe3a143c38e8309521c0490051c782d204a48768dea99bb201c402873b090e11ec3f688870912) (ReplayFast.packedGroup 6 0x3c3c8f387fa9e1f1ff402582571e1d3ee67dc87f2a49f3f04927525181be47a2927c2571e1548ee91d87f4a49b201435187891f01492e8d08edf16ce2dfa924ce9f1ec9491e3c48f56a48b1fd424387dd2131490e4ad8fbb12b9440688087f49dbb1fd43eb8edca2db48548b692129f6743dc5724d499a5a48b271cd0c3231d3f3640387d51f99409e5c98b8d204e406490592111c7235247d9522586424892920c7ef01d604247bd4dc99baa2df48118b971b82383a8e3cf95196d37de4c68df7238e372291fcebf202a2afc5598d55242a39347d88e56a47b375c6ed51179482445c51f5101890e44028bcce571bb248548bc523b8a4a48e26fbc98f1bee263291cc7f5100a1f7c86c8e68a44737649115237900a1ab467052359cae4852919cd471bae37646ed9222a46320143eb878b198148961979224a413200c40287d3241148962a98883078e0ed491287f4a45f256c1fc895ca45b351c915cdd9242540ee81d8f20a45339e491380eb1ef540ee41f903aa44f39e46d982a91fb148964028329062e200c40387df0eaa482678c92091981488e9098e3aa443025c790521fa38e263290ecfb11cae48545598d2d201e375c6ed8e3b2437484c6ec92199a8e40845728de52252485e8518d109ff32e2471d4ff78092414a677c80306561fd2727d1a11fea2dfc6eb8ddb16d141c674b84fc9f7f3efc83851f79f7e47da811cfbf20453e5e7cb8e4e9a03340467750cb9a02432a8c4cf971f7e34048c44fc99f923e5c7df8ff6a03b3f247cb901c9dcb3f247cb8ee49ddb3e5c7764ffb9f2e3fea721cf971c85405e7df8fc91f2e405a71bcfc91f2e38da6eacfbf1ba938266808e089f6b3e5c7da4ee39f2e3f247714eeb9f923e5c775501f9f7e407a688cfc91a2140068008fc91ff148567e48a9aa4273efc5a652119a022f1a6fdcdfb14a137a66f48a1ea41f37ec52950859f922a7a906cfc91545376e7df8b4e9dbf3efc5a8520b9a022f226eecd01179544d66f48a1ca2ab2dec5af8b9723bd32fe0cb8ae4a38f263c87b91c699871fa46618cbe9def256c81552078fe215dc9034e3b9a022da45b28b81172a40a46e08e3b21962f249028ef69d6f3adc19088049ba73e7416c4f759eea19ec40151af9e7e42047e091ae9d6f3e2c2df85a70fde39243f9805320a603b407880ef1cf21fa475b85311ba61fc48aa91351005374e3938dcf0e5a36d46e991c10302200a6e9c17f0fd544d63938dcf0e5a36d489a8ebd031e1faa75ec5891d793ade2d387f30b7e1fbc7c58e490b76014c82980f11cf23adc0848ae715561ebc64a85c30f4a1eac3d383291006162c6e987f12236444c3fd91b50eba0c5c4034dd39f2e37a46fd90011f923efc64588030fde3924084805320a603c48848c751ff2296c8948a511ffe2a8c55c900901da289c4d490f7218239147278a1f1466293472a8a9f156e404c8038dd301de1fa473c8e6523da28645178a491cae2a6c55990151fea37745a8920b0ff62dc488990f3213a3b7c88d8b671bc62afc5bf8fb71a5a351c6ed8b4f16c62dec5cb8dc1196e379c7df8257065e2c7c6ec8b4d16be2ddc9068e0f184e09ec8428f0aa41b305460b827104d233ca905c8030b16479c0bf87ea9f37256c41b895ca3db47b4508510596be477e5bb8e0f9a02383a8bac07b101139263f780531fb1397e3f781b301da45ca862d0c51cbd46866f48f971f923efc6808a1d1466293472a8a9f156e3afc71e8e451c9e28645178a491cae2a6c5598d2d201e375c5a787f315ce43dc6a3902b1bb2390c5a68e4d16ca428c5bd8d11172e37946e0901b1baa2ddc707cb931c1d346636d8d191d313c5e3f9814d0fe6026478b4dff9bfe1fc2800cdfb200246843f98e4922ea296a8d0cdfb200239248948a589bf737a46fd8a1d23421fc48ef9105144d46866f48dfb1aaa28727dfcfbf0ff646847cd87fca003294480050f99a7e35147a84f338fea169c7994e6b8fc214c47354de99bd23e5e4e98fc113a1472671e8e451c8e269c87b902a9f373e6c8e487e8a24b44943f452019db21ab48994e8399823d5c76c91329fe7366c7b0cda91ec141c63fe8b9d218647da69ec8050f223d926d4cda91b4a3dc27b1c2572081471e22387f29cb3395472c8a59225229228d1cb6916fe2e045b791a316c541463a2880a9fab1fb42d385bf0fe61fbc0298cf29e1b0dc46cb51f58be647d2676cced19d6378c7db9109196d47de6808dd517962df48118b91171a409c80c91f69a032f0c1108bc09d533a7c8334d5f900e174c6af4d378bf23e1a8d8d1b110054486890912f1b61361e40185771a853d660798f590fdd41be8338d9d1ead33064028f5711363a126b0d04f1ac2394277bcb5f204e2df45c84fe59fca3bda670c8050fc6419a8e8c80323a219fc78e51b5a36a200a8b4c8030e0245a2672cce519c23302746cf250ab213e2887cfc11ed6443a6a1c8030eba1f6c75a51c386de1fa40179037238607a43fe86a91e4534ee06b8e6c9e8307447b58f411c3d3d7639486ad0f7542162c58e0700c633763f5867f19b934d63f186ad1ec93b462bb8ed09d0314942c58e1ea2e71fbc0298f08a18f0e1c8634ed99db245cc3f650cd8fd63dfc81c51018fc639a286bd08f1a063c5a673cfad19ce423a902cb7123462dba76dcedb0fe536ae6d583291005))) (q (ReplayFast.packedGroup 6 0x3a52737c17f0fd5433e6da8e91219d3cee3fa858b24ca33bc79d9027064220143f58e0723b235940bf87f10eba172c68e909307b60f7c85c90bf1cde14c4292852f0fde49b40c587e9215e1eb43d087ab1bda3d8c194831710be3aac7888d511efa1c2c2728641224235f47b44f7d9d561ff43f590751fca359c3458db106e635f43648f8d069a0e146c284f69bdb499467787eb02fe1fc43ae87f50b16172c68e8e99062e3aaa857ce0724ca33bc79d87f51cde14948ec902724da14bc6b287eb02fe1fc43ae858b0b96347484990af09220f546f689a9064220148448f7d1a56123418b90e521d634bc6af8e289efb1fd429287ef24ca33bc79d8321100a06a4703918105da1fd49328cef0b161fac79d902723b205fc3f885cb211211e46b2875d1a3a3a6458f8aab21ee43047228f971bd2355450c8a35241e149452d8fff241a2ae48008abd1dde404480f87ef2252293472a919f1dce3b7c8428ab71d7e06a40c58a27145e292472b9215156634b48078dd71bb62da480587e90a6231d429785231ed63bcc19088050ea2325473289771c0e322c7be870b1e5e13945b8903320ee2dfc0b480f101d244249338f6521c61e2c6d8916b15ce38a46b9895b1a8e462c5ab8dd9203a3f245b192131baa2dec5bb8b971cc62e4c73090c51b82377490592111c12473c65b8fb7062e378a933c79d062e3aaa7bec7eb24ca33bc79d902702fe1fc43ae8d1d03520c844028e0720ea44ac33d8e950dbe438c3c487fb06123df49398d9b0ffa380c74b816924ea499a737c7eb24ca33bc79d902723b205fc3f887f50b16172c19088051c0e3b3484085bf0f5a1e843d587ef24da1fa47378d65204e1fac9328cef1e7605fc3f8875d0b16172c68e9093215e124419088050ea2381c7b183171e223aac697848d1a2e344c7b48ff31afa3a5c8904e6fa4ca33bc3fa8321100a162c3f5817f0fe23b342e587a11aca1d7468e8e99062e3aaa846cf21211a045c09082d8a04f0cbc19088050eaa161c9328cef0fea16ec81387f10eba172c7378329062e45a470c8e771d1d49e60d5809d021a423a813c17f0fd538e65b48b7f027a0b2c5138c6b196e38ec71c91a09dd7428c6888a491cae485455a9025201e375c6ed8b6916fe2e548148ddd243a3baa810ce3b1dd732dc771cc6d196e31ac7ca87492316463c7718eeb204237649098b651baa2dec5bb90269e1f466c7874f3b9e7649e43f991230b4e0c8c4025161822647b27dac8031f6a34448128d471bb2484c5b28dc9203637947728abf144e1d742788f249e771fd493c87f30b4e0c844024f6d900636c48958f6ca4f30ca493c526f8366460293cc32f10061fcc93292790f1649bc3f58e070fea171c2c58edd24a63ccc297844f06420c5c79d81b322c2346c6608f570ffa3b6479e4d1b8fe61e2c2e38d1b1aca1d4484990af092212346948d2f1db641f46a08d90a2c31fcc93292790f161fac36e8f571aca458279dc44f0fe6171c3f588030b16494c7038f3b22ee226c76c87fd00a606cc78552679eb213dc1b6834924cd49f60bf87f0a2c345843ae817f0fe149ee3fa858b0a623b7293cc32110093a063f486250c5218fc7f4904aa1bb03d486e526f8fe649943f7926f1d0233be19288050fae1f4c677526f8b5a168c40283230fe93a06740832f0fe93a0619787f324ca1fbc74088050a4a425c76e4e8186460c7c40187f50b8e3a027b1c0531ec546ae3838737235549de86890caa4431fbc3fd81a9005603bc0248fef1ef6041c91092771fee0b3416782ad20f648a49378fa4a4ef041c3fd82d305aa050c83d8f051f4a079c73c522181a248827fbc7ef01de3fda939c7ef056649ca93ac34f069613da939c7ef035245cc029911301e203a4913527182fe1fc2937c0d51b75495e3fe8b9d24ad49b63f781a901de05a4935c7ef009249a679081951ef53fc674f87ef0356373439b8ff10ffa3f648898e78a4cf47548325265862e201a931c21b1e59398e8148e631c0a2e42900c7ef100a48046fb8e9f19c137de3f781b31ed6476c7fb500584360acc16c4e379bba3f2471b8b7917263984862920b242240128ddd1bb1bed498670682d8a107387c4439082a3231ff45cf91911c75497e7228f96a36b200c2bb91b49c8f38f47234fa78fe2172c401875d0aee107c7d391d91a854976029924ea1571af47555055a0aa06540654d2b8fd6494c1979089089e34ac24690932156123a6dbcfe91b6d48de91b87fc9f17428c7c58dc8a2c3201c68d9160a4b73d1c0e990809b7f041c6df52598fea160c7344f8b9f16406a92bd0d11c7549563fa85831c3d494e7e080d72111477e5af91df196d37ae76c86ad208237ac3fe5247900e3a649234d01a4263402928c7f50b9615c48444f0fa34232da8dac75d2369491e4038f5f20f21e243b38db09c671ab47194ec19d82491c6d8519d9c864672920c0492481485e90b901a9f1734446f2519da036393490bd2171bc9391e7228e47135246748154e879c863932912ce0707820eec3f492250ffa012c7438f8b1e1e49443fa4f0f9d0e1544194880307821fa491287fd110616ec2db880504be1f9c3f7913323ce1fea743ce8707821fa491287fd00960eec70381af24a13a1e91283c1076a0f1c4418329062e201c19088030fea1f6c3f488050eaa3c646d88e871d3e) (q (ReplayFast.packedGroup 6 0x479c78c8f1d20e61fec5b887070f8a1f0c3de8b7f182e31b465b9261184e330c43b83c31b5a3e9c877817f12ea3bdc5178a491cae48545598d2d1a8e37649098b6516f62e5c6e08e0f16ee2d7c879918d1e9a014c93b4f4d8fde06cc81d8f7b1e9a0b8473c4fa79d122c7c8008dfb1ffe483455c9009203e2afc77790071dce3b7c6f48a271466293472a9085156e3afc7fa8dd71bb62da480587f10fea16247ac80f109f6466c8b78a1902fe057c8458a2f1eb6021c7dd8081149235bc11f91151cae1ff45ce921521a22acc6a48e3a99872aac52d87ef225237ec7ff920d15723bbc8038ee71dbe26a487b90c11c8a3e5c6f4817d144e28cc5268e55210a2adc75f8ff51bae376c5b48b7f2002402480f900b03661fa4077804902fe40ec7bd89751986025c0838ef7145e292472b9215156634b46a38dd924262d945bd8b971b82383c5bb8b5f231a3e6487acd6f01ba3e0a930d2650366381c13d827523023d8c7b990431f021b943fe87e9014218848318dac9d9f322c1908c95241633bc7328d99062e378c7db8c75163e49943fa858924223b74573922515564004401923b14b61fbc3f991291bf63ffc9068ab92012407c75390810b962afc77790071dce3b7c4d490f7218239147cb8de91c0e1fc40be8a271466293472a9085156e3afc7fa8dd71bb62da48058e69036647646b287511d9e1e84877817f20ea03bc07880e912ea3e7438587e922123bdc3fd8b7110ee0ecc65b8a2f1de6292472b9215156634b46a38dd9242634646138f0f245e490c6d68255047e445493bc7fd173a49da68cc85f062e33bc13d82751a3241047b78125024e49826ccce0724ca1fd42c4920b24224894401832124761fbc6778ea72102172c3f8817d03661c2478a90ef23b23c6478e8f2508461ef41688d991f020b5c8b98ff70ffa1fa43528dac9b331cb43938d989d4f49949128aab10060c8491d8a5b0fde1fd42c4920b24223b743f991291bf63ffc9068ab921ee2b9c0d98c951352322c6778e65163e381c20f8487090a11dc203842108364974613895d12ea1ff45ce8e3d1c8a3e5c6f48ea70e1231d418b8de31f6e40ac7218e4b146a293472a9085156e404c8038ee71dbe43d43f88abd1f4e1d742e58d871eb203b407880e91a3a35948848ef322da32da87acb1f24ca1fd42c4920b24223b7457392251556400440183212476296c3f787f3225237ec7ff920d1572402480f81b31d4e1c2c5b889a9080e257421089751c7a39147cb8de921ee40ac7218e4b146a293472a9085156e404c8038ee71dbe42746458c9519de399438483171bc63edc63a8e350e0e3e74703925d173a1ff42438c27083611dc242841f1f82338c0be91ff07660f0c5138a491de648fc72b8ff5242a375c5598ddb1dc62afc6aa875d0b96361c7668e4d23b21e8485190ef1e223aac6888f5901e203a46a8902509f644246c28d47196e43d49114ee3963e2b9c93292251556200c190923b14b61fbc3f991291bf63ffc9068ab9135238f47228f971bd243dc8158e431c9628d45268e55210a2adc80990071dce3b7c8ff8e0702fa289c91f8ff51bae376c5b48b7f1492395c90a8ab324160f0c1d98ef32002402480f909d191632546778e65062e378c7db81b324221fd42c48d2d1a8e37649098b651c722dec5cb8e631bba3c3c87791d91e3236b43c490d10d4a3e0471d8e9f196e3fdc7714f0f95ce1fcc8948dfb1ffe483455c8e3d1c8a3e5c6f490f72056390c7258a35149a39548428ab72026401c7738edf23fe48fc7fa8dd71bb62da45bf90012012407c84e80f101d244247874edd8fea169c76e4ce38ff649949128803064248ec3f781b32422482c67787f50b12381c3f480ef00923dcc877903b1ef609cc12a824f23b232e46618cb51cde350c8398daf19c607d40f687f31d1207cc0a380970326041c8458809028633fa753c41f1c0e3c5475391471f4d48461908804997f32fc5734ef7a18239147cb8a191c96283c72181711ded45e69098a4922f1473e8618e3aa0073e7438590050ff5482e18b88069cc31d448d54f8f9f1e09f291dc8050fea16242df923aa28f476487750bf9bf63ffc9068ab920023bbc808901f226a43047228f97143228d45268e55210a2adc75f8ff51bae376c5b4900b145e292472b9215156634b46a38dd924262d9471d8b811b92406c6f28d1121463934721902b12b625741fe83ff220d45b66fd8fff241a2ae48008eef2022407c6aa9135146a293472a9085156e3afc7fa8dd71bb62da48058a2709f628bc26784cb1492441c72b916d1c754676815919ca1271e1c3938f80a4cb4994401818f0fd5408e39487371b6939be2d392309e773d9c1808e84a04f1fd429285bf1c3d49963f5818724ca33bc3f587f50b16409c22784592112172c0bf87f0a04f1fac06c9026a3232da45bf91a11422283c8cd810101fe46ac8c84d3b8a4a16fc69d50278fea49948138321100a3cec737902305da1fc42e5858b0eba347467787eb1b0e46d47928d5d1fca1c1c84983df062e42fc34591471ad61e1c87590cea04705fc3f54dd5a056390c72690a31a222e743fa858b163e379480d8dd516fa408c5cb8e63172639846ee8fbf2416433c80191cf2316484471b9019240a405a737c2ed24ca1fd42c58f3b1cde1fc43ae8321100a172c68e8d87062e) (ReplayFast.packedGroup 6 0x3afc77392151a223fd476f8ab3204a37946eb909d1a8e406c6ed909f1bb22da49098b7f16ca2e5481491f7196e31b48d487c105c249849218c271dc5410e905926519720f0c1d98ef319160c8464a8cef1cca1fd47538531062e378c7db885f18ea14bc2918f6b244a200c91d87ef0366296c90889a90b122c7c55580ed01de03c40748a27221232dc8218c271c8e1fcc57390f72252051c8de8f5b157e35547cf90991c2a361c7ce870b0f421fec5b8817f2236374c0b7817302ee25d480282a9023a49e47c28fad173a36cc6738e2521e640bc17e918903f242948c94f5b95ce48945558a5b0fde1fcc8948dfb1ffe483455c90f7218239147cb8de91466293472a9085156e404c8038ee71dbe4004804901f07860ecc77981b310063afc7fa8dd71bb62da48058f5b23ce3c6478e87fb16e236b43838b7f233628645178a491cae48545598d2d1a8e37649098b6516f62e5c6e08e0f16ee2d7c879922700a6495a7adcae7244a2aac80087f3225237ec7ff920d1572402480f90f7218239147cb8de91466293472a9085156e404c8038ee71dbe3afc7fa8dd71bb62da480583c307663bcc43b88030ea205fc8cd89751eb628645178a491cae48545598d2d1a8e37649098b651702372480d8de51a22428c7268e432056256c0b683ed0fe648940a3927915ce2aac80091291bf63ffc9068ab92012407c87b90c11c8a3e5c6f48a33149a39548428ab72026401c7738edf1d7e3fd46eb8ddb16d2402c1e183b31de621dc401875102fe466c4ba8f5b143228bc5248e57242a2acc6968d471bb2484c5b28b811b92406c6f28d1121463934721902b1dd2256c91792432316377c718808501020fcc6d68cd10676388c3c4880b002a1b1c854903123df1fcc6e8861b1c4a2e247988e3b014247bc5cf51bda44a2aac6fd8fff241a2ae44d490c11c8a3e5c6f48a33149a39548428ab72026401c7738edf2002402480f83c307663bcc0d988030b12381c2f08407084249744ae89750ffa2e7481592091c861d4472591ff247e466c5248ff51c9a395c6eb90a3242a376c6888ab316d240948058d471bb2484c5b28e3b1702372486190d1203636b4772875b231646f2723c7f50a6231d46458c951cca378c7db9225100648ec3f780f101d2442465b80ed144e0f0c1d98ef30a5e148c7b581b314b626a42c48b1f1556400470385c70b4e1e2c7998fc108ee101c210925d12ba25d43fe8b9d1c8e48c47cb87511bd246648cd8a331bf628645268fff145e39549068a49210a2ae472b8ab7242a404c5599011202a407c8068ee71dbe35b46db8dd3157e34b48078dd71bb62da48058e3b243a484c7268dd91c86351c7d9902a9ba7200c70a911b1ba536de74f81271b423c2a6b6c87710062e245c390c321a2441c3068dad0eb641d475584e51d2235b46db5043a4ca200c190923b0fde03bc0768f5919720f0c1d988770fea3a9c18b81b32422482c67785891c0e121c13d82751d323ccc8c090431e161fcc3728dfd00a6046c0a380a10ffa37848448f5f1e323db43c492609ebf21dc3a887a11d563d7c3b6875b09ee36b483191ef0c3a3f6c8254de18a5e148c40185891e8e17442ec8fad24123d9c3a88de10e523a04818ce91206236d265ccc8b064232549058cef1cca1fd47538531062e378c7db885f18ea3dac9329225100648ec3f781b32422162458f8e070fd237dc8ed80491dea0b3415990ef20761ff48ec8cb9197e479c7378d430ff62dc467187f3157e09ec6138cc29d4f49949128803064248ec3f781b314b6325490889a91916482c6778e650fea162458f8aab2002381c76e87f315ce43dc8948dfb1ffe483455c9009203e3a9c860925b210239142e58f531f2e1fc455f92791bd205f47778a27200e28cc7738a4d1dbe39548428ab71d7e3fd46eb8ddb16d2402c6cc8c75062e378c7db8ecf084a102c6ae867f0d0625d44ae8c270ff62dc48158b7f1c86392c8ff8a491cae48545598d2d1a8e37649098b6516f62e5c6e0927719860ecc7798f8b1ec6014c78480dd01a645b409d8f9918d6477a7c5c80324ca48945558b1f0fea162490589a9064248ec52d92111dba2b9c3f990f70fde44a46778ea72102172c55f87f102fa366463a8c8b192a399418b8de31f6e3b3c211842512ea102c4ae867f184e37ec7ff920d15723bbc8038ee71dbe43047228f971bd2289c5198a4d1caa421455b8ebf1fea375c6ed8b690d062dc45bf902b1c86392c8ff8a491cae48545598d2d1a8e37649098f5324b649e43fd8d5d24ee330c1d98ef31f161c1c3fe8b9d1dc53e2e8608e451f2e37a45138a33149a39548428ab71d7e3fd46eb8ddb16ca40046fd8fff241a2ae4804901f1dde401c7738edf16d2402c2798fe7068a0d4425e8f951bbe32dc7fd8f8a9987499491287ef0366381c3f4804922da31ac65b8cc3182a09bc1388f72a2db0b2c1649052a4ef48940be8a27155603bc78a87e90e0e0ecc7798f0e9f4f47643ba8f1521dd3b3e6458321192a482c6778e651b320c5c6f18fb718ea2c7c93287f50b12484476e8ae7244a2aac80088032476296c3f787f3225237ec7ff920d1572402480f8ea72102172c55f8eef200e3b9c76f89a921ee43047228f971bd2381c3f8817d144e28cc5268e55210a2adc75f8ff51bae376c5b4900b24b63d4c93c81b31d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x32546778e651bc60ca46458fb71dc648ec52d885f184e1d4477a858b1a3a3c547a7907121061db43fd92430f423aac12a823f21aa09f28dfd23b14b6162c68e8cef0bba176c838922f1dfb1e2477e5267890a11dc2c58cef0f3a408c69f8ebd09ee148c2ee876d1fd2499c6a88f709e573a7c8294cb9900e169c2e3878b1b4232e47554f07900e33bc90585c71e0e3aac6cd90cd1fb64692838c0ed144e3d6458f8aab1dba3d3c5b88f0e9f8b49043a888071dc63bd42c591d91a3a06cc67787090a623b7478a87f31f8a172c76687a11f121d047808e0302d201ac3f484ad20e13f167718ef50b16490440385311dba1fcc68e87091e2a1d4c3a891d9036633bc90587f121de05f40a3806b00de0bb43f4916506de3f1479591c121fe337416882d7237e438482990c920b21d3c3fe80bb015e02dc0888e8b21361dbc7008dc320f23dbc7a38f671e613a2e7d5915d1b6a1e1c82f860f0c3a36c46908e8aa4830c84402504b81de43ba771c1d71de936b63c38f889deb0cbc3fa526d80d649b2749c80707ca3dfc74c8e92a19b095c13e8dc300de4452870c1b31e2a43848b9515d8eb245728e7cf951b6a473c65b4d8d900e34740d98cef2416103c7bf86a51afe1e247b28d8d1d3e433481150ab9a3a06cc90584151efe43448658cb718d63e5416490cda1f234cc7fb90e6a48b201c3ae87f50b961d4c3f58575090e19fc92290cd0f4242aa7c7c2191f1d39667738ede9acb1e243c38d64a0071ff41f483ef1efe47546bb8f68a217201c3ae85cb1b3a36a483050d3a1a6442a8cbd1970fd134667d588891e3d41c62bc90709a3b0cbc68e4d659efe43ac6da522f92b6257491783e71b6141c61b790709c0b42e42495179945e45e26e0c8070ba63e2268ec7ef0fea149468e4e539ca637047028b94a1230ca419090d9100542f68bd8db1234f256c200895c99df0c6c67788069a3b0ca43f787f5100634742df8321100934763fa8d1d0b1a1fbc19092389a3b1fac0c78d1c9d973b2c3fa52659bfa3b6422e90409a3b425c3f787f51a3a16fc3f5880324ca3b340bf87f09a3b0c844024cb99b8609f2765c5731d953a9e3fa85711d95451e6fe84531f05476e03f90469b3b366c6ce8f10a1a70fc48695265862e201a908d09d24394596401867322c9482e197920b06524842905d20b19de49943fa8589244a381c22d844f08b20ee476a90990fd214943f88df723b61fbc74f88730366451c83352119006482c67792650fea16249129211064248ec7538f6b0a6214bc18b885f19721fc43ae85cb1a3a469c20f840b1aba19fc34186731e664264872907721d61fec6d887f309ca38a43c48d7f1e4a15342a78eab0ea21eb43d590b9217a35446be8eff0c8242449398f68a34f32e493287f50b12482c3f885cb10061d7468e8d55226a2af46458321192a33bc7328ea70a620c5c6f18fb718ea14bc2918f6b244a48ec3f781b314b648444d48b1f1556381c70a8d87234e3e7427784e509e23cbc8ec8d6520ee289c81981691de6101c2068f7f146603c40748f3312ea1e2490791992212446c3f98ae71a323ffc65b900321ee309c90687fd173a42fc55c8edf1dde401c7734cb999160c8464a920b19de39943fa8ea70a620c5c6f18fb710be31d47b59265244a200c91d87ef036648444d48589163e381c65c84250846107c2058d5d0cfe426c341867312ea3ccc4ae8c2716e21fcc72c90ef22e63fbc8ec87fd173a3bd43f483b31b5a46ac90487890d4a3b8c2ec8f81157e3a7c89e875d02de05d48299059219e3a5c7928eab1bfa011c08384ad0ade3e7486a8d4505b2412c2fc8e0b1cce43ec06980971b793bd63fd885f1ed61fbc0d98e071bee012477a9241059a0ab481d9227020e32d404b8fa501ba36ea72cc8030d062dc457392251556296c3f787f3225237ec7ff920d157205f4513842512ea102c4ae91c91f2e37a45198a4d21ee40ac7218e4b23fe39648428ab72026401c7738edf247e3fd46eb8ddb16d22dfc8009009203e42745248e57242a2acc3fd867f184e19cc6ae84230a6231d429785231ed6162407780f101d21fa488483b31b5a32dc7798789245a410c55f8d550eba172c7888fb51d56377c7188d510d920cec19a880aa0871fbc07480f1221232dc07787e915ce296c3f991291bf63ffc9068ab923923e5c6f48a33149a43dc8158e431c9647fc72c9085156e404c8038ee71dbe48fc7fa8dd71bb62da45bf90012012407c84e81b31e1e46848d591ed0ffa0aa40878e48a45b31d43f780e901e2442465b8f5915ce400452d87f3225237ec7ff920d1572402480f8a2723923e5c6f48a33149a43dc8158e431c9647fc72c9085156e404c8038ee71dbe427491f8ff51bae376c5248e57242a2acc3a8876f0eea3c3c8cd84f7157e393474b85cb2236428c6d492731a222e245ce9025245a432a65ccc8b064232549058cef1cca1fd47538531062e378c7db8c751ed64994912880324761fbc0d98a5b242226a42c48b1f155640047038cb907660f0c82190ef22e647643fe8b9d23ce3c6478e8d8f1a8641cc737920923562dc46d684e509e22afc3f98ae70bc21e2435290d11422289c77890f722523e0489a901f1bf605fc74f902314663ffc4ba8ff7231629349068ef71dd2395455c8a2f1c8642147778a491c9a2adc8038e572146) (q (ReplayFast.packedGroup 6 0x38f47228f971bd228cc9078fff241a2ae48008eef2022407c3f488071a3a33bc3f98ae721ee44a4803902b1dee29347738e43145e395476f8a49210a395c55b92151d7e2acc7fa8d2d1bae351c6ed8dd916d2484c8058b651702372480d8de51a22428c7268ffb1422283c6ef8e31232e137c68584cd067645944058db10e8a4282711c8070f0e2aac52d817d144e38f47228f971bd228cc9078fff241a2ae48008eef2022407c3f488511a3a06cc6778f470b8e173c3f98ae721ee44a47f7900720563bdc5268ee71c8628bc72a8edf1492421472b8ab7242a3afc5598ff51a5a375c6a38ddb1bb22da4909900b16ca2e046e4901b1bca34448518e4d1ff628445078ddf1c62465c26f8d0b01fa040419d8e2322ca41d440580151b621f148548dcb23dd3b0e77a848508ee3f043f48321192a33bc7328de30652322c7db8ee32476296c42f8abf0ea61d444038d1d0366482c7618f4f1ed6148c2f091730ffa439c690914b0f121e1c3cf8db11b6a35c43ad8fe920f235346a78f689e9f3b8c58f8aab241e3ffc9068ab920023bbc808901f135205f45138c270ea2201c77a858b1a3a33bc9058edd210613cc27d8f4f0fe62b9c3d0876d0ff62dc487b9129200e3aac77b8a4d1dce28bc72a8edf1492421484e8e57156e485475f8ab31fea34b46eb8d471bb6376490991c51fab095c7c88fd49d873b8c58f8aab064248ec52d920f1ffe483455c9001157e3bbc808901f1f8226a40be8a2710a2309c77a858b23b234749058f470b8e17743f98ae709e613ec7a790f72252401c7ce87fb16e23bdc5268ee7145e395476f8a49210a427472b8ab7242a3afc5598ff51a5a375c6a38ddb1bb2484c76191c58ffa2e748e291ce9d8706cc02982b31d8533ce6778ef50b160ca4403915d0fd205f47718321247634740d9920b0f5633cc8418f6b22e61ff481184ad24cd33ce7718b1f15560c8491d8a5b241e3ffc9068ab920022afc7779011203e26a46778ef50b160ca4403915d0fd205f45138851192a39946f18c8b1f6e309c63a87511a3a171c3f98ae721ee44a48038ef7149a3b9c5178e551dbe29248428e57156e485475f8ab31fea34b46eb8d471bb637645b49213201633cc2568f95204636d465b8b9f1b3e3fe2679c8070b8e1fcc2ee8f471d3e3f04677858b065245748ec8d1d0366482c27984fb1e9e3e743fd92670ffa014c761c2571d8633cc88c8ec719aa337c7c752678fd2499c87351bf82fa289c4288fc51dea162c9058cdd064232546778e651bc60ca46458fb71dc648ec52d8c27157e31d492087530ea2201c4ba8b1f23b234740d98aab21de3d6407780f10fd246fc84d86830ce61dd43b78fa70ff62dc427b8f6b0a4614bc8b790711d163f0c6d287890f161e849178db1211211dc23d925d13521ff478790e7182a305c684833721bd36963fd8d1d01de1fa407480f11eb2217c40381b319de482c7b88eab1aa236546e290cd0ffa439c6848d3f1fb6135c6e88da509b636cc85d82990c820b647b481271db21ad47854fc39ed6347407480f101de3d6442f81b324163d1c2e385dd0fe63c7c7e187891ece36c47d683e7023a39e4870908a9f8717641908cef1b423f0a745d071157e05f48df868316e2476468e81b321de289c4288fc51dea162c9058cdd064232546778e651bc60ca46458fb71dc648ec52d8c2718ea49043a98751100e25d458f8aab1f8220fc1388f331e3e305474587891ece1e8491790891e1e3d1c4d480ad1e613a2e77a858b23b234740d990ef1eb21dd427b8d0b19de201c7718f330fe603c43a8916f1f4e14bc2918f6b0d062dc43fd876f0ce6426c07787e901d248ec3a98b1f1556482c7e18f7121123aac6a88dc50b8634c4405927313521ff4916838524863e1c2fc903c9f873dac68e8cef24163d1c2ec8f651e0e1ff487386a51f853c1e0d98053222a49cc9138fbb19ea422a838cef50b1634740d98abf02fa46fc7d38f6b23b243bc7ac877509ee1a0c3fd876f213603a407880ef1dc63f149058cdd064248ec42f92410ea61d444ba8cef0f561e743d490711e0e1fcc74587fd21ce1ca469f8fdb20463dbc7b88dcf0bba489c78f8dfd21923a6c2344e8b90be201c68e81b319de014c93990cd244e0b047b750c9a3b23bd43a8875310be34740d990ef01de3d6484d876f0d061fec3ce858b0eea13dc78387f31f4e3dac5b88321192a33bc7328de30652322c7db8ee32476309c4038b1f1556482c4d48f630ffa439c3948d211fb63bcc7b7922d21aa490c12a827ca0e349043ce87ab1d3e34748ec81b321de03c43a88ef50b1605f47ac8abf237e1dd427b916f1f4e3dac3418b710ff6426c07480ef10a23f149058cdd064232546778e651bc60ca46458fb71dc648ec42f8c270ea6201c4ba8b1f15563f0441f82711e663c7c8448c150fe63d1c83892431f7648b484589a90172489c870c29919ea0b62838cd1d2416445481e87fd2206439c9138d3f1b9e408a8dfcd1d23b206cc87780ef0fd23d645138fc51dea162c9058cdd064232546778e651bc60ca46458fb71dc648ec52d8c2718ea49043a98751100e25d458f8aab1b2e47f47d5915d13523f0492e87fd21ce34847799267237e41c42f0914b0f121e2c9178db11e1e45943858b70a297201c7b286a51b6235c48a55071900e1d4c7798f590642) (ReplayFast.packedGroup 6 0x44a40be8f891d56289c89c91571aa2370c8668da91b0a09f4830c7fd173a0e146b79061231a0d1c6ef91889f233f1477a858b241634748ec8cf30fd20dbc66e8321192a33bc7328de30652322c7db8c7524821d444038ee3237e365c7bb909b197248b42568f95196e1a0c5b887fb00c201bc8a685cb204e296c3ae8d551f3e309c3a98975163e06cc55590991e663c7c84085c30f5a1e843d587f315ce0fa41f78f7f1ed6148c29784ed13523e2475590f72252372c8b98a271aa235f46d787fd173a202c8c68385231241841a38ddea45b1dd40378cef1dea162c40385cb204e482c66e875d1a3a476467987530ea206cc9168fc11f223dac2f091730ffa439c0be84f71d2e3f6c3c38da11d56370c7004f9182fa3f42916cf1f0abe05f427b4cb99eee1a0c5b887fb0eea426c6cb80611dea162c9058d1d23b233cc3f4836f19ba01bc8a68fc5064232546778e651bc60ca46458fb724823b8c40391bf0b96409c42f875d1f3e309c3a9875112ea2c7c5558f5901da3c5427b8f6b0abe3a5c78f8d9d0f0e3f0423d8cb9135248b27bbcd9700de018477a858b241634748ec8cf30fd20dbc66e832910be201c8df85cb0eba49043a98cef23fa3eac7bb8e151f8211dc242855f1efe1c2c6e587891afe1fec6d78eab1aa208ec7c88e9b1aee43343fe8fa7095a3a443a38da710160e14816834722153e9e6778ef50b160ca4403915d1a3a476467987e906de482c7d385e109e2499c6d04fa782fa13ea6cbcfc51dea162c9058d1d23b233cc3f4836f10be46fc92087530ea2201c0d98cef21de3d6407680f101d2365c34187751f4e1fec27b8f6b0abe3a5c78f8dd10f0e3f0423d85e11b6636dc88d917c9b2f3d642c5920b06de0ca442f8d1d19de365c8fe8fab1f82157c7bf84fb0f123dac2f08db71ba533ce0d980ef00d643ba8dfcabf1f8a31d492087530ea233bc7328de3100e25d47718b1f1dea162c55590011a3a06cc9058cdd184e0c8442f8329192a48ec6458a5b1f6e05f451391bf00c201ac037815d0fd2490c8a68e3d19e6426c34187750ede1fec5b88d3f095a3e5465b92491a623f0423d89a91c8a3e5c6f48a33241e3ffc9068ab91dde404480f8d951ed613745088a19145e293c72a9085233e2adc7738ebf1dbe427468087f315ce44a47274d01900e1e2c65c8eab1d3e370c82980bb04f936567718b1f155605f45138753248638f44d48e451f2e37a4519920f1ffe483455c90011dde404480f914d184e1d444038ef50b1634746778edd210644e43f98ae70f4243dc89490071d563dc477b8a4d1dce370c7ea8d95145e395476f827d0ffa2e746da8a49210a35bc8618e57156e463490a8ebf15663fd46968dd71a8e376c6ec8d009a633f1477a858b241633741908c9519de39946f1832919163edc63a92410ea2201c3f484ad1f2a32dc0be8a271dc648ec52d8c270ea625d458f8aab200234747998f1f210242243f98ae70a5e13742e187a122523bc450889a91d5637ec80f91351a623ffc5198d0b241a29346da8ab91caa364c777919f16ae3b9c716924aa4931d4403587e9095a3e5465b875300de490c0ae817d144e2144771923b14b62c7c77a858b23b22aac8008d1d0b8e1fcc57390f7225247247788dfb1f2e407c7ff8de9241a28cc55c8a4d1dde395480390851dce2adc76f8ebf213a3fd46eb8ddb16d22dfc92491391c2211ec6a4524995ce2aac52d8d1d0fe644a46fd8fff241a2ae477790071dce3b7c8e48f971bd228cc5268e55210a2adc75f8ff51bae376c5b48b7f20023bc480f909d1e8e06cc6778f6b09ba17648b98a110ffa46844d480b3017a1ad479890531ece4922708cb1f15ce34743f991291bf63ffc9068ab91dde401c7738edf144e47247cb8de91466293472a9085156e3afc7fa8dd71bb62da45bf90011de2407c84e90f71f2a32dc6778e692272170c6a4c9a91dee46845178a0f2336292426a82ad0536395c88c92150ffa2e745598d49239d34fe679868316e21dbc3ba8673213625d49208753237e01bc9218e3d00c23bd42c5920b19ba453403587e902ba05f451388511f8a0c8464a8cef1cca378c1948c8b1f6e3b8c91d8a5b10be309c55f8c750ea2201c58f8aab200234740d98fd109ee3dac291852f22e61ff45ce90e71a1234fc7ca8cb71c22337c7e0847708f6441c4d48e451f2e37a4519920f1ffe483455c8eef2022407c7ed8cb90fe62b9c87b9129200e3bdc5268ee7145e395476f8a49210a427472b8ab7242a3afc5598ff51a5a48ca7edc79d0e523f6c7b84cdf8ffa201c78f90891f7634843d687a10f5636c475586c923aa1b1c2018f69080a42e43204e119ed645cc3fe832119de482c7a385dd0bb23c7c6908db11b961e243528daf1eca3a7c39490531c2202ec05b8cdf1c0133ce4ba92410ea646fc03792431c7a018477a858b241633748a6806b0fd205740be8a271f8a0c8464a8cef1cca378c1948c8b1f6e3b8c91d8a5b184e2afc63a8751100e2c7c55590011a3a06cc6cb91fd1f5645744d48477090a39147cb8de91466483c7ff920d15723bbc808901f19e63b0c2568f951b6a32dc3c38e231a163b742d391bb1a7a445c7b584eb09ba40ac77b8a4d22e645945088e43145e39543fe8b9d1a3e3934842919f2186452c55b8ee71a463afc76f859f243a3e4c5b8909c9a17))) (q (ReplayFast.packedGroup 6 0x1fac031858b23b234740d98cef24163a4c292852f1ba21ff4896816920663b8c8b881d705da41b49038eab1ee246c426e8e991fa63f9433d86d71a4241fc84490e70b864882896c8070eba3d640778d8b0fd2439c74b87871b4644b43618e99215b0cdc6c24dd19dea3a4c29885251ed63f143a892410fe2201c3ae91bf0fd6162c68e81b319de0acc8b980f101d2362c74b8dd10f0e36cc88d91130ff619ec0c790749d273f143a88ef524821fc440385cb237e1fac0c5858b19de13d474b8da303ae0bb484086d723613f1619088049b47201c3ae8da31d4949068df817f0fd546fe77a858b23b234740d991bf00c649041b784170fd203bc67981691dc60c5c4034ee3a0663d4c8725241862e49026c5cf5901da13da920cef5248246fc2c58cef100e0ca46c587f10b961d7477184290826385427290769dc7201c6c587f10eba3bd42e592410a6247642c58ee3237e3f143a98e930652217c06c852f0a463dac3a880631a3a33bc9058f3321321fcc2e187ad0f421eac6b48f631e223aac3f487fd1aa242b470a84350e163cbc27583e5200643e487350ad8ffa1fa440387f10eba1a0c20c90e521d641dc26e8e9721ce36a48564d8b82fe46fa749c80719de482c243867f086a05fc3f885cb0eba3a4a920cfc50ea246fc0318ee31dea162c8ec8d1d036633bc905924101b205fc3f88d8b062e0c8442f8329100e48ec76e85cb0eba3b343f990811e7e1eb43d087ab0852104c23b848524ba49b47888eab1c2a41dc87290eb0ffa1fa46a8870b099e132c74b84df21ce3d24856cd27215a3da26c5cef50b1646fc7e2817f0fe21d446778709031613d474b8317100e172c6c58daca48346fc7718ef50b1633bc243908102fe1fc42e58317100d3f161908804a37f0c5c77a858b23b234740d98cef100e46fc3f8875d0b960ca47e2836f0fd203bc0358169206641b487284e7082a41d27e2cfc5241633bc7719241237e1fc49228321192a39946f1832919163edc42f8ef50b16201c2e5902714b6309c3ae8d551f3e31d43a9875112ea2c7c8ec8d1d03662aac90f8f591a663e5465b915d21361a0c77887fb16e23f0423b848508f610447d089a920ee40cc26884cf0996137474b84e102d2359476e90831b3a36a4513806100d601bc7c48eab0fe62b9c3d687e9229a370c6a88fd521ee44a413e9061101545768df8ef5100e1fc42e5875d0b16487c6998fc5241633bc7719241248a0ca442f90270ea61d448ec91fd1f56457470a8fc1090a11ec1f28f7f1aca36d438584df09d635fc7558d9d1b521fec7a88edd210635447ea8d770fe638a4936854d0fd242e43208f68a43f482c6778ee3248246fc3f8924510be0c8477a858b100e172c813875d0ea61d448ec8d1d243e426c34186730ff63bc47e08477090a11ec208907709a2133c2658e971aca36747c48eab1aa2433440587fd1fa217847b28da10d4a3dcc6d887e9066e439a7e8c6830ff6426c7718ef50b1647649058edd1fa21fcc14f926d020a1fa478283851a6d3bc63418b710ff63f149058cef1dc649048df87f1248a0c8464a8e651bc60ca46458fb71dea162c40385cb204e296c6138d55226a1d747cf8abd18ea1d4c3a88975163e2aac8008d1d036642647998f1f2102170c3d087f315ce3dac4d490f722524724778902b1bf63e5c80f8e431ffe2864726920d146a28c455c8a4d14923bbc72a8e57233e421490a8ee7156e2acc76f8ebf1a5a42747fa8d471bae37646ed92132156014c8b99273235a03c488d50ab8fe20f9477987fd173a42aa90fcfc5241633bc7719241237e1fc49228321192a39946f1832919163edc42f8ef50b16201c2e5902714b6355489a89751f3e38f43ae8abd18ea1d4c3a88b1f23b22aac80091fd1f56457470a8fc1090a11ec1f28f7f1aca1c2c4d48ef3243e35fc75587fb16e239148158d511aee35f47cb8e43171228647268a351462483c5278fff1caa48348428ab9156e3bbc75f9011233e407c7738edf213a499c6c68edd0fe649b472f8a271b2d363640387f10b9634740d98f6b0bc245cc6c687fc9b2f26a4677902714b6309c58f8aab1a3a3b7484187f31faa44a45ce8eea9cbf1fa4385885f19de3bd42c58ee30fe2172c813875d1a3a482c27884e9027a397c76e90831ea21ff43d590e71ed243e687c90ad8c8238a48568642a4cf3bd423d89a91f8233bc2c58329100e45741908c951cca378c6458fb710be309c63a87511dc62c7c5558d1d241603b407780f1144e46647758b9f173a499c7ea8f64a37f3f1463a92410ea61d446778e651bc6201c4ba8ee3163e3bd42c591d91556400468e81b3241633cc3f4836f19ba46fc6138f9f1aaa1d742e5832110be0ca471e9135204e32546458a5b1f6e365c030806f229a3ddc84d86830ce61dd43fd8b71197248b42568f95196e3e447e08477090a11ec4d48e451f2e286451a920f1ffe483455c91391ed613b48b98d01144e1ff45ce87f315ce28bc87b91292012293c524902b203e395472b8e43210a48547268ab71566428c809923f1a22401c7fa90251dce375c6a38edf1bb6376484e8b6924262dfc5b28e3b1b92434480d8db11dcb465c7725139a29a33bc77a858b1dc6201c2e5902714b61d746aa8f9f184e34748ec8cf30fd21d4c3a88b1f15563b7484187f315ce1eb43d087ab21ee) (q (ReplayFast.packedGroup 6 0x6cc6778f331cde11ec92e87fc9cbb34749058fbb010e39746b78e751f053af62638ebc9f3346347cc8d6f008e3e0a7f3c7e906de289c78c91e716e21fec4018f1d09e63f9c33c84bd1f2a490c6f28cb6a1271a947c050ff9a3a3f5c2c685310e123c54835923b100a46fc0d98cef21fe424c3c3874f05a20b5c8b990590ffa044430f905ea1b320147eb85a70b1a41ac8df8d1d036633bc7378f330f161ff486c8e8500a63caa776c6791cb937967298d471bb2484c5b28dc916f6406c5cb8e0f1bca2ddc6888b5f1dda46348cb915a9ffb11ec7fe506b83ae3f5a8fec67f23f93f5e19787f4a2c329247d88a41147e458472651a396fe468c5b851bfa37e0ca44014e9b9d3636047eb906aa37f0c5c8df52419f82035c84051bfa37e1fac9208ea300c63bd42c591d91a3a33bc403927d1f8a03648e587f10eba3cfc27184ef20ee44bc1908329100a41d43a98fe51ad6411c6d8807500fe1e246b78eab21aa380279fc8071a3a47649208fc523961fc43ae91bf0fd603640d98ef524fa3a8c031858b19de0cbc190885f0652420479f8e1f100a34548f487530b4e409c3d087ab0ffa1fcc9368f111d561fa46978d5106e612343fd84930922090c85c90b1235e41d438484e71c16190489085f91e8946be3f587fb0486359c34551e980a647a28e5ccf323953f1677a91bf0fd6201c93e92410b163f1427184ef235e1d74764912f05da384c74a83211009335e82391db19ad3b260bf87eaa35f46fc3f5817f0fe13f167e287fd23b23bd48df87eb100e49f42c58cef235e1fc43ae8ec90ea21d4c3568fe30fe6075c8408f3f1c3e409c7e0848b08f21e843d5926d23723aac3f491f10db23da2764c3211009476e3f5823d23b546be8df817f0fd53f1668e81b323b23bd48df87eb100e49f4920858b19de014c7e282b3235e3dac29284e309de37dc8298e490fd203c407483731d9205fc3f8875d225e3a5417690749d931fec402825f1d9239f46818db32226446c0bf87f0a35f3bd48df87eb100e49f492080630b1633bc8d788050ea63a4c3f8875d23ea1e848dc8eab09ce075c84086d7031e41d28fac1d71d993a4e8df817f0fd546be68e8cef064646ba93ec5cb24f93f1640391bf1dea162c67785311f8a1fc42e5875d1d2620143a8875323ea1e847889131237147d60eb8ecc9fc7201c0eb8edc9d271fac0318d1d19de075c8d74fc5a37e05fc3f55241862e49043f88d55226a34748ec91bf0fd6062c5138a33241e2af403189771dea162c0d98aab19de39944038de30b961d747e287510ea63a4c61380d91fc63dac292853114b631d47ff832f06420ca49068b1f192a322c55c8fb71dde47d40b4917320663b8c8b887fd173a41b46ff92071ee2131c89e8fd31f2a290483f8cb7149a39548cf8ee71dbe42b40248d691b424152856ccef100e1d742e58f711d56354426e852514b614bc2918d550b16482c3f490e7215a348478585e1229547d69208abd15561fc46aa91351a3a47648df87eb0316289c519920f1dea3f8c2928a5b1ffe483455c8eef19de39946f18e930a620ca46458321192a3edc1978b1f18ea14bc2918f6b01b2309c7e287530ea2201c3ae85cb12ee162c9058f5901de03c407491992352293465b8e55233e3b9c76f91f51f3a1c043858f2f09ca1fec83b912f04863bcc80287fd173a439c7858d450bc23a4481187872295401642f88071a3a33bc86690051c1a3a928face931dea3f8c298832f163e2aac9208abd0fe2355489a8d1d23b246fc3f5818b144e28cc907852514b63ffc9068ab91dde3f143a880f12332293472a919f1dce3b7c6778e651bc60ca46458321192a3edc63a8807235232dc07787e91eb2217c297852301b2309c3a9875d0b96018c4bb858b2416362c83a8e971fca1e1c89e8da31ee2359c6a88fd323ea439c77d8b9d215a3c2c2f08d2f1eca361435291589e172c7c2e590891e66170c3f98ae7135243dc85f50ad982a3bcc36890ac9df734740778f590366482c02990cd04ae1fec77d8f0aa3eb34740778f5910be0cbc0d98cef24161ff402990cd0566095c3fd8f0b230a380479685c304d247d4844907d228e3e1a7f1d1bf0fd63a4c06c8fc50ea249043f888070eba3bd42e58d1d23b2062c031858b036633bc7f18169206645c40eb906d1bfe3aac7b88edd204e42047668f3f098e36a489e8d2f1aa23c043f987ad1ec6217c93587fd0fd23da468b848d1b0a124c1c290b91f1a19027f1c7eb01b21d44403875d0b96162c68e8cef1eb203bc7f184f309f60cbc3f4870b1c6a3a5c8408ecd1e7e1fec3c38da9227a368c3d68fd51ee23da46978d511a2e123470286409d273f143a992410fe2201c3ae8ef50b9646fc3f580630b16476468e81b319de482c74987090e161fec74c8f6b0a4a3cbc27584e5206644bc8dc81691f9a491c3c380ef01e203a43f98e0d1d2249cc6a291a49d333a4c38587fb0e123e747e287530ea249043f888070eba3bd42e58d1d23b246fc3f5818b00c6162c0d98cef1d3205a4819917103ae37fc7558edd204e420479f8da9227a1fcc7e086d50db23de49344e998fe2201c2e58cef0b1634749058f5901de03c407484fb1d2e1e1c6d1911b1d3237448738d211a4e43926e8cd1d19de1ff480281db0db64202749cfc50ea61d4492087f1100e1d7477a85cb237e) (ReplayFast.packedGroup 6 0x19e47a5909b1e3e3474677906b062e201c79987f322522b9c0be83212476296c64a8c8b1cca378c7db91bf1e3231d48f38b710ff6289c4ba8851163e3f5c0d98aab1e8e172c2e885cf157e333c7ac80f101d2057c8848cb721e63e14673908f1f5a02847b391151b5e489e8cd9227235639d288ac7e9208a426c78f8255222a40f43fe81e521ce341c7c38d211a1e0e246d8880b0d4a475436390629b5f36bc8c69178a44f03a40788a11141e466c0818707244e3dac78a50f3864232540c08c8b19de399418b8de31f6e31d468e80e901e2442465b815f1eb22afc3f9912915ce41ac0be88032476296c8df9097100e3c6442f8c2723ce2dc43fd8a2702fe25d44288b1f1fae2aac08a811d021e39e48f6829921e636cc16c91790b86331c67a825521163c1c6ef4ccf9fae3d1c67987e90302200c0bf920b212e38b482286791e96426c78f8cef20d60c5c4038f3310be0c8463a91bf02fa479c3fd88511a3a06cc8778ccf00a6011c3fe91ab19f633ac15682e1053633c47dd8f051cce32c401b803b214e42a487d8ce71f5a3d9c71250fb808e1fcc93c8807020e045c16c90fb21fa034c04b8dbd0f7e3cc41328e2499f734740298b9d0ffa011c8358b1f15ce2aac800817d0302200c190923b14b61fcc8948dfb1ffe483455c9009203e33bc84b91bf23ce2dc47eb8317100e172c55f8eef200e3b9c76f909d10a23d1c93c90f7192a322c7328de31f6e217c6138a2702fe25d40d991a9233632dc89a8a33149a39548428ab71d7e3fd46eb8ddb16d22dfc7298cfb1cf2423c05a89a91dee28bc5248e57242a2acc6968d471bb2484c5b28dd512b648bc1f390d11de638ea67dcabf22522dc43fd829921e645e466d8e6719f633dc67e908b01063e9409d8dbe999f34740d990ef19de425c8358f4b062e201c79987f310a23f5c7a392790b960604401817f241638b4822867921363c7c573817d064248ec52d8c95191639946f18fb710be31d48df91e70ff6289c4ba8b1f15563dec8b6810718d632dc6678ce9055a0a6c67890531e0a399c7b58cbd19623d3476b4ccf820e043c55f912916e21fec73c91ed053243cc8bc8ccf19a6336466d92631cce33ec67e908b07ce020c9048fa50b8643d28bccdfb1ffe483455c8eef200e3b9c76f8b6716fe44d45198a4d1caa421455b8ebf1fea375c6ed8b6316f62e5c8009009203e42747298c272486370c8e48e0f1f2e2ddc50c917916bd33ce0c0880302fe482c84b8e2d208a19e484d8f1f19de41ac18b88071e661fcc190923b10be46fc8f387fb10a23f5c68e81b301de01246798fef1ef6041c66e8299196a07cc75690890b8640ec04b809921ea3e92756cf470b963ab266ecd1d01de06cc0248f7b020e3fbc42f87fb20d63f5c6778e79055a0a6c6788df71fee32d47828ed7197a00947a6c5c320763d3404b81ed10113ab63fd8299196a33ec67e908b1f76020c66d8fa500523c12716d06b163e33bc84b8f4b062e201c7998ae7155640040be818110060c8491d8a5b1a3a1fcc8948dfb1ffe483455c9009203e32546458e651bc63edc63a8c27237e479c5b887fb144e05fc4ba8fd70366482c720836f23961ff43f4815f009200bc81b8f7b22da336c0f381e9021e39e463591ed21e632dc89a8e2d1466293472a9085156e404c8038ee71dbe2d9c5bf8e531d5a490c6e191c91f2e28645178a491cae485455990151fea375c6ed8b6316f62e5c7078b7716be484c6ec8d471a5a2afc2e5875d210213bc7924ead8cf23ab27a5c18119de425c8df91e70ff6200c0bf885120d63f5c68e81b324163d2c8e8867f19ba3e74839903909de0dbc2b08fbd2102496c3f4889501de0124679802f0fe640dc8e18cdb03ce3eec845832124763dec73c8cfd04f209dc83d51ff895a0cf48734fe99e4a35fc3c486a509d63aac7c090e71aa23fa48114ea9900a02f42e186b51d52414a725cde91466293472a9085156e3afc81588051c86392c8ff8eeb1c9a3fec8c791970f0e1ca48498db0a1a743448694ddd96d22dfc5b28b7b172e398c6ee90209f6b1fa41b788071e3e3ed41f28ef2a4c71ff402982b324c5377e1f392090ff936ce8358b1f15ce2aac8008a5b1a3a1fcc8948dfb1ffe483455c9009203e3bbc8038ee71dbe427487b90c10366482c4d48db323d2377c3fe90f11de536ce8358b1f15ce2aac52d8d1d0fe644a46fd8fff241a2ae477790071dce3b7c89a8a33149a39548428ab71d7e3fd46eb8ddb16d22dfc87b90c11c8a3e5c50c8a2f1492395c90a8ab31a5a351c6ec921316ca2dec5cb90012012407c84e8e53028e06cc06e80d304e230548d08e0f12b62ddc0428b5f16ae2d5487981f1244e36cc02180ab1012070c86b4ddf8fd2200c8df8d1d036647a48db87fd2356466a718c7e906de20147eb88030b1a46fc68e81b319de482c7e0847b0bc247a43fe8eed21ce46ac66092090f0e0cf48674fb59006201c3ae8f250fd20dbc4ba8f1f1f6a0fa47bf83ef1c62377c8c58d7f0676414474851b7a0d62c7c55591351466293472a9085156e3afc7fa8dd71bb6483c7ff920d1572404c8038ee71dbe1fa440191bf1a3a06cc677920b135247a472287fd173a3e5c87391ab143228bc5248e57242a2acc6968d471bb2484c71d90c321a246dc8674dc3982a370c60b4e6f900a41ac7eb91bf1a3a)))) (q (q (ReplayFast.packedGroup 6 0x3b9c76f8b9d0ffa36d48e78fbf1de63b9480d5037a0d62c7c84b8fd71e96121c1908317100e39bc5738aab2002424452d8d1d0fe644a46fd8fff241a2ae4804901f030233bc8df817d23ce2dc4513847b135243dc8608e451f2e37a45198a4d1caa421455b9013200e3b9c76f909d02fe25d477b8a2f1492395c90a8ab3202a3fd46eb8ddb16d22dfc72988051fd631d40d9925d0ffa39946f18c8b192a3edc78c8c271f82200c9058d2d1a8e37649098b65206e3d6407780f101d2057c3f4910923963bb48d59227196e432c8db895b21e6257281bc18119de425c8df817d23ce2dc48358b1f1fae3d2c2438321062e201c7378ae71556424452d8d1d0fe644a46fd8fff241a2ae4513847b135243dc8608e451f2e37a45198a4d1caa421455b9013200e3b9c76f817f12ea3bdc5178a491cae485455990151fea375c6ed8b6916fe34b46a38dd924262d945bd8b972002402480f909d1ca620147f58c75036649745ce87fd1cca378c6458c951f6e3c646138fc10ff6200c90590ef206e3c843f48eed235648bc86582e11b86377486190d1219e47fc6d850cb900646a48cd8dd5196d48be3fe895d245e43448654f219a3a06cc7f780491ee63dec8b68f2104de041c63580970132305465b8f99220940de7eb8f4b090e0c844029091212e0c5c4038e6f0fe63fac63a8d1d22522b9c6778e651bc606046458c951f6e296c23d8fc1237e05f48f38b710ff6289c0bf897520d62c7c0d98aab2416109c1b78f1d0fd2139c024802f1ee628448b68f21206e3b64127825518d602640f48f231b5e32da7a5cf4b00c201bc0c0880302fa425c7f0867f229a05fc905806b0fd20dbc78f86792486309c339815d19de46fc8f38b71144e322c4ba906b163e3f5c55590011a3a06cc73283170642201c6f18805192a48ec7998fb714b61fcc57390f7225247247f58dfb1f2e31d47ff8de9241a28cc55c8a4d2012395480f9085156e404c8038ee71dbe4274754908121123dac291852f0b8645cc4d487fd173a46ac8698e4b157e45a47bf875d07d23fa2754d06b163e33bc84b8181100605f47a58fe10cfe0c844028317100e3ccc5738aab200248ec52d8d1d0fe644a46fd8fff241a2ae4804901f237e479c5b88a2702fe25d40378679248647247cb8de91466293472a9085156e404c8038ee71dbe42747f58c7521ee32546458e651bc63edc030914d241601ac3f4836f1e3e309c339815d02c61fec7eb85cf0ab62afc7548ed722c2170c6e682ad053644644d48ee10ffa2e7472585f92186434c86783891a713aa60bf920b212e05f47a5806b0fd20dbc78f855b157e3f5c0c088031fc219fc18b88070b9e41ac58f8cef064220147998ae71556400491d8a5b1a3a1fcc8948dfb1ffe483455c9009203e46fc8f38b71144e25d40378679248647247cb8de91466293472a9085156e404c8038ee71dbe42747f58c7521ee32546458e651bc63edc030914d184e19cc0ae81b31ed614bc8b987fd173a46ac75490d31352392a8b0c18119de425c8df817d23ce2dc48358b1f10063d2c7f0867f0642201418b88071e662b9c555923b14b634743f991291bf63ffc9068ab9144e05fc4ba806f0cf2490c8e48f971bd228cc5268e55210a2adc80990071dce3b7c75f8ff51bae376c5b48b7f2002402480f909d1fd631d487b902b192a01848a68c2700d61fa41b78fd71dae170c4d48ef71c8628bc8b08e57242a2acc6968ced2342466c25e870709e533b66458e651bc63edc403880319da32dc8f691a90e0e3f9a7a5cf4b064220127a5c1811006425c8358fd71a3a06cc6778f4b0a621c2476b8f150b7e169c87787f306063fae67791bf212e0604401817d0e123c9468e8fd70a623c540d982d105ae0c5c7f58ff722e6201c3f487fd0eb2470487f8ea11b693d2e7a58c27030233bc84b91bf02fa479c5b887fb144e322c401817f12ea41ac58f8fd71556400468e8e65241631d418b8321100e378c64a923b1e663c647db8a5b0fe62b9c87b9129218237ec7ff920d1572402480f8e2d1e3e411433c8cf30fd2333c84090891ed6148c29785c31352391477b8f97145e37a45248a331cae293490a8e551566421455b9013202a401c7fa8ee71bae3b7c6ed909d16d22dfc8748f5901e203a48848cb7244e36cc55f8f9b1f69489e07881b3244d43a60c08cef212e46fc0be91e716e241ac58f8f4b062e201c7998ae71556200c190923b14b634743f991291bf63ffc9068ab9144e43dc8608fd7199e42242e189a91c8a3e5c6f48a33149a39548428ab72026401c7738edf02fe25d477b8a2f1492395c90a8ab3202a3fd46eb8ddb16d22dfc8009009203e4274840852f0a463dac67987e9241638b482286791e3e32546458e651bc63edc63a8c27036643bc8b987fd2356434c8658abf1f3635547bf875d07d23ed43c48f251afe3aac65b84eb1aa243a47ca50cb973a2c7c8008dfb1ffe483455c9009203e43047228f971bd228cc5268e55210a2adc80990071dce3b7c84e90151fea375c6ed8c271a5a351c6ec921321960b849218dc31bb9432e5b28b9d163e40046fd8fff241a2ae4804901f218239147cb8de91466293472a9085156e404c8038ee71dbe42745b48b7f1ca6200c8d4919b196e3754865895b21e70f9c7794ccf99e61fa40c0880302fe482c84b8e2d208a) (q (ReplayFast.packedGroup 6 0x13ac91090e702fe2014356924d20da351481152719d6249c43f55155a2aa3f5c2c58805206e41ac67792410b9642047eb858b1d621fac8df8cef02fe063c8a752419d621fac0bf87f0a2ab3f5c2c588050b4e1fcc2e185bf206e3ac43f5806320d646fc68e81b319de0c4c43a830706163dd48aa91690b961d746c3924121023c9434091810dae3e743838f171fde49343d287d1226e366c08a8e031f5944de74f87fb036644dc3f987eb00c649cc3fe8729204635e48a18e031d2e43ac10f92791e623eb475d91db012e027c083811b208e3e0c65988089fdf05fc3f54f1799de46fc7eb858b062640dc68e8eb10fd620142d38f750b860c2c8aa875d1e4a1c1c7ce8d8720d6172c84086d700c606cc92091810d0245a43fd83071e2e21d43f985bf02fe49343d287d11fde366c16a90cf1c063a5c84690eb02d23aec04f91db23a63c127f7ce9f03661fcc7f787eb00c649cc3fe87292046414c82c8d791c063a5c8758047020e085c7988ebb012e45d4823524d900a49347c08e2f225540de18b8806a23b17142d38e1ea2ab05fc3f8518d8ff62dc48c691549adf35bc88e4eb19d620c844024eb199de3f5c8358eb10fe215d481b87f30b8a169c8418f6b06520c5c1908803100e43640ae8e6ea06f0c8440290370652200a81bcfd71d621fc481b85cb0aea46fc68e8cef24161d747cf8fc1090e11ec19483170642217c8da8f191b0e45a479287fb0cf2109c20887071aca439487590771d563a4426f8d9d1cee3e047ea8ed91aee1ff47b98db11a4e439a7cfc2ed20d62c7c5558d1d225237ec6778fd71d621fc481b85cb0aea409c52d8fff241a2ae48008abd1dde404480f8f3315ce401c7738edf1aaa44d487b90c12132170c4d48e451f2e286451a8a4d1caa421455b8ebf1fea375c6ed8b69201642042988c751ed61d747cf91bf1cca322c8da8f191fda361c8b48f2516e2309c33c870709e2139418b83211aca289c89790771bc632547558a2f1de636c420c8fb71aee35f44ba8f81171240ac74f8eb71c8637dc5ce8e4d1dd540de18b88069d633ac43f98eb115ce40dc0308fd71e96121c037914d00d61fa468e817d02c6472c0ae8cef1cca0c5c6f1818119160c8464a8fb72122296c402880710be11ec4d48c271f82425c8df91e716e21fec513880302fe25d48358b1f155640040d9920b21ee44a47f590c11dee37ec63a8e45145e3ffc7cb8a49241a37a472b8ab9146648545268ab31caa421455b9013202a4044806901f1dce3b7c84e8e4b1fea2afc6eb8f9b1b0e35548b485cb0eba376c815909b0cf210447928e430e0e39348518d11204a351c6ec92131f56014c78490cd1ed6368c75e90ce9f571fa43fe8b9d239e12b426390e71a8a15ba758d03702ba0c844028317100e0604401909720d63b747b590d89c9706046779097237e05f48f38b7120d62c7c5558f4b1fae424452d8d1d225237ec7ff920d1572289c23d89a921ee43047228f971bd228cc5268e55210a2adc809817f12ea3bdc5178a491cae48545599015201a3b9c76f8d2d201e375c6ed8b6916fe4004808901f213a121c19088051fd631d481b806100de453403587e902c6472c0ae8c95062e309c7e087fb100606cc9058ae71a8e37649098e4b0cf23bb47588fab0ffa397402982b304ae3c244ad911920923dac0a18ced012e4642725d06b163e2aac7a58fd72122296c68e912902fa289c0bf897508f626a487b8ef7145e292472b9215156634b45738d471bb2484c8608e451f2e37a45198a4d1caa421455b9015201e375c6ed8dfb1ffe483455c90012026404480f818119de425c8df91e716e240347738edf213a121c19088051fd631d481b806100de453403587e902c6472c0ae8e65062e378c6458c951f6e201c78c8c271f821fec40181b32486392c02982b304ae3c248b6904902860b4c63580972232464465b4e4b96ca2b9c8358b1f1556296c6fd8fff241a2ae480090c11c8a3e5c6f48a33149a39548428ab72026404480f909d16d22dfc72987e9100a200c8df8d1d036633bc90587fd173a46ac7258e392196430c156829b1dc2433c82984ad220540de6778e651fae3d2c24383171bc606046458321192a3edc8488a5b100a201c23d89a9184e3f0484b91bf02fa479c5b887fb144e05fc4ba906b163e2aac8008d1d1cde1fcc57390f722523fac8608ef71bf631d47228a2f1ffe3e5c524920d1bd2395c55c8a33242a40245268ab3203e39548428ab7202640548038ff51dce375c76f8ddb213a2da45bf8e53206e2afc7cd8d552056390c72690a31a2240946a38dd924262d945bd8b971cc603bc7904e63830233bc84b91bf02fa479c5b8906b163e3f5c7a5848706420c5c4038e6f15ce2aac8488a5b1a3a1fcc8948dfb1ffe483455c8a2708f626a487b90c11c8a3e5c6f48a33149a39548428ab72026401c7738edf02fe25d477b8a2f1492395c90a8ab3202a3fd46eb8ddb16d22dfc81b8abf1aaa3e6c8158e431c9a428c68890251a8e37649098b6516f62e5c73188030eba3c943838d870cf245a48009009203e427472988051fd631d40d9925d1cca378c6458c951f6e309c7188f951f7e32da718c7e9206e2afc7eb8f4b062e201c190817d030212b47188ebc9f7f2d946fd8fff241a2ae48608e451f2e37a45198a4d1caa421455b9013200e) (ReplayFast.packedGroup 6 0x5fc3f84dcf9a3a48c475883291006160c3aa8317100e33bc2dd8dcf0ff646d40bf87f0a4633ac419488030b061d5418b8807065e482c68e8cef0b761fac8f587fb0366373c2aa9231221e388477687fd02c245ca776ceb11006160c3aa85bb19823bb43c387bd2412386c29e8e90a46333bc68e8e65065e0c5c4038eb10652200c3aa85830fd616ec90592310fe647ac3fd8dcf0aaa40cc0d98f190ffa095c02982b32306390489992630fd2078c0ef8f871be2349c6a292651d22433c7ef8f1b1e2613dc82d8e271ed6148c6848ff10a9a392485a8cc709ad49963f98eb10eaa16ec837816524c93c6675888030b061d5478c85bb19821e243c38eed1b6214f474890cf1c361cdc73087bd1af61fa47a18f729ddb3ac42dd88030eaa33042c18eed0d6219e43f490671bee421a918c1b31d6216ec9188f351dba1ff47e0847b1ed647a40b391729b9f200c3aa84ab097212ec86787e90f0e3a0a6dac7ef03563ac425584b9097639fc3f48db5055a01246e79228a4df018c9374e65865e3ac473288031cd616ec93d8317100d399684b85311cd60cb418a8e649cd739ac6d58eb09cd739ac92a87ef0fe606ac75884b91cd939ae75885bb1cd60ca44018eb10b761f847e7909724aa1fbc905855523f6477429887091e4a13e42ab87f11bce1fa47b98fd71d8a39041939202a3f747ec18b8806a3f714c475885bb23f539b63f480491eb20b4416b9052a4ab3ac42588eb10b7614ac399832910061d542c192551cda436c18e9167100d39b673692550652200c75881cf01be160c3aa90370e6614ac2dd83271e763ce48c391f89e773ac49058f3b1f721552736c1651d61495675885bb0a561ccc19488030eaa1f8492a8e6d1d62160c90590db1d0a1552736ceb10b761f8429590370652200c2c192551e8e3ac440187551f9e1fcc73692590e6634749058f3b0aaa3ee48fc812308a60594820503783663472742c5951d0944760d7911c9d1b200c74692549cd703643f585891cd53b2e3eb8ecaa407480c3fe508582fe1faa7ffc5bd1da9484672c92109ccb3b744034de39bc6399270ac6830e1638528b1c78b0b8e3aaa77fc25700a6032a91cc8050fea16342df92389ccb33bc7324dc1949a483a6f4ca191bd145fe3f8880722fe370429f8efea3671fc48d98db4a3c3256c4ae91e122c53b5e2928ed69cb715dc88e4ee18566077c078829b1dc1421e8438e1e9d731fd42df85251d7134d674f82b31a6a1ff2907d20f1cb537ee6fd8ffe9bd337a451a520d9bd228ca89ad1351465396e72d920c9fff3ffc9064e559caa42126f5c6af1bd5433e86788029fe31ce47f85229a4521fba760cec11009493e23d924ea23b44743fa4ffd9ffa1fd28fed1fd0fd547a68f487ec9da33b443fa4fd782fe1faa69acd35100943de7ac84c2a37f08843204eed87863bb268ccd190fd5437615690dc9e7733bc79d5203a4062012758ceb10fd646fc0c78802a407170c90151bfa37e43dc3f88fd70aee40dc3848fdf99de0ca418b8fdea1ef3ac40bf87eaa407201435a9202a06f0c8481b90f71c8a0ca467788051fae1fc42e5906b0ae6409c75887eb24a6422476591bf100646d46c3875d1fca3c9427784e509d641b418b8e771d2214fc6a2904d24421fca826cfd7237e33bc905845708a6419c8268df79d3e37da910ceb10fd6018c68e81b3241647a491091a49c8b3ac40bf87eaa1ef40dc64a880518ea3ac43f5806312ee41ac58f8fd7237e2aac8008d1d036633bc73285bf0b4e170c52d87f315ce26a487b9129218237ec7228fff1f2e48346f48ab92012407c8aa8c2706520c5c42f80d923d2200c6458de30ffa162c7db8fa901da03bc07880e9144e1fa48848a33235632dc5268e55210a2adc80990071dce3b7c77187f1157a35543ae91b51d7e28647928b711fea28bc7ce909d1bae29246ed8e5716d248545bf8ab31ca634b46a38dd924262d946ea895b12ba45ec8f091a700fe3a746b78125024e371c16c8db10f12446a771ceb102fe1faa7d4d1550652322c64a8cef1cca0c5c6f18fb71fae200c2c58d1d03663ac43f5806301b220142e191e9173a1ff4613906b163e169c5738aab200216fc52d87f3225237ec7ff920d1572402480f89a921ee43047228f971bd240dc63a8977237e482c0bf87f1157a35542e5875d236a45a46c38eef14323c943fd8b711fca401c51a87071f5248847738a4d144e3b7c72a8a2f213a42145248ab71cae3afc90a8ff51566375c6968ddb1a8e2da46ec8b7f2426394c5b28ee302d2336c75d8dd509de13942758cb721ce41b46a28f949dc71c1c3f8875d0b96162c40290331dc645c4701906d1d5636246ce84df09ce473c7c090e7182a356469090d49d772c7c4d490f7218239147cb8de91aaa286451a8a4d1caa421455b8ebf1fea375c6ed8a2f1492395c90a8ab31a5a351c6ec921316ca200c3ae8f250e0e336c6ea8cb71f2a46a42638ebb19e2382a66dc0d900c6256c4ae91e1012601fc7058cdb1add45568aa8329100545564028fd7206e45542ec9271249a3ac43f58fd7237e33bc0bf818f0eba162c6c38f251d2a1394897524d9d621fac0bf87f0a4e33f5c8aa85d91ed6162c40285a70fe6170c2df90371d621fac03191bf19de482c18988751eea1fec93987fd24e21d748b48d871e4a1a0438384ef09ca))) (q (ReplayFast.packedGroup 6 0x1fa470383bb20953c9e75887ed0b860c844024ffd8b8e3ff2799d097036a214c0d388051e661fca8b2c5250fde200c18b88070fb63a243f58eb10fda11ec84b91650d063c9c7868e151c0e0eec3f4904b0fe145968b287f11c7a05ec58f5165862e201c4018eb10fda45942e18321100945963f587db1d621fb423d81d7213138f63fd8e3d0a62425c7448317100e08743f588030fb6459429287ef1ed6289c6f18eb10fda11ec3f88abf10a205ec78e909b0cf20c8440285c31e6642243f98f4719f23a7c15987fd1f5e3bf47b391f3227e3c0a67cc7fb0fde1fb43f58cf91cf603c414d911921ba444267cc7f10ff61fb43f5829905b233e467b8cf5211641ec7338cb524621fa41dc90ed1e3e1ff40ee8fba9cf71fbc3f58e7b1cf23d640778fd90fd237f41b7904e9e3b0c8429287ef0ff614c440187eb1d621fb423d8e3f0fd2437407787db1e3a41d48b28c7514b63dac4d389751916201464a85c31e66385c3a987511f6e42245738aab21de46648cd91a90f7a381c0388cb7207235849218dc31bfa34d46134e3d90060c5c40387db0fd63ac43f6847b030a05f43f890990b860c8440251f3876247ca7ffc1a702d134d669a90529d13075c67790971d123ffc3f74e8990060c8440287df1d621fb42e18e890fe21fac23d832f21320c5c4034dc39b8638f2744c15f02b6425c0bd8e8919de3ac43f685a523b21fac23d88031ffa479c7ff8ed50b8e1fec7b58eb506063f1c78e90731f4613bc6ba9045077a360a7e3ceb10fda16943f5847b0ce619e47e38d831e0644343fe8dfd1e113ad6403830f10093a260bd87eb1d621fb423d90971d1233bc84485c306422012744c17b02be056c0b18153212e3d1c3f991d90fd63ac43f6847b10063a2475a85c30fbe3b1476b91e71ed61fec1818fa30ce619e46c18f1f06de48c43f491251d061ff470e91411e05360e1dc83b10fd236c474186a71b06419c7ee8f2a9f473c742778fa29d6b0c844024e899d123ad419088049d6b47643f58eb10fda11ec40185c30fbe3b1476b8eb51ed6102c33986791ca20c846fe90531e123a7c8f14e899e8e1fcc8ec87eb1d621fb423d88031d1235d490685c30fbe3b148f38f6b0ff60c848a28e1d0f7a41744358806a28b1fb47418f570fd21a9c359914522a63942906c32110093ffe75887ed0fd614947ff4e3d9c7a497c9068a4d1caa2adc75f8ff5247a28645178a49246a2acc6968d4724562d946fd8ab91dde401c72c90012012407c5b4900b2346394c8c68dc91e6e46727d7ce9f055e3eba827c7ed0fd61fa41dc904f1e523c7c8228d631ad6347a876c7ed0d6a43b2888c7fd0fd21ad43f6838f22214306860925f1bd2370455c8abd1dde293472a8ab71d7e403472c87f1173a1ff4292852f0a461fbc85f81a715c941f63f98fc71b621e4c83e52379a3a1fb42c48ec4a3472da48d1511f9d621fd2908d01f242148c61b7802f0fd13ac668e83211009347684b8d1d1d6248c488f8329246e482c40187550b7644047b587e3221e3d0488e813f023249bc70f8ed11f9605547d6520ba46e48c43f18eb10b7644048878f6b0652200c3aa911f0fde04fc09e920b1d4e396c40387f300c645a418781ab230241bc7698e8d0aaa14dc74852378fe205fc88f51019d62440419488030eaa482c2dd92370aaa14d43f98537223e399403191851a3a014c91887e31eea45a42928d3b0ff6457c6f58eb320ce097c82052379a3a06cc75885bb24620ca44018755246e39fa732d1851a3a014c75885bb1cca48c419488030eaa48dc90591010fc606cc8b98fd91eea39fc07880e90ff6155429a85390fe639e493982bd2236201c6c387890cea3db288ec1a9223946168808eb10652200c3aa92310fc616ec3fe91851c663abc7fb920b061e155440385391b0e1e24895511da23a1fca7fbceb1096246163fe87ef230a1fcc0d58eb10b7648c419488030eaa48dc73f87e3220245a4356920b0aaa14dc7fb90230fd2398467051859d6216ec19488030eaa1fbc8808535241646142aa4e618652200c7308eb10eaa16ec2aa911f24621f8c18788071c423d7486751018fe205fc88f51859d6216ec918832910061d5491b81b31cfd410688f8eb10b76018c918904109021abc1c683c908d206a48c24f5d8f0e3d727e5cf671f963d5a91bce9f05660abc91b511fa4621fac75885bb223e3dac0ea9100a23f447c91887eb0fc6075c75c511fa23e48c43f584871d6248943f185bb063e0c8c4018e690eaa47f427791d0a23f447c91887eb090e3ac491285bb239a200c8e891fd09de0cbc88051cda4623ac43f59225090e47343fd87e30b760cac1898e692112201c2e387f31b6a155490087e91ce20dbc33b86711a32348c760511f9d621d5419488029b6b1fbc0d58eb11eb236d473f91730f0e3a7c88f51cd8fd619f48e6523186423ac41948803062e201c19785bb2462149491c8ecb0fd605fc3f852319d620ca418b8807065e217c9058d1d19de48c406c80630366373c66087fd04ae014c1598eff207e3cb465d91eb0ff6090c0ee827d19ca3314665924f208e058489d917319923dea927c0630366014c75885bb249e49440bf87f0a3d73ac4401875523d646d484287f099833ac440187550b76160c2aa80d919821e1c71090cf0e6e39848338d7b0fd21ad47b94e218a6e) (q (ReplayFast.packedGroup 5 0x36ac5558a271aaa44d44d39099232a497c50c8a2f149e483c55c8eef0a4a296c72a8ab71d7e403472c853118ea1fbc29185dd1ed64004808901f184e22347e08977105e322c792907523b21d4c3a88f61056645447558d671f12355c6e586a71afa1b2c6c08ef3171238044c7832104a632547b291e11f6e36748158e971bfe3a1c83b90331f6248d45598d2d201e486491e922b16d2468c5b2900b1ca62e547848159034e1fcc83e917f236631ac6c98cb716ae48745af8b9f16fa0834707905716ee39cc7708b6e9e131fbc78481690fd2362c1b98ea319ae1fea7c4c7f1100e1d747558f891aa21fbc446847f08ea44846d884cf1b0a3a5c7e991271b3a36a469281a706423c247b287e908a236e28a8d1510fe13d868eb88031d1205fc3f88317100e1d7476685e3212e3c943a8875323b241d40c585250fde177475887ed111a11fc23a8dab1f82426441787fd1ec241a41c787e901de3ebc3c591711ffe1fca7d7c38f0fd20e1c3f888070eba14943f785231f123ebc7558d511bf2431c6c281b520ee448477e8d0507fe34343158df520693d863fe91d710063a240bf87f1062e201c3ae8ecd0bc6425c79287510ea6476483a818b1d621fb42408ef91bc614c463a85250fde17745138d55134e42648ca925f143228bc613888d08fe11d46d58aab1f8225dc0c38b1f105e322c7b08e971bfe44bc83b90331de635ac6d88d7f0f1243446a68eab1d3643544c78e0110d232547db91af0c0618045b78d8b09ee05a469981a720fa471c29287ef034e1fcc5ce8abd0fe2355489a8a4f241e2ae47778a5b1caa2adc75f900d200240449088e87218240ac51f895b0a160ffc6a551afa35e46fc85c868e9ec31ad44038d9d0f0e0c847b250698fda1ff435a87f1100e1d748348d9d1ec141a63f687fd0d6a201c3f787f11d2e37fc8979077206635ac6d887891d563a6c6be906920ca49d43f4909501de37cc1ed8169216e42cc0d38e2b0fe617fc29f90f709ed475e19088049d9b3a240c3817f0fe23ac43f6888d212e200c7668317100d3be677c8802a42f1fcc5739129242d36ae75887ed111a3a240bf90971b560c5c3f88803100e1f6c3ae85cb23ae3c9474883211ced42667448187213211ec88f87eca1333ac467783211d1205fc3f881870fda20142e19099062e201a784c0ef009e3c22744c803062e201c74487eb0fb6075c91b832110093a264018317100e1f6c74487eb1d621fb423d90971ed6149429887ef1e6645942778f2703ae1c2c3fd87ef0fb61fac75887ed08f63ff43f9909921121fc47a38f53043a0c844028e3f213619e43ba91e519f138fe3f58e3f208a) (ReplayFast.packedGroup 4 0x19787f5065233bc744817f0fe242642e58317100d426684c8e89030e425c8448d1d0642201268ecd1d0b861fb284cd0991d1205fc3f8882f212e200c7e08eb11b561fb4240888d1d9a3dac2f185dd0a4a14c43f78317100e1d7477c91d71e4a3e74380870b0e0e38d427284eb09de1fec897906d20ee40cc6a98d551b0e35ac6d88d591aba356c190906720de452474f8e910fe60b646a281a71be23d540778df5196a041c086905300f601dc66680451011355640190971d1220bc0bf818b1f8236ac75887ed090222347668f6b0bc6177429885250fde0c5c3f888070eba3be48eb8f251f3a1c043838e3509ca44bc83690331aa6061c58f8abd1556289c6aa9135134e42648ca925f143228bc527920f15723bbc52d8e55156e3afc8068e592002404480f870b16e2427483b87fb1bc631d46138977191647643a98ef3217a44846d8916b1b46458c7558d731bea3a443f98ae70f462d5c8c581a722523fd464a8b671bde05a4524923d1f6e2dfc74380f1246a2d8c90b91a9156632dc696921b1b91354e3f888070eba354c6bf86a70f123aac86a8e0110d23d947ab8e9f1b3a476416c91b31b8a1fcc0788ffe9e4b475c84b8e8903163ac43f684811d9a178c401817f0fe20c5c403875d1df2378c0c38b1f157a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000200020002000000000220000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000200020002000000000220000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000200020002000000000220000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 57, 97, 113, 129, 169] 0x2000000000200020002000000000220000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
