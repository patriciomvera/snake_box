import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1c236464859)) (.fork (leaf 0x3105209411021441004) (leaf 0x129822))) (.fork (.fork (leaf 0x18220420821) (leaf 0x9211404805)) (.fork (leaf 0x10f1ab) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xbc5712e0)) (leaf 0x1822f45683d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13a2644a885) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1822e450899)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0xd55a3246)) (leaf 0x1a232462849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3746685d)) (.fork (leaf 0x19a2b44688b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xa213424845)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc958b240)) (leaf 0x1822e450841)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1422644b889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb155b2b4)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1d22a453829) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x12681c)) (leaf 0x3a03c0688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 7 2 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1b634c6589b)) (.fork (leaf 0x13222442809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x420740c815)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17a2744a81d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xc257d23c)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x114195) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16e2a453887) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0xd95ab354)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a626c4a893) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1021f43c875)) (.fork (leaf 0x1722d459835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10d1fb)) (.fork (leaf 0x1c62cc528a3) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xd0599244)) (leaf 0x3883906a0cc19031461044)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11b886)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xc3)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021c430841) (leaf 0xe25bd24e)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 5 2 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 11 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 9 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 32] (by decide)),(inc h 14 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x13222443885) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11e22c0780b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbf57723a)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x16a2744a885) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0xd75a7248)) (leaf 0x19a32c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762dc59833) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1822844c891) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xccd92242)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22844c889) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4c018)) (.fork (leaf 0x1d22e454889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021f43c871) (leaf 0xdfdb836e)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 11 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 8 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(prev h 13 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1c23746a89d)) (.fork (leaf 0x110189) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b454891) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f23dc7a879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xc5d84306)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2644b817) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023e4788e9)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0xdbdb024a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1c2374688a1)) (.fork (leaf 0x1a62cc49883) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1722a44c889)) (.fork (leaf 0x1ea2f45a835) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x128649276))) (.fork (.fork (leaf 0x10a175) (leaf 0xd2d9e33a)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xba56d2d8)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x10113f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286))) (.fork (.fork (leaf 0x12a23444885) (leaf 0xe5dc4250)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 6 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 2 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 0 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 15 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f236464859)) (.fork (leaf 0x14e23c44887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x6a0940a805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11d80a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2644a885) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fa3745e89d)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229442825) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xd65a5246)) (leaf 0x3a06c0c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b446885) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe21a428849)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1422744c821) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xcb58f240)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b22844c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb355f2bc)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x2023f4708c1)) (.fork (leaf 0x1722c454889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021fc38861) (leaf 0xdedb636a)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 10 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(prev h 13 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c23746d89d)) (.fork (leaf 0x1922a44c889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13225c0c817)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x10d1f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13225c49817) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1f23a46c8c9)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ce2a453827) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x104a07) (leaf 0x12589a)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1a625c49883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x13a25446885)) (.fork (leaf 0x1722d44a835) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1141fb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1762744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10915d) (leaf 0xb85692d0)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x73)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14267d284))) (.fork (.fork (leaf 0x14624c42883) (leaf 0xe45c124e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 14 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13224444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15e23c1780f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xc157b2f4)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15229c51887) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9350)) (leaf 0x1181cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1422444788d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ce38c33863)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c230450891) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1e22043886d) (leaf 0xced96242)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb5d642c6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021f430841) (leaf 0xe0dba372)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 11 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 13 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3846e85d)) (.fork (leaf 0x15626c4788b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1021c420831)) (.fork (leaf 0x1822c456831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xc7d8830e)) (leaf 0x1822fc5c841)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e25c43817) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x119802)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0xdcdb224a)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1422744c895)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x15a29451885) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xd45a1246)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1e23bc74871)) (.fork (leaf 0x17626c4981b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xbb56f238)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62b45582b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a25446885) (leaf 0xe75c7250)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 3 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(inc h 15 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23846c859)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3a05406805)) (.fork (leaf 0x1622b4558a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fa3e47a875)) (.fork (leaf 0x11719b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0xd5da4246)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x19231c24847)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1822844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xca58d240)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644b819) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb255d2b8)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f4788e1)) (.fork (leaf 0x15229444829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0xde5b524c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 10 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(inc h 13 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15222442809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212423845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c49887) (leaf 0x131832))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac356)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15229444885)) (.fork (leaf 0x1722d452835) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10f1fb)) (.fork (leaf 0x1c62cc538a3) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xd159b244)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x6604c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10e21441803) (leaf 0xe35bf24e)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 11 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x103103) (leaf 0x1181d9)) (.fork (leaf 0x15226444887) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12223c0880f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xc057923a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1ea394718c5)) (.fork (leaf 0x13a25442815) (leaf 0x130830))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xd7da834e)) (leaf 0x3943a86d0ce19832c6108a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x15e23c4580f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1021fc3085f)) (.fork (leaf 0x16e2cc49833) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c230450899) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xcdd94242)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1b22844c819) (leaf 0x10be10266))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb4d622c2)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x5602c)) (.fork (leaf 0x1d22a444829) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021f438861) (leaf 0xe05b9370)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 1 (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 4 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(prev h 11 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(prev h 13 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c4688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x1822c456891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1f23dc5c879)) (.fork (leaf 0x17e2844f88f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc6d8630a)) (leaf 0x1822fc5e841)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e25c49817) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023fc7c8f7)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1722a4538a5) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0xdc5b124a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a2644a893) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2944a835) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15229451885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x123896)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1b62744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11c888)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762b45582b) (leaf 0x146685286))) (.fork (.fork (leaf 0x12a22442805) (leaf 0xe65c5250)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 84 [83, 82, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 66 [68, 74, 2] (by decide)),(inc h 15 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23644c859)) (.fork (leaf 0x12e23c43883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xb21240c809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd219431825) (leaf 0xbe57523a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1d638c51863)) (.fork (leaf 0x13225442815) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x124818)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1021c430851)) (.fork (leaf 0x1762dc598a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c23045089d) (leaf 0x139842))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x121812)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13225444819) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a884)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x20238460881)) (.fork (leaf 0x1d22c454889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2022043f871) (leaf 0xdf5b736c)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14226410819)) (.fork (leaf 0x1822c4578ad) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xc4581300)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2644b887) (leaf 0x105603404))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fa3b46e8cd)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e29c51887) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0xdb5af24a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c688a1)) (.fork (leaf 0x1a626c49883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a31446885)) (.fork (leaf 0x17a2d452835) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xd259d338)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1762744d88b) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb956b2d4)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x7c078)) (.fork (leaf 0x15a2ac5188b) (leaf 0x143856))) (.fork (.fork (leaf 0x14621441803) (leaf 0x1288a0)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15226444885) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x3205c0a813)) (.fork (leaf 0x1622bc5588f) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11e88c)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0xd8daa352)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x340580a012223044010) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1021e438869)) (.fork (leaf 0x10d1b3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629c528a3) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1e220438851) (leaf 0x122814)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x60040)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1021e438841) (leaf 0x12789e)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 11 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 120] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a23445885) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c22844f89d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x120810)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d2394648a9)) (.fork (leaf 0x1422644b895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb0559232)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc708c1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdd5b324a)) (leaf 0x1c234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2744a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xd4da2246)) (leaf 0x1d2344648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xbbd702de)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0xe7dc8250)) (leaf 0x1f23846c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 0 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23846c899)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11221404805)) (.fork (leaf 0x1131ab) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x10f19b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xbcd722e2)) (leaf 0x1fa3045e89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23645c899)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x15a2a452825) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xd55a3344)) (leaf 0x1d2364648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15a24446885) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xda19426845)) (.fork (leaf 0x16e2d459833) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c23045089f) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xc9d8c240)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a464869)) (.fork (leaf 0x1b22844c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f47c881)) (.fork (leaf 0x1d22a452889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x12689c)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 10 5 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f636c6989b)) (.fork (leaf 0x1922a444885) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1322540c815)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1de39c718c7)) (.fork (leaf 0x117195) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0xd9dac248)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a625449883) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13225444885)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10ea1b)) (.fork (leaf 0x1c62ac538a3) (leaf 0x124e42482))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xd0d9a244)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb7567236)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x64048)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142854))) (.fork (.fork (leaf 0x14621c42883) (leaf 0xe2dbe24e)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 14 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1101d9)) (.fork (leaf 0x15222443885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1181f5)) (.fork (leaf 0x1422744a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xbfd7823a)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2744a885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a29442825) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xd7da8248)) (leaf 0x3943a86d0cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c237c6b85f)) (.fork (leaf 0x11318d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2cc51893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c22844c891) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x108a0f) (leaf 0xcd593242)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14226444819) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb45612c0)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4e01c)) (.fork (leaf 0x1d22e454829) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021f43c861) (leaf 0xe05b924c)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 4 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 11 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x113189) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1422741081d)) (.fork (leaf 0x1622b454831) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc6585308)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c648a9)) (.fork (leaf 0x1ae2644b817) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x2023f47c8f5)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0xdbdb035e)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c237450861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1d232454889)) (.fork (leaf 0x1ea2d452895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x128649490))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x123816)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1762744d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11c808)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a25444885) (leaf 0xe5dc4386)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(prev h 15 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1b23244c859)) (.fork (leaf 0x18e23c44887) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x11e21c07807)) (.fork (leaf 0x1da2b45588d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11d88a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2644a885) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x202384608a1)) (.fork (leaf 0x17e2dc53897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15a2344280d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2cc51893) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c22844e891) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xcbd90240)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22644a889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e4708c1)) (.fork (leaf 0x1722c454829) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021fc38841) (leaf 0xdf5b724c)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 7 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1622bc568a9) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xc458123c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e2644b887) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1c2374688cd)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0xdadae24a)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x15a29446885)) (.fork (leaf 0x1ea2e45a835) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xd259d244)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13a26c4981b) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a2d2)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf3)) (.fork (leaf 0x1762b4558a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x12621441803) (leaf 0x128820)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 12 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 9 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15224444885) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x19e23c2780f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11e80c)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x15229c51827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xd8daa248)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1a22c44888f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1d638c35863)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c230450821) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e220438869) (leaf 0xcf597242)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb65652c8)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x5d03a)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021e438861) (leaf 0x12781e)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(filled h 28 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e2304588a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x11de34466))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xc8589310)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x108609264))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x119882)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1622a453889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xdcdb2362)) (leaf 0x1c234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a25449885) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a29451885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xd45a1340)) (leaf 0x1ae31c43847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b468871)) (.fork (leaf 0x17626c4581b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xbbd70238)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762ac5182b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18a23442805) (leaf 0xe75c738c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 10 3 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 66 [70, 98, 2] (by decide)),(prev h 15 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f236464899)) (.fork (leaf 0x12e23c44887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x9a11406805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xbdd742e6)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca38c51863)) (.fork (leaf 0x13a2644a815) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1c23745089d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2a452825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xd5da4346)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a27446885) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc216428849)) (.fork (leaf 0x1762d459893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c22844e899) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xcad8e240)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422644a889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d22a452829) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0xdedb624c)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 10 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fa3846e8db)) (.fork (leaf 0x15226448889) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x19216424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xc3d8023c)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e2644b893) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc216424819) (leaf 0x1c2364688c9)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2a453887) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x102a03) (leaf 0x12581a)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1a626c4b893) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xe218428849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xd1d9c244)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b45686d)) (.fork (leaf 0x13a26c4988b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xb8569236)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x70060)) (.fork (leaf 0x1762bc568ab) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x14622c42883) (leaf 0xe3dc024e)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 14 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1922a444887) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1422744681d) (leaf 0x11662526c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xc0d7a2f2)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea394718a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0xd85a9248)) (leaf 0x1131cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c237c6785f)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762cc51893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844c821) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xce595242)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb55632c4)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x5a034)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021f438841) (leaf 0xe0dba24c)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fa3846e89d)) (.fork (leaf 0x15623c4688b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1e2304588ad) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11d633270))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xc758730c)) (leaf 0x1822fc5c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4b817) (leaf 0x132834))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023fc7e8fb)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15229c52889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0xdc5b1360)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c236450861)) (.fork (leaf 0x13225449885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d452835) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xd3da0246)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x114a27)) (.fork (leaf 0x17627c4d81b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbad6e238)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62b45588b) (leaf 0x144858))) (.fork (.fork (leaf 0x14a25446885) (leaf 0xe6dc6250)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 10 2 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 3 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 15 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x3185309611021c41006) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1322240c809)) (.fork (leaf 0x1da2b45288d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea19431825) (leaf 0xbed7623a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1822e4588a9)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2b452825) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x124898)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1822844e821) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x121892)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722644a819) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb3d60234)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x42004)) (.fork (leaf 0x1d22c454829) (leaf 0x140850))) (.fork (.fork (leaf 0x1021fc30841) (leaf 0xdfdb824c)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xc4d82302)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1c237c6e8db)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e29c51827) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0xdb5af35c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xd2d9e244)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb9d6c2d6)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x7f07e)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x12a22442883) (leaf 0xe55c3250)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(prev h 12 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 9 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(inc h 15 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1be36c6989b)) (.fork (leaf 0x19226444885) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1a624c29813)) (.fork (leaf 0x1622bc5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc1d7c23c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d239c718a7)) (.fork (leaf 0x10e195) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0xd95ab248)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1a625c4a893) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1021fc3886f)) (.fork (leaf 0x1141b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1c62ac528a3) (leaf 0x124641274))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122894)) (leaf 0x3883906a0cc18a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3605009912c25044018) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1021e430841) (leaf 0xe1dbc24e)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 14 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1021fc2083f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x11e635468))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x120890)) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13225c4a889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb0d5a2b2)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1d22a453889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0xdd5b3364)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16a25449885) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1722dc4c897)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15a2a452885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xd4da2342)) (leaf 0x1d2344648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbc571238)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x3205404805)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0xe7dc838e)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 10 4 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 3 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d145aa8b6516ba2d7c05f850713a540de5d48ba717da2fac58d8b1d018214244e95031a06640c45f4503397b63fec5ee5031a06240ac8178bd717b22f045e1903316ce2e1c7548bb9206b2e9c5188ba89d533aa45cf503397862f045ae8a2716bd40be815902f16d940ae815902116ad40ae8158eaf168d40ae813902b166d40c68119030a04f408c8138b24a047408c7fb8b10a047408c816901f15f62bf45798af515ca2b445658a03159940c68189027205640bc8108eaf177e3aa45cf8bbd17522e9c5928b37168e2d5c5b68b8716ce2da45ae8b5f16aa2d1459a8b2316362c74061850d13a53aa681790231fee409c8158eaf20424094754902916d62bec5c28b1117422c945c08b3716ce2d1c5ab502fa05e40845ac502fa05e3abc5a4502fa05640bc59c502ba04e40ac5945027a04e3fdc5895027a046409c5805023a05a408c573502d95be3fd45705029971e40a45c65031a0624084757902f20563fdc8138ba3174a2e345c79025170a3aa45b58b5916922ce45948b1315fe40a65798a0f15e93aa65c78b8d16ba288c5af5025971e2e345b98a2916e940c6818902b205e40847578ff720462e245c58b7316ea40945898b2916722d245ac8b6b16da2d745af8b57168e2cdc5928b111d522b9c57d8af315ea025c25f89d09d532b7c7548ae0a04b409c8118aff16022bd45738f2f15c140c681890211d5e40bc8158ff7204e408c80f8b6f16e22d745ac8b4916722c9c5948b1b16262bfc5808af315d2005c5658ad0a0573fdc8158b149fef2c247fb8b0aa06340848188b5aa0432d348008b4ea0633abc8188b4a9d5f2cf47fc8b3ea06340bc8188b3aa05f40bc8158b2b165a2c6c58a8b091d5e2c2a818d031205e2cba818d03120422c62818d031204a2c1a818d03120522bc2818d031205a2b72818cea31d422b22817d02120562c5a810d02520422c12812d029204a2bba814d02d20522b6a816cea11d3e2b1a815d021204e2c0a810d02520422bb2812d029204a2b62814ce9f1d3a2b12813d02120462baa810d02520422b5a812ce9d1d362b0a811d021203e2b52810ce9b1d322b0280fce991d2e2afa80ece6f13d239b2808d0111ab1406e8088d56a03340446aa5017a022354a80ad0111aa1404e6a7901193be3532807c00914b6002a806c00914b2002a805c00914ae002a804c00514a6001a803c00514a2001a802c005149e001a801c009146a002a800c005143e001a7ffc0011436000a7fec0011432000a7fdc001142e000a7fcc001142a000a7fbc0011422000a7fac0011416000a7f9c9eb13c227ea7f8c9e913be27e27f7c9e113d627da7f6c9df13d227d27f5c8d300153fa6468800a9fcf233c0054fe5919a002a7f1c8cb00153f86464800a9fbf231c0054fdd9152002a7edc8a700153f66452800a9faf228c0054fd59142002a7e9c89f00153f4644e800a9f9f226c0054fcd912e002a7e5c89500153f26449800a9f8f22440054fc5911e002a7e1c00b111a00227e0c00b111600227dfc00b111200227dec00b110e00227ddc00b110a00227dcc823000d3ede41080069f6b207c0034fb3903a001a7d8c81b000d3ebe40c80069f5b205c0034fab8fd2001a7d4c7e7000d3e9e3f280069f4b1f8c0034fa38fc2001a7d0c7df000d3e7e3ee80069f3b1f6c0034f9b8fae001a7ccc7d5000d3e5e3e980069f2b1f440034f93800e1f3c0024f91800e1f340024f8f800e1f2c0024f8d800e1f240024f8b800e1f1c0024f89800e1f140024f878f56000a7c2c7a900053e0e3d380029f031e940014f7f8c52000a7bec62700053dee31280029ef3188c0014f778c42000a7bac61f00053dce30e80029ee315b40054f6f8ad6002a7b6c56900153dae2b3800a9ed315940054f678ac6002a7b2c56100153d8e2af800a9ec315740054f5f8a72000a7aec53700053d6e29a80029eb311c40034f5788de001a7aac46d000d3d4e23580069ea311a40034f4f88ce001a7a6c465000d3d2e23180069e9311840034f4788be001a7a2c45b00053d0e22c80029e83000c22b80009e7f000c22a80009e7b10ec0014f3b8872000a79cc43700053cde21a80029e6b10340014f338816000a798c40900053cbe20380029e5b0cf40044f2b86760022794c33900113c9e19b80089e4b0cd40044f2386660022790c31f00113c7e18e80089e3b0c6c0044f1b8632002278cc31700113c5e18a80089e2b0c4c0044f13861e0022788c30d00113c3e004830b00153c36004830900153c2e004830700153c2616380049e0f0b140024f0585860012781c2c100093c0615f80049dff0af40024efd8576001277dc2b900093be615b80049def0ad40024ef585220012779c28f00093bc614680049ddf0a2c0024eed85120012775c28700093ba614280049dcf0a0c0024ee584fe0012771c27d00093b8613d80049dbf09e40024edd800a09dc0034edb800a09d40034ed9800a09cc0034ed7800a09c40034ed5800a09bc0034ed3800a09b40034ed1829e0002767c14d00013b360a580009d9703e40044ec981ee0022763c0f500113b1607980089d8703740004ec180ba001275fc05b00093af602c80049d77015c0024eb980aa001275bc05300093ad602880049d67000402680029d63010c0004eaf80820002756c03f00013aae01e80009d53008c0004ea78042) (ReplayFast.packedGroup 6 0x3fca8d9c9e710f221ec418884f1fdd46c60cc89d8a35f23b44788ff2a35b138c27689f2a357274c8b38fef09d214b2887c597221d46a67ae884d13e5469e21f844513e546964ea844d2347238c30851a18c5a18d44f9519f93b207b48ca519d892219ea8cdc9ed120626fc49f51999012465e15989e2a32b065c4ec506593da26e4832519393aa22ec45885cd1fe618447f18618a3231c14481918f907e44a28c1d1831be146068c08e40a31b460c6f9518ba30637d28c4d1811c85461e4e98829230b13c429551839bda401c6f751819c7a403471f517f93b2078c0cb51258be6449289dd13b1c0945f689d8e06a2f744ec70451799c2a0bd470b51779cba0d3472f517593da270449f9173920624148b8c17f13ad45be4e985270a563e6c7a48feea2db402c188516b8e221d3a8b4c6dd13b5459e23e84971fdd45960cf89d8a2c7275430886191fc644928b0c23113c5457e27980bd13b545764e98547106e14aa8adc9dd0a8a1d1a8acc93f128223fc7ea8ff2a2af0f244f3515593ba15344e58746a2a708bc4f1511787ae238c1e589ef12a21bc488b515193c608b45248230a29f08b44f1514d85420a5c7f6514b8dca1c343a750d1a1a224fc7e888b51fe5452614e82951fd9451e4ee89bb228b1c5c3a7506993da270483451438b4a04644ec51418a8a1c0c3a3513f904e20bc7f7513d93ae056c840513b9c0240247015139883a44de2ba85e0a26b155435c8746a2670d9c898c90d13ad44be4a289eca25b0e54462893ea25720cc894c8e3130d3e1e4298fee9ef727bc4d589a91ef63e1c4f95127935227ba88bc9c307c2445c4c551258bd63fca891c9d70dda18f4341512192862ad449f511f9372200c4a2510d93de26947d989aaa203077c0ee81e12202443278ecf1d1fe144763fc87f31fdd446e0158425139d44163f789ef13621fdc882511991ca0d1c4f251179066279a88ac0eb0a92274a889cfa71e8e3fba86ecfa71fdd44464238feea21b27bc4d8890313b224640fb910d07ba25144a38aa913c644441f089e6a22327bc4d8890313b2246440288030fee1fbc4e891111352211c7f786410d323d1c25a80a7014600a44e785850d0e437438489d2a22327644a7894d1fde190434d90d7221f168c7f9510d93de26c448189d9123222ec1ee8946a21701ac4e95109896a1a62883c9ef132221944d451059fde211c4a789a8a20722c445d8ff2a2031ac435189dd03ba276287fc1dd03d641f287ec5ed0bee3fca87dc9e7108e20a443f50f98f7a09ac4f350f79242246c4ec837f13dd43d6035817ea1e70b6416a89d3089a2792878c58d0aee3fca877c903131d43b64e8802721d701c405050e986c20d9c4c750e790f6279a872c5810ae23fca871c5550a9a27444e9804900d2033a870c9db12b213f436e50df900a200c3fe80a1006e278a86ed04300d619fa86dd00d1fe143660c289d6a1af27642cb863f0d354356244867aa0ff277483f8746a1a71d1c4ee50d193da25145588942a19f08cc4f150cd9d2a3a92823d0471b99432e8238dcaa193411c6e450c7a08e371a754cea9192543167548c90a1873aa464750c19d52323285fcea9191542f67548c88a06340c46105037a06e303285dd037181542e681b8c08a16f40dc60350b5a06e3012819d03317cd42ce8198be4a16340cc5f150afa0662f82856d03317bd40be8178bd4a15740bc5e9502ba0562eda854d02b1769409e8138b7ea14f409c5be5045a08a2d8a852d04516c140868108b52a14740845a84eaf9d5e2d0a850ceaf1681408e8118b32a07f40fc590509fa07e2c7a7fbcff7161d42767fb8b0ca05b40b4572509ba05a2b8a80fd01f15a5426680f8ad0a12f3a5c55e509593d6257a849c9eb124d42464f5890ea11f27843ca508d93c21e4a845c9e10ec142264f5865aa10f27ac32c508593be004a841c9e710f221ec7cc8aaf1fdd42060c489d6a0ff155c07489d0a0fb1d3c4ee507b8c7a192483cc19d13b141de4eb870520eb15f433d507383ba0672838c9ed0d6241be4818946a0db16542cf8ff2a0d727a44f6890506dd41a6481893ea0cf27b4356906592322502831c9d1011601ac14c80a6a0c3276c27889590db1417e4f282cb0472095282ec9e1139e279410b875ea0b7166c2d48ff2a0b3278c104825b0451415e4f187b70f7e279482ac2090451414e41b870b130d414648189050309413e379904d92a2262a825c34906963fc2824c9d700d60612823cdc31ffe3712754cc851ffa321a817d02b177640bc7545041811a023c4ec8fed097640147f7502ba04e40ac820502fa05640bc5c35027a08a409c5b2502ba04e40ac5b4504596ba2d7c821d04313a6121c24a89d100ea273a821c07d00de273c24689d0a0832e0c5cd8b9d204a2df2813d02720422d52813d0271d5e2d12813d023204e2cd2811d03f20462c8a81fcb1b163a40e681c89d3089e275281cc04b139e112c4ea5031a06e40c460750379802400c6015031a06240bc8158bfd17d62fb481e9037173e2e145c38b7316ea2d9c5ae8b5f012a12f44e85037a06640c481190271d5e40ac8108bfd207a2ffc5f3903b17a62ee481b8b23166a40e45a28b5516d140f65f68beb171a28b45c7503b97da2fac5e08a33178540e681190271d5e40845f68beb17722eec5d38ba917362e0c81b8b23166a)) (q (ReplayFast.packedGroup 6 0x273c98cc06923814c5e2ec8f610bad491e40582ad13a143868b490e1248d4c5645f863b0bad4c4e4eb86831e9a19ea988c9d5213218547b192fca497274c81c844924954c3e20e89cea61b24644f7519d93ae1ad48ce530b9fb23fca984c0771fd941ce83989d8a58303f496053079dda3fb2982c1dd03c227bc4ec891913514c0e2eb85e111624c067b38ff2a5ff24ec49b85d6a5fb3f9c7f9507593ae1c1c83a52fb9e9a45a297ccf4f1ea645a297bc9d90c9e129c3548698a5eb27542bf844721314bce072806b01414bc67828feca5df13a42788feea5db1c7c4ec52eb8802273a974d039088e11348e889cea5cf079439689d8a5cb27647f9910f0ca61a6a971c5830afa45c2970c235047627c296fcefb1e12035a96ecef71e06035a855c9d70d0a2a6433e502f887a185484c859121f9426630889d4a03f27542f58616a07b279c5268304a48b274c92280d5206702e47f64ff7854e470281fc15b02ce276435589192077443c34d5029a0522e5a818d031206f40dc81d9027208a40847579023207e3fdc8168af915ea2bcc819842b13a140ce81d9027208a40847579023207e3fdc8168af915e640cc5fc8beb214e026c5b9503ba07640ac8198bf9207a2e5a81dd03317f642cc5fc903b179d40a68149025214e2e62814d029205a2be47fb903f20463abc8109045204a2de2816d02d203e425c55d8ab921322b2c4fe8acca06740cc81790a917522e9c8558bc114622f0a96dc9d5192e18cc64a52d9a5b2276c68986f51a294b6668992671a294b5e96b89db25b2277469281e11a454b5e96b89ef1a4a1c9c69152d99a4a488469152d79a4a487c69152d59bc640146f252d3a5a6279496a89e710663832969d2d313a638341728e0aa5ab4b4c4e98e0d05b6382a969ce0d1086382a968ce35201638da967ce47250a3912966ce4d201e393a964ce831d0a4b24965c95b13b54b2674291f11d054a8e73892a313da44cc73952a39ce22414739529b9cee39e494d91eba3d627ba94dd29b254627b2963c15b03094b167f6923705de496a921c8c124854b0e16c82db13154b060b18180a57f25047d48788a57b11dc7f752bb9e063fb2915c62f24554ae66ad87551ab94ade6b68d6f0eea1dac4f952b592062512959c087011227c2958d23d23b93b5e1eb8ed6a55f15f42eb4ed78c5e277294ec1cb25393b6e4e98edd1db63b5c0e59268a55b27b44f18fef223a25047d48786a55727647788eef03294aa634c89d8a3b3275431791d8a54f40247f752a58c8605ac4ec52a39cee0dcc73c52a18d0a275a94fce8f1d214a764ed85f313a94a6e73b90f71cf14a662a289d0a52f06fc4ed529589b6274293fc9d100d649fa949c21f13e14a4608681171fe14a3e4ec892d09861a6293cd27913dd4a365b984b116e94a2e0408280a513308c2d28c24a50f16844f95285865a0cc44f688c313c54a0e16682d31fd94a06153927f806e470293ec3fd139d49ee821806b00f227444e784ab0822136a93cc91924dd49de4f791eb24dd49d61158a01219d49ce7fb903ea4e343246bc8db71b1a368a937c9ab13dd49b66ad875d1ab949ae0ad9080a4d3274c9148fed00ca0352933c1c913aa1c044ee5255a4aa493a932c9db02ca02bc0e0526393a6472c069807f2451498625384af1fdd497e48c89aea4bb012403c91caa4b726b44f7525982c603ec0c05257922e44ba92ac9e514da1e8a929c9d70dc61d3c3608684a4a327bc4d38aa11359493e3d089e4a49b269c4f7524ba396492603c89cea48f13e47f7524593a6019405880d4a43b13644e85221a44248728fad0430d7601c403c89d123ea15144e952438afe108c2eb524186ce0d844c6523f93ca093c5038254a47b1c4438b89db2477056c4ec523993ae240c8fd523785da0bc47f6523593b21a6c53f8692a467061c4eb519d8b0a46728efd1df13a148c64e880ef245f48648a491dfa3be022c051522d93ce1ec442a887ca45710a446085d6a45302bc05a8feca44f27b440190f7128947ce089810b1fe1477e4e891df238228748f9522582b605ac342522393ae056c0c3522183d61c4c4ed521f83ce07b44ee921d8e32276290dc9151fe548664e8808300c202aa90bc951136243ba90ac9c711be261a909c0bb22be3fb2908c9e710fa3e7443c520f821e04444f8520d84a6290c127520b8dc61c443a6520993b247740ce8089021e27c2903c47f0c8e19f2902c9d301a228840695203939e101453383fea3d747ac49289d8a403274c02480d0a3ff27640b5819ca3fb092c4f251fb93ae1abc83a51f982363fc28fbc53113a547d64e88429100e135a8f9c0731fd947c64a983a313dd47be12689e4a3db251c4f651eba1ee0de44f651e981b2274a8f3c9e723cb15344e951e393b24774324816b13b5478649f89eca3bf274405189ff014d47760cd89d8a3b727b448a906e9d6f276475b8eb5033547662be8610a3af18f432191d5837a276a8e9c9e50426092a8e8c9e504b6473e104824aa39b274c2968a690a55472e06789d2a393279446b8fe90f45471e036805f1fd947162bd86450d0d470e7e08fbb069a46bc4f751c1814227428dfd0430996274488d80a0a37b078c0ee81e513de276c4a889aaa0df27b435a906ea37727bc4a88711136e26aa8dcc22913c546de4e9852d14ea14c28dac8eb11d2) (ReplayFast.packedGroup 6 0x34249a853499a0e4d429b1cd0526c54b666819362a66f4cdc96c535d99fe4b62850d0a126b94cde8508d00a6a733a49a9518399ce4d4a9aacce526a946366719354a6af33849ab518b99be4d5a9b3ccdd26cd4da666d9366a27744ec9b4536599ae4da2850d0a126c944ee66c90a1a14232ea8beccbf21434284654517ba14232b2754cc831d51431664090c4a5a731fc86250c398fa430a9a1cc7b2185430663c90c0a17f31dc8605341a68242fa96dcc73217d428685092daa68331d4850d0a118ad460662d90a1a14230f28c4cc412143428461352cf985642868508c14a16f428460c50bb97ee42ea85ccbf521714cf699e90b6a16b2fc485b50a1a14242d299ed0a117e542ce5e890b2a59b2f3c85950b1979a42c2857cbcb21614cee99d90aea15b2f1c85750a1a14242b299dcbc9214342845d55029a1422eba813d0272051429e8539028a14342845c852a3972a42868508b76a4e742845bd502da05a49ca866ce932199426e55c909aa03b2aec84d529ba5364074951533fa67e4cea968d2d125994cfe99f933ca5a34b44967533fa67e4622968d2d123014cfe719933ea5a338c49685345a68a4d029a3d34726854b5696a92d2a68b4d148bd5347a68e45f296ad2d522754d169a28dfea68f4d1c6fe52d5a5aa37ea9a2d34523154d1e9a3918ca5ab4b548c153459bc24d129a3cddf268d4b566ee92d4a02734dc809534da69a4cda9a7d34f26914d469a8934aa6c74d8c9af52d9a5b24b5a9aed35d19fa4d829b2ccd526c93aa67549338a18b43149ac50c3a1864d6a860d0c126d542fe85f936ca5b74b6c63890bca16b2fbc85a50ad978a42b2811d0232089428685090a4a047408c81050a1a142428a811d0231d5d42868508b31213e2bdc84e509ba136425c56751f1a3e24b2aa1ec2a92877491c4f15267a4ce1bd44ed5329831e4ca2929d25313b945668ac89eca26f00dc89b528f95064a3a8d9d0fb2365464e2e19192a1a343444f6528ba00a4a2a925c44d24954c8e2419322a8734b1c4eb530583be4c12a1bc8df13a940be81789d4a5834b044eb531b88524c6a92cd25913ad481e90389d6a417482c4ee52398dfe48e290ac6ff2429452e8a589dca26b44d44ee511fa23e27b282bc7b920ad50d6821849ca86740e42285431a086126a871c55b21c54b7696e89d2a5bf4b7c4e9542f830a275a906d20d13c950b680482c89fff3ffc12b542b8382276aa14c1bb13b5509e0db89daa84b1b844ed54238e9a2772a10c61713a9507e30989d4a83b18544ea541b8e962772a0cc74913b9505e36c89daa82b1b6c4ed541384a22792a08c22b13c5503e4d289eea81b14b44e9540b8d2a2762a04c94113d9501e4a489eca80b1b7c4ed54038d262762a00c69d13b14ffe34d89d8a7fb1a5c4ec53fb8d06275a9fcc68113ad4fde29489d2a7eb21f44f353f39102279a9f8c87f13cd4fbe7ff87aca7db402441253eb8f3e27929f4d0030add4f9e8008472a083021482053e5a00e1faa9f1c78913c53fd67fa840e9ff73fec06f53e18372276a9efc3bd13dd4f763c589e2a017402c44c53db87fe273a9ecc0a713a14f5e0c189d6a7ab06044eb5093a1ee424a7fccff9009d4f4e10189dca7a30e644f65121a24227b29e7c61913a94f3629589d2a797149c4e953c98a5e274a9e3c405139d4f1620189cea787034c4e953c1814627429dfc0a913a14ef605289d0a77702ac4e853b989ae27429dbc4df13a14ed633d89d6a76703544e953b181ae274a9d7c24f13c94eb68028280a75709544f253a9860a279a9d3c25313c94e9606889d2a74721e44f353a189ba27429cfc01f139d4e7600e89cea7373fe422e53998f0e278a9cbc78513c54dde7f39376a72b274c41b854d0a594e4e0b0865113b14e464ed8f671ed21b7a89cc5e1227210948e0538f807210844e8538d8f3a27929c5c9d100e200a405053898f7223f29c3c9bf1206261a9c2c8bd11663fca9c1c08301163fb29c0d0050fb14dfe4f182af20ab09740149054a6fb07740f189db12a227ba9bdc1dd03c6276c82789eea6f323d447989f2a6ef3f6498051eb8d42443c2ef50f7a1ee47aa9bac0f10a9227429b9c9d709061acc83b5371920a26fc8294ffd9ffa05429b7d0390892092a816d02d15f14b6e96d8c98a6db4b6c64d536ba5b632729b4cceb19dd4d9e6758cf0a6cb33ac67652d9a5b234629b1d2d91a354d8696c8d16a5af4b5c694535fa5ae34aa9aed2d71a4d4b5696a8de6a5a74b4c70752d1a5a238e2967d2cf1c914b369668e50a6b74b6c64f5359a5b632829abcceb19e54d566758cf4a6a733ac67b5351a5b234729a7d2d91a3d4d3696c8d20a6974b5c6965349a5ae34ba9a3d2d51bd14d1696a8deaa6874b4c7085341a5a6384a99fd2d11c754cf69678e4aa6774b347295339a5b6328a99bd2d71a614b269648e86a06f40dc60f52a3a54639d294dd29b1cf540c68188c38a66b17e42f78ff2a66703ec0808ff0a663274477a8ee9014d43de1b990f713d944de014803b226e273a997c9ed10061ab44a2532d869e0d447f8532b87ce0f8c4f9532993b6022c0c99327a45206f2992c9d305a202d406a532393a2410c24891c1004e273a990c9d700fe436298fc585139d3e864f78f9d1f4226a2923c801248e279a98ec9d113ae4124035818d014d4c6e4e88423085a))) (q (q (ReplayFast.packedGroup 6 0x54b64e8808b052e4f62a95c9e713da1fbca048fa527e1549e4eb89d30fee1fbca935529932a4fc2a93cfef22ce4fe47ab940caa4b4bbc4ed8fef02b613ac8ea552382b64142a90c4f509d63fbaa8fcfdf24f154762ef8a650bb1546e85f8caeaa33096c9d45517a5ce4f4aa8ad40b1ea64ffa844c9db13ae059c84454fb93ca36c4a8894faaa27139427789f2aa23356c1058d5caa1f27644e98837130e26347f0894f221e3fcca858feeaa1b27647dc894d1fde443c7a793fcaa17276432993fd1e8e3d3ca065509a3da441445d950791624b92a82c9ed23da22ec45883cb13de4414972894d131a21948935503a5de276c0b38f5723aa13d47f754fd9e9a53f2a80c071139d53fe7da8feea50f167494354fd9e8e4aa27d3c9d9123e3e9ca0552f993de27644ed8951224e444432792f9255153ee6b290bd1af6375c6c694471b464084a7cd36d1c52375484f51ff8c72275283dd07b23fe276aa7bc9d324524ecaa7ac711247a276c0f59078a9e7081c8b654f18bfa17ec7f951b384c209948d954ef93da42648b188bb29db3f248f054eb840a4eb2a74c80313cd49d693a89e2a9cf09741af54e593ce4444a61530f80d64c3aa71c9d3088e12049e554e193ce44449f84ee7a2a63b9c8dc54df93c6111c22689cf13ca53760169058a1073e9c84154db98aa4cd462954d993c609748dc54d781fe10744e754d5994a4a9465354d39cbe412c72e54c99b363664a64878d13e5530ea6189e69e37309408a8c22a5274a4c78d8ffca52708649495111909e44428fcc09301223fb28a1d14323f1534680191aea933508480f9498a99f27b448388bb23c153364f688b128123f742ef530fa08601e498793b8a9972ea405b8ba6a993366c3c88d98a98f35bc1108d6ca98b3e6c7f78f4b1e9a4fa278fd1dd1e3e4592a61d3f11556439a8e7d1cf13c953064eb857f0b06273c03c93d49ecb3d947b19404a1bb3d3c86e54bfa3e646c2a5ecf6928153fee7fd920ea60f4ea4a088f01260d52ee48c92a8a95b1714a5690e4a9731d4ca5954b7a76606c4a1754b5915e22e47f954b3a08601e493e54b1a2c6276a95ec48b257952be7b68ff2a95b3f6c9cc549ba93627b2a55ce15292a385aa54ce5f235e39728d1c4492345529e7f986450bd650127e8d1e11fa244baa40d481278d528e8da94a2a94b410c03c93b4a9472454937549590c65252a50cef522c9527e107916ca93b45ac4ed549b922a22bca0454998be63fcaa4bc20d1fd9525642f8feea92712947f7548d9afe35eca22948ca92324548f6548f922a252aa46cd911b1a369c6d190bd26da375c6ea9447213e38a4810548b87360e744f794898e22276aa43c3db13cd521678d8ff0a90700b44e7538f805e4e3c4e754819e6a4a52a3fc9ed13a24cc4a3ec29927a151ee1eb89dca8f30ac440289eca8ef09a44f154759b0e3682a39cd871b39404e6b08d70a14342846bb50179ac235da9aed35d202d4cde99b9012a6cf4d74809517da2fa4d9aa38ccbd26cd4d968be9364a67b32f49b25341a68232aa96dd2db195546268c48c58a67730fc62c50b7a312317a8bdcc3f18bd4b5e60b8c28a16b305c61750ada15a42d29add35b2143428496b9337a66e44ee89d917da2fa45ec9a0d341230346048c4d189259f4b3c85b933b2679408e93381d6a67740a499d502da05a408a853d02d214d409e8169026a89340b4a24535ba05a4d6a850d02d21414b5e81692d6a66f40b499b513ba05a44ea8bed02d22f945ee816917aa68340b49a05181a05a46028c4d02d23114b3e81692cea16f40b485b533da05a4cf299dd02d267549ce8169272a54740b49515029a05a40a2a37c733122551b63998814a8d71ccc3cc546991ee1e5aa33c8f70ecd519647b8602a8c723dc219546191ee114aa2fc96712c951764b38910a8b7259c3b2545992ce1802a2bc9670a05515617f82e8a8a70d4c0a4545187520052a27c96312c151364b18928a897258c32e502b874e07c2813d027205551268138bb0a14f429ca245273a4e62eb2951d2a31759408e8118baca893408c5d95029a04640a2964d2c91d154a6e731929aa1473994851509d9cc6428a99fd33f1cb540868108e5aa68b4d1484e5447a68a387a852d0a51c3d411e6d69046a08b36b482254459b564112a21cd811b294d366c08d96a02340446b55359a6b235aa9a9d35326994d7e9a9935ea307460c9af5441996a3332a1fccb5199d3aa66348ea8a59b31ac7545031a0623142859d031189d42a685490b2a05740ac9665273a4e62e4a811d02317254a8e81192a2a5973a34748509b9596426a84bcacd21354076565901c9d5f2b3480e52d1a5a239629a3d3471d5d42769a38e20a13f4d1c70d52d5a5aa3862757d2d51c39408e8118b78a04f408c8135273a04649ca964ce8125914a6e735929aa14739a494d533f9c5e4cfa810ce2d267d4d166ed9344a14b37649a250479b82411a822cdbf208d432e6de90caa17b36ec86550c99b7243229b6cdb72191431e6da90c6a6d736cc863535ba6b635ca850d0a11ac54d6e8508d5ea023352c80853599a92404280dcd4720354ce66a2901aa033350c80c53619a82406280bcd3f202d405669e9016a5af4b5c80a50139a724052850d0a120254b5e8508d3aa69b34449a6535f9a1e4d329a7cd0d269d4d2e685934ea6a3) (ReplayFast.packedGroup 6 0xf844f3882f104e5664035806913ae273c2c592072aad566641789d301ca238454a81e313de07744ed81e526fa27b486f93b32af246f4a0391271f9e4444ac091250cae5012ab0c57f2a024b8a9d3d33513b6056c94b4f239e464e9aacad37d03ba263c37889daab1b27544f689dd13a25634482890313ae5654abf958313a603c4077870b13ce20dcad2905125c655841e59598ab4747344e7559993da276435589d313ce20dc385890313ae240447f89ef12325664ad1898b13b625344a7903f02ce443ca86c99927fa4fc43f7950d1fde3d1ca06559993da27644f789190d56274448189d713a61c2c4f388372b4a240447f88d911c6566488789e50e3e276c0b3816527fa569ca04950ba9c222c4a859580ab4f24144e89199126e1fbc3fe85df0bb6278c306911b29d645bc9de9009011e3fb2ab0c9ed2b1a240c4eb89d113ba2754aca957f2b0603c44e9870b01de279c41b95a520a2056c0b095a1079627baad0c9db13a6279c41b870b2b42254482795432b2f565c9e655a593a6410c03893cb2b3b111c4e755a193a6279c41b93f10e16240c4eb890121f65384427916f2a4a50348218f4d20a2056c4ed8951209e565e3059416ab2b27444ee89ed2b1a240447f89d52b0e1c2caca959713b252bc90f81df13b65684ace895912ae569448e891f224a55847f955a593b2443c4f693ff2816193c3268fef1fe63e8c4589408ab3b1c2cace55a392a25672ad0c9db13b21c2c4f6890111fe240c48288d912d6443cad0891d2b0244943269404ab43276c4ec870b13da4ffca05864d0ca2560491988b10b0650242ef8fa30c0e567e9779414a95f27644f695950e16240c4eb890111fe24144f792e712325664ace8951129a253c4ed910f207e4ffca05905124663d4c03885831fde273c7d184472812507c45894aeab3b262c41b83e113cd566e8cc82a72aea5022accc9d913de246448088ff11b225ac887912727fe502c7a9911107c2279aacbc9dd13da564c9bd883707c2279aacac6ab13b2564c9bd883707c2279aac9c1e303ba276c0f2937d1206275c48089772246552c1f089e6a24707940ee937d0e16556ca0a904300d6182c9fb558793a227744f6890313ae23fc4e980e500d64ecc82881a513b61bc49c99375263a276439083cb24f327644ed89ef12a2246493c940526ee4ffa98ec9ed1206275c4e8806b20a2276c9c986f101ca23fc482937d03ca078c98e818d280a27bc8cc952f224a526c4f153759206275c4e8806b20a206944ed8ec101ca240448286ab125e27649be81e503c64c74a9d912713de13e405c91112292279aabdd111224d56364ea89ed13a25634abd93750d6a1c1c83a89dd2b0603c407280ef13a6279c41b898d2a9a0f2c4f7554d93ce20dcaa6537593da1c1c4ee957f2b06274c9ba80ef2322279c829883711c22634ac3950f079627baac3c8e72afe274c4ee958301de4dd43839587079627baabdc9ed0d6a15f438389dd220255ec4ed93fb224619144ec937d03c6263c4f795812b2322c48ed558d93aa27744e889d72af655fc4e9870b2b064dd407789e720a62384ac6950f079627baac7c9ed0d5647b42ef891d21c9543e4f689d90d562464a87558d93ae55fc4e9870b13ba560c07789e7106e263482988e722564dd4ac383cb13dd562e90991d4ab0f274c4f3883713da253cac393f1132a56268978a91280d561e4f289d30fde1fdc3fe952513c647349e6825d139e40e48e75585926654a2ac1c9dd14724f4aabfc9dd01ca28e49e9557baaf62774abf83cb13dd560646c88e11fe555fe38589ed13ba4b9cabf89d9123254ce4f689d90d5654cc897557faa6220dc1f089e6aafb4494a0a557b93a227744e980e500d654149d95107922a501aa82c9ed07c20f2c4f389ef25ce55dc4ec86ab123247b489788b1117654148828a9525ca2534883557793de4b9c4f6937d03ba276c378898d131e2384abc91272aee2194548912eaaf3276c3788917122a44fc89284f9282955de8938865280d55d646089e2aa9b253caa6550fa3da44bc45887ef0fee543aab9d2e713dd55462d99550aae327bc4ec891913b6254432886f324f2449c8b4940521ba4ddca01556f8d56443ca8e556d9b3608f46cc556b854253aaab4c75b272d559e21189e2a35b505c9f485992359559687b91dcaac711ec2498feea85b0bdca16556193b64bbc7f786572849557e1f492029ddf3bbc8ee555d931e14644c850eb93a254742ec89cf223643aaaadd37d2a6254ec828555993da27bc4ec8919225e47b4882886b116222ecaac9126aa9727bc274954b25dd55664a692e4aaaf552c7f755559af636346d490bd1bae511c8108e29213e37549b68da31b4a366c6cc8d89047a35d47f68d6f044635b286ecfb521b9554e70a8e1705de0bcc7f655518b5e3fca940d28113a1553e3a9938caa9b279c23e84972a7e459aaa5d111122e449aaa4c9e5275e47f41029538aa8f3fb49c1815f23b9551637989511319550e3f787f725dd55064f384eb09ea484c8028fef2a7f1fbca70553d82c2056ca0b553b82c2056c8b455398112021c9709382a65b397c9968e5caa6f276c0ad905123aa01dc9094fa193de27b448b8fa1225d54d64e98fef25de11ec8fb553387c254144f351098caa4422a98d37d03ba263437989daaa5f27449ec8a0d2775)) (q (ReplayFast.packedGroup 6 0x2744a8f80e513a65154a999123209e0f2c4f7551393b2274c4ed815b13aa414438595a4aa3f4dd4ac155a1a7064f62a2ac9ed2a1e24144e889dd26ea54cc891897913aa5584ac1957f01e203bcad2905128aa56844ed83cb02ce056c47f88d9221e1aac4bc896b120227bca8f89190e524ff4a8985df126e542aa89c9ef0d56279c4e9860d0c624f2c9e68f4721ba538492893f5126e1fbc7c185db22de3cbca8955a191fe236488786ab13ba4e4cad09503079627baa81c71f12324ffaad0d39302b656841e589eea8ab27444f6950f13ba27549ba958301e254cc891957f12f2569482880ef13b2056c0b095a1079627ba8d6cf671ed646b2a87d5332246543c4c3945513a61c2c4ea554196e612d45ba545593a24dd4abf550f93ba0f2ca87517fa70645faac9ccc12b253bf64ec938323ba0df47f6550f93a227749ba9533224627b44f789d511c22a544c695832afe254407880ef13a6276cad289e72a1e056c8ea8efd28aa1ad42be954d0d0e5034aa090072a061fdca949588a8ab448c84090d91e263b8ca2a551f93de547c81f54af89ea52baa2ac2e728aa41aa9bac9dd147e4dd293cd1b91e2a3fc2884d14d13c54dd6a99912313da27744f7937513ae240c88089db2ab72544376898caae327bc97389db2ae2552caad531d99623312a2ad45506e143864e98a9511c627941678a1305be47a40d28ec113b63fb49c9900721c1553e4f287b52a9d448e42188391082274c4f382d713c94dd69ba95a713cd4dd64f689d12a6627749ba9509224623fc482884313de413c4ed910126f62764355891925ce4c744b7894d2082443c828923327fe54540389105139e41942c488b11fe63db44ea8447283d4c76a9993752a12210c4c5870b13a9448e42189870e162752a84d375108627444ee89ef25ce27b4a8488ff120225ac89189d912321aaca8f910f224e502c9ff8f53222227741f089e6a247277489195a713cd448e0ee89db108627bc973954b22462752a84c9dd13de4b9c4f6953113b22464355958923da22ec458951f25ca44141f089e6aa3f27bc4a6951ea6eb4dd44ee950907c2279a820c951129a40fc4ed550993a2274c03589ed13ba5424828890111fe03944f792e7107241044ec89190d564c748849111224e25bc4a6903f25f1442688489d8a63b27b435589d12a5e4f644f1919911824192820c9dd26fa07744c589db0de22752a84c9d101ca27bc97389ed2a12279c16d82cd13224df44a7894d13b22464355958923da466445d88b127b2443c9729041281554264f792e713da20e44c8937d129a276448c9508a6eb27749ba83e113cd4dd64e889d300d6277407289ef25ce27b44ea8a9511b2238c47089e5142647a4abb905126ea40fc98e89db272649e2abbc9ef25ce27b4abb89d912321aacac491052a0e47b2a84c6ab2a1256228d9c4f92221563682d900f2285564e9b492d920295626ac489ecaa6727b44ea95332b2656348d995bf13dd46ce4e889d723222794481870b13ba560cad380f101ca279c41b9053131a5514473954d129e276ca0693cb2072111c30789cf21564a947ab91d52a82401c7f787f7270246cc10b91fcab1b5634adfc3cb13b956364e889d52b1a54ccac995bd13da27bc38589dd2b0655fcad380f113ce20dc829898b2b4a45cc4a780ff139e111c8e693cb1e9254faadec70b13ba27b446f88e311ce23844f281552b0655fcad380f10796279c4f788372b4a56f4480917312d603ec07f8101139e111c8e693cb1e925384888892d0ffa496c4f1904b29cd56f638589e7106e56944f6898d2b7a40e422389cf01fe009c9ce820913c61ff49f88995280e174c89755bd93ce20dcaa289db131a253c4f693cb279a3d24aa6953f139e03fc840815b2a1d54fe4f39563092654faac9d53313ba27444e980e52b0556ee2c589ceaa67277451f9532a95f484c27594a3a00e3fbaadcc10301fe567484c553393ba27544e889ed2b1a54ccadc94a311be569ca5789e6a947237c48189d711fe27744e980e500d645cc82893b32396040c0d2903913b61bc4a0f85eb224a28fc4f792e712a2528aadcc9dd03ee27444ee95a713ce54cc4ea89ed079627bc97395b9106e56ec48c89d92b264deaaddc9d113ba5634ad389e713da2754a9983cb13de4b9cadc95bb295f20dc9bd94ae9efb276c7e0900d0bfe051499955bb906e1c2c4f792e702aa240c4eb890112d6564c937912713b22154423884f10b24444add904300d601c4ad289cf0a96111c9fb8f5721ba139ca018fd91efa56042d689f2ab77276447189e511ce240c4eb917320a2040c07d80ff020219544e7904b088e558ca7389e324060fa47a895811fb2500aadcc9ef1206275c48088ff13a601ac82893b3034a276c3788951272645a4a0284f9224a444448a9126ab6f24748f65533ab1a2754903870b2a65539e19794e6ab6b1d5c9c055b393a200dcad8d14d23813fe613180331ff156ae022804713e154ce4ee95a713ce20dca9889d913da0f2c4f792e7123254ca903c9d113ba27b44e980e5079627bc90395ab2b5e276c88089d700d654149d955af8de225444c755ad9c2a216c70b55ab93da0f2c4f789d912324b9c54a9532ab5327448a6927ea40f27749be9595152a481c4c655a787c22772903ca9513ba078c4f781dd13b607949be89ed13a6) (ReplayFast.packedGroup 6 0x5614b1681d12a924c2c39e854d1ee650e48f8896b12a2448489789db250a43dc48c899502b64fcc0c59079252e099408091f31e4e0d7aa1cc9ef131a240c48090512ab250e4a9d940513b613e4af49124a6174fc4b18898d132a44bab18c90320a248f4b185549920a2634890912f23e2254494290f7123226544ed93f302b6099483c91dd252e0d7c9948f2706da47ca768c8e122c615e4ac0558587ae275447189e511be239ca8487390e8250dcb1689d100d607440fc83dd07c20f2c4f689e713de1ac435390df13b24e8c1329631131a56148f88951250a276c1af815b21024a5c0808f2723e64ccc78ccf1920f158c64f393f1109e25ac482890120a250e4a70953b13b64bbc27c8f72ab0b27b44c69585280d50dea1b83dd13d9571647088d927225712aacc1610cc643628bac38302e641e2a1bc3d7286d46ee17189e4a72355cc46c9390a86f50dc8dd519d8c5e1aec4e885df233a43ac2c1919922e955ce90f9572a9db3f14a7651bba232542435d962d13a201ac0e881f907ba0f2c1f089ef13ce275446c88e10c5e238c4f291bb2ab21cf438b8711247a2764828898d23e2265c4cc929723aa56248f6961727ea4664b18928513c609a49ec91c1018e032c1af80351da25522aacc62f13de1aec4e8806b0ea240fc2a690511ee6556405780b52c624c2c89788c1220643dc48c89e320f2453482d9532ac6327440358f73015e46643fe93d92382278c045911b27163cb493189cf207215fc98193cea37718bc4f786bb13b61c444a8898d120a4144971939323765014a669124ab0f453489c530ba0ca4784a9189d8a37727bc4ed89510e221aec4e89199126e24b48e091bb22364c2c2ed550983a227449e9962d00d62754a3d83dd13da28fca87950911c247c44c683e112024144ac389e7034e55c2b17c20b13c558b654a89d4ac570dd483c562981fa05749eb562793aa507c546941cac4b27b43559623923a5022b10c9d5284250742c1961fa0724e72b0ecf4d2b2d586e223858b213158667a38f9b29c1585e4f393f5154e4fc2ae0d5c10bbd58569c285dca0db238446c906d234e16642d39580ac274f2c7a493ccac23274c22391cd27963ed4ab1560f93a6111c24893caac1b3cdc4f9560b9dee4e0aaa3c9d905fa0be4aa354f99afe364482289e72b5a388c6bd95f11b1a366c6cc8da9047e42f47f88dd7298e53e2b02c8bb2c09582672f94d11cb9511e6bf8d911b4e42f48228dd7288e52348108d651c52405484f92d91baa4da49b68cc11b4632bc6c690bf1af231746b78d6d0ee6536ab03c8e12b0243f42f289f2aa03540486c5391a6fa07749c855f193ce388caf8537f93c60ca49bf550faa1e0f744ee54d1a9a2412ab02c6ab123223fc4a556039ade29146b656019ab6085c6ae55ffa5de4fdaafec9d12236108ca8091c0abf732949c98ca6abf31ad49da54f99aea511c6c490211b4a53e2afbcba909e62e9aa8dd2d918ba546c9b455f5984a5634611551baa363302af9ce151c2e0bf417c8feca7234c2c9c891bd1fba3fcaaf8d5ad291957be5b9808d16e957b66cd8a4b1b3157ae4ec92e70d5624649829515222157a688895d8abcf40e4a0f55e5a03a0fac84d55e393ae03fc8b8554f93ca1124aa755e193ce27bc4199506abbf553cad389e6abbb356c3ad8d5ca0171d64805514fa82229048a7504d8dda4132aedcd9b1b32090411b89f0a0d7274401b906aabb3576492654a7a94e276aaeccfd5224d575e433925aabab0ddc8ee55d3915a22dc7f955d1984a416c61155cf9ade08746b655cd9e5a48a49e155cba072448c76355c987ba2772ae3c66d0cee261aae2d10f13b1570e9c589e2ab8329cc2f055bf93aa1c2c97a55078de24132a86d2d91baa40549b68d651b4a35d46c4540386ca53aa7bed01d07da426aa32d2291ee546a62c189d49d8f14948e553e193b642049f08ec728bf0514a9bd0db2669544e8e58a3101b53dce8f48a13276556f64e884232236278c835c2af2381515641b95449e5b0b3c16f8feca33b274487585df07265582a85d37d03ca54ea985d391261554ce89b91c0a6eb44144f3550f93da543c4eb890326ea54cc89189dd13a21ad4a8580f101ca03bc4e989e70e1226344c38fe1233a466cac493f122063ecc7d2857322ce4ed28cec9d71206274c384919d139e279c35a91992a4e1ff44ac8fb31f72278c4ed93f5279a503401490390f36410c4f2820904be4e749cf91612372161c7648f111e2a4fec7f892a506824a5c7969412aa174dd4ac15463885e518c250531fa23600a498f85d6aa1f4dd4a99912313da27744e8950f2a1623fc480945501e2039407789d313ce41ac4ea95bd2b4a262c8b99051020603fcadc89cf088e47349e5941f1f723d24ab186d71fd63dcc79d953f200e1fbc90889db2a264254a9b93f11e8a059c48f896928be3d7486e91a928ca1cc47be872f1fe616b4a01506b93ba03944e9870b13a951569ba9582aa17543c9ba9533224627744e8950b01ca274ca2a89872b7a2752a2ac0e513a61c2c4ea550baa1e27749ba815527a5547e6cd823f1b31543e4f689d12a66448c4ee950f2a3e03c4072950b2a261aac4ed80ef13ce515448088ff079627bc48c906b131625344a7910f13aa5694828815b02ce5434820506b93a22774a8f80e513a61c2c4ea550b93ba)))) (q (q (q (ReplayFast.packedGroup 6 0x40de81b8c36aa6754cc4eb567da7f61b44a105249a49215f44eb567b85b60b644c356799e9e3ec67d88feea5531af49c9815b247a276448c9261255159de482836713d959d687b8389281148469d1921127ea1fdca7f56738b2604144e75671a43e27bc38b871113b243fc4ed566fa726069cb16566da08601c403c940d0a8e2742b35d1111fde257489350d78d6a276448c90d6acd3446c01385d8accf274c977940caccb074403593b2acc717c42f389f2a37740e422491bb2395556e481955aa33b274435f919caad3278c21195689e3b3c9c78e53c993a64f2454293caa33b2744240919cac83276ca0a8a97282d467620e93b8aa9f553c4e755879b361e3c6cc549f864a527a932d36b218e51ceaf69472a40f410c81c851d2749541641690a992b2262a81ac1c5244540c64e989e7106e503486e93f0a727059c9c989daa16740dc8598c3b2062308c51b8c24a04f57748138bc3178240d485455ed9b5e57b46d855999bee56644f18df92a0a51e44f355059bee50f46fc55999bee491c6fc52f99cae446472a5037a06e55de60891a91825577657a95dd13c610b457955dd95ea57744e8803b15e5577657a842b15e540c661a9030a15351248545511aa2257744f155c98c5e57227e2cfc52aee44644ea958507ba0f841e589e713de2364471897725f143864ed89ef21c249ba97cc9e513da200c4139123118222c4881958913c6439448b825d227e591c4e7841d257a0fa497c4ec7a0723b1a7e2c9d511c62794ac281d113a201acae589772246260c54a95771f8a0f7451c83e1079627b44f389ef106e4ecc8e58049139e5664a8290df240e44bc7e881f91232245cac089d9227e15e480088c10b9e278c9d38f092b515416acc89d511c627944e8806b2b0a448c0e883e113ce20dc8e58049139e4ecc1ee89ed2b9625dc4c188d9152a55dca8288b11182440c2bf958313c618bca9792652c6a3ae47849586ab330f744f68a912aed481e90393d2acb71074b2d563591b22a54ac090e52c69596e2bf85d6aaef2754ac281d107ba28e41f083cb13da279c4f78a9512ee25ccabb965b100627648f094070d7a245c48a93d3227e5604ab981dd13b617acab8557793aa56141f089e7106e25dc89183dd13da07444e8806b2aee437c8f09407153e2764acc86bb2b0555de4ea83d711c62794ac283e113ce20dc89181d113a201ac8e58049139e4eccae5897711c2236454a83dd13da0f2c2bf95772b06467431786bb279e3d9cb205661817213e47f69007227d597e3888750acbb245ca04565b93da0f841e589e713de25dc997c919265d563e887958eac7f057cb1f56599e5a2792b2bcb7323f22dd2b2ac25d2c8d52167929484ac8f591c4f252498afe492497156539ab608446ae5651820e45b2b27c9e308561074a6c8209139d593602489cea64f4c9c4ed53a793aa458c9d393ceac971a44ac69078ac932a544c656478092473ab22c26704d24e8a755d1cb1d564ecab21c15f22c9590646c89d12b02440c2eb85df22363f748e09199129558fe04191dcac7b04fc4ed563b8e1a1d42ad8d0392396473cace526593aa15c47e18fc11f7a27440359163279e276c99a930324ca50a488d80b52b6158e648289d1262e446c8e0919907264782b1bd1c127763bac75e8fecac6b3d9c9e756339fba43aaac2ca392b094be697592f9278d54ce03c9170abd327947f68f2d04724ebaa89d05b0bc150e675c91dca5cf3bcca0854d7939e58c6104939caa93416c2ef52f984164dbaac2d58511be2752985cba909f22e9aac2d58503a20f5c1ee83e1079627b44f389ef10064c2c4ea8a9525f255244b589012c62276448c906529ae4b9c38b93d2a9af27644f79391224e3f4c42391112b02498432992a8ac6327b40e8958513de2a544f392f92a92240c48288032c624b9c9e98555247a48cc82494d72c3158c60e8958513de2a544f689e725f255244b588e313ca238488c96312872544c92456319202240c482896b11c6279454a89e710064f4c2aa87512c625384303806b2ae25864a6b9222aa2727b40e889ef2a922404481890513ce200c0ee943913b6410c035807f00ca544c87b8915122e246489294052ae205848888fef24664fcc9269009020209947f694d129ce0d7c4f18123083e46c40499294aa2707744ed89ef281246f4870d1271f9e44448929570a5f31afcac25571a82a3d5ca025439a6fa2634480890503ba55cc0e89051287255c47b955178e6a545a985c3dd07c20f5c1e5930b13a957ae32993fca72327bca8a957aa6172a544f6958513ce200c35f94ed13de0744aa4896b12024c2c9e995732b8a4e44af589d912324be2985c6bf10061554317930f0ea248f48285391920225ac47189e5152a0744ab9939103ba4c2c4e7807900924144a9d957121c2544a985c6bf13de10742bf85e10bb6181c4959415280a449c7ab9110aa9327b44f38803223e2634aa4891927e227642aa937d27a558669dc96192439552688f8995131956161eb9584ac5b58b44ed5585ab0a0f744f6562da24a5012a84d199238150de8f68aa9225d5616ac294372a1258b44e8806b03a2275446c88e107ba0f841e589e713de437caa489d90e2e2464897890120a240fc97c554993a250dc03589d511be0f844f390df079627bc47189e507ba2384473950903f2) (ReplayFast.packedGroup 6 0x15144e9855513c6279c16b825b275229544f78a8113821bfcb88971913ae240c9da90430912273c02491cb276207f4517949cae335c442ab854513a615544f189e705ae096c9d48a5513de2a044e086ff2e2a5c6492e89cf2cb6107494283e120fa59c4388923d13b622c445d85e1228e5c5c4ec92631dda4aac86782072b195c5e81c96352131497692e89d2ae331bfc4e08a810a8a274c2ab855513c6279c16b825b275229544f797152e225c4cb8c848912061a1c9c99717238a18fc7b689db13b243fc777926320724f3ab8bd71915025c4437f89030a8a274c4f1971309121a1c9c985570aaa279c16b825b275229544f789c12e2a5c5cb38873d0e2e1c44b878eef13b6401403f940324c65c1481c804909a242649e3927d234623847ac908b210e512c3b157198a8a274c4f197130dfe155c2aa89e705ae096c9d48a5513de270454097152e225c64b8b96710e7a1c5c388923d2e1e276c777807f28060814931908120a2468c81c970721324a14ac088df11ce46e480693ab025e4ccc792835eae2f0f8483e57198a8a274c4f186ff0aae15544f382d704b64ea452a89ef15022704b8c971700fe0f84b8757199f823ef42a289d313c65c4c37f85570aaa279c16b825b275229544f789c115025c54b8891a32e3259c439e87170e2248f4b8789d91dde276c03f820524c63aac7b99039008e3b0c84c93cf274e0cbc88c85ef29b2433c9d5812f02423ca49499332ae331bfc4f389c107c241f2b87c9d32e2a41f48a396710e2248f4b8789daae2f1bfc4e089d32e2a420491e83e120f95c560e881cb29395c4e4e780ff2e255c462c085712e215c4e024802d041201e49ce57118aaa279c2ab854513a6278c16b825b275229544f7857d15025c241f089d713a6270437f907d0e2248f44ed970b2cee22c4b86570f9dde49a49148f0123a93bbe7788eeeae1b56047f9894d131d5c2e4eb81cb29815c264eb89c10dfe0f841ed907d0e2248f44ed81cb2e0e59dca605707a3da24544cb9581131d5c164818fd1225e56044cb90eeae0748f438b871113b2276c8f992a703d64592a6ed4dd13c55c0675c8fecadff310c6228c3b1e364b5ab7ec9d10d7e4ee2799d3971e664f72b7dc83713154d1e4e9854d0e064d1ab7cc9d1270645349e050dfa1be200c4e856f7936e56bab7ad039009242642c889ceade7274c8e591e905c248a2b78c9d122364f02b77d6c31f893dde7bb95c0addb274cae59098add717847b49102add3279c23e854d29c159964e980e52cc95b9e4f3883727e1595e41b89d2a68f20dc9e55345a88a369c85e8dd71b464db46ea93451b3e4dac6e99347267e38a47158e2322f24b52b61c3dd2d855b8ea2490a72dc6595a945c21325155b965d48ba72bee484c4ed50dba9b65a8486d56e39752457c5d356e19c4e4b4473056df939e425c0088eaeadbb42e4b4056db86460d8cb2856d983a255fab6bc0e501e24f32b6ad38323b95b4e9c28f692b815b46104820b139e29a49755651842a5942b67cef928254bce97989d0aad34e5cab496cd842e273ab65c76d27c94c7662a85f518a557ee9a5934f19f6462cafd931ca043375c9a2909f20415af6b5e8d6ead93274c2a394e2ad8f10a44f18329054a593ab62c4851fdd5b0eb4889ecad833f7487256bf8bb22a342ed56bd8ee635b2b5dcd850f02360ab5ccee923b95ade3f787f71fdd5ad68789312aa5354a44c6508b93c62794105908aad67598ca0b56b193ae03fca9955ff93a6558caff551181ca3f1295ac9ed0d464ad2b00d6012a22273ab57c0671fd95ab69a29347204338a481056ab838a276ab54c9ef12a255ea98cc02726314fe682193f8a2670edc899898cad3b275cb4e8ff2a1074ee4841921cad4f4ee47a3921cad4b276c89289db0cae505c7a78f4927415a8e4f388370a9a4e8aa6acca5194e535432489daad433154629969f8bea05144ed569da1e25a6e32293faa8032764a008aa127f95a66ac09498ad2f48fc9d793ab207249f43ad89cead2b1d6ca5952fdabb24bf4926569393a2487453c9294ad2326fc1f089e6ad1f38a48518e2725a145de733917721395a366b787711ad95a2e22089f2ad13450c611568793da23048cd4f778bae508445e88b31fd64c027bacf751eee5082b42c4a9254d5a0e4f6890326b542eeb3b8361130d3aa64a79260a353410c8d4867522e14a9e25992a723f14d6e4f688c1100e4782aeec44d13a94f2682191a90cea4202762c9d902ba42047629078a1073d1c84190e69e3b3b2c78e5187a30e274cab1953510624f22908c9e7279a584c90851df93a200a48ef54f993ba1aec86952f992a2449aaccd59925f253e2af8d59925f257c2a46d2f92b325232a23d59925f2511aa7dd2f92b3253eaaaad59925f255529a3d599268d55deabb95dd26b544eeabb95dd22754606aee957723014b3eabb95dd259d42ce8598ea8a59b42cc966502dabba40b2853d5dd214d49ceaee9272a54757749515029abba40a285bd5dd2aee42da85ad5772169409e81390baa8935774a2450a1aaee5774850517daaee57748be5345ab324d1299fd2f9267d4b5eabb92d6a0434be481052d1a5f24b42852d5992149427eacc909ea5ab566496a5189abba55dc8c45365aaee57749b25337abba55dc99b5341abba55dc9a05681aaee306ab3fd5771839)) (q (ReplayFast.packedGroup 6 0x273c20f894f20123e4c540922b11fe2414403853f0aa2270437f942f208601ac03f920329024a547f697050c5a1cec1e483db29363fcc7b78f7126560f9c42e9127249a4a3c49593791f0a3e0cb39939911ce596ab82c90313ae274c482942f00fe24044e086ff2e0a5a54b7796710e2e5c3c4ec903d254e5ae2934d711150248aca4389db0a8a274ca47890313ae072c48089050aae201c2aa89e713821bfc954942f208601ac03f8079139e107c94a926113b2488c08094b913ca0b5ca59875b21aa4f1c7a88fef200e49a4130862f2e0a5a54473905f2e055a5648189d72e0a5bbc83e50d59206275c4e9890503962404954942f00f2273c3ad904300d6201c20f929524c22764911810100ca01fc4e090392b9a024c46094bea967274c032807900fe410c0e594b325d640e47a894a32b9952e603c89cf089252e2a5fc9e713a611244f282d713b209849b79675067e52faa47c62f291d52f64ec8919297a52eaa47d48f0aaa5c4454089c10dfe263c40389c10dfe279c86a899707b644ba86ac9e707c241f2a47d48713b65c44403855513ce15144e98a810aae270446c88e3291e27947e082d70c5e4354878857913ae273c0e5925ca1ab279c47189e504c2274c16b89c1100e523c47388e113b61bfca5289cf083e43540e596ef20fa451cb38923d13b25a5481c91cb2786410c035807f016a0f6c94a912f23f25592b4ac9d90dfe276c4f294a5139e435491e89c12ce248ac4e981cb083e3f044039695279e4e9c99a8f6f2856480c9e280c309121d6ca5b90812756040479491f329ea43dc1c2912ead2b274c8e5969523f952964e994a50092503aa43d711100e15144e98a810aae270437f89510e22521c4c788e111b2523c7e0969d2dde18bc83e548f91b25604a5a948ea90f5c442aa85451502155c3179486ace7275cb39941ea5f73d2497d4fb1abb2449c89289171f61521e48189d70e22274c4e086ff20fa521c4bb9584a90f1bfc4e089d31206275cb8a88ff120a201c9249421224a521ca4d57118aaa279c54085570a8a278cb88880d054a0a4c14d8eab13de591c317967b2e3e5c82b3dc9d313821bfcb3d93f8ae43274c4ed92290c5e270437f89051202240c4eb93212e2a4a0c7f693c3201240e495494c121315c7e31789e713821bfc38883e120f95ad6b5a89d6ae2f02c481953f993821bfc4c7912f2dee47c44cb891927f22762b2dd1ff0c6e539a9fcc9d313b648a483e90ff038e4754a7b816b02b64fe2b8ec997225d591e75589ef13c615544f3971105360a4c52382a5101a15144e98a810aae238c4f282d70c5e1bfc47188e713a6591c4e790d511b22384b8e965b083a15fc45891030bc24c0cb8b8f6924c6276c3888ea8ae3b1bfc4e089d32e2a238c4f288e711c25bbc83e91472ce21c4491e89d913b648a493192692856475481c83a51e0a4eac10391f320f243dc89789051206433cb8593332e374f3c80693349d5715547555293a19640846ea8ec3a6da4324af68d9e9d570f244f34f25a99a5262990c9d713a6072c0329320ae2315544f383c92e215c1e45890e4a92f03fc08191a3139d4c8699089d29ddb03fc08485dea643059405791e920724c82925cf611ece5082b75c82b21514f1e25e84c1278d503e9d88a2f239552564f38a5527515c46b8889e511c62a044e086ff13de52544eb890321de2534a07857d247218bc9fd84c72dd6175aa07d49513821bfc2aa89e72e222794471854513a6275c481967b13de43bc4a6894f130e20eca078a81242e276c2ab90d5139e492c0e3907d132e0f6c89784c9247149d609f90daa81f278c37f8a8121aa273c01689d7120627bc2aa89e70aae270439d903d04ce0cbc1ed91b92dda08347f7949d2626503c878524b93821bfc48189e713a659ec92593b3016a02bc4f1802d13ce099c9d4832f24ea46e47769496a497279c4e9967b13c601ec50293c3245240f4133832f1dda49d2a4ac9e30aaa279c1339495138227bcb8889e511c6155c2aa89e70a8a274c37f93a922464b0cb3d9507129e24044ed81cb2552492c4e784490c5e5c12925c54513a6276c0e5807920a15256b8889e50aaa15145408557292a18bc92557099dca3fb2b76c9170fea44baa07c9ef122a503c7e791eca497270437f89e711c6274cb3d89ef2dee276c0e5924b2dda01e44e786ff0afe4262b76c6ff13ce47644e996f713b6072c37f89c1130e5bb437f89c1131e2534872857111625c22990d4c1213152564f788e30aaa279c2a289d31502155c4e086ff2cee240c3179715292a59c439e8711247a276cb8593212586492c84c53218a8a274c37f89c115025c542ab91f123aa27044e99715120659dc8289321018a5c3aa4ac6ff1382274c4f797151202238ca4a894f12a2276c95490512e0a01e422489ceae0b240cb3b9051246601e44e785932131525637f89c113a627bcb8a890311fe2404b3b88e313ce4b0c4c5924b1056525492695d9262152564f389d3292a527403f93b321b24e4c954916909f2276ab39c6052ce6433c9c9815b1d51433e9198a2527ad5c463179710a93b0bcca4e52ab9ed23fcaa5dd4bb13b15276177949520023fb27d8d4152ae23ec2931c9d30396498a754c9db12a25012947c90113de27649478919252a3aa48935719929e3fba86ac9d71206162c86a57118aae) (ReplayFast.packedGroup 6 0x3fb44ed80b11deb25443889168ae0727b4b8183db13cd4a6603f807725315c0e4f697030aaa2a2c2a68ef513a2274c1d8806b2b9249f4b3889d51066238c4c591f111c6468ca1089cf0d92276c9e189ef247a062c94b810701fa517a9e1c3c513d9445615793d0a4fb2a2c1ee907cab9327b4ae489d4ae070f744ee4ef5acb627b42aa8a8b0a9a27444e9806b239640e477a873b078a29744f7947f248a0a8cb8191c12236006493e875d139d4916b8592452ce6276a77ac9ed1dea0f7483e4ef593a2274c03591cb13da0f1452e89ef28fe1c4491e89db03165c2cb81801b2346273ab78c9d122365bc477a8eb523815abe04096ae9deb274488d96f123823bd4984565bacb644544e8514993a2417c03b8063270645249e0505f93a247049dd808322914a6694c89d2a147446c93e55a993a201aca978ebd2b5150964ed912525de50945519416a377111c8dd56a5a24a507a8d6d3bb1fce5c02abac0292aea009c88d85d6a88f4ae4a234fb19f62276a7b0cf6123593ef67de96a4a5a34b448515037a06e3132b3fd0371895409e813967ead73213442889f2ad2b164c4e781090b1e275ab2dc0e913a6153c07889dca22b155c88a89dcaa7f11eca9f52bf8fe64afab74c4972dd159aeb3589eeac9743dcb254ed19da22752aa6cab72a995736ae689d2a95b171ca56545583a65152762cec513ad5c569339714acc302c4b3051bba376274ab1ad63513a953d638b94f4a93352644ea510da21a274aaddc06b2b7543d687a89d6ad071accb4156edadda27b2899d26722655566b3b9558aa2f499ca8b564f8852593ab14d62913ad3fe60ab8ff8abfb10a4afe55a580d65692a01c29f28054c7e01b931eaa07540c4ec55bd883a56f2b0dd61b13a953062be94c0a347468c4ea570380ee5c0ab6dc3432db5433e86789d6adb35b644ee5649ac92264281ad03513ad3dce7b989d29efb3df44e74ff781de3fdab39c95122d14de66b7877b1ad949a66c48d8b24d23612a86c90313d95a06155943d224142e6a2490af21725a044ec8cd32bde462c8169349215a4d8485a96ff1ace31746bc90bf1b1a32bc6d48cc1217a4da4a869020a51f23744d9898aa16742cca2090272cfe40dc6258c6525a632cc664935f26b2512485790b92d0230cc6238c61268632c4662935526964ce46b4944324e642b485a8c4318ba42fc6578cc126ae4d249b08d67291a359480a92d926d251c46698cd125b64a24af791889f0f212c7c357058d5e434a95cd60125722792886c54509064f2ab85d70b13a54f1e89883ad23e2263a8ffd1ff02b227728abc9d30a8e4f2a898d677226152fe96a8e2aa567055c9594f3593da230435d91e0ae1f47c44c651a18ae2560292fc9dd0aaa1af48695455838a07444ed945513a53f0e38b9422a65f4cbc4f64fad994a4e4c653527793a6072ca3252a793de297c9ef4fe7a3823bac9dd56d593b2056cb6a570385460d949d64f51a3824eec76f8eeb2e01435652f835e9f5f43bc7d78986ab77275c82180692b764ed2a43d4870aaa279c1e489eea81f503c4e954b3a1ee0e2c89754b99ece52d2a40c9051206433a934cd832c06404ab85c1cb29ed40fe4ec926127f950e67609438a587072c4ed86c9284148ae93193b123fa276c76f870d1fda3b0475c91dcae230cfc1a193331fe20574867548fa07242628b6c32722d9521e2a289d30aae1554a4389db291e241448088ff1206275cb88922b258640fc91e970aa07f275c0e5903f29814b0e4e9890313ae072c4f389c10dfe23644a692c3131620ac4f2925d0afe273a915c54513a6275c0e592a929815c46a4389db0a8a274ca47890313ae072c48089052e22201c54085570aaa270437f922b24d2403c46c894d13165204954942f208601ac03f8079139e107ca5c929513ca4984a5989d921aa488c90181012666507c7a8970323e63f9c95391b106f649daa40c6ff138215144e9855513ce253446c92c3201e2a04915890312022414a408fad0e7642627d6cfad0dfe27044a688d911fe15544f38fc3283e0f2497e54818a8a155c4eb89d3039620ac4f2925d139e107c7c98807150214fc2aa9039087a572c931904300d601fc94a948124be27640ad9223254e040499991f3070246c2a40c9d70a8a274c91e97030202433a934c9c10dfe49a44a7948113ca48d6471882b13155206934894f1f265c44540948713b615144e9948f1206275c0e588ff1202201c2aa89e70aae14fc2a889c10dfe0b5c92e89cf083e520481c843d2396498c821806b00fe4a5491a91a10e7a1cec38b967113b25c3c95391dd1dd240f28d0c9c113a6201c48288ff120648ac4a789e705ae275c0e5925d139e10f481c91cb246a410c20f806b252a01fc4808f9324be276491192a70202468487b8125236146864e9890313ae279c16b925d139e10f481c91cb24be01ac82192951382468479a92eb0eb62304a5f51a1929e1bfc8d0525f929e270437f891924f646864f383c907c2449c83e885d234148d64eb923d2726056c4ec891924f648d492f8ff30b5627cc42e9157224d497e2d88fd913e6217492f54819206275c2a285570aaa279c4e982d71db6072c92e88ff100e2a044e09481247a4e4c0ad94bb13b24f1c48c92351ed652d47f990671fb20f1c88654818a8a155c2aa89e713a60b5c48189d724ba))) (q (q (ReplayFast.packedGroup 6 0x5d9cb6e50b9a9aa5d9c95c974f21714086ba79020a68b5d3c9a25599ae9e5662af8d74f2be15236ba7948ca88f5354ba79446a9f75d3ca7d5555ae9e5552abbd4d52ece4ae4abb513ba9aa5d9c89d5181aece4602967d767259d42debb390b6a15b5d9c8565011a5724042809d2b920254286a6a97672141405e95c9016a2fb5354bb3917ca14b5d3c8525189aece46229b2d76729aa4d9299bd4d52ece4cda9acd2b926b14d06bb394d526814b6ea6a92daa59b4b34a6a9440a87f5354966943eaf4b535465757a3a5723592bd0d74f1ba540de81b8c64a04f409c619579fa06e319abced4d519615e6ea6a8cb2af334ae46b35797a57235a2bcad74f1ba95e4eba78dd6af23409c618578f9ade1de46b657579752532cbab4fa59f663e92bc6d6ed2e314c260319308af1716442bc8ff2a31f1c2c8c75197ae9e35fc6bd8d931b4e42f48239021291a37549229196af134eac8f782592b555e1eb2d8555235a3dcabc2c9d700d64202bc1cf350ffa27b2bc0c15b20914ac61bb89d120c6022cb2d941924424ac2bbfd5ef13a15286a509078aefb0b5c4f3577b80d6276c0ad907923ba5b549948efb016a4e92bbcc9e71c4656b4949577796e628ac5ba5689ad123092bbacd751b124a4eba79292a4cb51d49325773a9b6275297bc9e713a220dc2a390fb2ad611d4a7052f993b227bc97c871f25ee4442bb8d0272ece535495c974f1862311c6309343196233148c590a7215e5b746168c4318ba42fc6578cc126d24d449b08d6713b633eca6592d9205a40548568d6525ae35ec99d8d8d25b636a499e904726ce405c6c492939b4a4a4abb7c9d52932255c872576d93b602bc8ea55058de65412ac2c9772b095dae81c844923ce2792bb4c9d50de25cfa936c8df138a59fe38596fa9f5b27548b18a77284140ee81d89d8a06740a4816909b17522e9cb728ebf2066274a8a7d14f13c54b3681b8c6d259940de813903718623eb44ec967f2c033c6c61d4fada04e40dc9448c30a9ab53547d689d6a5734ae44f1960124da27929f7c86127dd409e813976797da596c5f55765a14e42bc8588bc1299640b2bb1c9d11fde49843f8921caca71fc47f7526da4da594c4e75761acb65382bafd0f9272d5d768bb92c8ace7276c38f9672aeb72364bac4fa59f4a3fbabacc95713153e1e70a8f871c2d5d5e27e89daaeab31b49a156039afe36446c98d832c0635e2b70d09f25aa38a4b7057539fca262a7c2cf852cc55b363ad96ccaea3111c2c890989ec742647b1941cae9f374487c8dcea917522c0a29296a94f2384a53574daae64df4893574b8bbe3da495057498f6a278ab83c62f2c755afe46c88e1221e5afcb8385e0ae8f3c944ed56c18bae5b04b5f563b8dca58eaae3d6952b8e45c2ba2c77d27c955f64ed95d92a9655f297cc9ef0e3e4be2ba1d21323995d0638595a4aa2b279c4df93f29f4f3e9ca8a8feeae4f27b435397269e473c8c8fe54eb85420b7ca75573f9f9a29aca4c4fcda83a42647e69124ad2b5a544ea4fe1930e3f844c6573d931a2ab44c7510ba072111c88591caae77275c03895e2a32f35d49b68d8f1b45491e9239196ae7327244c35737a24614949d85319a6322742a8dc9db19f24c74a8d547793a620d4a3b53f9a7f22742b9ac25d239d5cc68c985cd2e61520e81c84472906535ab99c6872e633db49e7530d83ba077c98689d8aa13596c26889d122365422b97c9d1054e4e2a8a1c9d920f247cc8a185deabbb44641a291d92bba27927f1d0991fc64f3ab96d65b01de434a794c4d51e5150dea1b89ecab6f27b445895b6ae030f544f34ef19e063bc4b80572ba3da1a342ef519993a24f648ee919929655ca699896d4ae4f27b448c89bb225d487e0f5921f13b21cb44f75725ac961a344ec57238afa55d29fcc02723815bd602489cf20723b44b7a912528395c86072907ea5235a542be9080aaa35544948571f8792279a78ccf1d1e3159ee4f7913f122e213c92d5489a912506ab82c6f92e09591e4e4883313153aae353914a9e5346649ec55658c5e1aec83e51f994764f5aa2fc9d50afe468aaa7c027006e553aa3bc44d2795553eaa789e2a1f343e4a3b55e193a200dc9de53c38dfe237c4c75697854a0aac4f1842913a15bc689893b4aad7274493093a0aaa3403caa84f7f9efe27cab3bc90313da5c0cb3b854d07b6279aa15d2971e1250aa78bc71713b227b41ba93d11e2e53d2922cd852c06360aae4d677120627b4b81854d07b6279ab3bc90313da0f744ee4ef59dea276ab81c90313da198c335867113a65c0c4849677078a27bab3bc9d503aa07444ee81cb13b649f44db87111d52181c826c3c507b641344f3570393a65c0c4f2965b120627b433c86770cc619c4b3b83dd078a0f6c52e89dd13de279c2aa89d100d63dcca3f95c92396491476a82a3275a55ac9e88243048a09244f196f12d2d49164e98f732b9249dca449244ab930b3c16f95c8a09b27bc4a8904d0bd621a497e53e79ed64f9ab38c827129e262a8f3c9d324c63cb416f806524ed5c0e48189ed2e060f744ee5703ae06240c4f686770cd619c48f396710e864f0c4e981cb13aa276c47183c507b657829e1c54d07b6279a8f3c3d303aa479ab38d671078a27bab38d27d234a274a93ec9b72e295c0e48186790cee198c33586712cee2424b8155c9a452) (ReplayFast.packedGroup 6 0x27946d895db232d55466129551184552860ad81cb13a2488438b94f529425b541d291f29e1f418c93b532d9b624114996909d13ca57cc7875801a73a084c7d757ffa15e5b72b11c9ed115e588abfed56d232d5fee88c88e329ce2792805c8b9201558de4f686a72c6d551e70a8e171f0e0eec1dc90052a8d5fe6af990051f0d42c685390b0afef147c9e785232fda1b24b2453e1a3e24f82754d393247a3aa2bfad41d07ee5082774c21327393ff62908986a7bf27b44e092152786237c8918ec71ec650747f590d0a66327bcb4a89d513a24264a47976b1ff23f9c9988121025e00949ef8ffd05f627c28e8d1d12f7952864e892210e224c9ca508ed901160484b6a8ee927795fce4f18cf92f22311cbcf89db263a3184862979b199246349a593392f2e429c85796dd185a310c62e90c32f3a33148c5934926c25e64b0192cd23064d646c1944329aa4054bd18d7b2f7a36349b38da9267a411c96d933b25ae42b48168ba9174e13ec27b97acafe33d2c80e557b93de4becabd57efa8de128abf6c5130a42506aaaac9db03d24754bb680b51df93c3e78795551fe15fae779914eafd3275c05a815b038642048ea85f52d2a4f3aaf4d5e91fe15f9ebb38cc0afcb277435890d2a72f0fe41f89396a3a347449b357e393ba1ac483e55f1af465e64af857dd93c64e64bee93dcafc3429c85796dd185a310c62e917b18aa4b5c36b90ad175240b2befc9992c2d42a641390a8afbb299cb66939cafb7448ca47940ea9cb2744a9780832b654ad64f68903256a3f4434494e527f5439e9ec838723b9482e09f8ff0a403279c888913f2c2d51f61bb947caefb0f744f6542da17e5e9466092d0a5c3238cb23520fa4421c448ee816913b558de48c9436ac1711f424b85232222585a77ac9d127f20a8c4e880270092486479693b1281e3bd2af3c9d1004a02249dd54f7a39653dcb7a89da9d7354bc75c95b2a9cb410c537857721e2273cac08fe10092263c891895729c9478e87b81cb27f61a248f15205a47a4a949fd55abab5627c40599204a96b275445794b52b023f844c791231fd6579ca0751e3839627bcbea89d113b2478c0f491232e1e582a8ebcfed13b648a4bea89d120864c9c8eb81652c6e4fec0138a6f139d41ee4f1803729b13bd6b8b8ef4a8cb44fcbe78feead075f544e89043248e0a8cb419464a3c72764bea89d1208628bc0f4940f008e012402289cf14de4fec8f1907b1d4e021c9c1810f241e4b841d0942cafb321a4893568393ce20dcb744fafabe640047c3560b93b24a9cb0591e2a3a34b6c99e50b1a15e42c45e195f720593eb67d689d4ad234db4bca5653a15a4b5aa72d40f13b55686ad089d0afab5f5438389d4afab5f541eb94e513da240c24489cf2ca629ec24784792d2247444f796ed1fde253c7d7898d2232448cb2a968313c547461e597d4ad2353944f696912fab594c4f29043091211e4247848314f65394bea89ef13da27744dd91d105c6273c02483452caa278c40397d92efa480490589db07aa279ca70911121ce474c9149007227d5f66a7289ed13ba5f544f789bb0912594c23c848f14f647440e789db241615541ea89e6a3a327b44ee89bb139e240cb768fef129e3ebc4c69119104e279c8e8935b13c55f561df94e514f65f52bebd125282d47464f2804905ae4742beac9ed2f662752bbed65b0aaa5df48e557b3af662772be9c827129e2642bb0c4cb098e53829d2d3a523d2448cbb057d18bae17847b495d2a9cb0f74a7257cf929e2632a1ccf0328723fb2b2ad65513c95f0e2aa965e9e1f36c44f28f0f2a3e4cb4be157cdaf9a2772a72d4e513a95f364db916aa9cb277437d862f2f5e0f6c4f350e793ce43e412e90e70ffe278ab29d65307ae5392be5d4d52f834cec80a92db2f464cf46bd93672f813eb68928facacbf26f4b2f5593af4a564cbd1568f9b4a367c9b6936b2f2a5e8496ad09f25aa5a3aa72d653091e11e44ee83d529c95f2680a97a32f8f35ecbde57c59afe35ec6c897bca9cb279c2aa83d1077e27344f689ef10065392be1d19721395f066c997bca12f273c7579097001a003c4f857bda02e363c9348da92f795efea6a9014af7b411c94954a3a9524272babcba72f625d5ca515013a6d65e82968ce6726d24b6480a97a31aea36246d28ec32526432cbca909d2f26427c72f8e5d1c52470c96894db1c4e4cec96a92db2f424cf4932936720255d76bae929eaf774d24bdb9446af734d24bdbd3612f3153c662a94f118a55eb64f18d83256e5eb2bdac9bf22555ece3179486af632ea4b8b8ba6af5f27744e49134af5b3634bba548793ba2704a4390d2ae3320ccb9c57a798aa314c0a197a6aecf42fcbd2569b8ae65a6ab29d65307c2594cbb38a7b091e11e4b8c89dca4eb315493a8c52af572dcc2598b74af534054bd157a7827a27c2b8cc3db079227b44f789c112065bb4b8c973caca75d9c53d848f08f2594ab3ed67d1311510605691e8af1b5d5c5d3565393ce594c4df89c91f4b27b41ee89dcaca7594c4f3883313da240c401973d225e3e949f8855513ba0f2cbc689eeaca7279c41983dd078a27744f785552ca6262c47189d4aca7279c4a7965329c942ce9a48d9126c25e646bf57678e0e275295ccfcb27b9546e88785e2a9ab5354a8d574fae9e4ae4bb394d5216549a695c9268adbb)) (q (ReplayFast.packedGroup 6 0x55dc8508d8b1b4a3b0c93297952f425ab2a95cf9b12d625dca9e952b27e23d24a7f4fada08627bc4ed9757078a0efc1e589dd0792279c4e886e913da1aecb90907d0e1a27647d697f5171e57bc85896dd204e3c6c6168c492f3e579c669922122aa2f0c866929f1d1239f496491771c4634cc52f8cf913aa31b498e92d318c25e6c9a1943f2f3a460c6659359231a4d2c99c97971dd649fca72952d2a5e0a8476e95f32f6240b485696ff18ba42fcbd28cc723164d249b097991afe4d34aed962720724b74a59967511fe22c42e39498ac4f275437490992c4e15fc36497132c8e279296ed2dd25bd576e04389db0dd227b435d97212ff6238c784815702a63f04aed98072f4632e4bdf4eeb93aa410c4f783c5077e0f2c4ee83c913ce1ba44f686bb20fa1c34bfa915529f2278c79a88c12d0e3e6c47f94092cea3baca3394992fba3f749c785e2a8cf27b44f188c128125a1c2e2857f2862128424f9467289a4f8c82e8aa510665d6ca5653e3a812278c4f693e3257e3f6c84957dd93c61ba4a4c909928423f747ed90390d92178c4c59647084621c44f289cf01fe5f72775d04313de274437489ed0d765c84386919f13c62304a0489d522323bac98c91c12636273c09c813b0afe43542f190f91fba4e5cb1a519fa77604b48cf4eeb93aa238c4f288d922321c34910963f13da1aec4f188c128123bac79691ef0b8a15fc87294ad139e3f6c87c804927c65b348fe51ef813a3bac4ea88e313ca446438689d9244258fc4f686bb13c62304a048f352262410c8f7900d1fba3f6c2f18423139e03fcb1480492fba4e7487c8edf042a57a28f7c9d511c6279438689d9244258fc7758f2d013a021c88c89ed13c6230437486bb2e42410cb7a94ef276247bc9c18ef125bf4b7c95351efa0864ec48e589e51ff2488476a8edf245647bc87c82591d624e5c904816d27395fd637489ed0d76275c481969b300d3eb64ed89d113de0f2c4ee83bf0dd20f144f686bb20fa1c344ec83c913ce4554b9090431f5a230445888bb13c654b4a9786e913da1aecb90904313aa44947848f252ede5fd4b1396952c8e273c81c89e52c6300a4b184f098106446447189e51e5a0974b7a93b123fa4ebc1028f0727053bde77b92a71e123bec9d94fad93a230ec7d689d713de5d5c1e589dd13b60efc37483c513da1aec83e870d13b24884b3a963f23c223fc7cd94091a66334c67c8cb9259a460c9ac8b8f2bde42c4b6e9027188e5e7c38783c913ce45545e194f90ab2150cb9090cd253e3a2473e92c922ee388c82189d518da4c749698c612f364d0c664979d231a33149a5918b26724d24bcb93612f3235fc9a696b31e4a5a542bf9481139e50c424f944d1dfa54bc9c5818f0542308c98595f32f953bf64ea857f13b642a463689d913a230ecaf78cd313de2e3c82189e31dfa446c2db8c252fe6551c7d786c92bfa3b7cb104efd8bb25b047ee975b10e2424c7c892acad67334c67c92cd23064d645c789db13a22764af790b12dba409c61d8c472f3e31b4969979b199246349a593392f2e275498e8c6126865e74662918b26924d84bcc8d7f269a44c482188d912d6238cae896c113ca36c4616911b18864704a6a90152f46551ca75914d2be65ff2aa3cc6d13aa27644e895ef19a6276c5c789e32fe6105c70a8e172a8e215c7a48f4d2d653eb64f783cb13ba0f144f686bb299e276c1df90691162240c1e489e72d0e278c374907d0e1a276491089d12e424554821952f2a5a020cc0385732d36526488c8fac9def3bdc78193b29f5b458c7d6903913ca3cb412e91cb276247f49d78171040a3c1c77e580793da1aec83486e92206255c87788d913a95d5e4f7975707962772babc9ef2eae0f244f3575793b65d5cc03980913de3f6435d83c513d93f667ec83c513d93f664ea88df13a21ba431d9721248e22fc1e594f910de21d44c59215270e23f447f89d72ede3f648755809877e27baa19c9d1248e46fc957580793de0efc4f7980707962772c03c9ef078a601aa30c61b18dd58feb1f89d8b00f5d5c4f783cb13da22fc35d91e111fe3e6c898906913ae27444ed86e90c765c8482194f920fa144c38689d9300e15644ea88df1e4a5a542bf857127ae273ca18815f094251841ac9433271223f44f187b72a5a5964b2a543393aa27b435d91e111fe41a44eb94090dd23f548ac91252ede3f34bad96472a7a40e4a1984fb2e6d601e1e489e6aeaf5d5c1df89eeaad342b4b7f575793b627bc4e897572cb603944ee86e90c7653e41e289ecaeaf27bcbab83c513da410c86f83c913cd5d5e4ed89ef078a27bc1e589ed117e27bc4ee86e90c761aeca7c907d23c241a4a0496750a26488438688ff13ae27644ea88df0792279cbab964713162794891887111fa0d641ae8fd52ed25264b7a97130b8a55a48fe575793aa237c4e889ed117e478447f9409208647c4364976f2c4e5fd47ea9039139e4a9c9c490ed004e486496e9108ad4b1bc447f96a4af9740b461690ad18864b5cbe5530ba6165d5ac02c7f129c1577e1ee89dca3d3596cac154b793ae27740e889d12a1e03948f894b722463becb24913120a25ac40d895a9139e3dcc8f489e32072577aa5bc9dd13a203944eb81d1296e4ecc0d880b5035642049e9812f23823b848d65803a246481abb1c6ad2ec5412e825835eabb7) (q (ReplayFast.packedGroup 6 0x4c4bfd89d4ab9f22eca8989e32442274435d97210396410ca8d868d2b9e5c2495a89e52f6a275295acf73015e5042b84d11b005217844e7857f13a950464e889e3229a09749df941129b23bccb8455cf8d76573c4f292b52e31573e4e897212b9d546e0e589d1208627640ad97812792546aa89c9e32442274435d97210396410ca8994e524fe56cc4ec829705424004386891f23ae44fcb8755138cea278c91089d10d765c840e590432a2605d4a8d870d0d1a178488d91c11fce3b8493b932713ca47c4b9e551ba1ee2744b1f96d5229a0db48e0972522361782a89d04313a21aecb9086752ff243dc4f192212a261a342f0911b25ce2794bda89d4aa2727444ec815b20f258fcb6a914d29d647044f2911b11ae544a860c9d10d765c840e590432262240c47f978113b2430487a96b12352275409b8135139e525c7f389e52ed64b9c7f188c10846546a860c90319724b344e891312f0233444ec870d19f6460c9ac94cb28922f0c85796dd204e4a246168c492f3e1c5447f8f9b0ab23d6c35d97210396410c61d8c4318c65d54862979d2f36332c662918d23164d2c9a4933926c25e5cbcc8d7f269a589494288c1116224ac6c297731b2243047f495cf13ca36bc4199647208a50c4b4a93d527264ff47a38f872b0e43944ea5587ab0e25546d38fef217a3eac8108d6f24e25e52a18cdaf13ca361461d8cfb19722f0c5c789d10bc250c420983f507e20fcc1f794c9271a4fac80e886d0f5e385c4f9974f1e7a5182a18d43128c6127c797944b27fa3d348448f6d2841573e0e589d120864b9c88d91a90bc13fa64e888c1250a072c82192b525ce446c8d485e0a56b279447189d4a5cf278c4e8825d29d649dc14b92e7277d4306a659449178642bcb6e9289185a310cbb98c5d19f6409c624979f18c64314bcd97552f3a332c8c6934b26725e5c662918b26924d84bcc8d7f1b0a36444f192cd23064d649a68b8f13a2410c2dc8597221e1a2c5ba902d215a4b5c99d90c12f4a33049b492d9202a5e8c6bd8d8d1b52411c95a97db13163fa46cd95cf1b5e465c9a28e171f0e36244368f4b202e4954757936726824cf2ae7cd8513c6523ca7591e71f5e573cbba52b5971e2744ac088d718de2794bb894eb1f5d589665c92cd13a25e0466889d90e1a33ec8c19359299651245e190af2dba409c9448c2d18925e7c61d8c4318c64314bcd97552f3a332c8c6934b26725e5c662918b26924d84bcc8d7f269a072c5c794092c4a1a3c346977316ea177ca8e85d918ba40b4b4a89cf223642b49ea92c125ae059499d90c12f4a33049b492d9202a5e8c4ea90e523424ad4b4d89e51b5e20ccb2395871fd2465c70b8faf10da0834b0f924ea56b5a544f18d83256a279441996470f6a47247f587552c414ad66bf8d7b1b26273c871804905be4e741238215265941a64f783cd077e0f141e483cb2eae466c35d89d1117e0d6cb3a906923c25024898978113b2589495a86ff13a94ad64e891312f0227647cd88bf03961aec8219721256a41f4869915524421c343468ef7289e5ac48d49099139e0fc42f1544f917e072c35d89d12086177ca8e85d92d2a273ca18911b27aa127c0b2944f2ea6278cb4d914d13ca415c4199647212a23f2ba9c8bf0f724e24ba989e51066591c84ad51523e23f947d99094aea7275487190e522465d4a95ac8df13a95a6e2ef951d0bb25a544e7911b2d35518e4e8911b28c650c2b4dc04929ad5e060e59780a33727bc1e6904323360efc1e5969b0c5e2752b4dc9d712061bec3fe89e313a2491c35d972121a621bc7f0969b220615cc9fd92b523815a6e4eb89d1263e47028cdc9ef079a5d5c1e283bf07960f24711919b0c5e27528cdc9d712061aec8cd88bf1fa21bec699907d22aa5a6cb4389d4a56b3da489b568799f6532ca248bc3215e5b7481389d12e42275ca678fd12ee640dc4f790cd253e3a2473e92c922ee5a1c6c289e32b1232dc9668b8f208644ac2be89e51b624c4c9fd92b513b2334caf79183205a4d6485690b52dfe31246318c5d2eaa4314bce979b199633148c6918b26964d2499c93612f2e5e64a218d7f1b224114bfc95811ed244dc8e08297054248a47b991e32b023db49e78c6d205a42b446c95d125ae3dc47b48cfb1876178499d90c12f4a33049b492d907e2405475797a3214235ec6c796deaff35f6c4c356df9b525f146368c3b19f6560446c8f6d1ed257449e785e12ee249941f896df2ff15a6e4eb89030d9e5a6c877958113a95d5e4f790cd253e5d5c1e283bf07960f2473e8e8913ba279c71192c922ee3eb4a7f91bf0c5e2752be2d0bd219657b46d157e18fde5adc89f8959131946fe4f687fd1b0a278c4e8924713b6277437486bb1a6633e45c7904329f24554b90907d10de21ac5e1927f0e1a385c61d89d919a657bca9690b1237e3ca49c596dd139e409c623979f2fea22c445d893729e25ce44c68fe118c23c244ac86cd220657448628c6f2d6e2ea47be93652fc25e6c9a1847f26ce42fca1f979d19725e948c18ccb198a33049ac918d23164da49a5934925b24ce49b090152f2e5e64bd194432f895fd62eb857f13a953fe4f689db13ba410ca7f862f13a953fe4eb89dd0dd21aec481969b0ffa278c4e8924729f25c844378fe122065ab698f91c09f5b27bc1e589dd1f5a18bc4ea5265af26) (ReplayFast.packedGroup 6 0xa401b88b11176273c23f84990b0a48142f0968123e2253c4a68fef1fe6401c7b493fb03965db4941940f20724e9ab40c98d131e448ca0790392c69476e48186b513a22304a1b91db2d02265c8e0898d131e446c891940f20722754b1a857d0bc559364ee964d0c5e2752b26d06f13ba1bec48186b520d23e94baa89d1208643fc8a3907d26ea0e241cb83c52382446cb2697ed13c641ac98f80291176273c23f85850bc24814bfc907920b63f844a68fdf2cf55fb646087fd129559364819043122e265c4c6973d224644fc4f2940f08fe59329bac6fb12062744821978313c64dd4ac48f95248e1fbca3297ed23814dd64818917132e26344c7973d224644fc88c847f239759544e7506f87ae41bab56c9d12f0647844f192472d5941be1e890692eaa27441d7906f23965e044eb51cba0d227747d291cb0a265c1431789d4a0df277435d89d90e2e2464a7e906f2e4e0efc1ea9374a0df27744ec87170d762464a7e8fa51f3625c41df83d5224e44444f351cb93ba1aec8348fa512061bec8e589d90e2e24648a3972721ae41bc7ca91030b7a5c041df894d2721472e4ee86fb0d7641a47d291cb20fe18bc4ea51cb93ba1bec48183b10d7641a47d29755039e274482193252766472c057903907aa279cbc189e329ca45348e0911b0052273c23f84990b0a495c4a788271326275435d862f255e17844589634ad1f491c4f1802923815f16b0495f52f894d9684e8e5d295223b47be95d126ca4cdc9b190152f4635ec80b8d8d1b125a3abe2d7c521394c5e84e8f7d2951486e90d89eca4af27b47f796b724ad486e8f6921b13da478486f9509262d5d264f39247055e5d249f95217a78a1dfc3c193f2a3a342b480a92d72f464cec6bd91d0afdb11fc01489cea5ff437ca8492feaeab276c83489d50de25d547d2c9b713623e92baac9d513b641a44e8975512a25fb44ee80e507960f741f089ed13ce5d5c7cc921713ae5b64ab992fb2af5485e4f692170d6a240c46c88e12a225644b4e57ed93b641a44ea975512a21c4497d97ed04020f2c1ee83e113da279cbab8f992af744fc48b957aafdb276c83489d52eaa254438892fb0c5e2744be695652fda506c35789ed13ae0f141ed8a5d13ce51bca8395af21d23e6489f887110de5fbcabd8fc71f9643dc7d4911527b951be83489d513b65d5438895650c5e5fb4a0d97cd0d5e27b41e28a5d07b6279ca378e671a6633e43528cd318da4c7481b92d32f3632e4664918d26964ce4bcb8b8f13a22764af790b12dba409cad68e7f1d12433496592c9287e460c9ac8e2313ae596c8318bc32086236447088e32ba227946d88c2d189231849a1979d198a462c9a493612f3235fc9a692b9071e0d941b195a12f625824ab6902d213a465c85697a32dfe5efa95cc8e313ca23844f689db12a24bec4e890432fde26348918f99227e55ec49190f72dea44949e893b1282a0a8cb8b57ef9f364244bf79434a8df275c4f689db12a21c4497d89d111be4f0ca8390e91f3644fc438886f10d250d4abd924d094643dc7d488f928de4f4484882af25715d561eb83d113da27743889564a0d327bc83483c513d9600e4eb81cb13aa2774821965b20fe506c352922113b2056cbc0929123ba0d9485d9099011648a4c01519ba50a446cbf5d7eb277d41a64f7906907962772babc98d1316240cac289d6a0d327bc83483c913cd41a683486ff13a951060709440a0d341a44f783c91c460efc1e583c5079a5d5c8cd97550c5e27528bed03725a65e6cbc89449215e5b746168c4918c24d0cbce8ccb171e49cc85692d7188a317485f97a5198e4d549a593392f2e274499d92db19864d5c9a493612f32465cbd1901525b24da48be95ef19a13d1e7a38f4d27f95d563fe89d1248e433494f8e891cfa4b2469986bb13de410cb90907d21a6455486f886f10d621d42ac8e172eaa5ce47f0943313aa263436791f11fc25ce491089d10d765c844f181cb208644ac47089e51ee6097405a80af2a365afc887958f1fd2446c9429410aa3744ac4f288e122322744b9081cb20862764a8d815b2f0255548e091df23da3b947719709139e22c49b79634a8671aec4ea867520862744b9090df0ffa278c0e5912b11c227947b980b52866276488791eb2e124a1495a92e6a86744ac4f2904313a25c8486f87fd13c6491ca19952d238222c48f39709207258d2baac9d10d7644c4481893711fe24b4bc089d90e1a27543fe8d8519f62744bc08cd120865c8486f8c3b299651245e190af2dba409c623979f13b24a246168c4318c64314bcd97552f3a332c8c6934b26725e5c65c8cc523164d249b097991afe3644966918326b2510c7ca81cb171e53047df88d92ee6262c7f2895511fa5adc8bb954118da5dc2a60c9d92ade443c2ef85d92982518c9c98f2f27f941a6834862f13a941a683486ff13a95f1667d92cd206e4b4cbcd8cc926be4d64a2490af2dba409c6238c6126865e74662935526964ce4bcb918b26924d84bcc8d7f269a30b46218c5d217e5e94660936925b24054bd18d7b1b2636346d490472f8a5dc493297f11f0d41a64f783cd219a4a7c1df8e89078a39f4964906922ee399c1e48e23079634cc52f97572336072c35d89d120865c8483e90d322aa488486091e12f0644b4ac488bb13c643dc77b95132b9e171cad497f92102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e94660936925b24054bd18d7b232e364cbde9367267a4b6c99d92d7215a40b45b98b75096e12e4a64560bac1641bc4f689d113ae41a47d297552d5a5e045308383286a5fdac01ce67213950d607389e72cb6275cbc083652086072c89e8f132d2a056c4ee89d50c5e1bfca1a912b2836600c35289e5243e1c44a7a88e123ba3b14b6a942b265202d416791f11e5659247f892072e35508ea0d8a8f28455fde4eb89d12f020d9483192292086072c89e8f132d2a056c4ee89d50c5e1bfcb85851f0a465fdc84c93cf2c9223849f0570ba0c63c3cb8589e5224644a2b05d0691f4a27444ee960b13aa5c86357862f0dee5c82b05c9dd20d23e94b0589d90e2e2754b65c9dd0d5e18bc37b907ca40b47c41d5898eac17274483789ed2c16277435796ad20d23e94baa904313aa18bc2be86f720fa43fc8698717240a1c747d090e7011a022cb65968f11c627941e883db1ee65a0c79689e724524704a0794a50ab2401488d9039139e55349e7847f20d604b4888946513c641e43f690f727ca1db43b4876f2c0d5a3e4ea86f723b240e4ae596f3130d5b2e4e8904320de27b44ee86af20d23e944ea86f72eaa18bc87f907d0e2e15f4b56920521ce022c0468fa12c16073c0e593fb26260f6c4f397f9225623844f28f2d281e529481c89cf279e1264ade8f6d28ca4444aa6970d20d6248c4f187ed2d955ab64ee90691f4a5d544e8904322625ab4b2d968f13ae072cbc090d913b248f435294190c5e2752b47d6ad2cb627748348fa50cce19bc869862f13a95ab689889dd20d23e94baa89d120865ab428985212c16275c0e5978121b2276491e86a52845582e289852313ba41bc4f690691f4a27448218491139e0f6c4f3960b2d1e5ba2b56d13113ba41a47d2975513a2410cb5689d703965e0486c89d9247a1a944ea921793ba18bc37f907cad5b27748348fa50cce1becb5689d90e2e41f431789d4ad5b5ab433989dd0cce44c490b97db0c5e2752bedd06f20d23e944f683db20862974a3f89dd0df65d5483e90ff2fb61c5c4c58fa113323dde37d97db13a2476481c940f1e5a2794a2f9749139e470498c911b00523ddc4f1521793ba485c31789d4acb346bc1af521792ee25ac834906f13da0f6c7d283c5208644c452e947f121219cc4ee86fb0cce3e6cbaa907d21fe1c5c7d0904313aa485c4719659281d3e864e8808302d2439a90bc9d511c6279446c89e7208640e402493cf139e11fcade91112a9a41ac4f1946d0bc64e147b79216a8db58d49bb8fdd24b555362eb85e11fa658d2b56d06f07a227b2837d0691f4a274483796ad13ae55340728fc528da3e842918ffc9f4351b44e8954d01ca41bcb5689d720d23e947e297550396410c7d0950f23e2264489193b30356560a7d0d46d13a25534072906f2d5a275c8348fa51f8a3e841ee89d912321aec38b94fd1f4a58dcb9397d32d6d3e864e896ad13ae55348348fa52eaa072c0ad93c928da03948378fc520862754bfcc62f0dfe5fe2a36c9d12a9a0394b5689d720d25d540e5904322623e6c47f90512f022764820921f0e2e560a820c9d90d5624647d2904129fa0f844f391110796449aaa6d0691f4a277435d954d0a261484869862f13a955364e890691f4a277435d954d13aa50d631786ff2e4155364ee954d0dfe2752b1bc9d90e2e1aec48c94fd13ce3e944e897272c6e47b47ca9247117650d425183c928da20447d08fa3129a52f4a48cff322065242aa6c9dd2a9a18bc4ea554daa9a277435d90691f4a5d54b5689d7039632e483789d12086451c83e89d9243e48f4bc0978523324f241c880830116459c4f39283281e4ecc81c80b520be446c09a85d70bc222c445d968123e24e9a8b3ce7d13ba1aec8a389d913a241f4821923d1e26072c9e495ef19a653e4be68bc31a663a24a6590cd171e5e0cbfc89e31b0a459c733973d23da562445888bb1f2a491c86f887710de5dcc9c58c3b1c4626344cd92cb259231b4be2573da2322774bc18d8513c639f435d8d331d12433487b89151342265ca7a92cb131a5cf409292c922463e644378873187659544ea8c6d29da388ca6d97c4a2cf22fc46d88d5243555364ee954d0c5e2752aa6c9d120d25d54b5689d722625e044ec89dd0d76451c37f89d4ad5b41bc8348fa513a2410c35a89032d5a148c2898a7d092226344e7954d129e039c8b389171f4a27441ed9589286e5a3ab56d6ad2eaa593488089d101ca071c8ff93d30c5e2752b56d64d2d5a0f844f356ada0d25ab44ec964d1f4a5d540e3906f21ae543c8f897570e0e2752babc9d101ca41bc48186b520d23e94bab898f1f32209c4ea83dd11b256dc92b95112d69435e83496ad13b22744b2680e51f4a5d5483789030d6a410c37d871721ae27542be97f907ba56dcac056adaeaa593488089d101ca071cac1964d2d5a0f844f356adac9a0f7483786fb2c9a27448348fa52eaa03940e389030d6a410cbc196ad13c622c445d952d2a5e020c9ba87510df627444ea912b0afa5c344f297f91e5a0974a7b8f7321c64464ad88ed505423ae44e796352271593635a906913ba1becb2689d9228e18bc4ea564d93ba1bec35a90691f4a593483f862f13a959368348fa52eaa41bc4ee964d13ce0f6c8ed862f13a9476e4e889dd0df6240c35a904321fe41f4be691db13c60a9c8e0911b263e) (ReplayFast.packedGroup 6 0x5c964f689cf2c9627bc86883c913ce499c92f89d513ba072c4ed8eab13a241fcae1907d2442455473e90cd253e075474492c922ee01e446096752c7e5c949c58029229a089c96e804913ca4a9e47196470d925882b92c9ed139e279c933925f13aa27740e589db1d5641fcae188c128123cd483e870f2442434c2ac8f5b22aa388c0ea8d332e4a2794471964710661ed48f892c312ae1b249f992a7295a5b04a0e8857082e5a2ab92c9d913a227b40ea89cf11fe570ca049725290224044ea8f5119722f0caf78b8f19a6072c4ed807924ce27bc02492dd1dd260047df929d11b2255cbac8fcd2a7a42a443897372cc213e410992ad22364e72c00d5d130013ba64e889d9139e467c0138ee9270560064e78c6d13aa30ecb6097f322366002b92c16d020e5c947764f5193da273c4e895c303aa01e493395c902f25c8cbda912f24323f9c4f290f700923cb496e939d1ea24ec2868d64b039627544ee89ed13b607544e7926721a21aec7eac9d513ba27b475589ef20fa41fca4392211faa0f244f34fd5939e27b47ea95c393a2491c3fe95c29fab27b445f89d913a2275446f91e1281259d489888ff2c7e0d741ac8fd511fa4e243db89e313ca59549c582cf22993f5603c89d51faa4c44a4c91252ede40e4b4a898b2c8e4f5c89197372a7a474cb3050d183aa237c4ee89ed0396276c03c92670d625f94ae497e321de41fca4392c312ae27442bb90d12e46491c8e0564b93da27744ea92392c17582c1ee964aa033056c0af8cf929aa3fb49a49019202a55b4af857f78aaa48f437f8750a0df275c9e990d92ae64e4ca5d565d93da1fd4b2e564bac9641bc4f686bf2fee3e94b0583e113ce200cb3d89d91232419499785cd0b7a3d1c820567ba0de27b4b05964b13aa0f844f3880307ae0f2c54686310c5618bc35f97f71f4a5f544eb81d12cf622c445d85cd280a5bb4ac496d903ee3f14aca56d993ce5b64ac1965b2d4e44fc9f889952c915016bea89d713ce200c4ea81d120863e6c495955920a2056c4ed89510de24494a02953d2ae61c947a496d92b064444b2d925b243a58648418f83227e25dc256960d2d4959eebea89d713da279c40181d1208650248f089151f3623fcaac905102b6276c4a886f1224a5014a9e9573133a3d24b6c95832cf65d84b2d9618ac9741bc4f6960b2c96200c1f089e6ac9727b4bfb964b13b224648378c6d13aa39f47d290cd2c16419cb029589117e230445894db1cce36141e583d725963a24964928d139e298c23b9041ac1641bc7cd97f713b23e941f089e72c0a5f544eb81d12086414482095730e2e560cb6c965b2ec6209ca70528dac160f2c8378f9b2fee276448c8fa507c2279c97c8cfb2faa32e4966903725a65e6c664935f19a246349a590112b5a388c898960525125e4494686bf13ae0744821917320a25ac4083904118765824ab98717188e427469a96d918c24ce45c692f726865e5c5e1979d28863314bb8918b2165592e4f6906f2c16592c4ea91a9139e15fc8378a632c165f544eb89ed0d7e5fdc7d281d120864af44ed815b03ba420486c90511e264484ac488bb21ee2464a0c9073024a178295ec9d52352273c2bf906f091611dcb0597d513ae27b435f97f71f4a074437883e113ce4af445888bb29323f14b2d94e1104e25dc92b52bd93aa1bc42bf848b08ee12044f686bf208650248f08915122e23fc82892bd224a4e928d4d60b20de5f544eb89ed2fee3e940e890432352276c0ad90d920a20ebcb2595892792148c289852107c254a2b25c80307c2279a9e4d1a919f641bcbea8cb9259a31b44eb960b03a2410c4ed815b210203fc61d8bc32996512485796dd204e311cbcf92d32f3633249af97f71f4a27b435f905126b6361486c83af1d12041c9e481dd13aa39f486694cd2242562445f88bb1232592c73394db2c1257d466985e107960f846308c2d231a12fc26692cb13ce388c9a18c432bf62dd45c692c92b5a5e7462e9011213a331485f918b2f4a4d24660901b26d25e5c96c944320325e646bf8d912ee234d41008fc52ff146a64f6960b20de46a440183e113cd46a64ea86f12c1641bcbea89d713da1afcbfb8fa503a2410c1eb83e1222e46a446088b11176278ca6196950ae245ccb8654c393ca09744ea91250092279c3788951293244647e295112b02473cb2d912329865924423884f2c3216fca6251a993aa1bc44f686bf2faa275c821940923c2245489888ff20a246a4b5891252932175c263952aa74b056c4ed895d2a7a53bc27e903927495fdeb0583cb13dd5f064ed8cf929e24b64be0543583a203949e9541982b6592ab05c9dd2c1618bc4ea560ba0de2774b058fa528320f6c4f391350dfe2752b56d34b2671506683789ed2832485c4ea575593ba1ba4be6541987aa27b48379419242e2752a0cd06f13ba582c7d294190c5e2752a0cc9ed13ce200c4ee85550d7244d4a0c898513024fc44cf911ea9874fc4a6191232ca95f9ebf39368ac1727bcb0583c913cd485e4ee86b90dfe5ecab05c9ef20de0f344ee960b0c5e2752b05c9dd226a1bfc4ea506fa0de27b41ee960aa0d325344c5560bac1641a47d289dd13b21c5c352921713a9532681b92d32f363324966918d26a64d64bc89449215e5b746168c4918c24d0cbce8cc523164d249b097991afe4d346218c5d217e)) (q (ReplayFast.packedGroup 6 0x434cb3b8cb9259a23fc898907f1a6631b4471978713ca3dcca7590df21ea50bcb4a810101f63b0486d903725a65e6c664919f29965e0405a81b32892276466895a919f642bcaa8918d13c6360c9af96dd2f224d2cb119359185a4ce4ac08c492f2e3df4630944324e64d0c856979d25ae3314622918b18ba4d2485f93612f4a5e64660960326d24b6480a97a3265a3b4cbb592ffa79e3dbc901519fac1627544f689dd0dfe5c0c1df948713a201ac1e489e720fe437c86996771972467aa75c9d511c6279446c960b13da277437f9703077e521c4e8806b11fe434cb3b913120fe490c4f194eb25fe5e0491489d9052e5afc8cd956ea5ff27542bf89ed077e521c4e8806b0792279c8699677197241fc97f919e9eb727bc7ad83c913cd3d6e4ea88df13da23fcb0594d713ba1bfcb8190d32cee44c483e92211eb641fca8689ef24be45542ac91bb13a201ac98a90f5285e5a54a4b94212132279452f90392b963dcc4c591f10d92276ca209331816606b4998531593aa15fc45f942121324c54a8e8f79087a104c9bb8fd593e61ecc47e570393ae162c48193b4a37727b44ea925f20fe274403591bb0afe4262a6bc9ef29ae0f244f354d793da277435d89d513ba1bfca6b89cf2a1a39f44f690cd253e27bc86997031cce0efc74492c922ee3f5497197b5130e279489190e2a5c73f541e48e23077e27544ee86ff13da45545e190d30ab241fc83e925f171e27444e780791a6631b489889012cee23fcb588cb918764b8c4f180292e8e2764668914b0e2a4a244ed8cfb2f22532c9609321188e5e7c969979b199246349a593392f2e4b9cb12924710d64efc70b964713ca36bca6490db020e0c94107949f06ae46e2b23c9e30092438c16f825d041257347799160a5cf34cc6688c6d13b24a24bc88c472f3e4b4cbcd8cc9231a4d2c99c9797299627444e789e3005223fc480913113aa277437f915517862e3c03c9285116224ac97394db13ca36bcb2394c91f0e3ebc10682a12c424efc7f584b5221e57ac881574793a25ac44f689d52f02570cab09746a5c727b48aa907d21a6497c69989dd13aa1ff4460962513b64b8c7924fd593aa277437f89ed22aa41fc869925f13a2273c03c88e313ca438c7b982df059e5e1c7ea89e3005246b27eac9ed0ffa3cd2bc3c9d511c627944ee86ff21a6438c16782df22aa497c4e880792cee44c48b897872d2a55d2b81c9dd13aa1bfc869907d13da455483f925f13a2273ca6b80792a1a27bc46f83bf2e063f544ed93df226223fcbc089d906b622fc9c389e300524b9c4f296470f6e23f47f2910f1dda43d29c3c9ed117e1ff4a04868d1dda43d29efc9d527be4852b81c9ed13aa5c0c9c393df90de4f7aa6bc9ef29ae0f244f354d793ba27b44ea89d70dee1ac486989cf2a1a27bcb05925f13a201a4b918903276a5a542bb83bf2f6a279487180492246535c9c389e32b021ff47e8550d93da277435d950cac9727542bc901eaa1b27bca8683c913cd5436a8689d513ba27b40e589db1d5627640ea9267290e274483f907d21a62894b25960b0afe4f0c43790df2a123ca497f96491fc25fd42f0808d2fc21b1436693e722054f0e73e90cd253e54340ea8e89259227bc4ee926721a641f483f89d513da072c4ed94872c9615fc9e19177243245549108a252c16572465c919f2842426480f92c3291e4a74881898b131e5024b3a973711fe5cfc7ee92dd1e4a178c75c9566a33f34cc67c89d513ba27b44ed8eab19a631b498e903725a65e6c664918d26964ce4bcb915513b2521c4e895ef171e42c4b6e902720fe236447095d1185a312463093432f3a33148c5934926c25e648cf8fd12f06278ca968f092a5d467e6998cf913aa27744f689db1d56334c636931d206e4b4cbcd943f23064d646bf934d13b2521c4e895ef171e42c4b6e88d911c2574461683c91c46297ca2f89e50afe45545e190d30ab241f438792211eb641fc898919f2a5a54bca75808301124714af990332ad2576a8cfc96b13da24044ea88e128be27942bf89d913a2278c21192431182178ca049675022a3f74b1f919f20f253bc89295812dea022c21e953d0b323cb44f993b10f6213f427c92aca78707540e589db144a499c4f689d511be22fca10901f25864a749e1898b25fe21c48ac88fca4332754b25857f24ce27b48aa950d13ba072c4ed8eab13b20754a4389d120fe41f48698a252aea570c8e092191fce4eeca4091e11fa25e0c45d94cf29315206a2f89e51e5a27542bf89ed2aea012491088ff238a03fca40819125ba45344f184231182178ca0497dd1fba4464768922b07f65d7a8e2c9ed13aa490c79294cd299f3c244f155c993aa15fc93395c9299e3f448e29698aa1b592c93389ed13ba2754b0589d70d62162ca8693b4ac9727b44ee86bb1a66592c0e58cf913aa27744f689db1d56334c636931d206e4b4cbcd89d921a227bc1e489e724ce497c869907f22aa41f49108f51197233248c6934b26725e5c5e189d12bde2e3c85896dd204e388c73e90cd253e075474492c922ee50fc8c19359139e01e4b9289e31b0a4e2ca96952f00520a84a2180832be65ec49c1902d215a42d4b7f8c4918c653549a190152f3a5e8c662918b26924d84bcc8d7f1af636446c68da9208e4a4c6c48d751ada089495389e52ada53ea953d2a713a9) (ReplayFast.packedGroup 6 0x41244e78f7d26de10f406492b7174e4b3c96857f398da30ecae89791188e275498e8c6126865e74662918b21625b746168c4318ba42fcbd28cc126d24d449b097991afe535480a97a31af6364c6c18d8d1b52278cbcf92d32f363324966918d26a64d649a68db1208a33e45e189e72b5a388cbf997bb2ef23cfc7a085e71b363624ab894151aea3edcb46908f1fde51ac80285052e2e1402958d2b113ba2754b9089d09deb1c444ed81cb247a48844ec838306ca0d8ca7a91dd2daa47cc1d29328a5634ac4a6b89d513ba1bfc88389d913a25f94ba5806b07b6279c1e883c511c62794b05906b20c6278c77a89db0396056ca5389cf2fbe162cbb58f0f05460d9416f93ad23825b3485154a781fe43b41c7818a9deb27544ee86ff220e276483189d100d6238c4f288e111b25f344a887110cca198433596492836146c4348ef52bb2273ca53976b22c54ac6a6b89d513ba1bfc88389d913a25d2c03597e507b6279c35796cb0afa5c848699755256248842a695bd13b55d2e4ea89dd13a2275cb9089dd13ae1abcba557df939e162c4f389dd0dfe153441b84472c2e5f7c9018533109e242c7aa9200ae9727444ea88df11c62794ba58ff913ae535c4ee86ff220e27649b28069139e162c036805f2fca0f4474490cd078a4b2cb698e7f25923c6cbc895ef19a632dc96683db13ce56b47118a5d1b62399c4708b8f1a6631b4b0590d32eaa56ecb7892a10a9a276c67d896b121651f45e194cb2eca460c79691c7206642b4b6e93592ada42d4b7f8c4918c65e7c86293432f365e746648cc5231a462c9a5934926724d84bcb97991afe4e149a689e31b0a511415780371b22453ca6c93c11b4e081c0438089217a582484e902129f65e5480a936d25b2368c9b48d8d198235e4bd28d6f217e086cbd38c5c9ff3011c7fc5385a59a460c9ac8d7f269a273c4ea88df07b6279cad68e23078a238c6d889e51cce238446c911918da4dbc84e91972f46405496c936919825e9485f8c5d216e31547be901d0c16108c9c28f590bc64444a36536f939e275472e94a906aa3db47b893cf26de5b3421192eaa20f277434f9144a6cb27744eb86af26c95f7ea0d97df2c914d96ba594d713aa5f941e283db13ce2774b69906b26ca297437f960b20fa434c87f87170a9a3e848fd89e313ae279c4ea88e313ca238446c913112d6242ca3f8f2d281e40e402489cf0b164a849e792031eda3d648888423270a51b42f1536593ae27544ee86ff13b61abcbe656d393ae1bfcb0583970d624c64b8189ceae9732dc96689d729ae275446f97e507b6279cad68e2307a23a2486683c5259629744718db113ca399c47088d913ba1bfc5c789d11a6631b4b058c3b247247ec35796cb0afa5c84ae88e7f2262434cbaa92210e2e4a84bc892c90a9a276c67d89d919a6311c5e194cb230657bcbcf902d26b251f4bb292d3215a5b74bcd90b52dfe4b5c6648c6322f646349a190bf26965e74bd29339198a3304bcb918b26d24d2496c9361202a5e64bd18d7f1af64d346c995bd00d2471cab68da7232e42f484e97931cbe3974a5488f12e96536cb698d8526c956f64ec89d511c627947d08f2d281e40e4024954d2b7a273abf2c9d513ba1bfc4f697e52cb653e2bf2c9ed13ba1aecbf254b593da275486f8837276602d475c89e324063dbcb8694b5220d5f96bf289d12c162754a6b88d92a1a01ac4f688e313ca23844ee86ff24fa41f48699755228e488491e89db13b25e14b4a90512332022c0418f2d24c64f3cb1c80ff2436279c94089e3286e480c48a8f6f2b0158e64e897852d2a276cbc0806b13da58e49819491250a230488d85ef28565042bf2c9d12c162754a6b88d92a1a01ac4f688e313ca23844ee86ff2fca240c35897e32eaa451c910923d13b627648cc808b01063cb49319732a437274403589ed0a9a486c9d980b51d7223044f1573393da27542be97332921498e81c851724c554364f6923913b9524e1ba811329e958e64f689d100d65e04898963929213f264f688bb1f9247b2a16cc6d13aa45eca1654d793de0f14a6b4f97839644f29dbc9d5283a29aca105663acc61b24208898b276e3e5c2569492a4a7494ca1054d793ba27b435d94d72a1a27b44f789dd13aa582c37f90d320fe5c0c94f83bf0792521c4f389d100d6490c4c3898f10de572c7e89099283a3facbc55243ac1627544f694d713ba1bfcb8189ef2a1a4a7c1df948713a201ac83f83c913ce4554bda89e51ee641f4910924321be44bc87b8ef71d723cd44f1524393aa277437f89ed2f6a2794a4389d100d6455483f907d248615fc4f18eab13b602bc05a914d2a5a5dacaa6911b238154b64f189d113da54b44ec96bf23365caa755c9ed13aa490c4f1857f11c2277437f948713a201ac8aa907f21a63aac4ec952d2a5e4714784950911625fd294fd60b13aa27b4a6b89dd0dfe5c0c83e922120fe434ca868e7d219a4a7c4f791312cee23fc7ad83bf14be0f24744948713ce4b244e8915500d645dc99090f5285e5a54a4b942121322794ae58f73131647c436489db015a4cc2990c9d100d62754921857f28be278ca10909913ca572c885898b059e1b247f589db26064c84bc0976b223645344ec97eb250a55ba8bbc9d513ba1bfc4f683c913ce45545e1960b2e060efca4389d100d645dc5c78e231cce))) (q (q (ReplayFast.packedGroup 6 0x3b0c9b597952f425b82857c9e52ada34cc65b8c6d13aa27744eb86f7220e276478d9791171e2744af790a7215e5b746168c492f3e4b4cbcd8cc9259a334c8c6935326b240b485696ff18c64d0cbce8cc523164d3c99c979719f64d249b097991afe4d346d889cf0d5e5b2c950922521fe1c7438d8f6d295254e47fd8e67213a465cbd1901525b24da466097a5217e317485b8c5329b6407484d85f9027e3d641f290db210e3fbc4f9920d0cbe23bc3bb90f928d242349f74ffb86ba0d649d7553993b23c1411d82351dfe509c09e95391ff64592826c9d513ba1bdca1096f70e222424826941aaf9b535c4ea89dd13ae1bdc4ed86af2f994a96bf289d513ba275c37b90992e96494cb9b94d70d5e4a92a07d03922461494a0752a5a07227444ee89d70dee441c4ec960b21a65d5483e92a10a2e276c91092a5281e3e8487391230116262c9418f2d1332279c4f2954f2e924702b9bc3d12e95494e4e8974b29ae27544ee89d70dee441c4ec97e52c1647ec8ec857d0d5e5b2c898903924a64a8486989db254a145c1e892392e6e3ddc034805f00da273c8d189e52b9a2974a3e4f77a442275437b91d920721abc2be89d113b23e84873940f2b963ddab9bd60b13aa27744eb86f72fca1abc2be925329ae441c4ed91d921a6145cba596cb25420f449528a2f2e6e0334bb283db13cd5d964eb89d50afa277437b89d100d2273c8d18db113ca34ccb0597e50d5e494c67d94d7220e334c65b8c6d187650845c789d92bde276ca65902d23b2434c28b8bc3215a5d94b6e90b52dfe47ec48492d7217e5e94660936925b24054bd192a11eda52a491c8e7f1d124b348c19359204e311cbcf8c63218a5e6c664918d26964ce4bcb93432f3a33148c5934926c25e646bf934d1e864a9479c96cb0e361c74910903922625d2c86695ad078a29741ed92cb28fa388c96491c72ada46d48cb9802a5af31748bd8c5325ae17e4ae851b59eda0d741ac91b5275e3c14a1385f92fa2574c2098fd4ae6f48844ea86f723b240e4357857d13a227647d090e7281e5cdc7bbc08b2506262c4cc8f76ae9727744f686bb2e95548ea8389872a46276aba5c9d513ba1bfc4e8974b00d627b4bf294d72e2a41fc83e9325247a41444c395cb25224262992d4d72e965f944f681d513a201ac4ee89d50d765594a7c907f228e4884388923d13b64a4484c90390a2e503c99296f305c25ca2ba5c9ed13ba2754b059238afcb27744ea97e52e961bfc1ed913513cd524e38b949313b15d2ebf289dd13aa27b435e86ff24be521c1ea89e6afcb535c4ee89d50dfe237c47088e31cce27946d897e5078a0f4452e83db2e964ac4afd906313b21c5c352907ca0c727544ee86ff13a2535c831965b20fe506c54e87111dea5e044ed506393a201ac4f389d513ba1bfca6b906313b6072cbc0913d22620e0c1b283632e1652842a6941aa0c7418c4e8806b13ce27544ee86ff29ae5f34388941b0a9a49dc74490cd259627544f3895113ba1c44bec8e7f259215345e190b0afb324f449a97d92c9142c66998cb918da275498e903725a65e6c66492cd1e365e445c789d12bde42c4b6e8c2d189231849a1979d198a4d549a9935900d641ac6c18cf926964ce4bcb944313c6418c4f395ad1c46277435d86a519a6462c9a493612f3245d41c7836506c64c64ad09609206655b484e90ad2dfe511a8bacd3319f232e463689d5263a3c6cbc88b8f13a257bc85896dd185a312463093432f3a3314669918b26924d84bcc903725a65e6c66492cd26aa4d4c9ac806b20d6360c9a593392f2e510c83189e72b5a388c8ba838705465ec481690ad2dfe535480a97a320324f5c08081252c1246c484e93832ada523280cc9d513ba1bfc6998c6d1d5240642f594a2a2eb47049ec93d1026a064486755fb93aa277437f94d72bf627648a2c6a5228957ee95889d12fca5d2c03589d507b6279c47189e513ba1bfc88c94d72bf6596c07180e120fe506c35292210e2248f44ed81cb2f0244f41c1836506c645d4b6a8ec523ba3a9c99482cf285647c47808f05074a3b3478e92412f123fc441b8f212ef656ac1228ffeabf74ac44e897e52e9601ac4ea83db13ce0f4447189e513ba1bfc83195fb13b6072cbc09131071e0d94b8595a12452153441b82cf01b6506c9209039244247c4bf455fbae965f9483192b113a201ac4ea83db13ce0f4474490cd078a4b2c47189e513ba1bfca6b97cd0e221aeca0d8e7f0ab215342a192c92bf649debc0836524ed57ee6998cb918da30ec4ea88e111b25744bc88c472f3e4b4cbcd8cc9259a277437f97cd0d4a334c8c6935326b24c7463093432bf64ce4bcb979d198a462c5c789d12bde42c4b6e8c2d1886317485f97a519824da49a893612f3235fc9a6906300d6237c1ed89e72b5a388c4718db113ca399c88c94d5202a5e8cbf982af2a5e020c7848f2d1f82500ca5495a12ffa4272bf9cd33197231b461d95d12f22311cbcf92d32f36332496689dd13aa1bfcbe686a519a646349a99359263a31849a195fb26725e5cbce8cc5231657bc85896dd185a310c62e90bf2f4a33049b4935126c25e646bf934d1b62535480a97a31af6364c8228cf917861c444a883db13ce56b471189e51cce582c4f18d831b1a36a4bf9909d1cbe3974a54960911e223d47b285eb06c65b6cb1691631d52) (ReplayFast.packedGroup 6 0x597448a96792fad5ac627c96a89ea7411c1f0895113aa1bc448189d703a224047e88fa52c16544430389772b0a1afcb2d93a127724c3ca7093f11ea643742dd9051282e056ca814fb1acb621a49e9957303ba3ec2aebd04712023f447d283cb07c2279caeb89cf2d62276448c92f8ad63240c4eb807912a2275437881d111fe240489891712d624144b4a815b0d7e3c94a6695111f8a25dcac0965b1f7a5382aebcfa5208e3f4495195d707960f844f397c313aa1bc448189d703a223fc89891170d7e492420e8f251f8a596c9cc57c39202276448c92f8a22f411c4ea911713ca0f844f38a3907962544378890313ae23fc8988fd11f4a5f0c2a9844308324e6c3dd89e32732541cbb4964b10ce403448a925b2e2246bca735399a08e3e94b0595112df95f0e7e889d50de2411c1f089e72f86240c4eb88ff1f4a582c9cc8fd7125624e47e795111f8a596c9dc4fcf93aa1bc49db97691f9e46f29ccc41d1fa13f5e48189d7208e3e94b058fd72a223f14b2d96fc9faf3f444ea86f1208e0f844f397c3222e279451c83cb12a2240c4eb81d111fe44c47d2960b2a0e42a49db97692c96403448a9711237a46bc7eb88ef29ce4e6443888672bb25d34392957ea37b3e944ea86f1208e0f844f390a92a0e0f2c4a881d11fa2582c937925b237a1c9442a88692aff55fcb3155d7a08e575c1f089e6abaf27547d292a311be541c37890471206275c0e888ff22623f44aeb89cf00f2578ca9996950d7e3c92aebc9d511be254447f8fa52ed222ac47589150796575c47e52a387ae411a812d653267549ce9399025254545a6a4c89db03ba056c94b57c38d7a5f0a94bc9d52842526494b4fd193aa3f448b489ed0dfe577a8b4cfd113a227548b4806b0e0e275a8b4cfd122d227547d28f630de21c2c54a87070dfe52dc4ed4f6387ae411ab56d6ad2f2d3f468238fd107ba27b27e8d04707ba3f444e88f6300d6411c0e891692bda03944ea8fa527665bbc90289872a1e448c76396951ee627bc1f089e72256437c82989e52e4e49744ec89cf0b165c827b9c3cb208d3b1e82389d101ca3e94af693b313aa3d8c8b496ef130e448c03581d11d8e4814a878fd12c164264a0f873f07960f844f789e72256414c4f28f731db6529405a89cf296a56cc80589e2a7670f5c8234fd193b627447b190472bda03944ea8fa51fa25bbcad783cb13dd3f461eb90469ec7411c7b183dd13d9575604595d49ec757b44ea960b2bf145a6823916907ba27b28b4d5ed208e274407289d51f4a45a49338f6300d63f44378870b0dfe276ca8791f12c92448c9d981ab2b053f461eb90469ec745a44ea870713ad45a6af6904713a203944ea8fa52c1657e4035916903a25bbc9028987131e543c8918ec70c5e1aeca0e8f6321323fac881924921ca0e447e891ed248e58ca8b4c3d7208d57e64eb857d2bf157b6af691ff208e274407289d51f4a18bc1e583d707ba0f844f789ed13ce240c48088ff13ae074403596ef286a543c828957323e24e4c0d3967f13b61bc4a83916922463ec48d99664abdb2754af697370dfe1bc48988a9b13a2275c4ed92671f4a543c823806b21b203940d39582ae6f57b4898904713a203944ea8fa52e6e5f940e8806b2dde4c0c8b890d92d625a54adc94972726273ca10909913ca442cae58f7305ae0b3c16f898b1d823ae44f391ad1fda47c47f589e30266543ca3f90df07960f744f79523247a276448c86a7281252e49ff5303a08e240c1ee89ecafcb411c4eb890307ba27b2b9bd0472e6e0f744f6573793a25cdc035904703a244c44ea956101ca57b4b7794211f4a4264ae5898b2fca43648f8950f03f23fac47f86bb2606446c97993bb248e0e5c75e94cd1e4a4cd47f989db2852492c05a95c122115f96823890307ba27b2b9bd04713ae240c1ee89ecabdb0f5c823c9d51f4a2774317925ea08b411482395ed1b4d5ff64f28db12ff95d2e81c91fcaabf557c4e757af93ce12bc2539261227e262c7d993f0ae43072c9355541aa823fbc5b984bb16e93e961e68fa513dd497e92f972113ba27541ed89e70dfe5eba92fc9dd13aa27b437f89dd2e421af44ea925f290e0f544f35297a66a4a5ab90c9dd13aa1bfcb9089d12e965cdc03597e529ae27541e283d107b6279cb4a857d0b0245142b889d91f2e27744ed87112dee541c4a8941b226221a486792fd1d515c86bf289d513ba5d2c1e886ff213240e41ed89e714ba0f144e8973729ae45144ec9721249a276c0e5940f2f02596c898838306ca506c82992212ef549364ea89dd0dfe5084388901f2dee541c4a8941b2aca44c4438886f10d215642a192fd249a449c7e38fcb21ee4f4415793dd1e663e12b90d4d713aa2774ba583d10dfe4514bf2909913a25cdc03597210d5e5b2c86997152eaa48f428b8f7713b545168a289dca81f01acbc0940f21755c86b9089dcae6f27444ee89d513ae5c84b9b525393324fd28fdcc5d2ecd5cde4ea89d70afa27544ee89d70dee582cb9b890923f55cde4ea89dd13ae1bdcb0591fb2e6e27544ee89d70dee5f94a6b974b07b6279cb3895ad24a65b4c73f8e89219a0f1496592c91c4627449528069139e468c4f28ff914ba441c4ec961b17865f34a65805f00da413484c84432072508479c960b2262242ca3e91c71e5a48a48574ec3a02e49a46c78da51b3e)) (q (ReplayFast.packedGroup 6 0x275431781fd2545408e7d283db20a6279a951d2a307b6279a767c9d51d960d84823922103ea3b3c0d0902313b6076c0ec85f528a640ac0a38eb3078a07babbbd77720594a8e82389d31392431a765c9d52c7a18bc1b091311d9648840fa81a1254627bc82389d31f4a0f1c86389e6a283411c4e986b922815c1ea68925a9d973b2c0b79707070641e2b1ec5f52c795c1e4ea862f2e0e279c3529145219a276a8a2c62f2e0e279c82389d30e0607148a283c713dd5c1e352904713a61c0c2a689c921a65c1cb55535ba8362a7486956039afe580a951c9db0e22276c82389d30e0626dcaa289512836142ca0a4f3793a61c0c9a38f37272941d64ee853b0e3a506aad7c9dd038a543ab05d1312f35485e1ed83e1242e27b2987c7110a9a1d427ced2ef21ba3e749d0520f93b20e1c14c82a32706483c7f6562ba3823cd6a1e82ab054e3cd2ac9d11b09a6470285fc41d0062273aa63c3db13d95e6625c93fca6c3278c016820929b13c664a69490a04b4da4a388cd325b64a248125621a87a5a5c9dc4ec393ca36c4ab68ec2a19b0f7c1e390cc9ec348840fc907cabab57544ec579d8c961a1abcdd123076a261a8a2c9b722895536aa69098af2b3fac881516b8dca45aa969c6fd22b54336baa89eeaebb5d7486652cba596433279acf3513c5521e4ee86bd0dfe521a866cfa521994316630979eaf4330b4813520b8de225644c456a198aa314cb50920aa58f4b1c4eb533fac622792852c6fd22a952fe31794f8a4d3405c934575daeba27baa1dd4d31fe2465c84e50c78a9a1c0ca0d51f386c647caa39c70b2b715c76b8e907ca26b44d44ee5013a02651cc86351358dfe18bc89a5479a8f250eab18d631139d427e84f9013297e429499f50c7a18e5e82bcfd79f218940de81b92d2af275e7c9695027a04e3122bc8d79118915e8e8138c46a16b5e4462350ada15a42d29aed35d2f45432e8659792a1934324bca50c5a18a5e6a969d2d32f35430e861979ca6874d0cbce4f699ed23d82a48d49113d94ede9db9620a41f483c4ec57318b865cc2ae1c8032b855fee46f97faaf671afcbd94f0b9e163c62b82d70513b95596ab289dca8ab26d4a2a55c5952a5712bcbd0f90f81508ea1189dca65f0f7499756759f4a59d2848d1312121497e7d2925ea3f7330462191faa6734b3481b92d32f3633249af9359204e311c63093432f3a33149aa934b26725e5c8c5934926c25e646bf934d1b22411478694c72d1235e46168d8d188636a4bbc8c5d1b1242fcac98d74a93b3854a4e8e16ac073644b018d84a17b42f4bc94fd1a6725e5aaf2d5e5139d411e8238fd107ba27b28cbd51f232d47ce4ec91f32c563fc27e8d04707ba3f44823930f2c162764997cfa507960f844f7932f13cd582e9878fd113aa582cad789d70d6e41d2ad7d5af261e4a8c7e8904713aa3e940e886bf0c5e0f2c1f089ef13ce5bb488f880326b64784aca85cd2db149ae07f926aab5f411c1e590472b5e0f844f355afa08e27547d2930f13de4a8c7e8880326b656bc4ed81c72fa65654997960b1f8a5bb488f92271ea64e64ac1951120ea056c8ee84a90126495c89f90052c9247c499353998dfe263c4cb87509f8b1afc7e857ab96e62dd4bd584a91fdd4d6e98792a31fa2411c4ea8fa52c16446454a88e30d7e57e49ad958907c2278c7e2965b273254a420e912323954c3e823930f079627babf3cc5d2fce5f02987d0471fa24c3c40183e113cd4c3e823930f07c2279a987cfa51fa24c3c4ec90671206575c85489db208e275c0e889012c160f849308f93108e209c4a794e1260a3d4a930c9d90d5a2404930951123fe240c4eb81d120de01ac2e69294a0df276448092610d5a240c4eb913120a24aa48375511acb603949d0530fabae276c823890313ae07447e881dd02b641441f089d713ce3d4c98750a99fa2411c854880307c2279a854d0472546240c4eb81d122623f447d290a913b21ab48338a3907c2279ca88965b0aaa5614a8b806b098a41baa8bd04707c2279c51c83cb12de276448c8fd10d5a411c4808fa52c16545c9c89127108e49842df9294ab0b3e94823890313ae596cac28fd107c2279c51c83cb13b22404b3892611206275cb2d95850aa615042aa89d912321ab40e888ff120244c47a9906f2ae601e493d940b139e3f4c9db902f2ab23deaa88d04707c228e47e889d90d5a240c4eb81d1120244c44ea8fa52c165444bd786ff12fa53847c984a72ad60394035906eaf5f279c7e889d90d5a411c48189d703a2240489889d51f4a582cb3897af2ad6039403590512fee41baa88d04707c23f447d2960b2a2225dc9d084a729c155664a7894d1fe6492cb54cf6d207d541e38b8750a153575c4ed90471206275c0e88fd103ba056c82883e113ce4c3c7a9d65b0aaa560a987c6bf261d3de642c885513e63de47bd55d7a08e3f44aeb880307c2279aaebc9d525461bc44808fd1208e3e94aeb83cb07c2279c7a990a92a0e276435689190e3e4984b54864f2975541e4ea8fa52546575c7a99507208e0f844f383cb23fe2544378890313ae074447f89012ab21d147d85559a08e4a8c48189d713aa3e94aeb8f532a0e448c37883e113ce2544b7d83cb23fe074447f89011fa2582c35f862f261e4144aac815b2dfa5994a1a95732a1655e4b5856fd8d7e5bf49d085cd2812) (q (ReplayFast.packedGroup 6 0x273c2bc955eae875d0c35789d6a0f7278c102907aa8ef363c6c692451ae952768bc949d13dd44d64e9940d106244d2ba1c9ed07b6279cb2b89ed07b6279c82389d30a9a27549ed97432b4a3e947119133178239fc8b88d33078a0f444f792cb1d1256b4964947713ca36c4a3e93cb1e6e111422389cf0c5e4dfcb6d935b283641d4b0b89d919a61c4491e871b1332268caf78cfb256e5becb24926d1cbe236430588e10cd6399c6368c552ba232e4b1493d7213a40dc96680ff1992460c61d918d26b21ae485a934b171e31847e890a7268635f4bff8cc5269a30b48c58c4326923174bdb976719824da496c97a928765ff49078f16a8fb51dc4f289ed07a23a2473f83c525964b244f78a5d07b6279c82389d30a9a27549ed97432b4a3e9489991711a6619a42678a8f26b6506c83a89d919a64884388923d0e3651f486c93d72d2a3e54909837529263c5c78f94f528f20abc046811b27464fc4a7095d513c63e047a596130ba21df47fa91a6a4273e54b4a89e713a627b4909843f088a111c4e780fd26fe041c07f8ff12c2e48b48078999222227ccb7d8f4b1e9a105c305906d27d25852909d69513ce2f044e993cd2c2642649e78fe311be2384ae894e128f2484a7cacf951f364fc44cc9648a42733ec65c8c6d171e57bc85397ff2f425e4c664918d26963f4461692cd23064d644ed89e72b5a569471189ed29c24444b0b8d8526fe510c9098c3b1886318c9a18cc523164d24bdb9603208a51947cf8d6f1af24a4c6c697a91b5250b496c965326d240b46608ba72ece068c6298c5ca8cb203ca32881328ba4242949cc6d214e5ffcbd09793199246349a58fd1185a310c6319343198a462c9a497b72c0635ec6c68da9259a460c9ac9443208a399c6ba942d1b12594c94993172051484e4f189db02024ccc83d95e12a6e08149c19213074a509aa3bc9ed07a20f144f783db13ce411c4e9854d13aa4f6cba195a5226651dc22692e111c619a44a889db23f22a3cb4a93db21315d0e35c89d0ad47411cb5189d2abab274c4f390fb27464fc47c08999109e5bec4c6961122de273c83691a726fe105c2ee51718d760f744f65473a08e274c4eb974128e645c2b2bd0472cad47464ed95f7263a474289ac9d31fde20a4b334ecfa72648ca8e8ccf928925ffcbd190c518c24d0c6658c2d18863174bb38cc726aa4d2c7e8943f26be4d64660935726925edc6bf934d2c06276466995ef29aa40b48e855dd8df25772be4d3db297d566eacd89ecae1f44c41d6970ea6c74d9c9b197c8ad8b11d4b6255079376541aa9bd63d2a6d490682389d313a218bc96951f9a3f245c2929d4af174d450650490d8a9135224a0d923d21b14f6e37e962fa08e274aa44c1cd03a65222ba8d75113a94ea64f293a91dfe4ebc9d59039240658bc9ed5423939e01c49eb51d5839a488a947c83f251d44ce7d29132a577274c41e8485279546164e9882d230944ce1ee91329ddf3ee49e6558bab16276a91bd221246e27bc38b923d0e223bbc95d91d4a26744cc82389d30e06508c8a0832b24a627941b09131208e274c1e289ef07b6279c41b954513b61c0c92091f122663b3c1b292210e2e48f44cc91d52c2e5b9ca3c89d5226a4d844e889cf2baa5d0a929c3612262411c4e9918f13a945061e289ef2266411c4e98703284645041ed89e7106e494c92051418706450431789d4a2830f144f7913306c2411c4e98703284648f4910871720f243e43888cfb13b6334c4ec8c3b1a663b3c5e0836506c644c486991412e0a53e44e88b8f197239fcaf7963f2baa5b54b7192cd2dca50acbff9183205a3c74bd19359215a39746218c632f3e33248c6934b1fa22754636918f268627946d88cc52ada462c9a497b71afe4d34b44965322f65d9c66093691d9a4b6496d97a9267a4d9c80b4ecd93b257bc82389d32baa5b948168bc12ca6275483c942b1d9a3c748ee808713b61c0c8989181267649d4b5088e11e424f1cbcd95bf20a647544f394391e0e5a5c9d48fff01da425ab44c9d5184a57d4b4485b511c25a7ca1050179af6580c6d3904506c23a2496592c913de0d9493490171b1e42ecb489802a177411c4e9870311f642ec41b83db13cd5a466d1969121965de46cf9553213d4e063ab87f909264e02899d04713a615341ed89e69d9f0f6c0fe83831f4a3b3c0b78361208e274c38183652262279c41b854d2e7244cc8f8968513b6275447189e5078a27bc89a89d12046431c9ad922113325b54a13961722be4dfcad150238c5e275289ad13513cd5a1682389d313ce20dc7d2913312a20f144f7562193a63e347c884752ccd5a5e15589d10a8a50f435c96972c425a4c24296849d9f0d8482389d32262275476788df20453b3e7678c6d13aa0e34765817d19724b340b78361208e274c5e08e8906c644c473394d30c5e4a8c7d283dd078a0e0c1c883db2046463c69989ef259639fc4f38e232232238446c89e51b621c4438b92c9106e1534ad690db13b633ec6698f2720f2477484e9133206e068c8c18ecd1d4e26646648ba726b2585c9fa918d2892278c6c290f926965ffc1af8fd1288647cc78681412a3e04a46999047178230ec8a095d120b627448be811d2c7e4dfc08f909b28a242128f9ccd313b205f465c816f06c63fc48f98c3b267154deb4f95369e4f3c9c7858ff0a547) (ReplayFast.packedGroup 6 0x48f4910904713a652242a689e7149a596c31793db2f16278c01b832f054e4f048dc8ed9224620fc81e930713ca3bc4a138207295e5d464709750a95f411c4e984472a6e15fc9e74ed99dde27bc38b89d92f16278c01b89d72f26018c03b94892cb65be476c904713a615344f38a4d054e0cbc8dc93c10e22276c03889cf088e410c91e922107aa531c7d2862f27b64fdca57949b11fe567c97f898b2232237c47189e50596081c81e9307258a3bfc175942729a24ebc1af8ead02a64aca97fd047139e274c4b595bea937278c82389d3088e1c444eb923d244218bc9ed918f2c92261c4f291f111c2081ca1395370afe4f3abc5ceef13de411c4e9979329121cdc2a689e707aa0f6c7d2978b293650dc4cb9648a9375224bc98eef13de1c5c82389d313ae01dcbc58071139e111c8218737247a48842a689e707aa531cb2d8fa50c5e4f6c47f959f293641a42bc92fea0d356048348ff2a937411c4e989cf088e4fdc1ea83db149a275c4f78fa51f82526c8b2911d1eaa15fc901516593b227bc804894f1f6a4e0c8a4898b24b6459409581272232237cb2c578ba08e274c2a689e71dde27bc4eb8071139e410c39b83d507b6531c7d2862f27b65e2c4bb95beaf1720b4a1b8917122a5e2abc9ceef13de522439b89d7247a4b2c82389d30a9a279c1ea8e8907b639f496483e1298e3894b2d8fa527b64a044f1979327ae44c4a1b97cf122e24544cb947d2aba26347f795810a2a1444aaf8f3527f15e4e4eb928113c6531c82389d301fe273cbc98901107a4e02bc9d2811b06278c38b89d91a662e3cbc98ed5026a417abc9c71719a632e4966871119f6460c9ac89d91e36411c5e095ef214e5ffcbd08c6d2f2633248c6934b1fa2510c4eb810113b64f6c4e9862f2b72238493a8c61268633148c593492f6e580c82280fb29a6237c733909d01fe273c22394971b625a54a63949d24a642e421188c12d7a58d42f15489a91243fc7d293db2cae279c1f094bea91343fc7d293db2912279c1f094bea9134f6c4eb95a521fe411c4e98eef13de3e94317948922e20f5c0fe930f2a0e4d1c4ed89d924d6273aa44d3db13ae569487f904713a63bbc4f78fa50c5e506c388923d13b652249a389cf01fe54c4894913113ca26344cc936106020c0c8765361adce585c92389e3065e4d82a44c9d71f4a18bc9ed83af291143fe7d2862f27b627b4ba183dd21a54d1e77789ef208e274c223934709264f6cb09911113ae56947d2862f21fe0f8452683db06020c0c7e190d32836437c94093d923822764388888313c602344ed87b92e0e26344cb9744ae0f411c4e989d713de44c449788ff23f256e40808133025e44644b5970706bd43fe2498fa50c5e4f6ca9f94e12f9e437c49d820121a53bbe7d293db07920f141e589e713da411c4e9854d297d5cd6b9a89e4ad47279c4e496a2ae8b501cba28eee9f870f841e48fc313dd4cde9b393372bee33ea899d131226644ba7e1c6a71f855e2e4e78447107a5e2c7f790ff131d5ed61f083d713ce240cbda4eef93a6558c223882d1dde5922776c6bd2e8544a64eb93d7210244c489450119fde402e7da8fb9224d494e9298ba8af17273c4a6978b129e111c4ba883d12e63fbc805955f2e1943feaaf9580aa93240c89889c12a91567e317891913b2240c4eb88ff1202245c48a959f02b6411c5e089d32a425124bff8cd329b624c473e892f21ee32e4966913113824f6c87f91dd1e365e846168c6d218a31849a18cc9198a46348c59353269e404477693d7206a475475b8d3321a641f4baa90a5290e3a247e89299132e26744d08cfb13ce38944e88b8f2aa65b5472f92cb269257bc038902d20124b24bdb96531fde35fcb018c452bca4d3462e91892ece4b6c6609471267a4b649b3935d1af649a4a3b97bd1b52369484e929b2196399c9478ec29ddb24644ec90f71206275c47f8901122e2454acf815b13824f6c49790ff20f204948eed0f71206275c4ec815b13824f6c49790ff20f224ac47f9131208e274c8ee8447139e552477681072b1955264eb815b27ae40d40389240a3bb276448189d702b643dc4e093db125e43fc8ee892b11fe44c482389d32a924f5c81a91d529f25ecc920965b00e202644e790eb2c6a4bd2acfd04713a64f6c4ed8711224a2544acf5549ad2a276487b815b21fe41e47f19548aa63275cad280ff23f1469e4e991a727954cbe3589742a8f71fbc3fb95feaaaf555c4f7551993ce0a9ca8c54f193a253c4ab981f3147e07e47d289d328f60f741f0950f13da279c8f88837265e240c48089d72a6227640ee937b13b625e4aa5950b21b2410c03893f7139e111c4ea553193da51ec4e9950f265e240441b91f113de55cc48c9127109e4444a9881dd26f6276c4bc92ef0c9e59caa98c9ef2ae651eca8791f113da2464893884713a64cbc480953113aa57143558fa6aa6347c4b3f89d4a65f20dc8f8964913a953c651f89ef2ae607cc0fc8fa513a644c4a78947b07ba0f8499789ed13ce543c48c953123e249bcbf38fdf0d5656dcac48fc925ca4412bf3c98f15122642a78d4f107c2279aa78c9d922623e944e983d72a61465e4f28db1232d57d64ed95f529e2594cbf35531906e54c2a90cba92a422e9a79bc901107a261aa3ec901107a2632adac7f92b6942069eb8a3d21015f3e41697ceaabf))))) (q (q (q (ReplayFast.packedGroup 6 0x538c87e89f2a65f4cbc3179722a9c717a42f29102a3b327549ed91d8a913245c92d522393ae07149118a09258d49664ea8903208e274c4eb8901156644c4864925925a652244bb896b12f65d04a7189cf01fe54c49eb89db27265884acb92ef0fea485ca7083cb13dd5226a448ab3208e274c4ea925907c24b4e96989dca91349644ea8903208e274c55991312192279c41b96c9139e5ceca9883b313b6413c4f78eef0796277292cd259291227740fd94f0a8e7274cb739113206153c6481904713a6275c4ea94f1106e5d0492c948913ba071486f947322e20f2c4f7517192d6411c4e9883713b6240455990c922e25b9ca70884f09d25874b3354739206411c4e989d729e220dca44925913ba07144ed8ab328e6413c4f783cb13b953c6a4489dd07c2279a8b8c3e113b9522692c81fd15665f244ea5259a4b252244ea541ba83645c43a854899206522292cc903208e274c4ea913113ae5cec4e7844728e62acc86489dd2a1e47c492c815529e2279c41b926d2cfe5d04908911922e643e409b90d4a4b351cc4ee89d502aa27bc559950f23e2240c82389d322625cec4e78447219253c44f3883727964964a9f918513b553c64ee80ef29e24f4a92cc9ef1206411c4e9913113ae5cec4e7844711fe240455990c92e824734b2f917321b24b1c92c911911b2237c080939313b21aac09b910f12324ff4ad390dd2422496c87c904aa8e72754481904713a6275c47f8901156644c4864897f12e225ecba083b322e65cec86c94732d2a273c9c9862f239a111c4ee83d92c26507c4f392111e763d149b189db258e276489d89ef22222464a70900b24a21cacb0b947912764ddc7bf89e32f325782805d00b2aad44ee1e189dca6c743248e689d313aa111ca0f89e72c26277427886c70786555a861d343218631bc98e8c5ca3f7411c4e9854d07c2279a8bfd17f13b14d5e356956aac5f1bbcb17501f93aa15c480f52cfa06e5124bff902d215a409c630934319964b3c6228c5d2ece331c9aa934b1fa250fc9af935926764b6c661935726925edc6bf934d2c0647ec9b192cf26764b6c99e913b2512334a814d0292ca64cec96d933d266d5536942832923c156961eb83e121e2279a9bed37d2b054c069e78fe3260157f6afe85d6aca30c94b285643ac8645328f2d3db00d64794ad2559da23655d4ace954ca557175c2f08fd325553dfe7c18f7ea503277431793db228d41ee4ee86f922a95376bea8686a8ef35eca3b4f699ed2276aba8d75113a94b4e31792d2a2d745ac4ee563bae8658eab05d0c92c155e367c5978ca0e3240cb07579da3e25ed2878c83724bd40f689182d524bd491e4a883452232597a877c9d1223610ba9b0d0c91311583e864898eaf6b43244c6525fa192261ab2fd0c913153de67bc89ee9ed316547b45031a19240c2aa6d0c92a9948be91789d09da343247685751a1925d42acdc2ab2b3551f6864947caa0f5d0ca8357cfa1925f3a8b5c62f22d5429685289dcae975d2cb2f563b8c5e58ea840d08113ad4aee86492baa30b43248c251f9a3f2275abe4d7c913b9490692089dcab27596cac94f619f4a3d82b39d0c92ce5517e864945ea96751e4a5955c5ad8657128d2d0c923494576864915ca0c3432483054c7a192264a9e3d0c9278d5e367c7978cae871a9cba155498d765d0ab24d2892f414ea616593a8a20f3cd48e0578daf1a54844e957d589065f52a1ec9d3106e455abead7d513a5432686489d4a8f351e4a1e89e6a5ab2774a789582a3f742b48fd9024a027177453885dea1931c2cb1752d39dda4b4aa3ad4752192404c96a570fae1e543a9cacf8b1f122744b6293b8ae971b9cb1751b7a3ee46dcba553a193a2411c4e985451dda5b147f793a11e9e4e52777c62f27b63e9477789ef220e27448238eed223e274c4eb854522b643fc3a8950707c20f5c38889d913ce276c401965727e2538c4cc89cf2c9203fcaa45107a20e279ca6390ff0a9a411c4e954c7a20e279ca63932f1dde27bc7d2862f27b6497c1eb97b5208e2794481965713a626342a687512c1e26649b089cea4bf441c4f394c7265e18bc852925f13a5441e77789ef298e447c9978fa50c5e4f6c1f08a4d07b60f54869907d13da411c48189d3231e5f3c2a689e5220e448c288883d21de44bc923903ca1df240c48b8915132e3fbc87788d92b0243c4bce503da65e4f6c317972d207a27b44819071286e4a144f194dd20f600dc94089cf27823ad4b81930702f648da883c3d5298e4cbc7d293db0c5e5cb482389d307b627b4481918f13ca0f8477789ef220e27648b589db20fa447c7b0898d23e2265cb8e9071286e491c94289e329be537483d9323006e4a044e793f72782162cb81808b244a05ecac5511f8c5e447c1f083db07aa521c4f6511fa65e3e9431793db13ce155487f90d310060f5c1ee9657120654a488f54c79dde27bc7d2862f27b6275c82389d3298e151477690ff21a61d441f083d703fa48f44f388032cae5b9cad2899920a25922a63d04713a63e949ed94890a9a279c1f094c72aca5e2c82389d313ae5e4c03889cf088e52242a689e700c601dc8218eef13de1c5c4ec873707aa0f6c1f094c7149a596c7d2862f27b6240441e947d27ee56d4b8e89e3248e00dc19796f92372457ca4d578b93ae5e4c03889cf00c601dc77789ef0e22) (ReplayFast.packedGroup 6 0x48ec4ed954d22b64294ba589ef0786275491d89db2a9a456cb1d89d9283648dc4f695490c5e429477689d127b64dc4b7d936303fa571aaa6d3db2a9a2754317923b13b6407c4eb8eed13a24bd44e78071246e27b4aa489e72e5a5cbc4f188c12b82441c79a9437223655d4b3496c10b023f742f9941d266e2794130903d22e25254b8689eeab8344c44eb8eed13a22754aa6923b13b65704ab0954903fa45acb8f89eeab83275431793db25ea273caa48eed13a2279cb9692372e5e278c80f89ed284257f4ae085f32b363f7447f8ff2a477275c77689d113aa18bc9ed954d25ea273c038923713da552491d96952aea48844f3972d2e5e441c8e089e328f2566cae094cd246e27b431793db23ba4b4c34691fb2ac948864eb954d13aa552431793db25ea273c91d9221246e27b4852922313b24a041e589eea443275431793db25ea273c77689d1246e27b4aa496952aea508407e810700e244c40bb8173220e279ca0d937124421b2cba1836b291627647f8900d1e3e4e0c1cf9297117647b487b9142a20f3bb44e893db2e5a441a91dc9d71dda2744038923713da18bc9ed91f9226248ec9b8918f2c16279c4f2972d2e5e3cd413089e3292a57f44f785710b023c6291dc9d72e8648ec8404f199e32583aaa6ceef13a94a0691b9280aa6b3cecb179534a8374f6c317915b28355d0e9ed92372e8627b4aa689e722b64554a8383c313dd45ce9429054aa9b4f6caa683d922e55536ba1923713da553438b9524a5a75d0c9ed941b25a6434aa92c9e7078227ba8b9c9dd2e8641f2aa6d3db22b64554969941aac8b5914897954d132e45caac4d3db22b6506c910923713da55248aa979d2f6a0f2c4f797cf132e1c5cac489d92b861fbc3fb9525139e558ca06545faa9248dc4f389ed13823bb4b9789cf054e4f6c4ea945f0c5e4a0479d857f13ca4bd4ba889d9279e3f8c88c94911ece3dbc89b91c12292410c9d45281ae8627b49ed862f250247eca83571da2b6279a91bd23713a948569b19214a46f55241ed89e722b64f6c7d283dd2051517e4ea862f28bd4c1e4f195fd918257f2a1ed3db23fe07fc8695531aa62240c4f654839e76273c03880ff290554c6b3b866b0ce23e944ea83dd2053277431790d2a2833cec4e755c793ae479496395c713b61b24a104ecfa262198c7679393228153c6a7890292a61411e823943ca59f53c49675473a08e51caad2d5a52a615676ace9530a72b4e54a9851b7a08e46da8d3d047234d5d46ba89530abeb53c4afa50f1a1e254c2a3dd04728f54b5682392d4a0f741eca9856c5ad8a54c2b10d0472c414aee82392baa26b411c89a547da8fa54c279bcf372a61461682391849f3b3e74a9851d1a9e24744a985521aa4254c2aeed5dd2a615f3ebe79530a04b53c481250a5a14a54c2b29d4f12ca542b6a7890acafff53c4bff526da4da54c2b3fd67f2a615416a829530a31f463ca985483a90654c2abed57d2a615d06ba09530a2af411c8ab50b9a9e242e2a12d4252a6148468239210ad275a4ca9856e7adce54c2b64d0472d915beeb7d9530ada35b44a9856e5adca54c2affd0472bfd461e8239186accf411cb33566dacda54c28ced19d2a6141b68369530abef57dca985597a08e565ab08d0472c21584e8239612ac37586ca9855bfab7e54c27b4cf692a6154d68239534aa8b5514a985525aa4a54c2aa5d54b2a61558eab19530aa87550ca985527a08e549aabbd4f12aed4626a789188a6e74dcca985371a6e254c297ad2f52a614ba69749530a5df4bbca9851cda08e47328d5d047235546468c89530a34b4694a98515da08e45728aad1552a6145be823916eae071114a984eb5887e54c2a06d047281941868309530a7ef411c9fb53c18a9654c299bc44d2a61578641e9530af3320c4a985617905254c2928c8352a61402e4169530a27720fca985363906e54c283bd0772a613cee2239530a0971474a98553f892e54c288fc6eb2a61413e82795309fc314f4a98510d950e54c2beac5472a61456e2a69530aa031454a9852a994f254c29d0c4ed2a6140c62849530ac3b13bca9855298a1e54c287dc5072a6144ce27895309e9f13a4a9851f7a08e47da9e6d04727994f2e82393ca9f0f20dca985805aa62279c2428475300a5b12767cecf13ad3ece7d99112a67f54c481c844d267d45e68bc8f8713cd4b4e38b83cf13dd3bb6a988eed25a62752776ceed07c20f747a74eedaa623bb496989d49ddb0f84a988eed13ce20dc8994eed87ba07f4a9889ed1dda15149ed83e107ae0f2c4f389ef106e43ec4809529225d43eea9890470a8a43ec4f396e7109e5b1441b961d13ae3bb49ed90312742599c27089db083a4aa4a805133aa6258744eb8eed0a8a4f6c898913307ae0f2ca9489eea97754c41f096e6acaf488c4ec53dba7b62752b51d0f904c25a8ab0ed61d13a945ce86a89eeac3b5874a9891732cae279c4ea83e125a545cea98904713aa18bc8b994bb1dda1be48ad97d50a8a443490a925f1fc2183c88c88e10d0e3bbc955842913c65534b2290d5223e27ba8b9d53113aa4b4c1ee89ed10060f844f3561daa62151448190fea917522c4ed54bbaa620f5c96989d49e9f53a44f6515baa6247fc0ff915a9eaf3d5c7a794baa0ab41544f1517187aa279aa78d047178154c682389d2a4e73abc93957239176)) (q (ReplayFast.packedGroup 6 0x52c2b37d1f12ae659ba9cac8bb1162593c9e5965b25a9593e0e294b0a577536c4f29575117e23044f193c721a64a141eb92bb0bc2593c26682a7208e279a95dc25d02aa435490b89ef13ce200cbea93632c264aeca7054db9182278c45f89e504ba4f1c869928513a20f5ca6d85e102aa435490b89ef13ce200cbea93632d4e4e54a7054dba78e55d44e883d71d122e3446089e3117e279412e8eef1a6a22ec45894db250a10742ea90bf2c9e273c61d947904123b9ca71912326c6402caf0923f13ce3894bd58c6d2132458c9e791932e625b1c14d897713b633ec7b78e7d2dca527489781c51d5e4c34b76975d259e537465c56edadda24647f789d920024bc49d354e393a24a149e39575117622c49e794e321fa541482383e113cd54164f2964f28f2105421383e12552279c9f895052d725b12abad3c721a63cec99b957507ae23044f189cf13ca0824942948329b251e44e8825d207222c445d91532246402caf095292a02412c8db956b22322764a4c96ab22d1454e46089e3139e2794104825d250a520c77391532d5e402492f96cf2e69497e45888bb2232497c79b9361284244c4481892b1fd656fcb549102a2a723044f189cf13ca082445f825d250a520c8a988b111764e7407f80fd020e1784a42911924be3cdc9b093b72262240c4958feb2b7e440c7b6903f27fa3ee426084bf28195216a09948514720d7aa41c031005a1782abac8c113c63cec4e7933713ca082445f825d2e063ad481c8eef116222ec9e390d3250a55d40389483237245cc9cf85e113ce51e47c383d71d9e5f54266841529764e8ca068f811eba3ed4bcb97230f865084a2b91192b025cd4a098ef9229a400475f801109fe4fa436986c328fa0f2caa54ecfa66e279412e8f3b139e082481c89e71f0e01c49cf8ecf038a276ca4c91192e6a504c77c914d1d7607eca974ecf9e76273c99b8ecf2a1e00448f8914d26c23c1477d9119247d3b3e79d89cf2a1e47c4bce93611d9e560430593e8a78f3bbc4ee50d3a2aa27b486983db13cd434e2de915513da43247d283dd13ba456c86955bfab7e52644e7922313b5455686491549fa71fec9ca5155a2aa0f547e9921713a145a6a4c916913b647c49e3907124453f4e8aa88c111763f4c2de85b90b824a144f182a726024694ace8f3b13ca41644e751558b7a279c8aa83d70b7a279c8aa88c111763f4c2dc85bf0b824a144df936327724dfc925911911c62364b5f95c52b02416c7b592ab2f6a240c4eb89e313ca09744ec93012b3a40e4b68941323fa536477c82a12706590a955c5bd22aa16fc2e0924b2d7e23044f188e313ca09747e995811ed616e445d88d92556416c88c89bf250a47c44b593fb1dde4c04ace950f20725b44a2a941323fa53644f78ef9054252cc8bf524b937e16f42dc96fb2496440c7f59420a6ff16fc9dc89e726c626fc2de88bb11823f4c2dc85c1250a5f5440193a327e23e049bf96fb24965e54a10537fa6c65b244e78803137e455447188d92d7e5714ac089e520b627649bf9055013e46549139131120625ac91189db1ed25c0ca7753b993ce4d8c4df89d12faa200c9dc939527464fc4b498fb321ba3e047af936120da4f32a82c9e7137e4fc4422884913e54d869b08ab32cbd482e9058ab32a09586e805913327ed482e805920aa957385c70a82ef05f2279cad689eea2f345e4a5589ee9fef3fdc4e85549a6c6279a917c027245d43fe8e8909c9ddf275477790ff13ce5524b0d911913aa18bc9ed8fa51ec20f8452683db07923bb492090d320fa27b44f788e311c25cb48a3871113b248e491e8f35226259dcacf959b2bfa5a542bf9422abfb27944f389d52b3a57f48a489e3059654649748f011e063bfc9e794272756081ca9b4f35aa924f6c4f389d50c5e5cb4b0d88d911c227b479a949128be15c49835239aa924f6c4ea862f2e5a3bb44eb92390afa240c821959d2c5543feaa4961b2232275431793db22b643fc4e590a5283650f491d974b07ba0f5c10081fd2f064854be789e326c65ed4ac495272c895d2eaa489d50c5e43fc85289cb1dda27448ad923b2e96276ca0d91e51206275a8f2d13113aa48f40e2953121b24d8c8f2523ba1fe55244ea862f214a0f2c4f750ffa2b643fc4ea561bac36279c4ea915b21fe48ec48195dcac3748ecb0d95dca373278c104802904b60a9c8dc561b92060f6c4f655ddabba4f6c4ea862f2476586c4e79549265e4dcc8ec857d20ee274481c8eb52e064cdca1093fb208627947b6967d13c60824b188029273e3b24ad289e704b60a9c82c9161250a3c4478a85df0bae3fc47ba8f31201e5a7c79190ef21e610c49da94590bfd56964ea923b23b24cdc4f293db0c5e586c4e7967d2bba55249b989d126fe27b44e595a520f559f64ea923b23b25774aa4907720964f6cb3e89e72e720f44bc1d78313d959f691d91d92bba2754aa4907720960f6c4f683d51382497a9dad099276a412cb3e532f9dde2752aeec9d52a9248ec9ed862f2c36273caee923713da54c431789c11dda43c44e889e700e24cbc88355dd93aa48ec8ec862f27b6586c4e795492bb95e0e4e59782abbb577499b9039246e27b4a98862f2a9a2704b9a8eed13c62744bc191f5265e441c4f3554da46e27b431790f313ce42944e595a4a47748dc4f689c1246e27b4aa489d50c5e) (ReplayFast.packedGroup 6 0x597a821ceef13b9597e46f965ead875b0cb5556eb9dde27741ee8eef13ba5bac1e589eeadd75bac4f6913123223bbc1eb89dcadd7275c77789dd2dd6276c0ee81c513aa488c96389cf20863cec8648eef13ba275c4ed81c5201647a49e556eb9cfa27b44eb8eef13ba2754899962f2dd627bc965895d20523a24905919120164b24898953b2ae64b3492295832726056cb2d9596a59b275c7778d35197231b44ea931d206e3324966978d28925ffc90588d913de464447f95d12f4231849a18cc526aa4d4c9ac953b0e3e334c8c5934f1fa24d343928723185a237c733913113ba4464805895d2c5e44cc99b8db113ca3e4c7c591791f1e071467c93492f6e580c8229185272605740b6953d2b2e50942f585f10c164034a54961b213a4aa44e88b8f2bde40b478d94d52f5251dc6bd8da920c2279c71193c128765eb419294f2a0c33bbc1f089dca30b275c7778d35197231b44ea931d2f1a5124bff920b11b227bc8c888ff2ba25e846309343198a54ec38f8cd3231627740e28cf926925edc89889b1206e3324966935526a64d649a78fd1269a1c943919573185a237c733962f2266461479d860b20c20f84b365013a02617744e8911b246159b64e78d7f2016275c7778d3518da275465c93371b6227947c98f8b22f25e344f38e232cda4f5cb14810701fe582461d909d18865354bd4943b201a41a4afa8f7124e546164eb8eef1a6a32e463689d5263a40dc66492cd2f1a5124bff88d911fe5744bd08c61268633149aa935326b2334c8c5934f1fa24d344ee81c519f24d24bdb9603208a35fc89889ef1362499c61688df1cce402c4ae962f266e36c47c98f8b22f2586c8c290432cb64aa49eb89d1171e5a54af7902d1e36594c62e94d52ece5ea466094771af64da46d490bd25fa279c7119111278228e4b27860720c2465c7e090031ee2437c61d933b2f824b6c84e933d29a64d9c0839269139e3df46d2957728ea36146c187fd08464fcc3c093c4a1bf437c09285cb2cea41e28cbc8df1cce2364ae895812952403484e91d1232e4ccc61d564f9dde27740e289d511be399c46c95d113de26c4b178d3518da593c9e78fc1122a17c4a54925b213a470c8e897ad2ff630ea97eceef07c22772a9dc9d713aa27bc8c891311dde277447f89b120162574b1791332a7649140e294150bd64bf442383e113cd49164eb90d92466410c504914127ed40a677783d713b95bae77783cb13b948d62098f7ea32326c4b55533793aa4cdc77789dca66f3e9499b83d723214cde7d2933713ae0f5c91a519187ba46444f653379dde0f844ee4fb992065aaa91ad0c9246a3ee499b522fa45e274278dcc43188a30ec78d9652a2b743249e6965b2b054cde4f393372cb6456c4ee96eb13b607740e29582add7238c8648fa52dd55c767d283d707aa2774b8e9028a27732e4a988cb6a66f432499b913b2799510e4da967ea7db44cc9f6541f9526507a9a6d34d288649146be56abad562752c02c9e72faa6012b55d0c92d56463c4eb857d21e2279c1e583dd13de27b4be786b52bf24c4ca9f9256a1e30f84b55518fad56463c87883e113cd463eb55918f07ba27b28c7d6ab231e27949e390f904c2279ca2a83cb13dd4f1eb558eef278e1afc355954913b20f841e581fb13ce27bc9b197b4a78f237cb5588d922323bbc9e390c92d464a1445890d521ca0f844f7957513ce5f3c306936328aa5e74a8797d5300a411aa3dd54328f65b5cae189cead475aacb5196a713b655141e589eead4f5aacb51979d1dde56bcad389e710065a9ab51d36307c2279aaa4d5a72a92543a87cd0f9231e2794130825d13ce278c9b187fd2f3a5a8c9d197d52a1d5526aa4979cad573bbc4ee51f7a08601c48a091f6af6b2774bda95452d564df2aa0d5412f565dfc4ec56a787ba47829e3ca39278d4d5e9ab89d0a6e758bcb1057c9a1a65f244f38a9113a2200c9f893732d4e3f4c88883cb13dd4dce2e185cd26e6426654890c9120655d44eb53738b9a170c4e88a9126e64324aba50d3a6c6279a928d33724a24f32933c1c513b6074c93390d307960f844f789e712a25bea869d2851dde34d40e289db18da27540e98e8924ce446447188e111b2237c4f295d11cce434c12e83dd13da39f446088b122062a44872909923fe18c42e785cd0c56183486a835f18760f844f792cb13ce388c4a892c926c656b4a2a947d2ab624ac49b90e119721c9438f915713a22e3c8e8909d1cbe582447989a32ca254544e7979726561f0c9e2945b2115455e4f3936322ae4574bea91333009426693390992349434e4f188c107ba27b284cc9d5234222c41ee89eca34b2754aba83dd13d955d6aba91a5223242628d2d1a521a54b56b2d97d525a9434e9e388bb116255d4b278eef21a6536c95d93610bc24b54ad383d72cb6279ca87936324b25e729b0d4db278e22ec45895752c9e3bbc9b0972d1fc6458cb989583261a276a9b0d4db257627949e383d726c14c36ab9930d03ba40ea9b0c9e726c623049e388bb116255d4b278eef21a64a14a8791f12f3a4d84ac0970f126e41544e793950836104c1f790432b264144a5d93cd27464e4c7ae8f812e464fa2b87ceef278e22ec45895752c9e543c8f8947d13ce4d8cbce892b12065c3c8699479272a410c82893932cde560cb2d96d729763ed488993fd258e))) (q (q (ReplayFast.packedGroup 6 0x276caa1977d100627444ea962f13de596c8a095c32086273c4ec86ab0e3e3d5aaa1d77d100627443fe89e313b6550c3fb87ef28f22754b1789ef24a23c8c8fb9667279a27944e79039267e097482a820900524e7c07e8107064245449de8ff122c23bcc75d833f28263be411f8fed2c2e4a2cb5b8f7928854d7eab0935f282a2754b17977d13de55848d589b928121fbc3fb97ff13b21aac48c871f2722449cb3585a10b3a215442c886b10ca53f48d357ff93ca5df43fe89e304ba200c4e895430fee1fbc4ea962f13de26e476b90432ffe056c8a0953523ee273c9b1924722b6414488f90392322488c1da91cea8135df44f7956113723b5ca0497ff2d56560cb2d96e6a8132754b1789ef2efa55844dc8ed713b21aac48c94090e3e595c8aa91312a62540c9c893930daa5e6492256ab93de558442788472efa275476b97ff2b06596c79189cf2d5627449ac86bf2c425b14a398f9cad57056cbbe8ed700e24144b555561a82a279a9afccfb26be5922a04d4092ef95926bbe89ef13aa26e4b249561258e2744be49356a35746ac4719442af935df44e897c926b2485aab0d77d13de5924963891913721aac91b91311dae2754ab0935928e6510c84c90c926c61834ad392d52c265382963d53122623b5c4ea977d13b25ffc9639223139e54848ce564993de5df49ac9190acaf595cbbe535f93de5df49af935923214d7ebbe880313a23b5c4ea91312a624d7c4ec97ff2a424b1a9afd77d1006274476b89d5226254c49af97ff258e54869b197412cb6560a9afcc6d206e50fc89d8cc926be5df43fb87ef2a425124b248c61268633149aa96ad269a54c4898880313a21ff46c289e3171e3b5c4ea92cb13de33448c597b92022273c03892332e7600a48fc8c3b1fee041c94492d92f524d64744926d288623fcbfe8e6711c658244f28db12b324272808d0c92efa200c4e88ed713aa24ec4f78f572ae6560cb2d90112e3a463c46c9442a023404492c518faefa200c4e895732b06463cb2d89ef0e56275479d91312ac224ec49689370fde26e49b188ff22b658448b792112ade443cb0e925b1e8a48d42ed571daefa275449d971c9eaf1fdc3f789ef13b224644dc8f57239a449a853d0a7205a3c6c62e97032ece4b6c6609471267a4b64be3540793725adc7f78917280d4736435886523994786bbe953123c14da6bbe8cb92276478635a91e0a51351249448c2d18863174bb38cc126d24094bbb8cd0abff3cecaff567393b63d3c3279672a26b488c4ec5621a1925f549b196212d8a44d2bd1d7a32c025e42be3d3672f525f1a964d531259253a48f0523382c603f49195703ae064b3a777ceef2745456e777915aa32f5c0c8cb5013a0263ad2964c3e11d69499e9338eb49fef3fdc75a52d59dde4b52a5dd4bb1d6953c6b8194f0a447488c75a55af9dde56ba8e8d70323a15ea6b8197a8a1735c0c85c5573aae63ad2ac1ceef2b05569e77795a6aaef5c0cabb57fdaffa4b229b3d70326cd505e1e58eb49daf071475a541587c23ad28c7c0ef1d695ffe0ee8eb4a6b30f5c75a57c9af92279a8d5c3d71d69595e3558919225d3d5e7ab89eea6af24643569236ad933ad44e897d5120644c4864890126c65b249ab9657139d50263558919246d40461eb8eb49eaf3d5c8085237a46e5022a03d237280d478691b91e0a25f48dc897577daefa3ad288fd11f23554a2e16e928aa67f3cec99f575bac5e5d6a8aaca9122a94d7eb81935f26b1460eb81918326b1429e85397fea8935124bff56adae065ab2bdcd7032f715aae75a8fa507ae5aaa827d04f13ae26fc898918ea7db074c75a5617908e585c9f64fe19fc25904a0a8ed713ad590675a97fd2e0659044ec94172faa2e3c88689b92b5a276c74491911f0223fc898913b13ae01c49c989d518da58a49eb965f2eb603fc0838e672ba230eca6983cb07c24b2c71190ff25913f86bfe8eef1d6a5c0cbea8b8f278244347f089b92b5a276cafb94492ffe33e462a965b246e4e848998f4f2a8643ec8188edd2ae61c7c36189d919a642acaf78071205a42b478d902718c6430c8628ccb287e4d7c8c6935926963f449a68ed71d1246447c094732df651ec47f913122764bbc888948922324b2cb148cc5122e3f7c96489d518da4f3ca0f918b2ba2238ca6a91ff1cce4d24b2989e52f524f4c1f097b724ce388c9f9960328ee50247bf90451b52172c9bc8c3b23a250b484e8d832ca2534a76bceef1d6a55ccb2d81d32b053b768188edd28e6275476b93ce9dbb276c7a791331372555ca3dc3cb1d69450675a910d2cb658bcae1914128f55ff691b8e7ca95752acbfe528b86d64a2a76acdb113ca3b5476e956d2d2157feaff910d230d3c6e8568f1aa09f26fc7dc57039dde34d275aceef13b94b3e8c49601259d51ce4809190a4b326fc92c96aa9f0326c47dc541f93aa507c9e753a3a726279c9b193a32dce3e04b5590c910b2213c42394e122de51cc75a9703209e276c0ad89d9250e5002827d0c912a2413c97793732b2e06d4a874f799e9a565a91bd23707ba27729bbd62f0be2449430593770b4e4f3492d93c11ef146764e888032faa4672be4d7c92faa2742a44c9ef1fde4444a444f23ac5e3cec8c35043a0863bbc4ee504387ae410a8b0d1611e4649e2821d04313da5bac48196c2a0870f74821565f9366) (ReplayFast.packedGroup 4 0x4b2c74497fd26c650fc8c1934d226247843918725291256b471195151f0644644e78f3b0afe4114ac08ed11efa4cac2e585c9214e4f1461d94f12aee49a46d296bb28e941166d88cf918da40dca1f8cd3230633248c696ad269a276cafb944913b23e247c79541171e40b485697a31e36318c8618cc523165ee4b01904513aa5354bd489d1200e27bc7e0978f295242748e894ab217230ec98494e51b0544664ea88e31b62279446c95d1223227644f795ad18da01c4b14962f1f824034a5491972876427410a916d18764742b17c9d513b658bc4f7977d234244947f05583ab06596ca5d512faefa2a44897913124ce560ca0a965b21a64fc27c6d35f2efa27547c6935913de26e44ed962f28e6464447f8fef2222410c976957c9f1b27bcad6977d13724d7c4ed95f728922754b178cf918da40dca1f92cb1f1a3e4c7a795ff2a8258844e789d1171e40b485696672cb644349ac8e89232249b4a21975b2c8259cc47f97fd2276399c47186070c1217ac30589d919a64494ae894a91992427484c93f71e365e8c8c18915231a3d2c63190c329aa4ddcb568eaf198a5ea49a6918923164b6cbdc933d2c0651dc9b39045214e36a49348e231daa48bc8095667a6be276c7c68f4f13aa58bc4f7977d13724d8cb338f4d2b2e4d64b3f5543a6c6)) (q (ReplayFast.packedGroup 3 0x4d7c62a8c53263a17e42f789db220655844dc963d2c9227448ce86bf10064b249ab9135139d5926b1e89ef2efa27549af931d13b655844dc8ed718a64d647c09649100656bc0d781a92a424362b1ed77d13de27549af95611372314c62a85ef2c7a44c4827836921b63eec9b19581298d4d7e9af941513cd4d7ea0a935f19f227bc4ed8f8d1f225df44dc8f891f1e555c38f8cd318da40dcaa189d5122e213cab989d9225e4da4664918d2d5a57dca249541246e1afc5c7902d215a5e8c78d8c63218633148c597b92c065354bd494771b52501c4e8958327da510c4718db1217a23fc46c95d129764f04b2d926d1cce) (q (ReplayFast.packedGroup 2 0x3e94bbe93591f71505e4eb94172efa27bc4ea935f23e26014b6489b926b251cc8c88f81209e25444b689db1dae5054ad786bf10065f54777974121b15b26a0a89e6b00b4d7c4ea89ef2efa27449ac919112a225b44a789db300a5b24a0a89e6ad93274440196c8b00b5df44d8941530094d7e4ea89ef2efa) (ReplayFast.packedGroup 0 0x282e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002000000000200020000000000000100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002000000000200020000000000000100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002000000000200020000000000000100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 113, 129, 169, 253] 0x2000000000000000000002000000000200020000000000000100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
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
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
