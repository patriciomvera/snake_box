import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23dc748b9)) (.fork (leaf 0xfe1e43b867) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x124898)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1722d44c895)) (.fork (leaf 0x340580a012223044010) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfedf625e)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1021fc3e861) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xeb5cf252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbe57523a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x114e22442)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1f61f43d83b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdfdb824c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11a884)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10ae0e264)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1c628c31823)) (.fork (leaf 0x1922a444885) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf55e33c4)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x121812)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12263d272)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0xf21dc3a859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdb5af35c)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1aa2744a885) (leaf 0x2b9))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x105603404)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x12223c0880f)) (.fork (leaf 0x3105209411821441004) (leaf 0x14a864))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf0dda3b2)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xc4581300)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11be3026e)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x43)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe55c3250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb956b2d4)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x10f617268)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1aa34c2a853)) (.fork (leaf 0x19a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e82c)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd259d338)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x128e4a276)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 12 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 30 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 15 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 27 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023e4748d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd95ab248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e23a4588a9)) (.fork (leaf 0x16a2744a893) (leaf 0x18c711620))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1025fd260)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x9a11406805)) (.fork (leaf 0x12621441803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca12422805) (leaf 0xee5d5254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11e88c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x11862926c)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x42004)) (.fork (leaf 0x1021f43a86d) (leaf 0x142854))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe1dbc24e)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb6d662ca)) (leaf 0x1722844c819)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ce12422)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x11e23445883) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf7de825a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x122814)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x125643274)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [80, 92, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdd5b3364)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb0559232)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x108e0a264)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13a2540e815)) (.fork (leaf 0x14e23c43883) (leaf 0x14c868))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf35df258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x120810)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11f637270)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7c078)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1458da))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xbbd702de)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x112e1e26a)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2344280d) (leaf 0x154878))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfc5f125c)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd4da2246)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c848)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 0 1 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 25 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 19 2 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023e47a879)) (.fork (leaf 0xf21dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd85a9248)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x130830)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x9211404805)) (.fork (leaf 0x1021f43c861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xecdd2254)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc057923a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x11662526c)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x10617b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xe0dba24c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb4d622c2)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10be10266)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfa1b41e82d)) (.fork (leaf 0x15226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12d8aa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xcdd94242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13a8c4)) (leaf 0x400788ee1d834058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 26 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdc5b1360)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2644b893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x107607262)) (leaf 0x3bc3806f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3a06c0a813)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14b866))) (.fork (.fork (leaf 0xa212423845) (leaf 0xf1ddc3b6)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc6d8630a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11de34270)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x70060)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe6dc6250)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11c888)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b268)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a27446885) (leaf 0x153876))) (.fork (.fork (leaf 0x104151) (leaf 0xfadee3da)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x123896)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x10c16d) (leaf 0x129e4c276)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 24 7 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 31 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1f23a46c879)) (.fork (leaf 0x105177) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12581a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x131832)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1322240c809)) (.fork (leaf 0x18a29442883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xefdd8256)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f2fc)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x119e2c26e)) (leaf 0x1e23b45686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x5a034)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe3dc024e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb7d68236)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10de14426)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xf21a42c849)) (.fork (leaf 0x15626c4788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd159b244)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13b846)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 2 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 9 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x110a1f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xdedb624c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb255d2b8)) (leaf 0x111197)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x109e0c264)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x14226410819)) (.fork (leaf 0x15224444885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf45e13c0)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xca58d240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x139842)) (leaf 0x2023c4778ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe95cb252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xbd5732e4)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x113e2043e)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1722a44c889)) (.fork (leaf 0x11318d) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12f82e)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4246)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12c6514a0)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 10 1 2 (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 19 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23dc6c879)) (.fork (leaf 0xfe1e43b837) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd7da8248)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1722dc4c897)) (.fork (leaf 0x1a626c4a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xffdf825e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x10a20c02803)) (.fork (leaf 0x1021fc3c841) (leaf 0x1478de))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12a8a4)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xbf57723a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x115623444)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xb4561234)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x133836)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15229c14827)) (.fork (leaf 0x15226448889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf5de43c6)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xccd92242)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12363f272)) (leaf 0x400788ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 28 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1f21e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xdbdb035e)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x106605262)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x15e23c1780f)) (.fork (leaf 0x3105208c11021441004) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf15db3b4)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xc5d84306)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1388c0)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x64048)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x144858))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe5dc4386)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xba56d2d8)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x110619268)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2744888d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfa5ed25c)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x10616d) (leaf 0x12964b276)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 15 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x2023e46c879)) (.fork (leaf 0xee19c2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd9dac248)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x13a2644a885) (leaf 0x158900))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1035ff260)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11e21c07807)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x12b826)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc257d23c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13783e)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x54028)) (.fork (leaf 0xfa1d43685d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x11b886)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10d613424)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x19231c24847)) (.fork (leaf 0x19623c4688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf85e925a)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd0599244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x126645274)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0xfe1f43d85b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12689c)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb155b2b4)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10960b264)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x16e25c1b817)) (.fork (leaf 0x14e25c47887) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0xf3de03be)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xc958b240)) (leaf 0x1ca2a452825)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11fe38270)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x7f07e)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1298a2)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbc5712e0)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11361f43c)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19231444885)) (.fork (leaf 0x15a2744680d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd55a3246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12be50278)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(prev h 19 3 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [84, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(filled h 62 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 35 3 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23d474879)) (.fork (leaf 0xf21dc2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd8daa248)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2644a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1015fb260)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a05406805)) (.fork (leaf 0x1021f430841) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xed5d3254)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc157b2f4)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11762726c)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x12781e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xb5d642c6)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10c611420)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xfa1d41e835)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf75e725a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xced96242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x124e42274)) (leaf 0x400788ee1d83a058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 17 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 26 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb2362)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x119802)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1328b4)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x420740c815)) (.fork (leaf 0x12e23c44887) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12c828)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc7d8830e)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e635270)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x73)) (.fork (leaf 0xfe1ec3783f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xbb56f238)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13583a)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1021f43c875)) (.fork (leaf 0x13a2344280d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfbdf025c)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd45a1246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23645c879)) (.fork (leaf 0x108177) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xdadae24a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x104e02262)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18a2944a885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf05d93b0)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc3d802fe)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11ae2e26e)) (leaf 0x3d83f0768ea1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x5d03a)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x128820)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xb85692d0)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10e615428)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc21742884d)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf95eb25a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c336)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x128649276)) (leaf 0x3e83f07a8f21c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 18 3 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 4 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3ec778df)) (.fork (leaf 0xfa1ec3583b) (leaf 0x140850))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdf5b724c)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xb355f2bc)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10a60d264)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc21741081d)) (.fork (leaf 0x19226444885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf4de23c2)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcb58f240)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12163b272)) (leaf 0x2023c4778d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea5cd252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x11d80a)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x114621440)) (leaf 0x1101e9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x19e2444780f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfddf425e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd65a5246)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12ce524a2)) (leaf 0x2023e47b879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 25 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 28 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0xfe1e43b857) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd75a7248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2d44e895)) (.fork (leaf 0x1a625c4a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xff5f725e)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2a04c02803)) (.fork (leaf 0x1021fc3e841) (leaf 0x14785e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12a824)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xbed7623a)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11562326a)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb3d60234)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ae0e41a)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x620b414825)) (.fork (leaf 0x15222442809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x121892)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x122e3e272)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 2 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 1 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1f21e43b875) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xdbdb024a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x13a25442815) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x105e04262)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3105209411021441004) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf15db256)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc4d82302)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11c63126e)) (leaf 0x1e23bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc3)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xb9d6c2d6)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10fe18268)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x19a24446885) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc214424811) (leaf 0x12e8ac)) (leaf 0x3a03c0700d119c33048050))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd2d9e244)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x10316d) (leaf 0x128e4a492)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 30 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd95ab354)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x16a25449885) (leaf 0x158880))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x102dfe260)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x6a0940a805)) (.fork (leaf 0x14621441803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc1d7c23c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x118e2a26c)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4e01c)) (.fork (leaf 0x1021f43a85d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x11b806)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xa213424845)) (.fork (leaf 0x13623c4688b) (leaf 0x150870))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf7de83ce)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x122894)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x125e44274)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3f43f07d8f21d43685d07a)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12681c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x108e0a412)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13225c0c817)) (.fork (leaf 0x18e23c43883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xf3de0258)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x120890)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11f63746c)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x7e07c)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x129822)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xbc571238)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11361f26a)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x15229444885)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfc5f13e0)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd4da2342)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13c8c8)) (leaf 0x3ec3e07b8f21cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 25 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23d4748b9)) (.fork (leaf 0xf21dc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd85a9350)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1622b4548a5)) (.fork (leaf 0x13a2644a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1308b0)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11221404805)) (.fork (leaf 0x1021f43c841) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xecdd23a2)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x116e2626c)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe0dba372)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb55632c4)) (leaf 0x13225444819)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10c611266)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf6de625a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xce595242)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x124641274)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 11 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 33 2 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdcdb224a)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023fc7c8f7)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x132834)) (leaf 0x1121df)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1a624c29813)) (.fork (leaf 0x11e22443883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd214424847) (leaf 0xf25dd3b8)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc758730c)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11de34466)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x78070)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe75c7250)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xbad6e238)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x111e1c268)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d638c35863)) (.fork (leaf 0x19a27446885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef25c)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd3da0246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x129e4c496)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 52] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 31 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1f23a45c879)) (.fork (leaf 0x106a0b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12589a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16a2644a885) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1318b2)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11e22c0780b)) (.fork (leaf 0x18a25444885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x105145) (leaf 0xf05d9256)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc3d8023c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11a62d26e)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5b036)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x143856))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0xe45c124e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb8569236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10e615266)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x19a32c2684b)) (.fork (leaf 0x1962ac4788b) (leaf 0x151872))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf8dea3d2)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd1d9c244)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1141fb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0xdedb636a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xb2d5e2ba)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xf216424819) (leaf 0x109e0c416)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15226444885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf4de2258)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcad8e240)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x120e3a272)) (leaf 0x1e23bc748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xe9dcc252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbdd742e6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11462126a)) (leaf 0x3d03e0748e61c832054068)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d232454889)) (.fork (leaf 0x12223c4580f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd5da4346)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12ce52278)) (leaf 0x2023e47b8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(prev h 13 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 25 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 2 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 28 5 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd7da834e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23645c899)) (.fork (leaf 0x1a625c49883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1005f925e)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3205404805)) (.fork (leaf 0x1021fc30841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xec5d1254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbfd7823a)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13683c)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x104a07) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xb45612c0)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1338b6)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x820f41882d)) (.fork (leaf 0x1922a44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcd593242)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13a844)) (leaf 0x400788ee1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 11 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1f21e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x2023e4788e9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x106e06262)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e23c2780f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc6585308)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11d633270)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x6604c)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11c808)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110e1a268)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca38c32863)) (.fork (leaf 0x19a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xfadee25c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x123816)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x10a16d) (leaf 0x12964b494)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 31 2 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd9dac356)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23b4588ad)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x103e00260)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb21240c809)) (.fork (leaf 0x113183) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12b8a6)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xc2d7e23c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1378be)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x5602c)) (.fork (leaf 0xfa1d43683d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe35bf24e)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb7567236)) (leaf 0x1b22e44c819)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10de14266)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc216428849)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf85e93d0)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd0d9a244)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x126e46274)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 2 1 (by decide))⟩,(up h 76 [92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 20 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x10f1fb)) (.fork (leaf 0xfe1f43d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde5b524c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x32c3584f09812e24843016)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10960b414)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc216410819)) (.fork (leaf 0x15226444887) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf45e1258)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc9d8c240)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11fe3846e)) (leaf 0x1e23bc768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x10613f) (leaf 0xe8dca252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xbcd722e2)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x113e2026a)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a31446885)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfcdf23e2)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd55a3344)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12c651278)) (leaf 0x1141f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 4 (by decide))⟩,(low h 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 31 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 35 4 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23d45c879)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd8daa352)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1722dc548a7)) (.fork (leaf 0x13a25449885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x101dfc260)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x5a09406805)) (.fork (leaf 0x1021e430841) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xeddd4254)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x11e80c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x117e2826c)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023e478881)) (.fork (leaf 0xfa1ec3685d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12789e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb65652c8)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10ce12266)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x820fc1e83b)) (.fork (leaf 0x113189) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf75e73cc)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xcf597242)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x124e42482)) (leaf 0x400788ee1d83a068070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 20 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 33 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdd5b324a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x119882)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb215424819) (leaf 0x108609264)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1322540c815)) (.fork (leaf 0x18e23c44887) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd214424845) (leaf 0x12c8a8)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xc8589310)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11ee36270)) (leaf 0x1e23bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf3)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xe7dc8250)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd70238)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1358ba)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1021fc3e87b)) (.fork (leaf 0x19a2b446885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfbdf03de)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd45a1340)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12a64d498)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 25 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0xf21dc3a869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdb5af24a)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1a2334648c5)) (.fork (leaf 0x16a2744a885) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105603262)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xba1340e80d)) (.fork (leaf 0x3105209411822042804) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc458123c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11b62f26e)) (leaf 0x1131ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x60040)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1288a0)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb8d6a2d2)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x134838)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xfa1b42e84d)) (.fork (leaf 0x15a2744688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf95eb3d4)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd259d244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x128649490)) (leaf 0x1141f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 12 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 5 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 34 3 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3dc778df)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdf5b736c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11a804)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10a60d418)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1422741081d)) (.fork (leaf 0x13222442809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf55e3258)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcbd90240)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x121e3c272)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1021fc3e879) (leaf 0x15069928c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xeadce252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x11d88a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x114e2226a)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1422744c895)) (.fork (leaf 0x1a22844888f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd65a5348)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12d653278)) (leaf 0x1f23dc748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 25 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac4294ec39436286452f8a5d131e264407c856d10a53afe75d8ebf14b53aee5268e87149d3afe75f8eb91d7a29245258a33146a3aec4ed89fb1a6228ac760ca191176286a698cd3114213aee51a8a3313a222c44e94ebd9d723af44f04eb99d723abc4e54eb99d7234e44dd4eb99d6a3ae44d54ebf9d623afa75aceb11d6a2662758ceb11d662612758ceb11d023ab44b7897112ce25a44ac8945127e222c4a04ebf9d7e3ad475c8ebd1d5e34e45188d31142228bc50d8a19133226ac4dd89cb13c227ec4ed89dd13a2274c4e489b91352265c4c7899101f615bc4294d319d7a3ac47598eb51d7234e47578dd11a623adc4ef896f13f22614509899913ea26ac4ed89bb13953af675e8eaf13993af675e8d3913793af675c8ebd13593ae675a8eb913393ad675a8eb3130d3ad67588eb512e93ac67408eb112b53a064a98e8112a93ade75b8a009d7f3afc7578d391d7a3ae47598eb5142a285c5008dd113f234c44ef89cd137a26b44ce898712e63ade4b3889912d134c650089d1115e274a6e8ca0113ce22cc4f44ebf9d7e3ae475e8eaf1a723acc75889fd13fe279c4f48dd1130e26744d689bd139a277c4f089d1139626ec4d58999130a34c44ad896f0192259a698c9531a6225526e8ceb51d6225cc4ba896912b637444aa4ebf9d7e3abc69c8ebd1d723acc75a8eb11d5a278c4f289d1139a26f44d6899b133a263c4c3897312ea259c4ae8017127e251275cceb31d722622759c97d1d0625fa75fceaf1d7e273a757c9c11d1a270a75fcd391d7e26fa69cc9b11d0a26ca75fcebd1d7e26ba75ecebd1d72267c4d0898f131225f469c897e9d7f3afc75e89a29d7f3afc757898c9d7f3afc759897a9d7f3afc75b89649d7f3afc75d89509d7f349c692893c9d7b3abc75c898a9d5f3acc75789789d673adc75989629d6f3aec75b894e9d773494691893a9d733abc75a89769d5f3acc75789609d673adc759894c9d6f348c69089389d6b3abc758895e9d5f3acc757894a9d67348468f89369d633abc75689489d5f347c68e89349d5b347468d89329d533aa466f4eab99ba3aa64368cda9d3b3a745e24ea79d3a2f0a752ce9d17813a8e74e8bbe9d433a745de4e9f97763a764308bb89d370024475800a9d330024474800a9d2f0024473800a9d2b001447280069d27001447180069d23001447080069d1f0024460800a9d1b001445580069d17000445380029d13000445280029d0f000445180029d0b000445080029d07000444d80029d03000444a80029cff21bc43188809cfb21b4430887e9cf7218c437887c9cf32184436887a9cef1e340054e758f16002a739c789001539c63c3800a9cdf1e140054e6d8f06002a735c781001539a63bf800a9ccf1d5c0054e658eaa002a731c753001539863a8800a9cbf1d3c0054e5d8e9a002a72dc74b001539663a4800a9caf1d140054e558e86002a729c7410015394639f800a9c9f1cf40054e4d8e76002a725c7390015392600587370011391e00587350011391600587330011390e005873100113906005872f001138fe005872d001138f638d80069c771c640034e398e2e001a71bc715000d38d638980069c671c040034e318dfe001a717c6fd000d38b637c80069c571bdc0034e298dea001a713c6f3000d389637880069c47001c37780049c43001c37680049c3f001c37580049c3b001c37480049c37001c37380049c331b5c0014e178daa000a70ac6d30005384e36880029c231b3c0014e0f8d9a000a706c6070005382e30280029c13165c0054e078b2a002a702c5930015380e2c8800a9c03163c0054dff8b1a002a6fec58b001537ee2c4800a9bf3161c0054df78b0a002a6fac57d000537ce28480069be3141c0034def8a0a001a6f6c503000d37ae27f80029bd3000c27e80009bcf000c27d80009bcb136c0014de389b2000a6f0c4d70005377e26a80029bbb134c0014ddb89a2000a6ecc4b50005375e25980029bab12c40014dd3895e000a6e8c4ad0005373e25580029b9b0f4c0044dcb87a200226e4c3cf0011371e1e680089b8b0eec0044dc3877200226e0c3b7001136fe1da80089b7b0ecc0044dbb876200226dcc3af001136de1d580089b6b0ea40044db3874e00226d8c3a5001136be1d180089b5b00241d0800a9b5700241cf800a9b530d340024da7869600126d2c3490009368e1a380049b430d140024d9f868600126cec3410009366e19f80049b330c540024d97862600126cac3110009364e18780049b230c340024d8f861600126c6c3090009362e18380049b130c140024d87860600126c2c2ff0009360e17e80049b030bec0024d7f85f200126bec2f7000935ee00282f5000d35e600282f3000d35de00282f1000d35d600282ef000d35ce00282ed000d35c600282eb000d35be16b80009adb0b540004d6b85a600026b4c1c10001359e09980089acb04c40044d63825e00226b0c12d0011357e09580089abb04a40044d5b822a00026acc1130001355e08880009aab043c0004d53821a00026a8c08b0009353e04480049a9b021c0024d4b810a00126a4c0830009351e04080049a8b01fc0024d4380fa00126a0c07b000934fe03c80009a7b01dc0004d3b80a6000269cc051000134de02780009a6b01340004d33805e0002698c02d000134be01580009a5b00a40004d2b804e) (ReplayFast.packedGroup 6 0x418e2158870a0c308ac42e4fab9f5621ca769c85702823b4a82fc35f10d1417642a814d02a2214482dc4bb0bb14166127835f08b13d261fc8f4910e1415e093827ea0ab0a2c166505390ae06dc0df8d5f1b9239f2828c8710ede207a827c0ff10a5413604e808d1cf1412e15b8864a093122c126827ea08f19bc336866310ae2174439843f09160d4c822c3dd08b9410e3d287a11cfd4106109885aa07f1ec43d98e7e9ff721cc1ee8ffaa07b156c2af8878a07708d481cc263050d3fee439824d1ff53e3e2e18f8ea06f137c2728878a06b21cc12483f708bd40ce4638280a06321cc12983f708c140be304886aa05b2144275867b093d40ae23088df08bd40a611c8483204f098c14250258f4e1e8c73f4ff990e60d3c21a84811ff2408e464845ea04305142d88854a03f1dbc435501d830621527c8c85b1f22191a7fdc87306a63fea80dc70f067a21927e7c7711f9e215276fc871109a3b7a80cc8511122405280bc46310e540560108850a01b403462f500ba01632b2809d00d18c140468068c62a01f402c657500d98b63a4c62e500b99523a64655500990e610fc11c845e9f6317ac7d8500790e60d3c22f8da3073540161b8834f07353efe7df8c72a0073efc63a50019f7e31da7ffcc8306fe32127fec1fb10b13fee21a845c9ff321cc1a78481086a118a7fbc855038e3b8a7fac85904a63faa7f9ce9707593fc610c885a9fdf1c84439836b10cd3fb674883f506013fae42c83f703f53f8e2018e931fc53fa620d81ea9fcf061442a4fe58ac603d442e4fe386ea0c5a7f0c7d71fbf11644394fdd886e11727edc5671fb315a473d4fd7857621927eac32f064239e27e9c86b0f2e1f1443486db1fa30cd44324fcf8ee21dcc0c24fcd9e9a207c72c87651cfd3f2e195831d1cf13f2622f88729f8f116c4394fc590ae24343014ef590ba216c30e8ef49f87215c433886b0f2e37241f04fc18b9e059442d4fbf98de3a546384fbd90aa12ec2ce85e29ec317cc7b04fbb90be048c13f4fb987961ddc42a4fb7904a21c272ec7c70f8a39747348e7e9f6b1c7438f8e7a9f67212443a4fb18bce39fa7d7cecf0a36145c07f806510a13eb6411892b103d360e4398d831f570fd422c4fa99a823e846c183949f473a5c3c98fa29c7721d44228e3b10953e9e27586c09f4b00fc26188509f471a243a34fa19a620e546c98d9b1cf13e7e3b2886a9f3b011c0c04f9b8f8e21aa7ccc6850d813e5e1cd88dd1a613e563088dff0c8d3e4e42d870b0e0a39ec30985290c893e467aa8f8f8b9a39fa7c6c7630eda39fa7c5c64f10be3e2612e885a9f0f0a04467827e9f0b129c4284f838fda1f9c42d841310e93e0621b845e9eff026c0fd4f7d898e17627bdc869072a3de61af835b10a613cc4334f778b72167c73f4f7580763dce05080d69ee316a42cc8e7e9edf1eb44354f6d90d20d741cc4f6b887220c443a4f6990ae06f47b3c18d032639f27b2cecf013618d27b1c47b10e93d862fb818f1cfe3d7e74c8e7c9ebb0ca418d8e789eb721ac3d2875b0f993d660ff88589eaf11e443a4f5590b6170c30886469ea70f2c2154f5187be1e6442b4f4f90b6057c10b4f4d90e2209449388229e970af44324f498fae0ffc42c4f479a3234a27a2cd171a513a2e7458c3a9e873a2c61c4f419d1630da79fce8b18693a267448b069e7b3a245824f3b9d122c0a79cce8916013cde7448afe9e6b3a2457e4ebf9d7e2a4a761cec314fd3cce7618a7c9e633b0c53d4f2f9d8629e2796cec314ed3aee75d8a589e573aec52b4f299d762952793cebb14a53c9675d8a509d7b3af45234f239d7a291275cceb914513c8675c8a269d6b3ad44f94f1f9d6a27c2768ced113ad3c7676889d49d5f3abc4e34f1b9d5e271269ccd39136d3c6669c89b49d633ac44d34ecb9d96265278bcecb13253ace75989829e2b3acc4c04e819d022562789ce8112ad3ab675689469e233ab44a24f0f9a3624c2786c86f10693c2e43788329e1321bc3f94f0790de1f72782c8630d693c0e431869a9e03218c3464eff90de187a77ec86309293bee43684449df321b420b4ef790c20a6277ac86d03d13bce10188589de312ec2648eef804a2142776c21710b53bae33688589dd32164131866310b93b9e43a887308be0e2423c4ee584ba085a771c18710a93b863b688269dbf21c432a87e510413b7642f824705093b6e1ca8d8707313b662e385d11cfd3b5e432828b05ba0ada76ac13f1da7071c0db4e8b98623a2c6194e8995f23a2457d4d31872e21a275eceb9145a3af46984ecd817e030442d8e790a6a3a4473d4eb99d6a3ae47664ebd9d723af44fd4eb59da23ad44ec4eb99d6a3ae44ee4ed193a2274c767c09f10a6148c05288509d9b27dc5068a0f1ba227c275aceb51d5e272275aceb51a7226e275aceb11d6a26a2758cecb1d62265a765c98f13223b16762885309da13d4428806d10ad3b16034807110a213c442b4ebf9d863afc5404ec394e63a3c53a4ebf9d7e3af475c8a6f14ba3b247618a1113f227ec4f389db018e2742761cebb1d7e3ac475a8d391d723abc5378ec914e229647638a4514563b0c4cb89a91d8a26e44e489dc9d93297c52e88b914013b1e52f8a5d146622fc51a4ec59d623ad469c8eaf14be29745158a2d1432286c50689f71d86265c4d489b9139227644e889d301ee)) (q (ReplayFast.packedGroup 6 0x467e12e8286a33b0974132887510b61f94424519b9bfe39fa8ccc86902460e528cbc5ad0b4a16c4428885700ca06e28cac6110c69464e3e28769208546462da8fa2a31f216c30d85290ca219128c6c11b2317026c06b518990aa194482d5187812a39e283fc46b10ea41fc8bc88489a93352473c51858b663e8a6b2c13b0372359401151838b5e166c821517d83b645f28c0c14d10a145fe3068286a2fb04e4865517b894621428bcc26d0cea216a8bbc871079210a28bac60b10d53c8e2d585a51ff93af61cc88689e23214400e888300453ab60a680971fe93b2642990db020a3aee0778e789d6712ec26184c110ca026c08e8ecb866a035a763cf8f0c8d3ade75b8a089d7f3afc761cec31d8e3ad47688eaf1a723ac47658eb31d0225b44b38ebb14d6297478f80cb13cd3b1e7638eb91d7629ac7648a089d8f3aec5368f2b14d63b1c5204eb79d6e374478f8a0a9d6f3adc740896d1d663b2c7588d391d5e3b446e889ec9d033a047568f0f125e24b4788893f110a250275dcebb1d7a3c8450d8a191e4628cc45d8a34a2e721ac8b988571616182c5845173961243a4585517190e645c442b825b170d45c65c391710cd221728b8d0e1170d45be8b7885d10be2e5c1328b94a2df45bc43a8b970ce62e528b7cb9721662e528b6cc511d22314a8b5c86922d6214c63d836318f145ae63d8fef18f145a66508e971945459e659886b1f7232c28b2ccb91d3632ea8b1d16310ba21cc67d8f6b19f1458e67d908f19f144fe89f8872a28333a46759141228b41fc43a5141a2824514438516183a607fa6f0cde11baa21e28afc4c10b5a17626c0c853020603fc454839507323b6c6c08da51cf145765e3867d1791456e05b80b910ed45662d285d8a2af1f947db515590be049c14151538c8a216a8a8c4c110a1453e433867b09de1b1a8a6c28310bd452e04c8850a2933a5473d51478c2a079442d514599d2101c67551439a16343a8a0cce91f0633aa89fcce11e92338a879c22d10b943f66a78e78a247026c891513590be123c13f513990e2122489c50ef9cda39cc87785eb10ae44d4331866510a621cc42f8121091a43f4879827ea137056c0b18e7ca0db0b8483650f3a1d243cc8725129a1ca24443e750fd9ce639b487785eb226a217c439848d0cc6214c87e8121072a199442b886b2252426c438876f066a219289ec3db1cf9426e42f833310ca426c874827ea253217c439848d221a43a413f5135a1de17ac7368e7310b244d4894513b90b207ec77983fd03ae39e2884c489221144a642b825510be21cc093848d04fe071c42a909b225244dc4328871066644e61fb8428a26f21ac3b8910ca26b43bc2f5885910be049c42b90e904aa09fc42f848d10e5447688e8874a26711bc43a512b891e21c2877d0ef0bf2217c895848d10e544c60578300a25f2a542e78a96a25b172c43c512b90ae43a4093885d21c209fa877ce6d1ce643bc894c86b1f724432893c8670d8a247c361511b86a20d6473c50fb86ee43ea877ce6d1ce6439484d90f310ca217487090ef10be049c7398e772236447c142848d10e5449619a9123808e035a890c49f10a1447e131825d04ca21d442d911d8fca442a88dc871091e0ccc2158d31050a0dfc132911990ea41fc8855117866621c288ac77110a9444e15c88891e953ee63b98fb910e144467598ecaa21f21c419b842ca21b1f3443550ed90a60194876510b909621d2884c3330729441e25d849ea20b2f1c3458bc8a2072f645ed829d054a21da880c67b10a1426e84d886aa1ff0ddc18c839ca1c308ec42f50efa1de21747398e7710be049c8708284a1fb0d7c43950f9a1f20d3c1ab90cf1cf243ee18c8d30a1f30e641ca8327219d43de87990e4a1cf439c87150f5812a02b486750f385ca21ac84d8864a1df43bc42f50f18a5214bc73d50ef891a21ca876c0a9209d43ae18c8327218543a60e5885ea1cf219c47b86caa1cb1f2443550e38d8a219a870c26304ca211c43a50dfa09e43760548850a1b7214c04a80e502094366434887308ba11bc1cc50d790e60d3c22c50d590ce0b3c44882d0a1a702bc04b90cea1a3182c14350cf86e20dd473c50cd90b6191c4828640a197080442c50c99e9210947d6500589024012863c85901223d62862c855098e1de42ec50c381c603ac73c50c190ba08a46a7822ca17f057c0ac8e7ca17b1e6485dc45d10e542e642c81d3040142de35486af10f142d61af8868a16709c442f50b180de03fa857c0b3011e037a856c7030e1239ea855c85f023e091c13f50a981e23f9473c50a790a604044568102a14b214425488f5094141fe83f87f110b5428e3e789170f8d428643590430f8e1f243ad909f8f2239fa84ecdc51cf9426e3e689210f91426619b8870a12f059c73e509580ca0d7c07f509390e202f40598e7907ea0cc42165091811e028c73c508fa11e110c43a508f906221cc220885ca11b0fd4214508b90e21dc47c18826a113102473c5087873621a2842d07d11123bba841c33710d142064138870a0ff3e0c2078870a0fb21446a18d4d003d41ee0848852a0f31b8416f8864a0ef21446a18d4d007e3bba83acd431cf141ce438870f20a141c640f8870a0df0dd47ab506990d20dd4698906920db1b7c433506b81b2221c06e506990d20b846985067842a216a832c7770ee2) (ReplayFast.packedGroup 6 0x480e5aa92029f7f2d4c901521396a2484a90acb4f2425400e8019214a4232d2c90a4f199e324842801cb4d1e333c64597500196663c6678c8b1ca2d73c645904e8995ea3a228f7caf71d113cf65798f3ca3db2bc479e4f3b95de3cea79bcaed1e753ce65758f38a017402c79b517395ce3cda78ccf1922e5402e5748f199e322b2a807cacf1e333c645585167956a3c6678c8a98a3d32a7478ccf19150d3cbe78c8a8a9e6729a47994f3194ce3cc28b2d1651e5d3cb65318f2e9e333c6479651659e322992795ca431e55479e5208f2a9e5328fc7944f27947a3ca289fd13f1e4d3c9651c8f269e333c64792513f94763c6678c8a1c9d6f3c645104eb59d6a3ada78fcf1f1d6d3c6678c8a02a3bf281c78ccf1913d5444678c89ee9d033a048884f459a263d128a0cd151e893c4e4968f12a3bb24bc7894ea99d524772755ceab22813aa675491de9d573aac89f51eba3d6479a8b4d16922c947ae8f591e8a2d345a48b351eba3d6403a8b4d169201547ae64f91eaa2d332748b451f1a3e247b28f9d1f323dd45b68b6916aa3e347c480051f3a3e6400a8b6d16d1f7d47c68f88c6ca3e747cc635516da2da31a28f8d1f1202147ce8f99012a2db45b480651f1989e47c28f9cc4d23e545b6625916c9d3f2e9c74f51f9a3f2478a8fdd1fb23e947f68fe91f6a41f483c9055171a2e245ba904d20916e24832908cb4924213a2674491e49e7b3cf49024f3b9e76481a79ccf39242d3cde79b9218a2e745cc5728f349e5b29847964f25946e3c92758ceb11da13c6678c8f1c9d633ac47574f199e323c6a758ceb11a713c6678c89a51e2e25ac78a4f139e263c3c4a152bb9e9221ca7a3cd111e8e34346858d091e8a34544788d12a1c3438442e88730cd6214c127885e9b03360443451d58b7a475272ece5d10d5401e80388689f9b3f344384f93920e3e4a7d0cfa110d142be26390aea3231da48c851319d2244c286fc4f321bd467e119919e9d5b3ab442c51b38a2e46ca8e5c51723954ae68b08858a33b098c8ce50ffa1fe21a287dd0fb10d1416682c8872a0bb04fc82e50c99f724322884d10910d14126824885ea07740ec42f52b79d8a13da7a9cf5310e14ad633088589f533ea443452b39f721dea6f0cec500e5373e6e788549c17382c6f052b183fe2162851d0a310d540a6814885ea03340647775005a00a21a27f1c31b1fc54abe117885ca55b08a442e52ab88ea21d2954c60310ad3a1e743857ea54f197c42e52a58372215a951c2b910c94a862148870a53f211443a529d908621d294dc01f10a14a660c08854a52f190c42d5295904221c2949c82910e14a4631a8858a51f190442d528d8c92216a945c64710b53be67c18ef89d073a0c26e52898d92219a943c6c310cd3b3605a8ecca50b3a643ac52838d462192940c47710e949fe113885ca4fb11f443a527b8d8e219a93cc6cb10cd49de3538864a4eb3a5c3a3527389422142938c1fd10b149be140885ea4db06fc42b526b836e215a934c28710bd499e2f08854a4cb10bc4384fad9f5a21c2931c82310e1498613f885ea4bf0a1442f525d88c221ca92dc5db10a949662f18854a4af176442a52558bba2152929c57b10a549462548850a49f12944284edb9db621a2926c10310a5492e2ef8854a49304144295247820e214a922c2cf10cd490e1ca8868a4833a44180523f85a2219a91ec39d10d13c267c18f08a47704044295239803a214291bc7cb10d53a167428500a46b1a8443252338d4a2192918c69f10c94876739921c9ec306647b0522f83b2187442d522d9b6239f28dcc1c7237148ae4298369214d48a643887d30eca4202913c6c110cd48960508f6b807a035a847d08f1ed621726e7cdcf1baa177a857cfa5098242bc4285223816602f473c52219d221bea90fc7a90f5621e290ece612335451642a864b1f1e17827c1cf832289486e74c83bc9d033a044b65173a2e62c3290cd173161d485e8b98b10a42b2d7c5b1521396be2d92908cb5f16c145c68b88b8aa41f45c45c6520da2e22e228b7d16f1735482e8b78b9ca41345bc5cc516da2da31528b5d16b18f945a68b48ca4a2cf459c65a5165a2ca32f289fd13f19c945068a08ceca2c7458c67e5207a2e62c4a902d1731629480e5af8b66a4032d7c5b451ff96be2daa8fed171171d47ee8b88b90a3f345c45c951f7a2de2e7a8fad16f174147ce8b68c56a3e345b462c51efa2d631fa8f6d16b190147ae8b48ca6a3d3459c65b51e7a2ca32fa8f2d173162d478e8b78ba2a3c3458c67f4ec39d862a428efd13f19cd47768a08cee9d7f3afc5554f7d90aa195c7be51db8bde17a473f51d9826e052473e4d8b9b32362c06e4f83880e3e0c43851d787d60fbc73e51d58cfe1e543a351d3808e012434f51d19e920fdc40f51cf90a60d540758104a39b21ac3709198a3973b3c28f80d7007621428e4c859015a3d628e3c5ad10a147162168870a38717042d18e7ea3830ce44344fb99f7221aa8dfc09901ad46f642a85db1bee17628ddc42910e1445643590e9038e44543e251b990aa43a443587710bb146de3f29080a36b1f1443550df90a63b1427790dea36721647678515230207ea8d8d043226d46be26284b710f146b63f28874a35718243e251a99cc239fa8d3c0a71cf13b96772885aa34b06ec42b51a3881210c28d0c21b1eb1))) (q (q (ReplayFast.packedGroup 6 0x2fdc1608be11cf22f6c1538bd8a73f320c642837306ee39e29ceca9f1e5a2a5c792863713d23a029cdc5d31cfd448e19a9122a733332c8eb8cc8a72f4d1c73e507381ba4e548398864a47b21d4131885ca1ff21a419a90ff247a0dcc73c539581ba225c06f5393817a0c8406e539181420534779538f8aca157473d538d806e21da9c5cf650132471a9c4c85524ce23cc92d538790ba076c9c2c18d21e54e0e79c8b229be74a5c6f9928aa7033abc8f0537f978e0a345e4537d95920654563537b90be42cc243925ea6f31dc4435537781422142896c5c922594dd68748856a6e7214c86192489f5f3ebc9b8c51710a54dbe42d90f11cf6186c946536d85123fca9b5c5f70be639fa810d02102a221629b4ce4d20e1444e8898864a68b495c8de9344a6cf219427484f310a2219c0208ed6a3b72b248ed8ac69fe3216442d843f03a642e477983fb07fa42fc7f88eed26cb35049b1cd991cf14d860678ffca6bf259c0248968a6bb2c648a38b1aa6973024603934b0d5621e29adcccb204a33229acca9702c22a529abcc3f20da30f29aac0c5018639e29a9d06d23694d467e09096a69f16742d99042a0ab219c0359054a69b286c0768a18a69730243598c06a6932f6c1518bd8a68f419c6e18ff0a0ab41544334d5d9aba425a9a2ce5520854d0e2d085bd208546c62d4859923614d063d6921aa67f37ec6fb928aa61f4c3c8864dfd9bfa3e1299ed06d05ba46d43b788649dbf1dbc76f533b9c024a5a99cc85122f623dc92853378fca454a99acf8f24b54cce43284bd0cf648c2998c1d51de54cbe0ea90caa65b1f4c3b5867924e94cae3459272a65321543ba8f7ca64f21d43c787931cfe410c7cd8e5922154c962059062a6471e3c73f532199064c04642503f999640fc664531f9d8a01bc03291210cf6219a98ecfad10e94c6673f904326314c6e438870d20a14c663f0910aa6031c949805311a4e61a2c988531799961eb46645315809212f47eb53138fa61d947d15311a14a4944024904aa61f24947cd530da2122192985c8691cf23d741bb9086a61321a484388d71d794c1e36d88669d63219438688650cf61dbc25e8eb09cbb397484053058ec24c0e3f49262a6031c8c73d52f790d223bc97b52ff90ce019488052fd9b4639e297dc37b070221da97ccc090d5a301a978cbeb17ce4b0497852f7a19e421a97ac75b0fc24202979c75b0fc220aa978cbff17f630546089207240a311462192c51e3a325479a52ef881a418a71ad04310e93896913927b1c4a38d473d52ed886e21d4821910aa5d701044284eb18db648c28b2c093015639e289fc40d23893cbe9448e6b244d377e433923724f2489c6ef8e1722cf139c43c518990aa16cc8c4500f97ea303a805cbf5181545ae5e68bdc9d3f2f345f1500da01a3a7a904d2091d3d484e5989212a4232cc49085173a2e62c7a800cab31599482e5598ad29e332a2454d4f2d95122a82792cf251e5948369068f19241640368069003a00640048b5900b201e459c8f4d1e91e5e44fc8b251d58ece475289fceb7227d467e8cf885e9d033a0475852c79d024b1a75ace811d694b2674092c8a41b3a049064f199d023c62905ce8124154036740900ca0073a0480150019d0240028b5ce8122d5402e740900aa01f3a0480751679d02459a8f4ce8123d13cbe7408f2ea2cb3a048b2513f9d0244fa888ce812221477e74091de9d6f3a0475b52cb9d024b2a78fce811e3d4ba63da86e4a5cf1ed435b52e58f6a1a72971c7b50d1d4b863da84cea5bf1ed427c52dd8f6a1e7a96dc7b5092d4b663fa8538a5af20e441b52d584f20fa2969c38300e94b461f8816aa59f106c20c52cd88360a6a75cc44707c53ad675a8eb8a5933ad451152cb9d6a4b2a78fcf1f25914b1e78f92c6a223444450f51dfa3be287a758ceb1143d4b2e8888a24a593477c51252c79d62289275bceb11d6d47868f08d069d5333447544eaf999e3aa28f5d1eb198d3cd679a8cc6a3e347c47575219a4323aba962d1f119194b0e90c8c8c9d17306c74552179836485a960cc19242d4afe5f78c02a57b2fb460151f997de301274ece9d17ad45be8b78bd6a3ff47fc8fc5013a02647e28fbd1ff23ed3c3e80991f69e2b2ca45a04f1796522d0a744cadd1d11479e56f8e88a3df2b7c8f74ebf9d7e2b12795cebf15853c867908f2a9d733ae48f35111a2222812758ceb11409477e75891de9a7334246874f13927e3c4a78dc9411e25477649f91dc9da325048ee5169a2d233128f9d1f31da13abe8f98c8e9e3b47cc644516da2da321a768d16d19153ac675889ec9d6b3ac475a51119d6244428f0ccf723c1458e67a91629d5333647544eab99ae3aaa8f5cc9b23d53cd664c91eaa3e331248f85219988e47c2745cc2f1d15485e6168e8a9e8730ac7a1520798523d0a7a0cc271e8148166128f409e7f308c79f51e598423cfa906d20d17bd3c6678c8bcea41b3c645e54e9d976e3a728b7cbb51d393a9e5d98ea69d432ec47534ea5975e3a92751cbad1d45482e9058ea09d3f2ea47504f199e323a7a905cf19175547e65c291f8a3ef2e0c8fc51fb970247ea8facb7f23f547f65be91fca3c72dec8fe520f96f2483a8b8cb77241d40368069170a4132dcc8b84f199e324822806cf1916e947fe5ae91fea0272d6c8ff520196b24802808cb572401) (ReplayFast.packedGroup 6 0x3d241b490bd01363c1c965929310d23e0c48e922301ba037c7e5816f03ae4102783d01b100621a484380dd1f660dcc9114e2d90d63acc439824728b63d443cb88671bde0fdc43883fd1e920da485e87950f22245ca23865d1dba026c8bc826b26321804716817d1e0e037a759c86b1ea2516ca23824710ae071c87488551d66197447c865710e23b74a1691791ec244644398fdf1bde0d541b38867124a4c9c9998ecf01523f642ce88509fb33f64925533390e23d647fe81d70416053473c9265238a214419288d9266544667dc87b7223249927b0d44710ae071c42a8eb30cba21c41fb88729bf7279c9aa89e89d673d44a2d8eb320b221a2759c09b288e215c0e3885510d63d44a2d824710e60fdc7a483fb07fa21c432986591dba45e4135825d10ba3acc433806f06d2042c85d93f91b52488c06e80df20363e949db8f831bf64ff47288ef3254a07647b092a69bf7026c123886706d201bc0858da92162511c0e3885510d61dc4874924b013615dc2ba8869063a3f2c89d81d7029a41048908e4f27a13ace42a887307ee21c43b8809b21d23d4449293271d6616746fd8df910a24a9c0328571209e0d7c4344eb390e60fdc76e8eb3013643a49258dff1c02380c9538571272621949b4835f10d14da69fc90ed1d8a214433d924ea72721cc1fe809b272a4e4c9b4844d1d913ace42a88710cb2026c7d280df041221a49c88eb310a151ae439908f24b93ef67c78fbc9e470c7c73c50dd8b4e43747915469978e0a4c5e44fd99c064ce269ad04f1a6a49226f7c87306d23f7a716c87110aa215c2cc809b048e194c4898edd10b617f42ff917904d60974783887510ba4e5406e80df0cce219480d8fa5209e4fdc9db924b00ce1f8c7008e03214a493c9538e2d1bde3f62a33d2bb10aa46f47d280d7203651962139070a8c7035c06f8d8d1a9639e2a30c3f710e23d248e89081203639947b952cb90ae36a421f92490cce2172783c09b10ae091c3298edd10b60974911885d1b52199c92452e3a5c61f7c783536d82920f1c9b6545f81523ff28c0c06f0976460426388650976517a78fcf1f1ba24b2aa2fc8510152132425d945d90a20a2c91c533182724cc2a2dc873091a21a2a2cc3671cf13d467a88872a8af21a416e835d2485515643983f720b1514e3db880122154c6698c88749bbb37fc7018e010b8a49446ee92a6a8a3286c2b38a18a89f48bc3078ef29b1721c46c5832320c5508684089231f6d3d467a8886aa7d71dd49f59420a89b0da44335369a4ba42ec1fe8355244545e685991789c97392c9b4544b898248c2a23c247288e4982a24d01b210e03746d19222a88f21cc2468868a1630da48584eed88163bb2a22d01b1a61370e6e191d8a5a34b440b4540590aa501493354438b3a410a6eecddd10f13e4667991e0a81350247c84d6590a2359442b544190b619c4325860f1f214c961df9324a65f04e4997538590ba078c9c25407a80e21528edcccb1ede3322962cbeb17fe30549039217188a4b149788f3517a232547518f1d22e2310c90a9205166a30445918bfb1e722f945688bdb17b21a5c8ed543fa752503ca1ec0b11cf1501e2d29406a8773ee43bc91baa87350c473c54379f52036290fcde3243d50d65ed88d517b150ce5e38297179150c60488ef31a960372a17c0a1029a3ff29bbcfa509824ddc06b542d90be1214a15c26b24bd50a612e925ea84f286c2b18a18a70745c456893832429509654b93d115294e0e9c18b34a8472b247b08ac6a8433ee43b891baa80721547fe92a127fa500aa0fc9e7017e27a2894d12910d5507660488db180d506e1e18e7ca30b1da48c254199b223d4a8eed1dd09223c4aa0bc859028e3ff2a0acbc70d022f22a09c67f24e9504695188d31fad3bde43388510d163bdaa07cc09180e0b1415f8876a7cf011c9f35067881a419aa06c75f0ed239fa76cca971db22a52a05cbdb05422f62a04c64b10b5501e42a864b228a3e3ca02c8fb24b1500e7dc93fa9d9b14cc7665401a3ba124c78953ffa7f6216a9fed0210b56215a9fdc8552496243c92b53f9a09e22ec08553f7a0f6227c92453f58b3a16cc73f90430ebe44329f9c85524b2495c3b48f8ea7e349644889254a7df39e49f6c1dd1eb14fae19d8864a7d313047d2886527cf0cec06b53e58412037a9f1c5af0b3639fa9f0ce7f0b3645129c6c04527194f5e36d93d6a38f21547d2803d238e495a9efcc090586301a9eed22301b94f6e4f3853313d14f6674791d6a79b15949e653d790d20d7443353d583ae431a9e9c7e50ca642029e8ced91d364d429dbd3b710e14f3e2db8850a1ff21a416e90fea79b42a42ae8e931cf5475674b91d4a79741c448e9292a793011c7ea80d6a78f016c0318876a78b169c9bb8f22a7873dc493353c185ba219a9dfc0c11cf14ec680d833527624a529ded21d25154eee43888550ca6420493387e91ee14ee60eb8ef2a76f3edc4899292a76b3e3c3f4928aa7671f8494953b18ef221928bcd17910e94ebe29a93ada29239e29cdc5d527354e769648f271e622a349ce4dfd90a219ec6fe902ca75721543298f8f27114ea660482c1180d4e9e7b092a4a74b143c2908e7a9ee721549c4925b10a23e947b953a39ce2438a782cde71e094e865f38bfb182e481c62292c51e6a325478e8c43240a30446098c09180e)) (q (ReplayFast.packedGroup 6 0x172c85b8f8ea8f72f6c34a8bd8a8f3216c307928c9c23384494e5351a6a22a528cdce7723354c1e1ee930710d54c7e03288510b5a4c7aa36d46d20f551de1ba8d30a8eb433c69854739ef2437aa38c35b07ba4eeaa37c35d209d51b61ac90c2a7fb3b3c9fe86331ff93b2643887790e1a41c2799d06d10d53a26a0b8850a27b0f5c89e506da0da21a29cec03d24460382a0ac6672052217282dc8550cba416a88cc6e12485408e4399023202d34be8369242a8bf21640a6945e9aab35546979118a5e334bc6aa92f0a58b355469792c4a743355469793a0a6bf4d7ca0a939ca3e735548f9520da6be50549065003a6be505480151e9a6be50548f44f2b9e563a228f3cf2b23cd47be79591ee9d03505474052c7a82a4b1a888d4152221477ea0a91de9d6f505475b4f1fa82a3c7a796d35f1e593ad675a8f32a593505496452199aaa48628f8cd5523e147ae69791ea9e334d7c78c4f359a5e3cd28b4cd2f22d14b0e6aa92c29e3b355478e516d9aaa45b2806d41526be40329b4d35f15194e4e9af8a8e9d873b0c554545fa8be216286ed0dd0b4a2162899c84d210e44cc92f4df99b26368c8264fa59f4a012442a53339e92423c7e4500790e621a424690069ec3196442d87e51ea93c1e1ab8e78a897219433d944a9c5b3e9401d925aa893091c04d9248a8c30b748369230a68321c438286550fd63d329ddd3bb10e54e360338369209d513676284ef289a413a6abcd572719519e43a87e5253d422e42c83f7219541e6429890924a5460676284f324d5417e149867d10c9397660486b1180d4aae43a92ab250236e42198e7ca89f513c30788589ab319f49184f21826a050c73e4ec18cee4882805d41d20153c8e84790baa2ef21c48bb832d1e454dc6124824f26e2216275fc233217148be0ef922f10b93cae7618f2b155e2ab475f8a95118a2a5a75ad4151d6a28d45198ec11e41507660e941d183d355663291c118cd34be6618f5119813b0e761935fa6be21446978855150a052c541535fa6be215c54285bf150534be54193fd15094d7e5419021150950564b4941510ca4d7c42a84cb12cd50564b4804b12cd3afe5538ebe9e434b24790537fa6fe5054432536d87f64db2a1cc8550976169c92b53bb87ee3f7a9d3c7e51e99508e9be942310b93bc68218f9aa8b713048905447848e511ca2d886b1ea23bc442d93a7122e1e5c3c8879510e6219c1b48def217a0fdc7a4887127761dbc43294390caa34bc7a687e510ea497c2379308a87321ac9d38873048e516c7a8879710ce37bc1fb8871288e3bc442d89170f221e541b490bd27761dbc432877110aa448c43453bb9e920fdc12393bb038a50e41fb88711e92195498d8d5523a150e61fb887107fa3d241b4809b28724744840901b0fca21a4921908701ba035c43a82d91ab234ac97b93c71a8e042aa1cc8710c9e2474949901b210e037406b8da31b2605d4a1c53bb90aa3e3c9dd53a79ea2516c12393a728d64e9c7a8945b048e3974a298866a74f4e9c7a8945b048e21cc82f8fdea74f511c42b81c710aa43a4778885b10d63d44a2d82471cba219c037887307ee3d241fd836910e242ec3b8865320e242043f28875086e4e9c778885b288e071c42a88710ca621aca2d918120f14e9e42e88550ca6215c04d901b27f2035c7b98fa50c7618f492b92a727fa39449d34e5da88e215c0e3885521d23bc442d886b0f1e24943c9887307ee3d2443887710ca64eac72e88510152422ca3352cb91b24992a29c873211e0da485d4ef19de23d44a2d824710e6423c85d835f10d13ace3c791a9261d3bc604d8ef0a0f3071c42a90e910e24aec3b891b9263641c48de8e5110ca397469790789de3511c4358ef110e6091ca2d8f510f2e219c6f783f710e23d2475994532636219469790710ee221540e387b71e9a3e0c7dc8369217a0ff476e917904d6097488e885d25964d0433088551de6081c0238fe6a68305b40f69223208134be38894569de33bc4a2d82471a5e417c4394d2f9ea23f7a6aac71128ae2192778d4531d66422c1fb8872a117511c42b81c710aa072487481c310d63d44a2d824710e24aec3b8931b211641c482e88650e2221a4a2b8867124a1e4c98788731cba0fec1fe835f1d1e46f485d93092486132425d82db10a2019408592a524723bc483b8d3b1aaa373415482af25ee21dc73e88751a5e4d02a29ceb310d63d44a2d82470136514c48b87970f221e5443988671bde0da41fb8f4907fa42f4438946128924144432912310d151861fb887110aa1dc4a3394611cfd514ea2d824728a6497a83cc92510cd514ea29887306be21a2a29c857048e511ca2d886b1d66026ca298f511fbe0fdc439545384d621d48bc81c710aa43a47a888710ee2514c7d291b9237a394498c90430f1e3e6c4398fdf10ce41e48e8901b2331514e43880d7203641c495d8fde9d67516c123925f013621ac7598873048e516c7a8879710ce37bc7a4917907ee21c41359453288e38b442a81c704ba1e543c893191e0e391c42e8fb104d20ff41b490bd25963d844345119a3e647ac6488c949ec321c448392931f06196c32a8369048e488c7b0831d1f9644ec0eb816d20813d860e2824701c205d401a8ef303b2466495382d9278e4fe2a16c047066a0382783c8731ea21e5c4338def07ee21c4a29885507fa) (ReplayFast.packedGroup 6 0x2164245902102463eec92f90e91b2e216c32593fb27e6419474d94f2a9c74694439885f0916539442c852510ce438481094f90282538c0918fbb24be43a44358d970eea4ffaa71c8670e3e21cc42f848b29ca21647c48525244240848d294f921c221949ab94e30cb2195c325906310b6048c01e820f01b14696439885f0916539442c8f890a4a219c38f90e1234a53fc428868524424d5ca71864b1b2e216a7c4c7db0faa4a82a7fc153027653fa8d2c85910be122c81094d511f605040918fbb24be43a443586db1b2e216c325908924ce21742e185cd205254069918875232648da6cbc25d21122172a72ce1d1c364084433813f029e053409c885510a213ac9d2868522421304a7fc865066621cc42f848b10ce1c7c7488e1d1c364384a7f8e7d07ae53941fb814d2062515421890d710a210f427593a50976217483c8127293a4d949f454e590ca0ccc42f887310d6122c870885929ca048c7d2925f293a035c6a08d97211221726cbc52510e60f5c432833310be122c433871f1d22438421e825d2176497442d834f1e92192c73c93571b2e5402a72c8590a4a21cc1eb8e9b10be122c433871f21c2408447c94e126ae0504447908910ba10f40c9925d1e923bac948922129ca46948a38683281a43a487991451f1142263318858a9ff219419988731d224384810886729fe2174844851929c205343318858a113217c24581231f763e94a4e81a901ae350484483f70cc62162a7fc8650666217c439886b09163a4487094ff2a0a048c7dd8fa524be40a4a4e81a901ae097443a8d412a0e21641fb90898862435c844550790b63b3c42f90e110e6122c92f91791d32219c38f864b1f524d5c36f95031ec221349919114aa0b21cc42f848b10ce1c7c87090210a3223e426494e1029a21649ab95030faa48849488687228e198c7eb92791b82371443a94fb1dc9540e95090631e923704a80d2210d0e3f5aa7fc19f1f7553f63d09144a9f71f54385884d0ee21f9441551939252464aa61c929246d3e4666991291d5e21347c8527990ba098c21b90f2a9c3214427594e0a6af21a442f8873091a43849ab88c31f7553de25d94f8a9cf1b7c91b4f2ba0424fc442e885510be3cac31c885b04ba49a48bf94e720ca495a9f8d3f110a9539e42e902121d2067c13d925921e618e421e885b081639f2795c85f24be412412e90e910b618e492c5357955a2154434885f10ca21cc43593571c4e2f248e08e2917e612347a28c911a0614949ae88670e3e2e948709021183a048c7dd8a5d24be43a40d5819f19a63ad48bc8ae3158e4e4c7958ec3157e2b648f68b271e2e53c47dc88190ebe1da483293eb19e6539c7c183f70cc62cac774885d16de2cf443a8d3904ba47dc98b91e110b62d147aa916f1d5e44bc808940d2646410c55191f51d362aec7508ad517aa3cdc95f8b2516723efc8f18ea517a62fac5ff921729ee155492c94f9027600f473e93491b822f949518bfb0dbe305c93c9227240e1aa473a86af0d62139c896929d180e1c9c6088c83240a530aa7cc85109d64482a7bd02110ce53cc42884eb244e4484a7ac6df291553ce432813b007a39f406b8dc100363f5aa78c869024621548e0926724ae471c2aa949d01ae07d47d492911dd21b7c700866310ea217412e885b0b9a53be99194eda46e24a48da54eb887a4972a74c77110d5539e43883c307e646eaa72c85d20624a448a386111f1243ca991c7932645538e42f848d0246497a765c1231d9553863429106a2d72fdc5fc916b17e5537e6788d0323c153761a78357244540b67d28047205a2192a6dc6db1f4d53666048c0717b62f6435686951cf5535e438848f295d38c69198e3124615356428851f098240b2a69c3c906664a82a68c14110a14576a19915d10cd533e7288e4f22413e7642a813f1f3953368b68c96a7b34f6481254cb86662192a64cb19245e2c6a6c6c0d71b1a037aa43d48710a945ae5f8943522d5531e1bc8876a98b4a0c48f9234a987310c8f8533b90b61f9499d93369d77039475d54c19e8647c462194bfa40a3d04a0e8c0ca1db214c12890eca97b051c0ab9266a97714ec29f9250a97343c494b54b79f6652d61bb94b4a66f4cdc42d54b586e64c047468e78a96721444328f4b25460a3425f9120a96321440a3806700820a2c05492389e5f0d841af835b10a6219c2758f2ea95f21c419b92a09f4f219c33d8fa6a7af21ac8da93d7223152b66a38e78a9570cd492154a99caa37dc73f4dd3a462374c93b531990ea213498c54a7909a21d2a52c85f21c2199c42b94a3838e4982a50c8691a5e21aaa4fc87306aa4022a4ecfa501b145de7dc887122ee0f0c1df914529373a6c73e544990a6046ca24549994362864a1390a910b93f9650d8fe51431525e6499495a2d23332a49c8511e36004c768536993ce02d44f44f319e624da2a48ca9f156d520e56485ed158d409e1199026a3e331148f88f1d2905523e28c8e7aa91b0774779548b90d23e942608865066a5226a1b80d6a90f496c4859254a6ff048c4344f0190ca219c1468f00a86750cc9bf8850a90b025c73c5483992a3cd2a40cf8322a551fe54b939b152946fe01d91bea6bb2c6458d935d0c2e217291fcac9158e49162f6819d10b94f2e9e58870a1ab4354922923f1d8a44843408850a8fb0f747ef50b78b92)))) (q (q (q (ReplayFast.packedGroup 6 0x213485594a1288e45d48da55418b3616bc43590432a7f21343b8930e9fef217493c8437034242ea816c66310ba19b448186290c5607dc816886b10ba217c1fb88cd1e923fdc24688689fef21c43b8885f10d2048c92f902904ba21d442d91b7909a46da816c85710be23341fd8855205a071c7fb92991b763da42288fbb10d154f6a15885aa35b097413191ad10b554ee42e93cd24fd3b067da8ec0aa73063c73e5305a60a21c2a9bc869063a546aa9acf51217554ae434811d2a560372a99c435069e42eaa98c335244943a6429835f023a43a4924552f9dde222494d552da6262142a10d42110e154ae434885306be4924a569086aa533d4485d552786be490aa92c7712101548e7f790baa95b36946c994acaa430b74921551fa382421aa8ec1a324fd546e434848106ea421a6abd3951aae035a859c2732166216c33a8874aa3341b436d930ca13753c42d28ef2a7374e6c84d547790e610d41a78fc8a98b5314432511b823a545c88d831d28ed545e4348ebd24860cac8675271919649c2a8ac86b0f4a410c99187652369544e43883c920c5472643a8d39262e4e0295cc85903a64ae48e49186a59f11c46ad8ef904ea4b3c13b516789c2459a98ecf5126395446a51885eaa1f35ec6ba8fa521d151c6a388872a8b721d47d9892925393fbe7f7945b10a554360ed8204a5fb364497e550b8a62216a81bc52d0a5640da9cdce9b273554267a887971e56219a957d0f31b524abaa83cbf3286a2fc2a82c77510c953fe8e38864a9e73d446f75057a0ae21ca795cf2b10e5540e7a8946aa0af0f74795c35b1fbd4226a7c8d7da2f2497aa4dc24510ad3aa66cf8ea9293635f406b4d9790e20c6c89f4e3ba08638eaa80c68b10a1538e7d2949d29c6350406b5485815e52128bbd25726af45d493054e39f4a527406b8d99234d526e75490e89acb100c8e2540590be0494a5151a5886e44729b1d36310b546468c880a70122488c7e580d8a323035c06f80b31f954d8e29a9152a3a739bc7d95101807644048e95375a4c245d68ba9374a89b13a4a26542b890650aa82cc873091a4162a72c76f23694c7698391b4a0770f7443350e981be3634a5654fb86be3f22754c03b1f4a495a962d15d258937766fb8ddc9f233e444355169a2d23aa2761cec315814e4e7618abe9d6b3ad49c94ecd93ce27a4a0f8ecd10b553c62df885102ae16ec42c545b86da21caa7cc12510bd4c9e4929326a6234c4442854f5897653d2713ce2710d13ace3c98eb2a7eb4fd44354ff1887a3fc28d8c90b2361464e8c9886aa91712eca45544da89a214aa18d43110b153863318858a05b00ec8164f7f9efe2162813d02710bd4e369c68852a8ab123ca2a5331a66221629bbc4c726ed4cbe9978858a38f011c8e3517da2fa21629f4c4bb27d142c612c90b0a7234e4442c53539ea24d4a979c84d25e54db61ec936c9e4743847914ebf9d7e21629fbd3f710a54c3e987886aa62717049895401a8022142a7bc8510a2a53da7c4d02110ce1c7c7c4887129c2219433b870729f2216409f814d28b62152a7cc5250faa4882a70d4e129f20cd443454e190e6217c2468868a9f33e2443888670e3e217c870902129f2146438594e110b21f5432d92912442198c342868310ba21ac7a68851228e3e0c0a9814110aa53a4a7894fb0c7621d493390e9207553c642a885b1dca09749e8917f24cd538628c9021027e0534a708854a9f3217ca7c812310d153e67c4887110be4384810886724be498487481c710d621543b894f910b214943ea865929e23ba498e54f9838e2154435877121d206a4433871f1d22387470d90e12042053442884eb274a1a1489094f90986035c0f994f5244e1e4c3c78fdf2756216c9118d9d24b93e26434886720423e2442c813f10aa0534428868528b6219470d8e1d274a538419d84eb2242130c09c814f10e60fdc42f848b1d2243847dd94e5024621ac0d490e91f720efc06c80d71cfa350474d93632712464442d8653238a366473c834f087611928c8d0d724454d8e42f848b1d224d8c8c88f8f10b6435c91153639d224d8c7c7885b21ae488a9b1ce910fa2435c9b191c49f13217c43481231f1136c634192749f1321cc82481ab034e217c0e390e903524384245925f10d2408443383371f12389c7dc8db1234a216c9fd94051f4a1a1433b86830d0e21948a28d65077e526a8d2c25d0cc62172a7cd06b293a214434294f8a80b50142928fb910ce4384439885f09164694a71886510aa1c7c810864b27f64d5c8e3949d24420384a7087db0faa1f6409d808f22ed50162928fb910ce4384439885f09164694a718865077e21546d8871f1d224084911885b0c964d5c8e392210fb61f543ec91c5228a366474d8e791cfa350409d94e101ad538e42a887310be122c74890e12042219ca2d814d10b2538c0918fbb24be41ac0d490e910d61b6c713922310b6192c331940510ba170c2e682632a01389e1a790bb1b46421aa71c85f1efa048c8749048a8b7387470d885109d64e94a2d51a591863eea7c4c87310be122c8708f8910aa230c7dd4f8990e6217c24594e510b23e2429288670e3e438481091a529c61a1433b8e2710a221940a98141027621ac6cb865721124a449f8885d228e3804795855920ae00f487491b924ae540ca4d940c9b2f217c435814102a6) (ReplayFast.packedGroup 6 0x55d49028c0d258655dc8f295831aaa472498b89291f21472642a8d0323923d12a9ccf8320c945768ae9538aabb4574aae535da6ba4e0a8b5d15d22d551a6a348f30aa9f4d74aa792c4a743553c9d0535fa8d24d7a906d35d28d245749065003a6ba51a480151e9a8d247a2792d4691e493a768ae8e9ca433553c90c4e9fa2ba3a7a961d54f258540369ae9469201945be8ae916ea2e74d748b951efa3de4d7478a4f17a6ba47bc78b5587a6ba2c8aac2d15d17a1560eaa78c409d873b0c56c4eb59d6a2a92ac0cec315b555fe9ae8b24aafb4d74593557ba2ba2f4aabcd15d17a955deaa78c42aaeb553c62255739d6a2a8aab8c6db0eea48da8e4ccd3236a47243b88cf2aadf334c8e451e797f62f8460b91e69fdb0cb47f6556da36a46f4759925aa5974b2c8e24eb99d720ba2aaaca1b269a55527f9c3f307860a441ed81531fe555ae008952eaad31e3c3c987c10f7e4512ab3d2bb1f9142164288d4d21093fb61478feca8db51b4827556582824a626d5cdab10be21a424688729b57217c08d925ea2b3456442a4dad9b5a36ac8ba9563a3ae48da836cfc91b6642ea9a0ce9326820fd486151a78122469a978c5bd0b4239fa8f8d54f17d62f9c6008c15240e3a2c8f892f11886541c836510590b2026c779509f8f2a427a9c9c9e7116a27a29a8d351152d479e5fb94c1aa9e5302a19cf331fde490aa60cc1329813b1e763885aa823504443251ef9d8647bca19885d23ce520c57154339d8647bc8f3937d15c13b0e75a8ec3154650cc42d939326b22ab2a19ceb51d862a8c9c994c9a25e2aba9aed35d299221628aed15d10ca50cc8828866a3df2b648f7556190d2120486793089c13380c70490cc9fbb21cc2408fdc9d6b3ad4a34ca5f29f22972a9cd54f17e62fac5ff886510b24d7459592c125e22f4460a8ea3240e45c48f8921518862cd49028b2318223ce45fd8ad117ca2b2456393492a714416882946910a1557e3318858aabb553c5f58bff242e21649ae8b2b25e230545e892071d4647c48b88c43242a481459a8c1116462fec79c8be515a22f6c5648ac71cc64daa736cf8f243a39b491b509590a6026484a555b86be042a885ce751ce2442aa6ac8510b5a5352aacc66310b93ebe127811f06be3ebaaabcf1b002a3b42aaac56910b93b0679b8f3b15c24df4568543597d62ffc6008bf1286a2f92856d0ad1d8239eaa4bcf1d22da3254a4b555388063d5aa7dd4fb10e55256a4a8f471d56458c682547da8fa21ca6f7c3dd1bdd3df642a87750c1216947be54b19d9e52c28c3c0ad230d5546a5a8ebcaa9f30fc7998c3ca50b1a4c942554d90e61984336885d10a610dca7d554b9f061f9483152f3a5e62142a93d52710e55526102902d1de5551e9bb93faa03721cc1248f2aa963145c7fe505387aa39f26d7cf5128d549ae3459120a9e313ac81d8856a973216c3f58e211c361954a5c4e599cb23994925533da67a21aa810d02129e2215a891c11d224536ee6dd926b1b5e414aa2ec6db2232219c1ad88689f9b1dbc3b88865008e2152aa1d17524c13e7642a81c71f3948f642c80a1282d41b65f0920517fa3042733c86b0db648dc91a8e672645549e12690569dcb10dc11c925c9eef3ee440692a0a5e7214c04c824f209d50a6a14885ea6cb035c9b280d89c7b38f4944551390e20ceca89553d841e03729c1c85d16da520c9c14f49921a4a42816c629205a214c42f811b205a0fdc46681f707fa07e47a4953d25e63ddc43891751dca35a442f827d22f2549c429886b10d247041af952b2486421c69a904f0e1a551469f906d1ab635ac762886510ce21dc3cb8fc5247a215401c954310221ffc3b28fcf21ca48740ae86272199550eaa18875204e198442e523d90d61e5c3b891b50cc2213491e4ee590be497c24688689eef0fdc466952710be06bc435904f1eee114c92f552790be215c4358f7724be12344344f7790a621c413e8f77288e4454434906d2382549a7bbc85310d247041af9133209e06b485d52f3aa7a40b4429885f07ee21c446681f91e924bcc42a8f7710ae42c443588670ee23eb443a886909060d7c92f904f21da06b442890d9217641b4237930928953dde42a886b10be21c43b88fad10ea120c813866110b94bcea9e885f07ee21c47a481c710d6215c7a692f30fca21d424190270cc22172979cf49119a0fdc438885f10d63d349798f832a7a071c42b9175205a214c0f881f703f20fec42d942b10ea21347d690511eee21947728fcf217e3a6c7e6945d10ce52c4a2694472035517642b9447203651cc434501b90ae4aa433085e91fef217412e843d21e53b960e3885702de3b94330885caa7b217c4669261091a21a2816c85f07ee23340fc902d2a7a3fdc80d9261091a21a280dc87110be219caa2901b01ae3e94314862b0cda46e442b5545a3821c344348865091a0d6ca904ff78c5254f47fb954510e93fde7a483f710e23fdc42a886b1e9a1f94a2e4f778ede21947bb85b71d36214485f80411f9d551642f8483204e198c42e4ff7aa7a40b4433885f07ee21c446681f11e9219b442b886b10d21dc4246835b1f5a498443a86631fed54f642f812310d1517642d885f0cda198c42b885d038e467c2468868a5d73b1427492eb28b94bce42f92f30fd254f443a554390be21c47d6811b10d221ac246835f2382)) (q (ReplayFast.packedGroup 6 0x4b1c50d8a1901de37ea9a8caad10aa2b449058eed26a246a299ad33510a94f1e1b793c69d0b219c42a959909723a12805cfb90ee24a8299ad40d26694f0e42a8f8f27853d067a08f35192a47cca3c900b1e7d4b0e2a392969b0f361c06e54cd9e3a51e4a6692c2a43348648f552c3a58647aa79ad2191e69560e9618f349e7f3cfcac15581ab023cf2761cec323d955d6ac091ec9d6b3ad455e4f2d9d6a2aeaab9d57315753c967928f2c9e873d0caba4f419e8255da753cea72af13cf679e957ca3db47b4abe4f3b9e7655fa79bcf372afd3aee4298ebb249137766ee88549ccf399c432552baa56214aa59d113296555b6ab6886aa267565c8995327a64e21aaab2d56510ad4b3e6c892ce9c4f389c4394eb39d6621aa7f8c8d11fe146c68d8886a9e033c044355163a2c62152915c4e92455566eacd8854a8df51bc4295533aa6621ca88dd11b10d13b962418ee4ab5f50ac42f55ad9ea20f82ad5d175039d56a679986e2a7933d443ce50859e660b9a923d24710a548ee91d88529f8f3f1c43952cba59621c26a1cd432109543e6a1950e9eef4aec7bb4f499e9221629ead3d510b142c68588852aa074aeca81541d9f964f72780c7650f2646d2742c4e31d093bb65648199158d479e4328bf32816479a8f2cb35156e47928efd17520b9458e3b485b324ad3aae64194b51909510e5ff943517e5395672a9442ab33219cacc9388a97f52fc7559162a3a721d43f291d328cd4dbe917820d1d8d503e81f8e7f281e3aba6eec771268a44da6f5c77110a244dc8da87a90f561e848218deb27ea37742f254b9a9724dba903d2072ae93a867509578a9832fdca6051dda3ba21429efd3df23e14ce64288857267213bc8ef50bf90b642fc7768e7c9e9f3ccc825559195a25644751555590aa1dc482d545194325144aaa51df9c0e4aa26e8d1a9200144468888dd123bd4ae642d824f04ba10fc21e8ff103a64ae48ec84151e9d5686ad09578a2af193c8ab5067817a419a9d9c8710eb64eca971c85f10e612344344e2ba576410c70392731c564b8c7804e8b813a488a90bd2171d16507460a53a990ce307c9d4522b9d8a13bc91588669ae735cc6ba809d2791525e4f3853513d136868f88da1180d3b7e438870d1dbd47965688f38a97f3a7c8b58bfd18263034a5f91e52aee560ca4b55a790aa1dc49d54d479d8a351aad2d3991d1e4d6aad1d2bf21d53a8e42e8b6d1efa45c475155a1a3ea3a82acad59522e15646ac89214a81f39748f852c59d024b12696cd2d281d565eacb886aab3f21640a7959d87f63ff2923d249113a491aacdc77509824fea92ac49d09364952accd0b721cd3cc67928f309b37366c6d29248a8d33efcabd529b858e4a6a9cdca9727362a52793cf2728d148d693b88f524694ea69d491f0a8271daca094f19a24621929ded3bd1e31565e439884f10e2122c42f5595a42a564e56895919e722cd29edc9e713d203049ed4d47a0f6413c1aa8d46aacb019442a8857028200ecab28dbb1dc5559642a803b2ac9563e11b9372ab1b046c42f558b833639f2846c85f049e49829d7c871275e42348615589806a02e406f4d47a72a351c9e453af86460cc486153db93ce27a49ed9369275d4b1679292c49e2b369487e5383a7064822962d2091e633c649c1d1cf24213ca6a348f271e5228d47c8d4271d013c6ea258850a40b4814abb51a99e4a3c626d5cecf0a36145c4288dab10ce019c870885f28de21a28b4d20922d151be08f946eaaa721d421b9552aadf55bc4354fc79f8e23b485d4e699cd246a2ac2cac9031e2b1a6d5cdab10d53a8e8008ea322e656149088be724123c6a7a3cd051e8d3b267648864a3933a8cac28be71d8135568f88eae9e3730047604ed190a23b4478d800d001e21da760ce9f17fa45aca60cc172981555eaab8850a9833a2ca605555aaaa39ea879ce971cf935866af8d6121e551e68f295829ccb454c7329478aaf7478c752cea52af53df6564936b158d561e50d8ebb1431531e1be94c69e733ce4ac34d53a3c645c489acea51d4655ec89a53bd9d023c92a0cd1711ea73a8cac2523ba0f622f491d5135ab0a47c29a6d555143143ae9058f392b0e2cd490a91fd1d4a55ec8f895851d464d068b8920f16da48449be91cfa00245caa97d52f10a136ae8708daa9f5f3ee48da51699d3e2ff48b58c11297e3034abb91e51e3a560c64a916d1926334c8b44dab90d236ac48085171d9e1894316885f023e45e4439835f1f5e1234827924910ae3b143cb866110ba098c12e91cf0442038c43a8fc9268243ac9a68f5d07ea44d486191751f8a3d4c4268929210e506491b4f5390ea4d3489a91751eba216c84391b521ca36447dc8f532a961d949de534d90b621c499b87e50a7a3d32875c6db1a5e43ac43253418a362144767851710d2143428e8dab0c5e18b442f811f10e60d7c8278ba51f5e215c3308b6f10ba09745a28b2b15c2492410e8ac71d8647b4abe8b3d202247d4750957910b612341108fc9268239ec97c91ef1e1e45bc51a934d25923c9ca34826310ea4c847a28d3904be340c3cb8d5300ba4e3460e8d3510aa2ab47be860910ca2fcc87591031a5e44bcab98a9f15762adc95e8ad51d822b44960957f1e722ce4ac38fbf166a478c90a8ea522e22fa4abd8ea317fe2f94ac28c1517f62f849038c1117ee) (ReplayFast.packedGroup 6 0x3a3c6b3902523aa3ae4165929a9a9f3ccc435904f2492353c73c84352a6642f493e82cb21093c56971886906be4c2475e8f3310b2073412b8ef3245e21ac1fd95371e2a3d7c21a953324fa366c842cd6d1b5a3ae6ad68eb92109414642c887304ae4b8c85783f707fa4aec434835f20a221949848375282a43f2856ce7b0a3242b2882d0fd21ee3b6aacfc85910e6095c43492e32b3e1974329885f2156216c08f817d013644149f28edcab3f216443983f719e20ff41fd90af10d20d7c12b8c91165a4b8c557959f10be2e94855811f10d6334c8ba8edd22f23f4c42689271a0621d48a191e11ffe50ac814885b10ba2db432a94831402448c04d953710ca3bcca2795871e2a3d7c74a8d7b086a54cc88d8f33246e366c4338c1d21be4404abb914f2736390433c92311ba649dc93d8e190cce17eca248ebb1b4e4a9c786883b25c24b9c78284cca7372d145708ec3167a40448fa8ea117e2219442d95a527363abcab98ad51e6e2ce47df91e31d4a50548f78f0f22de4afc51a944926be369caa7514f90ce21948a7867b1ce249dc72f92f09b370d7c1659415209d3d7e1fe8e791a9e5054a244f1590d2047c1af953710ba21641fe83fb04ae4b8c7a88795217a54cc78a84331cf23ec40f08f5e9fa7217c971885910d2047c76e90ab22ea21cc8578257288e3f4c32a885b2852366c42e558990d646d48868f33268655dc76284e91b01366e4358869023e21cc1af885904ae4b8c04d910503ae0824a1688650ede4f5c8da8fcb1e663af43338d9a9fa74b8c42c886910be047c76e887307ee511c855917510d6071495d90af06be095c891809b10ca3bcc3b793d7279646d418e8fd310b63ccc89d88672b1209a475e93c71ed9567e42c887304ae21a4971885f023e5442857c869023a215c434887306be216412b92e3215e3f7cacf81a92119567e439886906be4b8c42c8257215e567c76d8ebd1f92368c8c38ffca15f21cc971908d10b221cc12b92e310ae544442a83f72576567c434835f10d61dc48578fad10ea41dc0d490d91db941de857885910e6095c97188572a22215495d83f710d61dc47d688752b3e21a41af8ebd07fa433c921833510b221cc12b886925c6567c1af8ebd21ea215ca88885510d61dc483b90d91db941de432907707ba06b498388670216512c6ac50af90b221cc12b92e310ae544442a885f10d61dc48ba83f707fa0fec95d886906be567c76d8ebd2486194c76e885b04d6026c19a887510ca213498e93b7288e42ec7c18da31cf244ec91181d7215e40840a6904124962144a0993d0a0ef1304428806520ee042aacfc87325c621a41af885904ae567c7e48f4510ae217c08f947d10ce5444439886b10aa21a49bc811f1e660d7c42c825728be235c899545f90aa216412b944b28be2142acfc85910e6095c971885710d2217c08f951110aa567c32e937927f24dd482e53f990b221cc12b92e310d24fe47dd507da30a21429fcc85910e6095c434835f10ae217c08f92e32a222154acf93f907ee19749bc92bb1f5a21d446b930921ea21ac1fe95611e8a4bfe434887306be216412b92e322663bcc85d8d4f035a556a9fcc85910e6095c971885710d2217c08f951110aa567c32e8865098e4fe481091b924c14fe6434887325c6217c08f908d1e6621a442c887304ae4b8c42b885f023e544442a93792b3e2194263923107ee197495d8fad10ea50ac42d926307fa45d48dc925b1cae18ec31e8f8f1cda216404d885f10d2047c1af825720523bcc78a91751ea206b491b93f91cde4a9a78ac869023e0d7ca9b885904ae4b8ca9990bb1cf2423c6a792a70ae25122acfc86910b221cc12b92e310ae217c08f951110aa4de47a2835f01363eec76e886b109a21d4a15885b0ca6567cadb8fdeab3f21d4137886b0386216404d8869023e0d7c12b92e325760ff41fb8f4d1f06567c16d88d726124e546ab94ad00b2556aacfc86b22ea215442c88652b3e40840a6959b10a1567e434811f06be21d4a9b81c9038645d442c82570136567c79992e31de63c541b89533086a3fec7a881ad24fa219c91b810b1ada475ca2580e910ee359c42880311ddd3c564328e7928c6353c7d28f152ab64bfc91855a39d42568a6accd5920f93d16799885710d221cc42c92e310be047ca239115211943f677992491b3643f2ab7d56f1e89450e8a18f449a7334e47a253c38f424f0a981c76326054daea5a8d309dbf3b7c4324f1586ba01bc0854f6d90d2047442c809b25c60d7499e8f6d24863b6c085832b1e2943ce879936aab2f4ceca8a54599e66490a7a0cf4128b23f227a2cf452b2e4502addcad52b0156e654f8eb49acb0c8c6b255b783523ff27c6c59910e2194c7b88f8d2605361e6cd94ad1b0e39e2adac85b204216a4a278ec6aa9f301c55b954e9fd33fa42244f4186aa54be21a8fc89aa33544a97500fa01e3d029dac85b1c8a4ed2ad9c4c70eea4feaac6d58d2a8553cea79879710cd4876821921d1c0a43328d1c31f234545868b08858ab63199c42b542ba856217a9b4c9e713d24da49df5577aaee215a940c8570b4e55e26decf571b7a4a02abfc13f0cce215aabec85f10b2095c97194472af3215ca2695432aef245495451ed89de4bc49544f3d90b202a40208ef3040e3f9a8b5cda921753a7e74f916aa3d740849254f3fa592))) (q (q (ReplayFast.packedGroup 6 0x56d474d95aca5ff216497188692156567c48391c120ba4bfa8c6c86b215e215442f88692b3e4704971887306be421c9218d6b1e66216412b8fbb1a7e3b748c680dd1ab635a47d28d2b295a21dcaad805900aa215c42890bd0b4e46d44099256a15f217c434959f238221cc1af92e324863ccc42c825710d642bc8999447236942be42f92e310b23b7443490ab10e621ac12b951110ae567c8e0835f24863ccc84390bd236a21347e4887507fa546c867826310ba42bcaa2886721be55dc810866721f942be42c959f238221cc12b918d02ea50c2a9ad5352aed567e42c809b2b3e2154857902f2b3e21546c3877110d5361e6c3886910be047c42c887304ae4b8c6d490dd23423b7286ecda92b3e2154439886910be047c857835f10b2095c971885d0cce3f7c82781b51d8a43726d4d59f155a21546d4912f2ae6194c4398d8710d2217c08f8ba5215e0d7c42c825719222cb48f792e325760ff41fb930319e23eb4681887522863ffca15843723c22d1442e8b6d2906199c78795bb15aa28d4827916f167a40448fa8ea121d22b8479b8b391f7e478c7528beb23f23cfc2d385a90b323e34428938d10ce307472e8d4d1e4e2a7c55b935d1ea647c4435935b19a63aba6a6c86906be4b24a9b95869e7f413c762885d10aa55dc93385c3213e21aa874c1af1f7536a6439886910be047cacf8855215e0d7c42c825725c6216ca14885d2156199c8278ec5035e43746d4877110d543767ef90dd1ea255da6d4cba510b24b8c439825710d2217c08f885b28522db45a38b2d215e2174a4190ab06be199c82781af15c23b0c59e901123ea3a846c392491b523b148f78f0f22de28d46818edd22f22454a158d3910ea423cacf8aad10aa324495d83fb07fa0fdc6fd8cf11f5a478432e8a01283a43a4a958f3f1e523a346bc81d701ca3534a8788971e5a561c89d909b254e492c4328bf115aa3a0400c95771c024afc79b8f251e26511c77f8b39156e47a442686211f7e4d748008cd525b64ba48f18f5322e63a945f39211286a2fec9049217182e3a7c6098f4323b61e6c7279231249e4a0c7078dcf2b52379c77e51dba84a476c906900f1d5d361eacf88551b0e1dc44354d879b0e216c434887306be216412b92e320da558c7e4544d9eba10c2ab1d59f10aa194c434885f023e21cc42c92bb07ee3eb48148874a0db567c55688551b0e216c8978653168a21a442f811f174a42bc439835f10b2095c971885d0cce24546818fc9206a41b485d8a35209e4aec1fe8cf124c63d4476281b526063eb47c192a915c23dc48a185a70b5216648f08851271a219c60e8e5d16da2cb4ab9885d290656ec59e901123ea3a848f78f0f22de2b5479b8b391f7e478c7528beb23f221a443a8fff06be216412b8c9125c621ac669935b1d5e47c47a9935d156e2a7c79392c91e3e561caab8edb06ea3cccab14d8790d2217c08f959f10aa42bc439835f10b2095c971942b285221d442e90ab0cce24547e490352176413c95d83fd1ea206c476292a90b32426c0eb93791ea249247d6865d1b0e3af47999193246d567e857886910e60d7c42c825725c6567c810813f028e2144a26885f2156047c435817702da3b74abc80ad012a527c42688751fbe3f24a3b846b08da4bdc6e391871b12486c8ec549f90b2408409f814710a221cc42f886b25c621a48558175293e55e404a80ad04ae53cc08f8edd22ea0d7c7ef8fc91b5a423c43a958910ba467480492b920a24c2c9848edeab1321ac0a38851027e408443495892aee55fc3b78ec528e621949e08d80aaf34b8c42c887304ae21aca79886910be047c76e835f256255e442e821b1f91527e971885904ae53cc434811f231a026c19592b12af2518ca4f885ca89b2164acf814710a204fc81090af10d221cc1af825725c60ff40f9885f2156047c435917502ee05b476e944d22f255f44268875285640a442d885d2aee3d4485e87952a66423c899843308d611b48ec921b1d32362484f8fb11cf2186433390db254d55f6acf885925c621a442f811f03e621cc1fb92bb028e214409f902104ae55f442e9029285221d442d87e527963edc80f86551e31567e439885904ae567c7bf4dad90b20254056886910e60d7c97190f52ac23af4432876f26a54146434885906e60ddc8c3559fa15e21a4439885904ae4b8c95d83f72b3e414442f811f2a223b74855886b02fa05cc0bf81cd1e9a1dc47c18fad10ea50ac814885b10ba4c0c04d887510b2095c1fe886906be36b41ba941521f936b642c82571de621d4435902f07fa0fec95d886906be4b8c75e9309210e3ccc4328dad23aa10cc23694631a9e131c6c49231243639f47478d67213e4a0480c90150cfa219a828c859013621a4828811f10bd4146acf885910e60fdc1fe92bb215e21a41af825725c6217ca88886b1dba550c7a6905110ea43243f28fad109a216c3b794472852219442e93091e7a2144abe93430cce4412828d59f10b221cc1fb92bb10d63d347c1885f25c63b7443490ab04ae42bca88942b2052216c3f29051124e216412b83fd10d20d7c78a8375282a43f278ad1791e2936b6799886b217a42ec93e9563246e35b46d690249a9f4b8c434835f1d7a4c2442c825707fa0feca0a8d4eaac721ac85e956324f94756799886b086a54cc85e927d246e35b46d691d7204b) (ReplayFast.packedGroup 6 0x48fc7768856a137199c42b552590e2194ca92513590d2123443953df90ce307c9ef559190ba50947be91a92b21380e596902d16553cbe43388511fde3cbc91394a92646380c939538f94364e3c50c559390be048c2439026a91b2164048948c9f234b1c7938a9f156e2b44905937d23523e4442e51fda3c647f45b6921526fa564aa60cbe917c22ffca6055b5aae64b1c7938a9f156e2b5cac08b3d20223cec59c8fbf23f63a8479c8b35242a47f4ada9134aa1f3a7c609900ea4830a540519240a6bb2ff45fd950717c140ee81d90ba9d573ffc7558874a55b367c956547d90e6094ca3e513f90e20c8c89f538d812244ea7c6c8690246466475e8da31f953fc642d825d1fe154be43984832a5d414e1ec90529e433d4443583c1078a39f4747909f10ae071c7905059a0b2217a79fc33505ba50da874c357069e5072a68c4f309d6534442b530389e6489a9c0d35b270146865f98bf1056a0acc8cc51c9a45e432a9ded2c91e4e3cb456a8f37153e2adc5688f3916763efc9018b45166e45cca0f93bca7634ec4438538390ba2dbc9be9382a41f482490791c8a1bb21a47e59474a0ab219c16e9054a6d70d5c9b5548f8a16523a7c0c873047e3e02898c28f064e44c26d4ceab23cd41161ad9044a0ab219c1ad9054a58b334c75783db2731479e9638f271e5a2b5479b8b391f7e478c7528a9f156e2b4479c8b35242a45c47a98be71d862cf480891f51d4247bc8fb916f17d647e4a21921723ce3b04a4c92c49b0f387497c8eab23e15136439848908023fe4a265271a4e23ff2817d4851ff94f369e68a18aaa70d5c1a78875219e554c73c500f9922403a86ac8931eb1372e6e590d49a57389442954e58f2e5392adad17126822dbc7c891a8a55f4abc8d354cd847e42e27a1cc11240a3d0c4348c0d273e5332a1bc869224a011ca1b550590d63ccc16e95051f354946432927324a20a347d2904a9db3131c8de547fa8fe3b6442d935910a93f060ad8fc110a937466e89086a7274e4c740544397d6510a96ac5a510b208cc9e255ab869e402297fc87307ae10f481851a3877e468a99ac85522c6167499a4d6990aa166c2d793349e7b21542cc85a926693ec642e86632129568e8b795a2aa6b4c0484352ef90e20c8c9774e8b81ae3a2c06c50fda9ca21aa9b9d04d26e5546e06c8df901ad3c861e083c51e413d2695d902d1e9146562cd91949ed306448814f2190ae3c847b451a5a11e4692ac4c19124d94596439848907e63f7a9ded3bd20014c7e43482dd2211539636d94e49daf12ec263885110ca010c76b549581563fb2a8ed51d249945b66698c9110d221945f9934917f62f846088bf7240a3034a3c91f3192a4864ab78eaf1ffe47848b69494a63b1dd498e5571aae221aaac5d2452b153cc68938f31250d3dae19d8f6aaa1b04f4a8651519c4a01948a8931e9e630a4c4325107a20e214274ed0c324774924446923a9ba352b406e5213a42a484c5a39173225e3742a28ce250216492403294d4a92f4b24963949728a13a9e7618b3d202247d47968ad51e6e2ce47df91e31d4e47bc7878e9d1d4a2fac8fc8f25156e2b4479c8b35242a45c47a98be723e230047608e5d241251fc798523ba49a48ec1a891649b7736ec94c55778276054c73e54fb8792219276ec37306ee567e82693dca2473ee479991b4a5f7320c97d8c84a1bf3e948c852f5a5ea21c2a36c24100b2039c0854d5ba10e490c6b58d5b10ed419e833885aa1cf439c826946ca1cf0d44771c0eb24993ebe7d794ae9b7736ec7715235a46a2192754d07b1d52413a8a3d14710b939d673a90e69c4b216404d8e2510ae437c891885910be091cacf8f591ffa4084434811f25c63b74930917529f6086c42e95771d8a199c82750dfab3e217c4348f5120b1448e434835f10e5389642c885f048e567c7fe8869023e4b8c93081a920b1567eacf887110b20fdc4394fbd90aa19447de93349b7705c46dd4db9a54236e48e24e3190ca219c33d84c1289638c471250ab90e221a418d90631b22421aa23c6db2895534ea698870a31b1dd4a65900aa9f721a497194faab3f21a4971885910e6095c1af959f2382463440b881112461ffc432885f023e490c843945710d63ccc9bc88670eca511c42a90ab1dba5444891917522f2215c86f958921ea21d4237951b07fa3f2287ad0e510ae21ac9bd90a0aa37463497188692b3e4704439835f1246219442f8859023e515c43390ab22ea095c9bc88552a22215c86f90872052546c87a941510ba43f48109534ab132164434885f023e4b8cacf91c1231a248c432945710ce2044439835f10d6511c9218f33215645d4872825726f22154a8888571dba1d943ad8fb9285650a443a885d0f4256247d88f3d23da21429bdd21d267e4aa2a4acc93292946368c6917510d2216497190aaa31b21a408e885901364632857d2231cf2216ca18902127f546368c6886b10be21a4acf91c110e60d7c97192431e66216412b9133288e46d28c6c86910e60d7c971885904ae3f2443588692b3e4704439835f25c6490c799908710b2095c1fd83fd231a54a48da884d217621d4867885910e6095c43588692b3e47041af92e324863ccc8da884d10ea50ac3fd870d10ca0b8c42f954510ce241c857885521563b74814937b1ad2217497f88572b56437c0e8957725aa)) (q (ReplayFast.packedGroup 6 0x21c44398e25205a096443592e31a92216c42e860f10be35f4824926110aa45d49f5932922ee5206432854729024b2a996d2e31a92389442d885d0c9e4cb4870947d2162219c95a8d7d10bd42c64398e250c1e3d9433190b0a56b217442d8d4925c621ac95a932d1c4a183c439864f21c239945d28b6d168a2b243308ae31d863f4442a912f155a55cc56a8f37167e40448fa8ea11e2e3c3c8b788571a9a2cac59c8fbf23c63a945f591f9252236ac5008ded0ee23d9433190b1146a42d4681886906be3ec4827924710a23b149898527292e3c9c54f8ab715a23ce459a921522e23d4ca968cf1236e21d48a18fff23c23b1c3f5863f1fb639ec92a92a71c6e38f2763cc91183a389442d885d0c1e3b1c7aa8e5d26b6334c6aa552d90aa4fa48bb4d4d90aa1dc4712864f24c245dc8ba85471f4a499c8c5863f2382420c7a64e659c4a216c42e860f0c9e4cdc8a987eb1cca4a3443992e310d642d499692b51a92353495386611fa2215c42a87710b864c8c9309175246e21a47378fb12a5a3e3a6a6c87510e63894327885d0c1e3d943318d4d1fb649241af88689fa3198442b8fd124c135367488d4d2a6e3aea6a6c35f10d14cb6971885d10e651f412c9261174a2db45a292b515924cb45718ec31c4a216c6a4887325c621ac95d885d28fa37bc433863116562cf480891f51d42198c51a8f171e1e45bc60e82590fa645d47e88855155a334c89787712ae6451456a8e491cba3cdc9ad8b3910d2324482c8fbf06be06b48f1904f1b023a949a98beb109a20248fc887522863ffca6f8eaf23e23d4c8b89215166a3ce45688ab7153e3c9c04e8d4ca65b21743308e24a8fb38943308856a56b389442e92b50cc2215a6f7c87304b237ba95ac85b10ba21ac95a8d4925c651f4439825924c151f6712864f10e645d47e888550ee2499ca3e88512b362194434835f066a5164736547da2ea3894327887310aa1dc4933877100ca09647128e6d1e6652a43318d809fa3071c42f4f9d8ede3e7443250b58db642d47e88868a56b216c43592e31a922174712887310be4ad4a3e866110ad51f6a3e932d10cd51f64398e2506d251f2996ce250fa61d94989879310a24cb493a80a900ca05344328293007a48e295ac24f1c4a1f4c327860f256a4a4433188571d9e42c4433931310a2425443453ad816a4eb26a4d2e31c4a24346a4514b8c9a36ac7a44fc1952a3f0454b4e459c7e3914a3f535d97ce4d726a4c85f0236215c42f8d49294621526a4c85f10ae21cc12c885d1c4a16b4428811b0cc642544344d8d9dde36346a480dea4573e9401e92309fdb0cec12c8065007a0264070810b1fda52b2824c1c72091528e12594a2a9530d7c4344deb9bd621aa6eecddd10d543e687c8868a69b38749a653f386b621ca8dfc11b1c4a16948df8854ab6b3e44ada4deb909a37aa9bdd37b20855666acc88549e5f0d6c7974ddd909a37729b9d37310a53d067a08872aaa71224aa950f9890243e26b4cd6927e54cd699a93f2a47748ec42950e7a1ce214a6ddcdbb10a947b68f68856ab1f563c4294ee39dc6214a9d8c337276141168228872a99b533442c5195a32a21628dbd1b710e14ed671f93b4ab6756cc42a5157a2ae21c2aa6d0e12a994e2e9c58e249ecb3d947125017a02e21ca7cbcf9710d149c693888589dcb3b944395197a32e389282cd05910d13ca69638f28a69b38849a650b5a16a5282730ce612951515e85a9518a37721c419d91ba9fab1984a14885ca0f73894336866110ba438408d92e310e649848ba88651f8a3b1483d84ef1dc6038c4338fd528ad532679694c92b7141ee76288731c4a19b4870907b2456452a771c3551dc535ce7dc886502363894330885d10e62434336885b0c22502442a804724be35ccad492b31f163e547b28d471f894ace4328855008e21cc84788712566544c19d877d26ca4b5c74a8f0aa0eb198442e546f90be3894336835d07ea108c210841f2486421c85582cb10a6047ca37924d1b4a41d27eec87304723f72ad4c855038e4a640d99260a1e706648795119866e446279fcf3f10d1373e01b80b901b13e767dc87711f39476e42c938924ce214481091daa9371824a4d917e9c1f3ccc698534da69a4e3c42955a3a3f6568a9f8c8550b5a4fc26d5c5171b56214a941d02d2521493e04c8f6aa26b217c89a9260a7e3194425d93f0aa4b21c43f29524a3cb3c948f29212a3b702849384fbd90aa12ec32891631f794abe0cf92aea83721c4950917d2835403e42a924b11f2499aa7bc8510d0a53da7a1cc111d862cf4ab98ad51e6e2ce490091f51d423efc8f18ea52886305c9038f1723ee45bc5f591f9242e3d0c8078d7929324832992d32510e14fd6091885510d646d48868f330f42522c9fa93faa86b21442d9868929ed562642b80572b114ba642f8fbb091a21ca7dbc70b1f6d4b6e42f826b24d13bfe42c824921154f3e33188589db321543ba8ed8a1e7063c87953bfa6ba3b04a609209242245cc8008ac9158e065c0c59102a4a33e0442e5475819a51d2806d209201a509c5b750a5a14a494280bd0bb119a405a6a5cd4b277d46fe8df93ce9e2721a41b8834f1d7951d643480a701220344a3a4f959f2a216a9e6d3cd1435367642f824d1f7551f6439902d28f9368e6d18d9d210d53c627494f09ddb4a2c6ec9336a47f) (ReplayFast.packedGroup 6 0x1e849b7862b0c623d546b49267105654542aa8d8aa6df0fdc24593eb109a4c3c3d087e50ca6422c7fa936f01421e4c9fa88509f27217c97f823d10e21dc47c9937f10ea2134a4d825d10b6549431892712196028410d885125d245d40e3827d24ba3d449fa8868a5d308f49748868a937217c439949b091a21a2a4dc85f047a497c0918868a6ff564c4344f939f2621d4ac988689f2708f442f92bb10e22134a92885b1f2650a409188689f27217c439848d10d140c6845917d043644f481855abab5621ca71dc875102a20147b08e3b1f254d1e43981dd043640d41ab834f1cf14bfe0a7813925fe39f442f934710e221cc24583f7029a214409f9021047a4fa4432937f04ba216cacd91751f7621a29bfc85f029e04e497f8e7d10e64d1c43883f709164fa4432937f0c520534428813f204208f492f949b24d2566c0d49067272e088c8185347829e04e497f8e7d26fe18a442f88730ca6216c0e9825d268e367c24688689b3f217c12e81d310e608f492f9269018e067c0d48f5907fa367a97fd37f10be4bfc438865310b609746c152ff90be21cc24592fe9b0708f442f8d8324be048c4344d8390e612344344d9fa44610fc1188d9f202d4e5e42d825d10e6458492e80c7087a4e5a9bfd37f10e2217c0a7813910e6122c97f8e7d07ee0534428813f204208f49f593e910ca13048bb812310d14fa643883bf23754dfe42f937f024621a29bfc14f02724dfc439885f09164bfc73e83f70ee20534428813f204208f49309177035213049f4925d10ca07d46c1843f23454dfe42f887326fe1234434537f8ee205344288139029e04fc810885f10e608f49bf884d1d5a42cc12e885b2a4a1f9495d929523823d74930917722ea06a493384bb09824e2492e80d701b221942e785c3087a10fc8d291a71b3239f47b7829f1b26496490d4f5d90be048c4344ead90be08f492f812310d14dfe42f823d10ea49949bf925ea4cb098c42f4fa7a172432c917928aa347468c9f752af90e610dc23f925ca7df469c9f75067847a216c0e990b91eb2419c95750c783ba431a937d17524dd3f1e34187d924413a266d58e2510a63b3c28a8e889dcf093c08d925ea16321d4858885d04c61214870840110e610dc92f8f571dce0fdc1fa885910d2047c1c490cf10a63f1c860866d10ae06849344ee79dce21a26c6d0c12aa542c643a90b1090a21cc08d8d8ca16342c4695885721c221cc43a848510a6198c42c83f71f4e219c80d88689f4f21cc43a848510b20fdc43584011f4e499496591c51f720f0443291c110aa1b6ca2588511d5a3d744344fa790e621d42428859277621ac74c8fa726462494a268fb907820efca6d8851029a02847f554db90ca2154a2584c10b3a20749bf9176a89b21cc42c83f708021214218833710d13e9e439885907ee21ac43a8401090a3e9c21888691fde21cc42c83f706b651341998ead10ca536c4284fa79fde21641df88650db621a41ad8fa710a205340508feaa16343844398875080212148588263086e47a4429866310b20fdc8138ee710d147a6439848502363632858c87321c221d4858932d023656ba858cd2b10ae21cc870886b10ea100424288530cc621641fb90b108620f041df885523d23fac0d4937f24c147a643a84851ea221cc1ee886710b20fdc43286db08623ee48f4885109d63e9c7188fef26fe3a3481a80a725ed47a605088589ebb51dc7ae4d2b8cc2199c6954eb59d864b247938e811e4a3ad456a8f37167e47a455c8ad11e722cec90091f51d423c5c8fb916f200245cc59b920323c63a945f591f92886479490791e9200245cc9089003225e2d1a806cd751af602449ee52f590e2213497a4eb79d6e46a48009173242240327e8c26f0232497a732c60f23914ad686090cea1630cdc43454e5a9ca21aa6c6c24f2902497a80ed1331f91370e3b8918d10e14a6642a92991b864072876c48f0246497a6eccecf1b56499c06b5465a5765192759ceb322294966a448f9722463acc43351478c2e451a976d08f25d946be42a91af10f249646ec8558aa4321a419a9520a82f2164a429416a05740ac439518ba8ba21929d6c33710d14d8e7e588689ed721648d38fea9b173ccca444d519a8a35427a0c191254951968e094649e0321ac85a8f009d53109c7d652679f4a05f48bb548184d6098c9964defa8fa217a770c7d31dc13526678956ea8fb21a42468872a65b4cb408d885ea5074aec941532d90e6389442d885d265a21c4a3e864b10aa217c824866110ad51f6712885d28fa198442b549586ce5252a3ed47d257621cc12c932d10e221ac9718d491c4a216c42e860f1bde217c6be904924c221548ba93eb265252049fd4def90d64cb4971947d2576352442d885d10e221cc6f7886728ae0964712866310be412442a926124be4fac8ba92671d5217342e1808d01324c8c42891b5246e566c494886510ea4b2c23584031e8151f64398259265a21c443592e31a92389442d885d0c1e51f4948885f2092198c7678dab10aa49846be91751d523ee43ba93eb1b1621941fa8f6b06764e5442890630a4e144c7c1915326c64eb2754d52d10a20194754547d90b621746a492e310e64cb4438886b1c4a183c7b2947d1c4a40b412c866310be412442a93eb22ee54b47d2885123160194876814d06620d546c6547da65a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fac4328da525de0fd41fb959f2233195c88c51938916046ca79885707ba219c85a91c3265a3b9ca408875049e44a48248854a2533d449ab931d225246d443291930ee24c94747913ca387122c08d824f238645d493051c3a3860cdc43451c3a386046ca79904910ad470e42a91c32a72122c08d94f310ae3b9c12e885b217a520443a9179049e38948268f5107ba21a4433835f216a421ca768e3b1f723ddc9f58771275e112c93081a1035a439c0858f650cc6451c93f504da9e6215c2458ee704ba216c42a91c30236093c826886706d201bc85d822102160264428959b2a422192826d5390916046ca7988571dce097442d90bd04be52048bc824f216a21a482c8e2706be515485d9087248608846b58e3b209a51b4a2888652232355a8e1d4f310ae122c773948110ea046c1278e25238621548c185ad10a202640328fed232e0874aad88689fdb3d441ee886910ce0d7cab890871fda21928e1d4f310ae046c8245539a9e6215c1278e251c8e3924a9c93e3238621544289565838e5592a9cce2509163b9c12e885b023653cc42b90bd22f241248a2ce491c86216c42a91452a723d5285ece250c96528c42a54f3a9e6122c127958d1dce520443a9179023621a41af8337210e490c79994ed1f7242f480394d71f9210c48c6884d0eca3f343b7881b1b222154850951b10ca4134a16820f11664cea85ec869066e122c1278ee706be046c92190871c4a0fcc85e8d771c4e368c6d291bf23a6097442d914b228e183c93f81a50cda4984771923b1a7e0b2c69b51d39a5621728dfd1bf1a5621728dfc869066e46fc1af848b0236421c85e8373049e53ccac68ee7290221d49218f3329da3ddc7dc91791a06097442d8b452a96474c67990632ade28041fa8d772b0e4b24434835f210e36946d18e271af6380c8f783f3248632447128d2b0cda51bc5b78ba524c228d4a958ee324763074787916f1a7e06b47938ecf15c25324aba8b3d202247d47508d37158e49fc56a91471e6e4a0c59c864b26be3efc5578ab723c62b447528f3917d62cd48fc92152832368269bcd371f86378496983e6a3a7516c42d887529da21343ad87650ede42848e98d72a17b0fd44348337091653cc127958d1dce520443a835f0236490c79994ed1f72421c85e932d26e6563c6c990ab1f9a0362ac7c11b1c4a4134336958ea6e7122c77390bd265a216c1fa8869066e53cc127958d290221d41af811b24863ccca768e25229618447dc866d26e642ac4268f9f214142f6245824f02363f547124e8b9f7221a419b959f1d163f3485554f38916093cac68ee7290221d48bc811b1c4a3d443cb94f30f2a1e4443383f506d2514c85e91cb24c221a498f833710ca421c71391cd27ee0264046909f1bf24134428930b1c8e1d742db945b26321fbc73190ab10b648d42ab8e8b293a05ec72c53f789161e5c43383690236093c85e8ee70f2e219c7129075044219b49fb509fa396093c245879710ce0da485e94f307e63b9c712909f20ea3a3c12e843d087e3e2c42d8e7d209a192c191840910aa3c8483151cb8f2e219c1b4824f091653cc1fa87910f2a3d44ac68ee7290245e408d8e2510d24c7c19b8865210e389c8e58f490c4644228e5cecf1b564f74a95885b2396501a884c24f1ea21e5c433945306d253cc43a811b1c4a4a0c74e866d1faa217442d93730c220ddc84f87ef28b54466245824f24be21a498f9309223244247758857220e217412e885b1fda2164775885710ce0ccc1fa848b049e4d5c92f948110ea45e442885ad097653dc86190490af252d4aa58fbd28b61e3c73a510790b2198c8844da1a73e368473c510989164c2442c8dab221249344288e9d0b4a3fb442b524d90b236ac2d68e9d92324a0a884d31f10ce21a4199911909164c241fa92bb049e4d5c92f948122f221646d5885d04ba216c8ca910910a23a7471dc8751b220ddc83294ed264654a43f7908f28b5442695d88591b56216c8ca931f10ce21a4199930907ea21d42d684bb230a4a0c821914722123644861906520c6552c4268e3b1055430e7dc83c922ed442625d85ad10ba4c7c43388690666442498488751b56430c926923b1d8a441c34294b52a3a45dc1e4954b28b6423ca94926122ea539aa8ed24d1d8a21d47dc89110ebe5034aa5932328b6423c7918e772a3a3f127a1c52d252d4c7e434835b263d56069ae9573258e3c9c54f8ab715ae560459e91ef202247fc8b792bf23e24e7ca498eb71e85396e1ab8faa9e9f213489b4f439d3e3d0a798d0e31e623d3a81fd35d207e503c7578e5b17b6530295ad2b51ead415643383dd20a94466434848f023e3ccc88c930caaa321a41949550a93712ec32b9256a6ff217c2d685b710aa528c42b503190b208cc85c889322c14dbe42f8263090649a297fc249091a3eeaa41cf371e762b8ca418ad0a1db50dc432536790ca0ccc1e49366a167036c45b80de9f2721ac42f8f9310aa071c11e90b31f7621a2859c85f10e612344344f9390be08f47c990b321da21a29c3d387227942ce439885f1f26122c11e90b322ea3eec43450b390be098c43a825d21663e4c43983f709164fac97f823d10d2048c7dd83372b5654449b791c51b7240c47c186290c4e18ac8a992570a8e538a9b7c873091621a4a388867066e048c42d83f727d6194c3f2884d261e) (ReplayFast.packedGroup 6 0x51f2712c66d28f952ae2b0947ca36f2424a3e52539bde494a9ebd3d710e547268e48858a0eb3a246d583f710b14f5e245824d038e3eec434558d9bde41e4996cf9310b940eea3e8e1b1c3e3fbc7da903aa60751f4433879726053cf679e92569fab3ffc43452e384923b9aa51c23529a936ee42880411b7553ce1ab83fd1fbd3b9e246812324bd5356091925ea9bb51f4a6e80d920d65352a7fc77110d55356a6a94fe9b0321cc21b848124b9363642e8875086e363295ad2b510e951c62449470a90337bc519547d90a637be6f7947d2902215c42f81c710e6360442f811b24c1520642f94811dce2192a40d48110ea21cc43594f310e2528c42d87e525c621347ea932d1b021dbc94a91c1023656349eb4ee790e64b8c7739179023641d48db8f33295546de7ea887310d653cc43891b72946520443a884d1c4a216c3f2922925c63604ac6907502364cb4a7690a10ede3e547e2866d20f63b14979507590e60d7c4344ee79dce21caa51d2e310e6360408d8fe11a5621728dbd47d038e21cc6c08def02364982a55c869091a52aa7ead2e310e63f5443894f310d53f564398d811c4a193c42d811b1fa94cb6971885f265a51f44398d811c4a46dc327885b02363f84a519074a36f46dc42d811b10e63604a148d2b10b946de43991b729e621aa8dbd32d1ea246dc95d9058a36f21cc773917910d63d44a40887510e6360442691b70f2e1edc433945322394cb642f887110e653cc435550b9c9e48c2a3ed47d10bd457e8af8854a6ab4d54a85547da8fa2154439932d06be21a2893d1271e615206439885f090652047734ee190a255dc6a1532d90e63604996887110be53cc4354d81849e217a996d32d1ea23604770885728ca3ccc9bc91aba35621aaa32cee11b02217c434811f2486389442b811f0cb24ec419a88650ef25194aa688750fca3f5442d554d90ae55347124d8190be21a408f925f10be520443a884d10d53b8642f8ee1265a06b408d92609dc3217c08d887310d61dc49968f511c4a497c9ab948110ea3b84a76885d1e66198c6c04fe184ba497a996d0bb10e64cb442e843710ea38947f0885f10d62134a79952510b6046ca144ea9a3823aa2996c86b265a046c42f532d8ee2389432c8fe110e6217ca79925f290221d47d68d2b238253cc438824f26ae497c770885d1c4a2134996885728b23f8492190871ad6196485d82671e02546c69e938b20e6456c3318d34a717389448c938aa8b351648944ee1a2f23894a7988710cb22134127825d10b63d843f295251dc24bb4ab34f01a9e621c43b88e250cb2046c8e0884d049e36acaa2855510ce21a49218f012a7e4d4c8c190431fbe17947009282a0eb215c83a8e24a16b42c47b35049a9da3ccc92154f3823653cc42b9049049e42d48c991c310ba38949bf8663214d4dfe127811b29e6215c8c9937f216a122c42a93ad1fbe3b9c8e1932d04ce2174712806500b2018442885ad2492454474e88650cae373c6ad52499d9e147c92450b586be21a29bfd4f310ae046c9bf904910a94dfe9bf848b023653cc42b83dd10ce42d47a891c3265a2174773948110ea45e41279357265253b43b8877527d621941fa845506764c94832913d1f063a3c4349309281a3b74416945aa6ff122c08d94f310ae464c127937f10a20264032955b10d1464ea79885709163b9ca4088750236093c71291931f564dfc428956526ae460c8418feca6ff4dfc7124fab849e122c7d5916b23263b9c8e1932d04ce53cc42b811b1c4a4984a51937f0392215442891971a763b4c19b88689f570d9c7d54ed38132488c070803110d20d7c6ad5193a3260cdc4345193a3864cb4a79885709163b9ca4088750236093c8c988512aca4d5c769906b249e083c432906528ba396c8948f5129853b4e12794f323262144ab2885702363b4c7a883dd2652515c433556590ae559442a53299c4a36ac8e1885d09163b9ca4088750236093c9ab865729da3a749f54ed3a9e6215c8c9885100ca02648e1932d0236122c1278e2522d63b4c9ab932910ca52549ce5193a9e6215c08d9193209221528c9c24f0916464c8b5811b25de396c79994a924854bbe8e1932d10ba046c2458e251f721dc49f592ef07ea0fdcacf86572499396e72d9058a2d70d548b54e5b9c060fdc1fa83f31cb6122c08d824f26ae470c9968b6d10ba53cc773948122f2340c71288691c4e0d7c91192432176423c8b28e9d0cae1964acf80d919e64bbc5d292612ade448c0be8dd0a2cb3b3c6d580dc9cb7122c08d824f26ae470c9968b6d10ba53cc42b8ee7290221d48bc8d031c4a21346798ba524c2528c43490591c4e55bc1af8e5b22ca515470190bb211e3a2ca768dd11bb23a726e8d1ef0236490c8439223155a3244434941f1c4a192c32b8b471402567c8358dd11dba0364a4e8f0f1e523a4c9778d8f1d9e03f4642945b249645bc8d082b117b2396478492bd0fee4b7c96e92e522324f2472794cf22f648cc6ed8dd5256e37a478153c9983e2b8c7969575167a40448fa8ea110ae508ca1293c915aa2a7c7358f37156e302459c94692ab944667ec93229d1721a41af91c3265a046c2458e250eea3a2c88c8864a327470c99694f310ae122c773948110ea046c1278e251ea20f7443390b5232621344949261294621a48ba885506be53b4ab890871f72)) (q (ReplayFast.packedGroup 6 0x389442b4f4390d6517469a8fb90ede44e2896c85b225a3d0c43c509d956e2b5aa50c48d1fbe3d44a5091b49f9f3e0c3fe91c4a23b21d4426848d048a497c7a791791b5e44726e2cfa92a2950460a680a120d60824aa4532da0b24cb2a9ed1a72a79526e42a85ad29354bae9758e2510ad35fe9758e2510ad53669ae94c129b247c2860d35d23e2530497c8e5d17b62f6473d86991cfd4bae82c92ea9f5b3b147885149a0b24bae439885f049a12348e0833725d621c48a4885d1f5a21d4435884d252a46b4a6a4fad90be21cc246885d22920cdc9758fad257656ac1268263086e3b94a3c8391229a06848608fca9f5b2174439824d091a21c48e08fad24c621d47c191ad086e3d5c1c2838d1fba51e48a681a11afe4ad2975c33710e21de419a8864a293196484c4fa982463ccc7d452739d9e36ac06b4dffa2ea3e1aa83c87304924eea928cd2b24a14afe7df9203168a2cd4a0f8f911e7147e68fc92bf2a0e2fa2978c65310b63dd613594d4aa03217c1199428a19b4724866505fa0be5402747c77110d556c669588569b6f4aec439885f1f3e071c42b886b124e1d6c3b788651b6e219cad8885d1d1e21641fb948d1f6e392497188689c9339240e388571a7a21ac3cb917522f209ec12e8263235a216c43a937b01b23dd406b88511d9e4bc48f68e051bfe381c947927301821a1429a85332292469a9bdc85b0caa4dea7dbc85f10d6071c42b879722ea43944348f3325c6564c0918d31286e45e412e91ad10ea4a7c42d94b50caa3edaa46c8671a7a21ac3cb876f0eb6249c42f8f9f1f7245d473f886925c6564c0919179235a21d48858d5f214243dca19904b250e449ca804d5f90d6249c3dd95149d1f389442b4db790be21ac3ad81c710ae21cc7cf8db71cfe3a3c6af885d047252341fd92eb1f721dbca0890211b8a3f3c1ea909ca5d7217c6db8d5f10e6071c7cf885710d61d6ca46876f10ca4bac7e2885d1cfe3ee44939175255238146ff8e071ac249e44348ecf01424cf48524d6190be4b8c4344fc590be071c42b8fc51c4a2162a46ce2510b13f1642f886b0f6e3d444398d5f10ba249c7e2908f223e4b8c4344fc590be217411c90bb06b621a293cd17904f609748d690cd01ad37167dc876f282221943ad902125e23f3c4288dc50516028473e904b247210f416490ba9abf217c0e38d2b10ad36de42f8db71f7221ac3b7941110be21ac74d81c710ae34ac42e887328a643843c88e49124e45d46af92a91ce6447c77388689abf217c0e388571c4a21641fd8d2b10ba43844358f9f124e40847e78dc51cfa076c6af927910ea410c88f8ee710d136de0e3885710d61e4474d8fb90ede5044432892722ea423c7378e7721ca3ccc825828b1b6e2144a2c92a91f8a4384695902110ba3f3ca468dc51cfa35848bc827b04c646b494f886927e643fa6bac8691aea0d5ca8b509794362864a1380f310b94e367dc877527193f0654b8a951f82425aa57c33701b94fb679d8872aad7214409e956aa90b39e4a4293ec9e773cec438885f09163ee4712885907ee52bc43452ad90ba10fc95690089e771dc44355425a25e5092a3ed2c71e4e2a7c55b8ad11e722cd490a91711ea655cc56a8f3716723efc8f18ea51d862cf480891f51d422fcca3e86851b51521ea43925b10ae09149ab5039a072217a905d1ef24163cec59c920123fe3ce459a92032b453606439885d048621d4a3c8d811b1a063489e543d817650f27d0c0b11f4148666c69478a6433214641837310d13f567ea932110e947cea42913a9c23121ca6a5425a84a216a94ecf0110cd51e621b848120453a7e74f9478a39f484488891ce9c2b3a048d44e1799064e7c1c2900ca60b470419a930510c93aa695d8ea8a71b2194145803d05ba0cd482551cfa352473a6bdc8591af235ec9c650e386b65482709ce1321c6385c70a929c9c27384c7085479981a51e48f98c9524323abc8f08d391e8e3ffca5f52af90e608fc9574d35a9da21aaaa3c7792a8d423e8478872a2b71e94a9f50739e664662975d45910a202840a392eaa0f3216c81b9152aa1b10f4a868e7cab031234434548190e621a42469542a4df550c467926ea07308cc81c547da8fa5204ac04eb7a9023adca3e4eb5a9023ad29b3d36728f94796a4091e4a9e353c4a3e54f7a9ee51f29e6d3cd28f94f3e9e7947ca86b50d4a3e509ba13651f2ac8d4812b21523ea47947ca9a35344a3e4da9a8fa52046d455b5a8fa5204ada53bda9024ef27c8d47d29023e428f3d47d2902479a9c7d38f28f9484ea4092129d4f5204753557faafe51f29a8d48126a156c6ad8947ca35352048d44f25a9023c92793d4811e4d557eaaf947caab35564a3e50ada15a51f2a58d4b128f94bae975947ca2cf459ca3e553baa7651f27c4cf8928f940de81b947ca9c35384a3e4fe59fca51f2a4cd49928f95056a0a947ca94b5294a3e5181a30251f26f7cdef20f1509ea13947c9bfb37f4a3e53a5a74a51f26efcddf28f94836a40920c9dd73baca3e51b3a36651f2854d0a928f940f681e947ca08f411ca3e538b8e3e51f27dacfb528f934f6279947caa373baca3e4f0189d651f2a2cc4e928f93ba6774947caa9b160ca3e53798b0251f2a32c51928f93cc6292947ca8a723f4a3e50598cc651f2979c8ff28f941ee288947c9f2b1454a3e52298ae6) (ReplayFast.packedGroup 6 0xfdca848f4f10ea3e041319552a97b217443587710c1221cc2448e2510b2217c12483f72a12408482e94bd1e9e21d47c092af04c640e48588d8d1b6a56baa5ec86b0ee2389442c8609204221cca5e925702f24c02a5ec86b1c4a216483a88730912217c12483f72a1212ec42890d520624b8c304877109762144a5e885b1c1a48bc0a384c520ba40848bc8263043646b443a91530f5215142959037235e4aa46f190351fde3a5283ac8731c4a216442f907510aa09241fb886b0c1252c432e90210ee2152c92b50d590b2217c12483f721aa422a79ec8550c123cf26a4c23910bd34b6695885d116e40a28fed1751f3e1e548da507f891a071c6ce4f4da0b2216297ac239235a497a9edd41f27b6216a815c85f0492122c1fb902aa60b21a47f5944f2a923ff410683fd260a1fa497a8f4d22a621d42a490051a960372980d2ff10bd51c6435884d2361549642f88692a4a215c439848d049a51c482c885d04ba535298dc85f090a09ac81955259c4a51c289ac85f047250a2920c365248156beac58dfaa8e3216442f947110ba097411988691dce21caa90c3d5087a405aa59cdc1296537ee8ba885728a64aa279dc8550b4e3cec82d4e95a8a6494aa38d4711a56215a75ed4d510d151c642f947110e612344345471a8e2216475e88671d2a415c434547190b251c474ac25310e551c6434947110ea3dd442f547190b251c47c9885ca8e321a475e886710b251c4822908f1a0621c495d887310be3a541fe8dfb174a0d6c6488cf1165a307c09194d51f7650a491195212b5e44d4133826903922db443588652ade21544269525168e4c6c5009191283a34ac9808ae320fe47f46969040a83b0ff40eb81ef28394c6e438865d263551c642c885f048a3af4433887328e221a275ecebd10d1429612e823924d13af675e885f10e634ac42e823910be42946a48ebd1a56217412e94d4a12721c484994ae9d7b217c42b90a51d2a3524439824d1d7a216443593b729f250148449261285650a442a950522ea21d442e83f7105e4634681956f19e638849148deb90a22154a9f87a122b653e46f590df272a4cc473f4e219d7a21644398857049a4edca7c942b2a0a0fdca1753b79d7a216442b8f9310ae4edc0e3885522ea3af442c887310d609347108e231f6a2174a5590f319e233cc1fb8ed9236637bc780942f10a13b663b8885907ee093409195af066e50bc9ea887510a2213478094a124a63b3c87450f390e6215c12690a5024656bc681956ea76f3af442c92ff10e554168528cf11a0655ba75ec87310ae09348528d4920b2217412e94d49a93123424784871a023522980d0e110d2388c70e9301294a498475e953510aa45d4a8291c1107e4eda819c85f2066497a708c85f1c2221a2722cfc1153d47f68f7934d25923c9c5568f2d2aea2cf48fb916f1d023c949ac8ad729062ce490091f51d4247e47118e1d1faa3efc8fe8ea52b6a47c454b8a951c8a3d4c0b3917123ca2b248798ac6a64b21544388e9908164c9483288650db63b64a775093841e424a852c85f214a215c439824d21fe402443494d504ba416442e50ff90e6429442b885904a6217c43490ff10ea048ca154deba6f2214425d94350ee219746f551f3a3e6216287fc87310b2217c434848d214a21ac42b82531d2a367409181c710aa43fc0a680a1285e35ec7fa92bb07fa3f2c438941d273a213432e8ec8a1ff429442b887310b2217c434848d1b3a071c42a81231d2a214487f84bb21bd43fe87f8e211c463ed4852885710b22144780958d10e6217c434848d0246094c7f0885d105e36740e388551dce45e48ba886b1d2a4e548b493790aa2390c7ce8deba2b637ac8de93229c87216442f848d1b3a071c42a917504a621c41fb918d1b2e41747b5516990b24294439886b10d2217c091848d10ae36748ba82531dce071c42a8fe110ba32445568b6d283e2e9459691691d2a280472190432a7e21c41fb83371b2e54f48e2539590a23c0434485b32241390e7118e1d1faa4d347218e4728023df475a53318b3a3f6287fc86910e6216442f90a510ae3a5487f900904a63b3c998913d272a0fdc225887129d221d496d8411035241bc89d53959d9e21641298ffd03523672a74c87310b2217c852885721fe402412994e903523eeaa74d0a510ae21cc42c886b04a6217c7678e9521fe402422a884d1ea244ec6ce831d20e64452837c87504d641ba87fc87310b2217c852900910ae43fc0e3885529d221a442f887504a6048ca1554e990e6216442f90a510d6402442b82531d9e3a5443494f31dce048c91194e9283a4f749ca8d7b238221940a686db0eea3c6a804c48d10d143fe42b8d9d10d142968528868a3cb215455691e4a6b32adc55c8aad26b246a2852ce2510b2217c85281232a0234ac42e516995c638948b453f3891621c2852c48d10e54cf61fb8870a2d32b8c8b48ae0a26b217c0e39134a2d345a47c98858a2d334ac42e5341a0023cdc59c8fbf23f647f47508ea52886305490391e5268245cc7a9921117ce45a2a74cdab10b2217c12e885d21c221cc695885723660fdc43894e9109a21aaa74c85f04ba21cc870885d1a5636ac42c885723660fdc438865d29d215348e85279a9f2498291cc85124720a3c6a88e78a6df217c11c936e9ac32cb43188b2aa0eb4dc483a4fc5a65a))) (q (q (ReplayFast.packedGroup 6 0x40cc7748ed710e9460e435884d0ee255048c1905523163e6a76bc86b109a21549ab865d0ee23b5c8bb954123063a764338f9b06b641ca76bc86b109a36ac95d865d0ee2155476b882b10ce4bd4aa08e9d10b93faea1b885710be4f5c42a887302463b9c8bc8feb0976131c2aa885110ca409c7f9932d2ab13faea1b885710be4f5c42a8873091221ac0919357066e415c433865d0ee245dc8108feb294255b41a78f6b10ea4d54aa0902728693dae814906910ba41647b54feb90be21cc7739179286e215c9eb8855091221ac09193571b3a0cdc82b8867109a4074803887506ae4c6c7748fc5285e3fac8e48f6b10a202447f18eb0a6ab21ac98791bd20853f8e42d865d10d61dc41998873091250dc42b90f920d2100c21882ab1fc64d548a9928d1f9e170c759555990e61224435865d0ee22164aac90b110b650a482c885caab32164439848910d64d5ca1b88570cba1dc482b886710121fe43e9930f2ab250a49e7885caab33d5482188752052556271acf551c6942c6439886b286e215caaf885d216220ac4268875216a3ba490c50b190ba50dc42b91ad0fca42c46c0506190aa16cc82d502790b20fdca17543790d621cc712885910be048c244943710ea409c695885ca86f2134a1b88731c4a216442f906125fe45d40918337091254043b291fd1e6641cca2e835b291221944338fa5244a011c4289257101e3e8aa80d5011a562172a80c8731c4a216442f906125fe45d4244824907ee54244268f5b0246540442d93e710aa1dc489b865327854f9e42f92ff22ea048c19b83f709123d0c43293e70792011c05384312b564d92a1bc8730912389442c885f04920fdca84906125fe45d4091833720424f147f5885501422144695885d2b2621d44268f432686219487b9436a0c34184695885ca0c3418443a886b109a21cc2448e2510b2217c12483f72a1252f493c917529f2497c844950125ea216c32a8fa726ce53b48868f3325e6219438690c529ca517441593d710ce37ec1ad921d26661f44aa8919ca5e7418443a886b10e61224712885910be09241fb9509109a52f493c917526ce44343d494ed1e663e9ca7c950110b6195497a90892a9a4de49798333263e50cc7bd88671bca4cdc94b922f2392435482e88511bf63cec70583c9262137963d587a910b6195442691752a9a4de42a0853f0a5a20ac8dc88791bf64dec6f28e53250d4d9e7d38873091252f4a7c8e2510b2540442d865510be4bd48308875049249e48ba83f710d654244268f5b21121dc47cf876f10aa21949b393d7263e4dec87a92a910ce519c87b951921de43ec1a78e7f282e3824a5d933a9f4f21cc24494bd29f2389442c950110b6195442f92f504920fdc435950920c221d493c9175211240848e48fa7266e15047308eff0ede532a77fce2510b221cc42f8249091252f493c917520c221d41fb886b2a1253e497a950110b6195484490211f4e472499b85411cc23bfc99f884d24be3d0c432931f10ce357ca3390f721f64d1a730c86b109a443441587a11cc1418643994bd29f25052a5ec8731c4a216442f94bd0cba21549eb865510b6092443590612116052409b9553217e097484d885caaa721cc712885910be0924845902127ae12241fb95092aa637ecabf92451fed554e712885910e612248cf8d2b10b94186a5e865510b6389442c81d31a562172a5ec33729793a5642f82491fde0d5c1a78e951bde39e442e80f1086e098c0ee9060a97b52f443a887310be048ca0a54bd90e61224712885910be09241fb886b2a1252f409194811e8552f6a5e8d2b10b952f64398e2510b20fdc24494bd10aa21941e484312aa636542048f4f008e4a8a7a7c8731c4a216442f83f7091252f442a83c908623e0c7a7885127ae41d4124886b2a120b748f6930321a240d410d843d23b2422aaa9c8731c4a216442f83f7091252f442a8865079210c47c18f4f10a221ac9eb907504925424aa982dd260640d47c08dc123da45d498051ed85ba219c799885128b221ac4268f5b21ee1e84a8a934323da4ce4703932b2629370621e8f3310aa0f24435884d10b2217c1fb82ad1b82476494c8eff299a3fc47f39175038a47f40ed8ef91a66428420e85d325a14c0e4338f3328b221ac426885f1fde0e4c981948124be5404344917921e9554e43984891c4a21641fb907510be52f442a8f4f10a221941e484312aa65164124936d10ce4eec7f783571bde3a5473c90a903ba422c8108f4b1b82476421e925d1b9249fa7a5c85125463d2c024926aa7774db44398e2510b2217c1fb8489297a215443283c908623d3c9eb8249206a4eec21e92e321164ac46da91d92b5a37041f28f4b259a361477b52e390e61224712885910be4d1c971536d90e61224712885907ee41d442f94bd10aa3d3c4288865079210c4aa9945904920d6c9b6952129663fac77f8d4503b639e473e8d851b823d2aa59d02129664762aa9d5ab10bd3d3ea5e885510e6389442c885f04920fdc91e54bd9a5621ac3b8860920ea21cc2448e2510b2217c12483f72a122174a5e8feb299a3bfc8e48d4510b63d3caa9884d236253b43d487ab0fca4abc8bc821b22a63bb483c852b206a40ac7f788671d2a563436e921f25514abe4398e2510b24b8c42f55539c4a2164ac988749e9f21ac30488730912389442c885f0492) (ReplayFast.packedGroup 6 0x4a52949d183252541c68c19070a4c7460c9314ea5881621c28f1c40110e13a862018870a3eb0c8c43851f7863621c2a6fc85f090a21c2a3cc40510e155061e18870a14b0efc438512ba256217a793c3f510e145be1f98870a7e74fcc42f4fc7866221c274ac33b10e143067ea90c0a9b33f54a6c550d9a925432824d04910d53de67bc8e94a90b521442c53efa7de2162a1bd43710e55676717959ca2b7456c435542fa85e2162a79d4f310e554fea9f886aaa9338bcaa44f319e623f1a77dd08f1df547fe5d291ff22dd404e5d2901322dd3c3e5d28f0f22dd4b1e9638f269e3f3c7c79352c9a5923c9a8fdcba523f556865d295a0aaf72e94abd54c5a57635847fe4e2f8492217a719ce331c5e5312937c85f24de21aa9acd359168d49bea2e926f246d4d661088b449ac3217c6b0812310d1358642f887320b221746a48d6110d212349ac4d6190be416442e8d6110b609744398e2510ae21a4246824d29a9358642f8e2510ae21cc8c18869091a37dc435877119a6416442e92bb049a415c60e886715c61f543e9891b1ac24294aa0887522863ffc772947929be0f6c1ab95a5279a3abc8fb8f75168947de42f8ba5155a21a42468df7225e4b247938a9f156e47bc5b7885d26fa3b0c59e91f722de55cc56a8f37167248048fa8ea123f232447df91e31d4a3a9c88893811ea647c472e93ab1d324f82aa0c86b0ee25504a7e953ea14b217c42b887310d212346fb885d049a415c43381c7214a49a442f886b04c638d4a9f88749c6b217c8bc8263235a38d26a9cba51aa54f5e35d86bf23694f4e8c193d2ab3b0554ace4d659aca21c29add35b10d5392e42f91831cd2392c88a550390be540c1268872a76733c48c18cf29a7b34f49d993d71a5621727f0cfef06b6489a9ebc85f10d621cc9eb8d4920523f8443a93a710b534f642f93b310d621cc6fb918327ae470438589072a8a21a44338d3d0f2e34ac42e8d49290240a443a884d25ea3f8492f908110b645e43b290f526f63ccc697936b28cd4e9e8c18655274d4ea699093a8a767217c0918868a7af217c43993d7090637dc42b8869024650529ebc85f10e621549eb885720fe21a29ebc86927ae34ac42e53d790be21ac9eb8873091a048c9d991c110ea21348c18d4928524bd46ff8ee710b63e1c432876f28425394383945d236a193c4338f5110b20d6c7cb94f31e4652d48ce4f8790be215443593d710e635247739179091a048ca148f871bfe4ecc8e08875109a011c89280d91f5247f48508e47239e36dc8518e491e7e219a6dbc85f014e048c7c391c1102e36dc99d95ab0182469a9d9c85f10d64f5c43a884d10e6460c42a93b32a0e21a4091848d2a8621746a4942925ea3e1c773885b2526455c3b28fcd0ede21644328f3f224a0cd4433948d014e39247db55439a56541e42f887310aa215c83f8868a7af4f5c43454d990ce3074a6c53d790be215443893d710ae048c19b95072a8651d443994fb1c4a2162a7dc85f10e2123c42a8f4329f644e2a3ac85f024621d4a3a902910e551d642f885510e24f5c42b8d2b10b9550e42f8871091e048c8709542a39f389442c550790be215443893d7091e215c4358f510f2e21cc433835b2a0e389442c538f965a3f14595547b974a3b0c59e901123ea3a84ab98ad51e6e2ce47df91e31d4a510c8f78f0f22de47e478f8f27153e2adc5688f39166a48548b88f5326ba2f9ca608ec128f648249c791cea63752449c05359a2ea4982792cf2526b13da60c48f689d33555c74c913ca0f73cc483d8fd49daf3c04890538190ba2dbc9be95949bef21540e3824d1f7621a2946d18319e2334c4359337251a450c6fb93809fd7217c1229510a86f352450c93cd04420d5c7e454e19a56215aa75c8731a9253aa8fdd1fb1d4142767969575167a40449008b47167244bc79b8a9f2139460e8c188689ac7216442b81392196358c95252a7a3922174a3591b7a36e4a9a734d175222a39a47cd518390e6217c091918310ea40a442e94e1286e215c42f8feb0246460c43a8ed71ff221cc126848927ae2154a93886710d64d5c19b87711f8a50bc428931b1e6641a4a7a94891aea51d4857d0af01b94c6e439848910be50dc42b8ed72a4e219c9eb88551fd6048c8c188752636216c12692f110d61dc49ab83371ee617342e193231f8a50bc4288f011b3a445491b8809203a46147f793a31cfd460e439848910be50dc42b8ed72a4e219c1268feb1dce45e49eb885510d6048c9ab8d9d066e1dc4426953f29420d3c8c18859204e5454428880f1caa54b49a291a721be5274a7a80c12b2d460e42a886b049a048c9ab953f109a3b9c8bc87710cb2460ca6e917724ce3d84a4e8dc501ad5456439943710ae217c7f5812327ae2154244886b049a4d5c19b87711dae2134a50834f06ae549c433953f0f423f14a178851230a410cad3859d10b6437c9ee94ed9d9e3f6276bc8730912217c09183f710b2416442e92f510d650dc42b885f27ae21543b88873091209347f5812326ae3b5c43a833707ee216432c918322ee52746ce926701ae3ea4a768f51109a3e6c773917920b221747f08f612a2a219c1ad8f23208e35041fa930b1f65460e2d6918310a13b5ea1b885710be21cc1fb824d1dd23b9a7f5c85f024621cca1b885710be09347f583f710b2109c21293d70912)) (q (ReplayFast.packedGroup 6 0x4884342885120be2164748904910ea3e7c8f18dbd1ec60fb46df886910ea3e7c43292eb256a444c7eb819105c600cca635049a552215443492eb1dce41247dd4f319c064cf495d92a910aa3bac42b937d15c63b0c59e91ef155a36cc2288457089640ec42c83dd10ce3cc4a12957315aa3cdc59c920123fe2dbcad091f928ca488434288511c3e387470d90ad17e6219482f8f891d22340c22a8f51227a3d9c9c29557168a3c7c7df8a9f2af62adc9c08f5326ba36c47cf9481236a21d4ab7886919224bac824926d2b12017c88194c1273e4bec0088033011e4052824d17529a641226d8c4571dce21a271fd46527164aec7208e3f0ed236c434193e324422164385933ca2fb4aec7ff8eab10ea546c7935385a53e4e129f7d13d10d24fbc8be95811b3945f621b8875255221548ba88692b0221ac7a88d4922fa370c97590731a694fbe6a495811f9147d689c8f9f1d3a49a2886c8691f8a3ba4886887324a65352a86c0a12b3a4fcc6a4843f2a1a36e47e391f527dd3b964348ee510ca3a7ca87933d2552215492b8ebd10b64c0496a923d21323de68ba937728764fea772cee50f2e21aa772d2a910aa495c74f950f267a4b2c7128ebd10b6352477288751ef221ac3048869222e370c69a93fb1e66522c42891312b5652146c8923d1a61522e91e948aa6df076c09e90ca9ef33a7ca87933d25524b5442a4ee5a4ae3a7ca87933d259640a475094f924a23b947bc88689dcb4aa442a92571c4a34aca878f931d3e4cf46a492511dca4dbc96591e31d423e7c76793fd1ffa3d646fd8db503ba562c9568e7906ae21a2a87ce2510b13ade7128858a41b4b1c54f8ab715a23ce459a921522e23d4ca4c8e792926483475b950eaa371dc442693d29d3f3a7c43492a924ae3af442d8d49247a546cac992f510ea215491e8e8f22ea194c435953f0f2e21343d091ab28e24ec494a8f3d1e66499c2aa94889d3f21a492b8d491f75528ea51885e9bef37dc42f4e699cd2217a83fd07f10bd3b5676a885ea5eb4bd442f511da23a217a7bacf7510bd4bc6978885ea7674ecc74f5341974a4d02839d07310bd5606ac0885ea943528442f520b974a482a8d6d1ad10bd51f65d2947c9d973b2c42f5487a90e217a956d2ad10bd5356a6a885e9dcf3b9c42f4eb7974a3ada7e8cfd110bd56aead5885e9d6b2e9475a4f438246217a818d03110bd4d8e091885eab232e94ac853bf974a4efa6becd7d10bd3f767ee885ea7eb4fd442f4da9974a36a2adacba52b694e0e5d293829f1b3e3442f552faa5e217a8f3cba523cd4b5696a885ea2db4ecc8b64ea7974a3a9a7a9cba51ea53a8e5d28ea2aadf4eccab750eb974a43aa80dd01b10bd549ea93885ea2bb2e948ae5545aa8a217a772cee510bd535ea6b885ea113422442f5007a00e217a9b8d37110bd3afe75f885ea2f345e442f520d974a48328f0d3b323c148265d29208a37346e442f5199a332217a8bfd17f10bd445688a885e9ff73fec42f51b584be217a7cfc26310bd44860e4885e9ca7070c42f5343822e217a9bdc23310bd4436463885ea18f08d442f5459848a217a774cee910bd48f6091885ea53f097442f548184c2217a7d7c26910bd534e13d885ea4df09ac42f51398906217a8c5c1c710bd3a76126885ea4a7123442f513186ae0ff4898525790be12344344ebd90be352412e8ebca7db21549f69256a3a34aec931892b23a1548ea91953b24a54aa6435886925523a7443352a990be4aa4091902910ea35249f9918b227224a483f885721321e5c937886529a64cf471288589d3b217c9548123205221d46a493f322723eec8ba907f10ae42641ad90492a124cf47128858a273217c954907f10ae42647dc91391c4a21628c5c85f20fe215c8c5933d1c4a2162987c85f261e3a728c5c85f27e63eec8ba907f10ae048c84c950929a6462c7d752a990be3524434848d2552215c0918ee710d65204814942925ea45e443a885b109a4a7c69e92bb1ac248f4a84885128b2431c744910d26f64d0c3b28e532a22155489050c790be4aa442b8869091a3524773812325ea40a443a929f1a7a358495d923d10b221aca8490c7109a52047dd8f9f236a3cccad593631e8643b27cfc85f10ae2144a2c886b109a3d6c6b0885902463e7c3b78fcd10ca3b2c19a8ecf01b23ea487290a1268639247158dfaa53f217c435884d024650a442d917910ae52047dd8e8f0ca605f40bc93d3252a4ec495d8d612a1247248da93371e661524a4454538e0a1fac931510da21a21aa954c85f10d212346a481c71f7553fe42f848d29fe37daa88c7e50caa4a5287bc6530fca4a52863c85f10b208cc863510d90d221d4886877127a64aeca849136a21b21d43f288551a7a4aec6b09509221a48f442f87711a7a4aeca84876f10ca43dc6b088592a224aa481090cb03ba514c92f917904364a7c7e490fb10e656ac78354538246217aa88c85f02465442954c7711a7a4aeca848d610eca1d6c954945321714aa63ad87650ee234f442894592576542495488731c0a1dc43b2875b23e1514e42f8d3d1ac22164810813f10e6514c9548e0523e20974a6a4e0590be381473f8e77223e3b9a8f8c85f1a7a202c8f89179223e466c94551f190be21cc7738868a1033a848e2522d9cf221648d388591eb23ff40f0922ca307460c8405295a306) (ReplayFast.packedGroup 6 0x34d2a14c8571c4a217442b8e1b1a9236cc9e2942910b6194442e88571dca219c43586091e76386c9f992a91a9236ccad993ed10ca12ec428936f20a636e488b8868a853217479d93f31a9236cca1493ef019e45829f7ce2510ad386e70d8eeb10ad386e42c8f3b27e621746d98e1b27de21a49758db89c37386c1ee88671e764fcc43a886b1ea245243ba86db10d234d48ba8d9ca29336cc70d88751e76216442e844f07b60f5c9f9886b255235247a88865259621a46e1914906ae0d3c6dc913d1ece40c469a949b1e6648f49308d31035a364473c81e71dc249fa818d1751b393cee70d887510ba21ac6a4865d0ee2213479d88591ac2460c43491ad24a6535279dc85d1e763e4c42b54719d7e06a48cf4f3b8cba217443587711c3621d44268fc5255236cc7a886091e7651c442893ed2062216c2aa95109c3721747cf8d491dce21a29c3c85d1f3e10dc6a493869b6736cc434538390b62d1489793829b6736cc99e8e1b1dd2115c7734e1b9c3636cc99e8e1d10ae0f7460e886715c6387c681845708aa11447a888752ade45fcaaf9385168a21a499e92bb2abe2dbc793885d279a4b2470192a9155a4274ad0937d225e55cc56a8f3716723efc54f8ab723de3c3c8fc8ad11e722cd490a88590cae36ac8ca886b1d564bac6488d531cba503491e935720913f567ea940f1b0e43043af85cd0fde39ec9428bf2a2ff21d46d9933d10b2216c82c93859b66386c99e88590cae387442b886b07ba219c22b844b08a22174954929f270a45fc89e932525d621a26d9c86b1c36115c22892bb0cba1dc44348db310ba499443a884d230646b4a6a52659b662174932886908ae3b9a6d9c86b10d2386c3b8865d08ae114495d8db30e0a514c931885b0fc63dd443a4db3a84e4b2470e885707ba219c43588691c361dc432e8c1d15c6387c6818e0323de115c2258db308aa114495d8f511e9a498c8388f831256324443a91431ffe47847ab885b168a44bcaaf94c9153e40b41fe9575167a404480993d3235a2db4ad091f91f7641fc8ba81a903422ab45638ab715aa2b44a418f3916722cd47df92152a2e3a340488e7b1de64be40f08d532589545e91e887510d61dc432e90cf2a2e558493e8f3310ca48dc26390c527b2395c91853d390d2115c7734f5790ea54949378e7b1eae3a3486783fd20b221627a6ce1d10ae21ac434845508a23d448e08f4d10ea21346decd9d20e644527a6d2bb1e9a21ac70d87710cba115c2288f511b7a21349e9918310b62104937917f226d36f6681914323c2387442b83dd10ce21a4648870d17e62194a138ae31c36387c701845708aa11441fe8dbd2a3e50acab0885b1d1a44bc7da8e7b25f2434c2a99464a1a74b247f58aad1e5a2a7c55b8ad72aea2cf4a158b451ffe334c1ee8c1d10a2524c86991112352482c75792c5199255ac23981ad229936f691e8868a8cb53c47ca958c9c3b34ac775933d1c3a21a442e8ee510ce48f4aa24e1d9c363bac99e865d1a562174435877123a221d4ac988689c372154954885d1a5611446fb88569c3f115c22892bb1c3e386c70e94651b7a3cc442a92a910ba49e4a708867271642b46958def10ca3b14a7894d11b7553867988855255221741ee94e09e6336f4798886b0ee242944344dbd90d23cc46de933d257634f4775885707ba219c42c886b0cae519422b922115c6387c70e8e1b215a36cc7a88e3f284a3b0c7735383a3524e0a761ce0303422b1c7618b3d23de462c556957315aa3cdc59c920123fe2dbcad091f910ba219443583dd183a219c0d68f8908a2115c225903b07ae36f499e88591f723a446818db308aa4aec7a894d31f3e4a7c43a956f10b62d1498b91951f7e5034abd8e5d10d23244855944325824baca4c8c151a5e4b249038a9f156e4e048ae8f53273e2f9c8b6913d03ce49fc6a194f11f3148867988dbd267a416442c4d3d9e6236f499e885910aa4aa482c885c9b7b114495d8dbd1bee34f442b4dbd8ee221aa798ce9108ae112c22a845125763cc43858dbd2442217495488550cba498c8388f83235a24ac7ab887510d24ad40d088571a5a46641c7925ea44348846958856a443509c9648dbd22ea3cc438594651d22387470d8e1f1a06380c8f78457089636cc22a845125763d441ee903b1f1206c46fb918b2242394c0d081ad10ce30744358cd324422b8c32e8aad158e42b471f88690d0a498c8388c911e5a42747618865284a3e0c4958ad5167a2a7c43a91431e6e47fc55b95a51ffe478459c8ad11d5e3ce459a920323f647e482f8f571ec60df41bc90cf27b23b446a18d51246e444411886b923ca2db46048d52a0bf1c2ca3292bb24421a144288e1f1c3a386c856886520be3a44a699561007a3c426decf310e16519422b844b08a24aec6de8dbf07ba40ec7c48df710ce488432e886920be1a1493190711f0624ac43a915526023ba28aac87528ca3a448a691551eae03546f78fad219d36fe69588569b7b3cc4385845708a24aec42e92a910aa197493191ad24d13cc699e885920b23cc48e08869214a45d47a8845508a22174824d23d20e640a469a8874a14b4cf4775885708a23672798d33d10b23cc482c885c9e634cf442c905908a2115c99e8eeb10ae112c1ee886708aa3d447988e1f2576387470d90ad10ca4294a32933d2552215477588572076)))) (q (q (q (ReplayFast.packedGroup 6 0x47cca47940b1bde3b148c08f931daa45d45b68aad27ae3c3c796909d18124af4ad092c117d22ffc60a92072b06325478e920518222fec5f2957b1f7e2ce479b8ad515ae48fc7228ab69afb21a491e9441219a3fbc95d933d0cba21ac3b8886906b6219ca258851029a41c41a7902d1d3a36cc2a68def1d8a46048ba8e9d2856216c43492531fd621440a6870d10ca470477385550a924e44050803d1afa513c8de93052472454c99190690ff64452838d0cd1fde4aeca20933d0cba21ac3b8886906b6219c838944b27324484729925326c63fac556942725923a748e888752856216c8978a9f156e514c5a28d03228647847ff92631f060ff41a78c1d089a32446698d2b15c60fec70190291fa235f45b69493235256943c98e3f20264be4a4790f11bdd404e8f7909d20263cb456b8f3716723efc8fd91f921d64d02878c85b0cba302497c86bd21e252e493a85d70ab1524e43a88692222524c6b68ed0a8973e54a255071a73245d474e9441267a1974435877123a221d49b1942b168a380c8f78d2b15c6509c96492bb10d2494c7f58aad213a404c796885b225e2a7c55b8ad71e6e2ce47df91fb23f24334681914323c2498c83883fd069e0d6c60e8867089a3fbc6488cd307f640a46be8b6d2af64d2c8c49061284656547a9534b90ea21a47e8954d26f244847299175168a47bc9648aad213a404c796885b225e2a7c55b8ad71e6e2ce47df91fb23f21fa48a191e11ffe3e0c60e8867192221ac3b8865d0a9e46e492d91bd0a86172431d85cb26464d2c6ef90eb23524444a498ed11adb43748678d6d24f9377e669886b1d5e4a346658e570f7a377a9ccd441260221a29b1d36310d14336a208869219a4c029a0d3411d5e56149cc50cda8824cf432e886b0ee245d482e918b219a4aec43492531d3a36cc80b908f1e86546c43a95332a3e41c491e8ee72a6e44cc6be90d9234e0cd4799944f10ca46dc86284c72462521c72b8e6caa3f21a491e886924a63a74a8f846f1dcd3d0e8c5917528824cf432e886b0ee221a4929885b1e86534c93788751d52474442692432a8a3ccc43385552ad93d0e4348e9d1dcd43367c99441a0b22162708c85527e6216c3288f8f24b6131c43292cb1f06384443a94410ce24332708d3f310ca4b2c6d9925d08d63b9a6d5cdab23664cf442c529d9fbe549c7f7929ca8973c046f75581a11e42ea94ed29d1bdd386e92988689b6721a46d988551c3641fc42b4e1b9b6621549548d2b10b93a2684c9198a6e34dc47444db39b66216482c8e1a9b67386c6d98d2b10ad35566958856ab4b5694a118ea71d5d41864348fff1f7a418472e95a51aa936ce434923d1b6621acac08dc31f8a512c708885b0ca23d0c43a8e2f26ae417498e90cb1ffa21949a98d4521f1512e70d94272592384442d912f153e53243288b451e86450c43a83dd10ce5604669886b183a0f6c7178db31ea2512c695877110d22b8c9c78c911a0655d48f78b3d23c240448ff8ff929f250149bc954d24f240a455681a116da2adc56395a115ae520c56891f916723ce47df8b35242a153c8148b6d1c5e497c7ff9177290e172c2e4934b1aa63abc6658cc92b4a1ef423687af1cae3f248b38fe09ff321a471795811ff206a47dd4ff987ba219c435944b1f8a1dc4708885b2b0238bc6d98f511ff22194263870d0db63ed27fccdb31c5e21a47e28ffd1e8621d47fc90cb1a8a469c6b891e328ca3fbc9b09560a3c736cc7178fc5285e2142a25ce1b20b23d0c43a95811b66512c43292cb23c644f409c8ea11c5e3ff48d38db31ff221a2a25cdb31c5e3d0c43a83dd10ce560443583d71c361dd436d944b227a04e482c8ffd1d0a53e4069886924be47149509081200a11c49168357210d3a166d98e2f1c360f7443395811e8621d4708885b10d61dd436d944b227a04e426390591ffa3d447da91c1210221a47fc91a69f6b46cc32888670ab24d84a17852f0a5214ac7f5935710a250d47da8e84a89736e48f191c12596512c4289059285d38467a188751c5e49bc7084f43ab0221ac7178db31e86216c7e2932f227a445c98388651d4a213494a4ea59d4a4b2a94ac8691b660f7443395811f8a38bc4358dc31ea2197494a94710e164e2c8388ddd28ca50bc4284ddd8cba38bca7c940526ae153c6ee54719b663d0c42d83dd10ce56044348fc528e22db45a3938f1c36509c96483d707b63f04adc8d2b15c655d459e90112b4247bc7879117260e2fcc717932f227a21949a492bd1e6621ac6e18c9123662a7ca928e7b1d1a3994a7c940524f242249ab90f9155a0684a9f8ab7158e2b5ca418ad11672340c79c8fbf2ade2cd4abd921517ca45c45fd8f53298232149908eab107a44c46f54e659b6656047998e651fde3e348114e659b663f147179465285e214294ac7050fc64a5288bcdb31c5e21a4ac08f51247a3cea7a1ce1b10d619c46d98e2f10d23f148d98f431e660f7443386d9260e219488b8f512b0248f443587710fca194442692952a3619c47f5935724be41746ee8e65219615141069336a22f21a47e2865107ba219cac083d71c5e386c6d99117259636e47c1913d283604e49978e65231e454c945852f0a5a14ac2e48fb522ce5634a7c927924be34c472992ce9e8736cc71795811ea23d0c79dc86b1b863cea70dc85d1c363e4ca144f3ba6ae) (ReplayFast.packedGroup 6 0x440c8be938b0d0a4a1c91387c3221555d677593f320e2217495488551a9250e442b886b267a21647dd917522de526c3ba886521c630744338c911dce4a7c42d92bb0ca236ac2d692910c262fcc25d9163232a2dbc5a2938f15c62ab4897957326fa2b5479b8b391f7e55ec8f78f0f2aea2cf480895a123f2340c7cf956f1b66425c0c892c9153e2adc9c08f53271a53dc86050e3a47a438a9c6c77517e6215c9c68057183a4a947c490c0a2df4aec838885d255221547758d491dce4a7c42d86512872215c6d5933d232a21648b78f271a063e7cab7886b27e63eec8908ae3225e21d45a29175236a52048bc923d21322ab45b78db310a2415496195b3183a421caa58d351e6651744328bf3201e4bec02b8f40a5f7214401e923d1a6232449c791ef16de3c3cab99575167a4044ad091f910ba4df456a8f3716723efcabd9443242e440c5f28bfb182e481c97d94c12b063d4c64a93811e3a2adc9028a9f18223c7c6038d6f1da14bee91e939f25f6023c7d080e0a2fb2dbc9c7885d25522ab442a912f2ae64df456a8f3716723efcabd8be517f647bc7879575167a4044ad091f922fa4f3498d94c0a01f4aec838885d255221547758d491dce4a7c42d86512872215c6d5933d232a4fcc7dd91751f3e21d4435885120aa426491e917910b24b0c6d98d031e4e45bc5b790872a9634d47998d310db21134ad99021033e3e24948900f27f652d48a385cb0b9218e42a7953b2a463a1c8b3554b90ba352442b95b3183a3eec95488551f3e21d4648938f23de2dbc94f8b451e1e2ab442d912f2ae62b8caba8b3d202256848fc937d15aa3cdc59c8fbf2af6510c90b886b262e55bc89091b5290245e47dc8775281a552c4328e9b1cba00f460a92071d8a3da49528f8922fa4f348ae92c929213da65b7885d253e2d149c795732aea2cf480895a126fa2b5479b8b391f7e55eca218c15240e21948f78f0f23f2485ca40821d1ed23d9c50c8be522da4c6e964931b1ea53b165f988651f723fbc60e8ec500ae449c881910b17ca1f0c5fd8fe118220a4c902904b1e6a0e1c64a8c831e39421e9f990991a92215c42895b3183a48f47138c911a063b9c7cf956f10d63eec890937d15c621d494f8b4510b645d48da948122f24e3c9548aad10aa42ec84391992092423c110821f1ad63ee43ba876920ca286476890ab2a96219497e92c922224244a2d803d1d1a3a9ca9a80e11f1250f4952805725f556ce4358d491f7645d4954885506b64e34824505590ae41c442e929f10b63bac9f992a91a9236cc4339055208a01ac432821f254a4084ad952c390aa216c32893230f1e1fbc2e692c31ad150e67758eb7267a3baca6b8fb920e2217495488551a923b9c94f885b0ca24fcc7dd91751b663b9475b943910ce3f14428835b2a1a1192775d07110ba36cc77594a310d2443495d94ff1dca406c43354ff90ae41c442e92a910aa197477594a310d23f1488692bb29fe3afc42d8d491f7648f4ac9942f22ea21d4428886b20b6395488e4ebf9d7e477c8cf510d90d2528c838885d255221546a48db3221a3f7443a886b2a36216c94f94d4a41b2fcc9c791e7241a35e49cf510d90d241c442e835b10ce3b9442b94ff2552215432e886b221a46b47cf94a723054436434907110ba352477354a3a4a621a2775ceeb24a621a2775c86910b23584838885d2552215432e8eeb10ae53fc43594a32306213443a910d23e9528e838885d1dd6215c8d694a2a0e321ac8388e2f1aa941c682c88589aab21a49298d5520e236cc695885724f256c474e8f2b10cd3a7642892531d3a37dc25d865d29fe3e548388db3286a4a74a7c94052aaa216ca158875109a4d52aaac8512aaa19749c4954d26f250d425d93350b92172c85b8f2b0f1e55349bc88511e02566494386d9093240f443c85f51d0556c6434925322ea3eea6aacd551a56215a6aad05910b238bc838942ea4f33fbc7ef4e9da1c241649f98e9d24f221a48388d552b6221548c5886b2a12215aad8d5b11aaa4fcc74e90711b6621a4795886710b253cc86b927922ea50144358dc30f1e1e4c73c8d9710b63844328905c9cf3216443591751cf240bc4288fbd27aa216a6aad3f31d3a53e48388db310d22164a7990d724f245d46aa95b1280a21ac6e191f71cf242048178ffd1eb2214481081d709764ffa840d1a710b147de8fb9081238a21d46c88e0f1a69355642a918b1aa9566632888672a9a4de442894352b313a768388d2b10ae3a748d9946b10d24fcc6d9929d10a2497486b93711f8a05348178d63254a432c6bc8d9723ee42046e682251dea3fa477d5371a0b22162a35d0e120e24fcca3593711d8a42247f78def29f25292844d07127e636cc7ef546ba0e24384695885728d64164a17546ba0e23b1442a90e11a56215c8d9886927e636cc42884bb20b23f7ca358f2b21ae4a7442c8fef06ae219c9bc954d24f242247c9939522ea069c43592a71ffa432c6e18d451cf2365c8fb908110b638448e286510bea17c43c78f831c2644b2817c14d205d41c68388d2b10ae386c6fb5071a0e234ac42b5071a0e2154ca2083fd25764cf4435877110d241c43858eab0e1a2fcc4328705219a0d6c60e88671a060d3c7f78c911a562b8c1fd902d1d3a380c8f79427259236cca258851029a35f443a956f2a36213442d8b472a4a)) (q (ReplayFast.packedGroup 6 0x21ac4269115224240045639585033e35ec87e8335277e51745f950fd90ea21ac426886521fa4e82a3fc85d155a3df4a3f91e523523a8a9cfd2cb190a4e7c41f900d23824a4a9dcd2cb28b221ac91e887324a621d473e951b10b644d442e8d2b15c6509c5b6941f1a0655bc83f8aad26ae3bac5008c91109a1dc49c78f5129e64ee4728908f1e663e6c3d290431efa500475a8c83273e0e2c806508f90ea324443994591a0655bc9658e7d10d6546c42d8b47247a494c89a885d1a562b8c728908f277221447a894f326ae41fc775884d0ee2522ca928865066a438c9878e2727ba219c821934f29d9423e92994591ea253cc91e913516da39f49c7907f155a3bac500941f258e4274ad0885d1e5a509c7408f2515ae520c59c8fbf2af62fac8f78f0f23f24d5c965908f1b5e560482283fb1c2e219c8ad9590aa4b394443a887328b2340cab793b924a63d44a7992cb1cfa21aca8d8ee722f221343b8923d2a4a4a4c7d98707296a5112a92ce7d10e6494c428948b28b23d44a79923d10b644d45b6938f20fe2ab47758a01283e4b1c965886b10ba34ac571909d2b42509c74095251a0655bc773917926ae324443a884d1f061f843f18f7d274a47948b88f531bfa219c9d4835b233137f642893271e0237f29d4d23d24a6216c89a8b6d168e4e3c42e907f155a3bac500941f258e3cb4a138e811e4a2b5ca418b391f7e55ec8f78f0f23f251644358e7d26ae4b2c3b88fc510ce4ea4a939223283a3f2c1fd90411af64f448f54e5190ea21cca2c8d032ade4ee442892531ea253cc91e92cb1cfa21aca8d885b226a2db45a3938f10ba41fc5568eeb1402507c9638f2d284e3a047928ad729062ce47df957b23de3c3c6958ae3213a56848fc95251dce45e49ab9301192221343b88fc51d2e1e4c7288e4f26a2219c79c9527208a0d6c8718b35211e219490a84c122e246e49258f5327524644911941d296e4a4c91894611f061f8c8398edb20824e94068913b1b963572a5bc8752382200c38394b71f2d4ee692994591ea253cc91e92cb1cfa21aca8d885b226a2db49c7907f155a3bac500941f258e21746958ae3213a56845a38f2d284e3a047928ad729062ce47df957b17d647bc78791f91dce324442687711f8a02840a6959d2a624e449dc941121d24d441048207273e470485d8f3921662a549498f8d166a3e948d487e11e664854a858ea2a5974b2c99e8872a59721ac4348e7d25961dd4a97885b10e64e4c744923d21323b9c7ba913f26ae517443a834f1a6a3d447ef552f90e63f1496593931d1254bc89590711cfa21a491e90991f76443c7738f7928764ddc8ba8f83042245e481093fd278a500c8e4943110ae0284053885110d616742d9945d1aca21d469a8da31ea236bca2d901b21ae497443391a725fa1e3c780867b264638cc6cc8f8f2b1a48cc9448f85251e37d43488dd71c7237c4394853725b21caa6b2d3931d1221a47dd8e7d1f8a42648ba9071259648f49bb94031aca51dc8d34f79a5964e4c74490711cfa48f484c8f791f754b2e9c98e8910ca4b2c8dd95411b6621d46b2947910ae21cc9f4846708d611a421a84372556469c42e813920b23ff29f4c87328f2215c6d988751d1221949f48e95272654bca71913d270e4fec09c9509285e3ff44288ecf29e237bca7c9004aa133a244328db310ea51e442b93e910e6538c82c9386a9c73a249c9925ca7f73a246d988751aca469c439947910ae21949f49393227a4e1c09c90591ff951e6439907122563a24432886b1cfa18248dd8fb9259636cc43a947910b64e4c9e293fb1d2a21a491e900529c536ce4328db31d1221ac74a93931cfa21a491e950924be3cec8398873069e36426d9c86510ae368e7448e95272621a491e903310e636446d1834f20e654a46d94d919d1244ac9c98869247a4d5c7e291bb25963a5483894e3227e216ca0191a7014e36449b282b11a6144fe895923d1d1244fc8d39092a72738bc4395213a59244bc54f8ab715a23ce459a921524264e4c5a24e89a7e621ca778c86b281a3bc2a97d52f27e621caa97c8732a5e21d4744885728b23fbc73e933d10d248f484c90731e763d447ef552f9d12215ca2c8fef10e64cf46b2952f1fbe21a48d38fc52b6e4c02744c8731d1221d499e94df1fde4942744c8731c5e3fbc99e93f31fbe3d447f78e891b674cf49f98e2f1cfa21a491e8f3a9d134fcc7998e8910d144ae7758872a0e341c499e8872a0e341c47178872a0e341c4434912b1f7541c673e817f29ae21a273ec85510d239f442b907f10e539f642a8d2b10ba4aa443953a1a886485c60f886717e255bc64893a127be39f2906ceeb10e54ee604b93b8a3cf4e3c8f3932124193bae4348eeb27e641c442e92a9155a21546a48db31dce3eec84c923d22f24a7ca408f9f236a45d442d8b4510ea19448978d032872215c571912110d655bc8b791c51b72402c795925d1fbe53ac7c18867183a086c10f83571eaa4174a4d92c310a23cecabb8f3328ba4a944328bf300ae4bea82ec85920ba432a7aac85b10aa3d542e191daa2df41c442e92a910aa3bac6a4943910ae21ac99e885927e63eec8ba916f29361dd45f988651dce4a7c42d92bb0ca236ac2d6929127e218ec7de91951e4e340c7cf956f22422b8c43a8b45236a52048bc8c9121c6219c9618f012aea) (ReplayFast.packedGroup 6 0x21a2909d253247a40caa0ad41524254e0ea0a9382a8b3516475b4d619ac23cca83dd07b1e654276a0a909ca70350549c051efa3de3c3a939d2731e6535fe6bf8f32a5d74bac799547da82a51f28afd15f1e6545168a28f329b5350546d44d699ad23cca8cad459232945668ac8f32aad355a479951c7a38e3ccaa04d4091e654c062cd8f32a38316b47995059a0b23cca712ce251e655676a0a8b389f8b505459e55318c963cca8a1c6231e654906870918a9f8f3c9c7e39240a4a7494c439518b9e66462c7128856a317462c434887324a63eea8f7d1ef282b51645954f3390b25166434887328b248f4799941510ad3cce79988731dd648f48a188512a6221940508fc52b3a21ac8e0930122ea39f4a2c91391c5e4b2c97894a12a9250bc0a692bb23a2498c7c1959306e20d3c7fd84352a66219c93e9529035a55c49ec91d70cf2359c9158eeeab2721cc77594592b262db473e885d284e4b249c792cb1a562b8c91e91391fd62ab484e95a1140238bc7ba885b225e532454f8ab715ae520c59c92bf2af62fac5a291ef1e1e47e497894a12382450c4288fc5285e340c64892bb24c63b9c8bc9549245e4ed41fe8f3301424c048ba8fff26d2518c7408f911c5a48ac93391a91e7218fc72b8b35251a48547514f3390e63bac91e914310a254c4432886b28b244e47178ee71e66517436d8d2d10ce215c1ee835b21b1450e43591c11cfa21cc7758e2f28b244e47ba885b225e564c42e942725922a7ca648b45271e47bc5b68f0f1dce45e49809175247a4b2c97894a11ffe280464891431a563fac7258ae3155a4e247998ab7213a17346ba948b1e262b5ca4195a126d246e48b190dd167247e474090211efa024495f91a923ca5314a27957b24c62fac681863f1d464a328a1d4592b26217469588569c973244669886b238239f44398eeb1c5e516489c8f7510b644bcac9885d284e4b2454f94c9168a4e3c8f78b6d1e1e3b9c8bc930122ea48f496592f129423ffc5008d2b1fd62b8c5569389156e42742e185cd15ae520cad08e4b167247e442692bf2286340cabd91e117d653cc91b8f8f1c8239bc7398f7d26b646dc9098eaf0c723a8c4f48e149f1f21cc7758e2f28b244e47ba885b1cfa4c048ba94a125964bc49c485cd247a3e3c99a8fa509822194871920d1d96219c76780a701223c048c286891e5e5582a79d2cb10d621348a18d0323c221cc7758e2f28b244e47ba8b45271e47bcac98b6d1e1e39f442e9427259234ac571923d1fd62ab484e95a123f2216c980917529424bc49c485cd0b863244669912f1ffe28047a887b9264654cca798ccb10ce307c9b48eaf21c656d44328c09098239ac99a51c1a38239f44398eeb1c5e516489c8f7510b644bcac9885d284e4b2454f94c9168a4e3c8f78b6d1e1e4c048ba923d25964bc4a508fff140232446de886517e21c1c9bb8e7f1a563fac571886b19a62ab47b991bd28ba2adc84e85cd15ae520cad08b3923f24afcabd8beb1a0650c4428916326b63df47349213109a45c48a18f5323c23abc751947b2352477474094d927b60f74a7954319f8a21cc7758e2f247a470473e945922724b2c9788dbd10ca4ddc980959310ba39fc8dc9021286221aca2e8feb200a3dd442d8ee722f245d4a5080a12a9241aca17944f07fa433c6a58f9722a6219c3fd956c9cff21cca2c923d282a215a6ded4592b2621746de8d2b10ad36f64398eeb247a483442894592272438c60e88671922470473e8e2f1eea216c897959310ba509c9648a9f29922d149c791ef16da3c3c980917525964bc4a508fff140234ac7f58ae310d6334c5568f73213a2adc2e185cd2b422b5ca4191f916724afc6de884d100e450c68191e1230a39fc9ad8f7d1cba3abc9098d529b7b21cc7178eeb247a21aca2c91391eea216c73e92cb25e24c048ba94a11fd63dcc2e690e310ce170c991920d10a240147e28dbd222a0d5c83494f5234e42ba906d20d2a615166a2c885726f634ac42e537ba6f6516442b8875259639f443494a121ee4704435884d0c1248f443992a91dca3b9c929930f10ce4a7c3d087a521c6216c7b8954710c952869658e7d0ee221aa87bc86b26f621d4965884d21ee216c94f8ee710e543de96590f71cf95526050814d2a91516643492cb10ea5164435884d1cfa1dc47e2887324a652849dc92bb285e415c428886726ae470419a944710c94d5e73e887528b221ac7e292cb109a21cca5093b9257650bc428923d24a64d5c82b88672a7e39543d08ee722f24c0483f8eeb0ee2401c9fa95031c9a4c9cad3885b27ba437ca7653f5a8b24b2c4358e7d247a4d5ca9f8851109a1dc488a93f529ea216c9ee8ecf272a3f6482154a1a8b221ac73e923d24a64d5c965877107fa0cac1ab94a0a77351644358875259639f491e887324a64d5c42693b9226e1e847ad951b10b644d45b6938f20fe2ab47758a01283e4b1c42e8d2b15c64274ad08b471e5a509c7408f2515ae520c59c8fbf2af62fac8f78f0f23f23b9c7d78d032ade4c0464887711f8a4e7ca3f8e9726a23ce459a921522e23d4c76091a9152a3f0410393df272241f2760d38f247a494c89a8b6d2ade217483f8aad1dd62804a0f92c71e5a509c7408f2515ae520c59c8fbf2af6510c8f78f0f23f24d4479c8b35242a45c47a98be71d824824908917310ea))) (q (q (ReplayFast.packedGroup 4 0x41944328f2721c6307468191e11b0e55ba980c85510b654c498091449b0f3adc799937d218e462c55695732b763f1480895a123de47e456a8f372b3a3efcabd8d8710aa1da45f9944326ba305c903921719a648f4500940d1cba40fc990907b1d9a4d948f3947d1f4a00f48e08ed6a38f21a491e8d35238e362a6b4ceb71ac2431c8c5885510b654c4492878f0f2635a47d29273232a4c8c77887ef2ad2450ca044e539d6e431c72991b524d14e0675b90591e66431c8c58855225e2804556937d270245c455b9415153e3f949a68ecd258d520675b9481268640ca6b0c8691d6e358497588731dd6490442a93f31a9238a474892bb1afe56ac7dd8ee7247a535c8e2917522f23e7c94f93651f723e0c435887510b63e94a98934524b645647aa91c71cce215ca938866a5d7490482c8eb71e6621a442a92eb155a438443592531922358495d8dc3238a3e0c4398d031dd635245008fbb1dce45d48bc8f9f253e4d64a1b8cd31a7255bc42d91ef259247848979531153e51647aa8ab710ae2b8c9c0937d2a4e42749de8f5310ce3074ad0957b23f23d4469a90490db60d5c9ed8da89ea33adc42d953110e635249298f510f264c8c7ef90430b9a0d5c6f98fd4a1c33adc43a8f9f10d2494c91e90e124bd3cce82c8b6e9d6f416442e50e3a1c6) (ReplayFast.packedGroup 3 0x21a46488fbb1dce426491e917522424a7c669885b168a44bca9891ef2ae65164add8ad515c63f149c08f3720223d4cace95a11f7e47e4abd944317ce4d7490b8c1722f2219c60f90e306b63e5c9038865248635ac3ba915f1da221448358fc7295a364c50c943f222230449c192051a064eca8bcceb7218e4fcc435886921323eec8ba8ee722f24a7c91e9301238e2194a2e8d691a69471e75b9301218e462c42a8eeb10d23b9c94f885b2a6245e49f98fbb22ea48f484c886b1ad2471a980ceb7218e462c9f98eeb10d621a484c8fbb22ea3b9c8bc929f2602216c5a2885528b22b8c9c08f53225e324469c87751b86)) (q (ReplayFast.packedGroup 1 0x35847cf8ee710d135866b08eb7218e462c42a8f3310d6546c42d929f242621a2799ceb71e66416477593f31ca652044359317218e462c556885526fa) (ReplayFast.packedGroup 0 0xe2510ae3adc6b08875218e3e7c4398ee710d135864398eb7218e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000100000001200000000000000000010000000000000100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000100000001200000000000000000010000000000000100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000100000001200000000000000000010000000000000100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 112, 189, 192, 224, 252] 0x1000000100000001200000000000000000010000000000000100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
