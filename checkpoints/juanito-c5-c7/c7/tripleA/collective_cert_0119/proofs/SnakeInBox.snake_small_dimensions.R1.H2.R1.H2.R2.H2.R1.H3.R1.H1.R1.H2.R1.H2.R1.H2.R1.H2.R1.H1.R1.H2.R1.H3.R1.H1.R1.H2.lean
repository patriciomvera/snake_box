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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23dc7a879)) (.fork (leaf 0xfa1b43582d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd4da2246)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x19a2b44688b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xfbdf025c)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xc3)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x146685286))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xe7dc8250)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xbbd702de)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x110619268)) (leaf 0x1e23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdd5b3364)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb0d5a2b2)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x106e0640a)) (leaf 0x1151dd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3a06c0a813)) (.fork (leaf 0x18a25442883) (leaf 0x14b866))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12c828)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x120810)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11de34270)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 24 6 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ea1e43a835) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xd95ab248)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b45e8ad)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1015fb260)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x10a20c02803)) (.fork (leaf 0x1021fc3c861) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x11e88c)) (leaf 0x1151a1)) (.fork (.fork (leaf 0x10c15d) (leaf 0x11662526c)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe1dbc24e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11b806)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xc216424819) (leaf 0x133836)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xfa1d41e835)) (.fork (leaf 0x15224444885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf75e725a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x122814)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x124641274)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 29 2 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 33 2 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10616d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x124898)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1722dc4c897)) (.fork (leaf 0x15a2744680d) (leaf 0x2b5))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfddf425e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7f07e)) (.fork (leaf 0x1fe2043f87b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xeadce252)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbe57523a)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11361f43c)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1f21e43a859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdfdb824c)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb3d60234)) (leaf 0x13225c4a819)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10960b264)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x12e23c44887) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf4de23c2)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x121812)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xea19431825) (leaf 0x120e3a272)) (leaf 0x400788ee1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 28 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 1 1 (by decide))⟩,(up h 76 [75, 74, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 32 2 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x10c175) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xdb5af35c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b46e8cd)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xba15429815) (leaf 0x104e02262)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11e22c0780b)) (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf05d93b0)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc4581300)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x119e2c26e)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x4e01c)) (.fork (leaf 0x10117b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe55c3250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xb9d6c2d6)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10d613424)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15226444809) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf95eb25a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x107169) (leaf 0x126e46274)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 30 2 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 33 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23d4748d9)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd5da4246)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a31446885)) (.fork (leaf 0x13a2344280d) (leaf 0x158880))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfcdf225c)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x78070)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xe8dca252)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xbd5732e4)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13583a)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1021e43b875) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdedb624c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xb2d5e2ba)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1328b4)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf3de03be)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xca58d240)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11f637270)) (leaf 0x1e23bc748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 16 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 19 3 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 31 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3ec5e8bb)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xb215429845) (leaf 0x1035ff260)) (leaf 0x3b03806c8d61a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11e21c07807)) (.fork (leaf 0x1021f43c841) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12b826)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc357f2fc)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11862926c)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe3dc024e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xb8569236)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf216424819) (leaf 0x10c611420)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xc216428849)) (.fork (leaf 0x1922a444885) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xd159b244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x125e44274)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 23 6 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0xfa1e43a835) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd85a9248)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1722dc548a7)) (.fork (leaf 0x1a626c4a893) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xffdf825e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x790da1ac35061092)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18a15424845) (leaf 0xec5d1254)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc057923a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x114621440)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x140850))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe0dba24c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb55632c4)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10a60d264)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c628c31823)) (.fork (leaf 0x13222443885) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xf5de43c6)) (leaf 0x1121cb))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcdd94242)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x122e3e272)) (leaf 0x400788ee1d83a068070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 4 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 25 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 19 7 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fa3ec768dd)) (.fork (leaf 0xf21dc33857) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b1360)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x2023fc7c8f7)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x105e04406)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x14622c42883) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xd214424845) (leaf 0xf15db3b4)) (leaf 0x1ca31442845))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc6d8630a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11be3026e)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x5b036)) (.fork (leaf 0x10817b) (leaf 0x143856))) (.fork (.fork (leaf 0x10413f) (leaf 0xe6dc6250)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbad6e238)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10e615428)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1021fc3085f)) (.fork (leaf 0x1962ac4788b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfa5ed25c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x123896)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x128649276)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 3 1 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23dc748d9)) (.fork (leaf 0xfa1b43282d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd55a3246)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x15229444885)) (.fork (leaf 0x15a27446885) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfc5f125c)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x6604c)) (.fork (leaf 0x1021f43a85d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x129822)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbc5712e0)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1fa3d4768bd)) (.fork (leaf 0xee19c2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x12689c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb1d5c2b6)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10760740c)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1322540c815)) (.fork (leaf 0x3105209411821441004) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf35df258)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc958b240)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11e635270)) (leaf 0x1e23bc768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 19 2 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 31 4 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ea1f43a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd9dac248)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23dc5c8b7)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1025fd260)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x9211404805)) (.fork (leaf 0x1021fc30841) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x107145) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc257d23c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11762726c)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x2023fc7e8f9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xb7567236)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10be10266)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1021fc2083f)) (.fork (leaf 0x15226444885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd0599244)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xd219424829) (leaf 0x124e42482)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 2 1 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 26 2 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 33 3 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x108a0f) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd7da8248)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fa3745e89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf625e)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x670ae13c24045086)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x12a824)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xbf57723a)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1f22043c859) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xe05b924c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb45612c0)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x109e0c264)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1422741081d)) (.fork (leaf 0x14e23c43883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf55e33c4)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xccd92242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x121e3c272)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 11 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 19 6 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0xfe1e43b857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb035e)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023f4788ed)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xea15429815) (leaf 0x105603404)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xda1341680d)) (.fork (leaf 0x14621c42883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xf0dda3b2)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc5d84306)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11ae2e26e)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x5602c)) (.fork (leaf 0x10317b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe5dc4386)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x11c808)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10de14426)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1b634c2d853)) (.fork (leaf 0x15623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12e82c)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13b846)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23d45c879)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13c848))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd65a5246)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232454889)) (.fork (leaf 0x15a2344280d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12f82e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xf3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14585a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe9dcc252)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11d80a)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x112e1e26a)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1f22043c875) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdf5b724c)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x11a804)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x108e0a264)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x14226410819)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14d86a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf45e13c0)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xcb58f240)) (leaf 0x15229442825)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11fe3846e)) (leaf 0x1e23bc688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 28 2 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 25 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 31 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x108175) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdadae24a)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f23a46c8c9)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xb215429815) (leaf 0x131832)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1322240c809)) (.fork (leaf 0x1021e430841) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xefdd8256)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xc3d802fe)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13783e)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023e478881)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xb8d6a2d2)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10ce12422)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19a32c2684b)) (.fork (leaf 0x15226448889) (leaf 0x153876))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xd1d9c336)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x126645274)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 9 5 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0xf21d432835) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd8daa248)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1a626c4b893) (leaf 0x63e))) (.fork (.fork (leaf 0x109151) (leaf 0x130830)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xecdd23a2)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x11562326a)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12781e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xb65652c8)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ae0e264)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15229c14827)) (.fork (leaf 0x15226444887) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x12d8aa)) (leaf 0x1151cb))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xced96242)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13a844)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x119882)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x106605408)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19e23c2780f)) (.fork (leaf 0x14621441803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf1ddc3b6)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc7d8830e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1388c0)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x60040)) (.fork (leaf 0x1fa2043e87b) (leaf 0x145683286))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe75c7250)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbb56f2dc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10f617268)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce38c33863)) (.fork (leaf 0x13a23445885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfadee3da)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd45a1246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x128e4a276)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 18 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 3 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 27 2 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023e47b879)) (.fork (leaf 0xda1ac2682d) (leaf 0x12964b494))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd4da2342)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13225444885)) (.fork (leaf 0x15a24446885) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xfbdf03de)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x64048)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x144858))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe7dc838e)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbc571238)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x110e1a268)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f45e87d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12681c)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xb155b2b4)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x107607262)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a624c29813)) (.fork (leaf 0x3105209411822042804) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12c8a8)) (leaf 0x1b232463849))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11de34466)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 31 3 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0xfa1d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd95ab354)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fa3d45e8b5)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x101dfc260)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3205404805)) (.fork (leaf 0x1021fc3c841) (leaf 0x1478de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc1d7c23c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x116e2626c)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0xfe1f43d83b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe25bd24e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x11b886)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1338b6)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x820fc1e83b)) (.fork (leaf 0x19224444885) (leaf 0x151872))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf75e73cc)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x122894)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x124e42274)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 20 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x2023e45c879)) (.fork (leaf 0x10716d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd75a7248)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23645c899)) (.fork (leaf 0x13e2444780f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfe5f525e)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x2702e03c04005006)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbed7623a)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x113e2026a)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1f22043c869) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xdfdb836e)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10960b414)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc21741081d)) (.fork (leaf 0x14e23c44887) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf55e3258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x121892)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12163b272)) (leaf 0x400788ee1d834058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x10ea1b)) (.fork (leaf 0xfe1e43b867) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xdbdb024a)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x2023e4788e9)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xea15429845) (leaf 0x105603262)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xba1340e80d)) (.fork (leaf 0x102181) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf0dda256)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc4d82302)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11a62d26e)) (leaf 0x1e23bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x54028)) (.fork (leaf 0x102a03) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe5dc4250)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xba56d2d8)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10de14266)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1922a444809) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf95eb3d4)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd2d9e244)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x10a169) (leaf 0x126e4648a)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(filled h 19 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 20 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 9 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(prev h 33 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23d474879)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd5da4346)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722a44c889)) (.fork (leaf 0x19a2b446885) (leaf 0x158900))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x73)) (.fork (leaf 0x1fa1f43685d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe95cb252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbdd742e6)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1f21e43b875) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdedb636a)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb355f2bc)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x108609264)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x13225c0c817)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf45e1258)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xcad8e240)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11fe38270)) (leaf 0x1e23bc748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 25 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 31 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x105175) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12589a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1e23a4688c9)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x103e00260)) (leaf 0x1111d9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb21240c809)) (.fork (leaf 0x1021f430841) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xae12423807) (leaf 0x12b8a6)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc3d8023c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x118e2a26c)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023f47c8f1)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb85692d0)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10ce12266)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf21a42c849)) (.fork (leaf 0x15222442809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xf85e93d0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd1d9c244)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x125e44486)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 33 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1f43c875) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd85a9350)) (leaf 0x1161ab))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1a625449883) (leaf 0x2bf))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1005f925e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca12422805) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc0d7a2f2)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x114e2226a)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe0dba372)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb5d642c6)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10a60d418)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x620b414825)) (.fork (leaf 0x15222443885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x12d82a)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xce595242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12363f272)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 11 4 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 32 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fa3ec768bd)) (.fork (leaf 0xf21dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb224a)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x119802)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x106605262)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x15e23c1780f)) (.fork (leaf 0x14624c42883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xf1ddc256)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc758730c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11c63126e)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x5d03a)) (.fork (leaf 0x10a17b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10613f) (leaf 0xe6dc638a)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xbb56f238)) (leaf 0x11419b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x134838)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca38c32863)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1558fa))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xfadee25c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd3da0246)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x128649490)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 18 6 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 3 2 (by decide))⟩,(bitC h 12 1 3 (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 2 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23dc74879)) (.fork (leaf 0xda1942682d) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd55a3344)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231444885)) (.fork (leaf 0x19a27446885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfc5f13e0)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x70060)) (.fork (leaf 0x1fa2043e875) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1298a2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbcd722e2)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x111e1c268)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1fa3d47687d)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0xde5b524c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb255d2b8)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x132834)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3105209411021441004) (leaf 0x14c868))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf3de0258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc9d8c240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11ee36270)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3f47d8db)) (.fork (leaf 0xea1942a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd9dac356)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fe3dc5f8b7)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x102dfe260)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x11221404805)) (.fork (leaf 0x1021f43c861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc2d7e23c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x117e2826c)) (leaf 0x1fa3c47686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023fc7e8f1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xb7d68236)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x10c611266)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19231c24847)) (.fork (leaf 0x19226444885) (leaf 0x152874))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xf7de83ce)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd0d9a244)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x125643274)) (leaf 0x1fa3d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 11 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 2 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 26 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 20 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0xfa1e43a865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd7da834e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1622b4548a5)) (.fork (leaf 0x1622844888f) (leaf 0x2bb))) (.fork (.fork (leaf 0xc214424811) (leaf 0xff5f725e)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xfe1dc3783f) (leaf 0x14685c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12a8a4)) (leaf 0x1fa2f45a83d))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xbfd7823a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11462126a)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1f21e434859) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xe05b9370)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xb4d622c2)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x109e0c416)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x10218420821)) (.fork (leaf 0x18e29c47887) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xf5de4258)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcd593242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12263d272)) (leaf 0x400788ee1d83a058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 11 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [90, 126, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 32 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdc5b124a)) (leaf 0x360300588ae1582a048030))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023fc788ef)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105e04262)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x12223c0880f)) (.fork (leaf 0x12622c42883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf15db256)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc6585308)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11b62f26e)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x5a034)) (.fork (leaf 0x104a07) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe65c5250)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x11c888)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10e615266)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23643c859)) (.fork (leaf 0x19626c4788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12e8ac)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x123816)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13b8c6)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(filled h 25 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023e4748d9)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xd65a5348)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1722d44c895)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12f8ae)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x7c078)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea5cd252)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11d88a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1f21e43a869) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdf5b736c)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x11a884)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x108e0a412)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11e22443883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xcbd90240)) (leaf 0x1ca2a452825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x139842)) (leaf 0x400788ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 25 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [84, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10a175) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdb5af24a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23b4688cd)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1318b2)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd212414809)) (.fork (leaf 0x20220430841) (leaf 0x1488e0))) (.fork (.fork (leaf 0xce12423807) (leaf 0xf05d9256)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc458123c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1378be)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x42004)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1288a0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb956b2d4)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10d613266)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc21742884d)) (.fork (leaf 0x1922a44c889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf8dea3d2)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd259d244)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x126645488)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 9 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 33 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0xf21d42a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd8daa352)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec568ab)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1308b0)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1201c02803)) (.fork (leaf 0x1021fc3e841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xed5d3254)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x11e80c)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x10915d) (leaf 0x13683c)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12789e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb6d662ca)) (leaf 0x1722644a819)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10ae0e41a)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13224444885) (leaf 0x150870))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf6de625a)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13a8c4)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 11 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 1 7 (by decide))⟩,(up h 76 [74, 92, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 25 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 2 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1ee1e43b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xdd5b324a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xb0559232)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x106e06262)) (leaf 0x3b83806e8da1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3205c0a813)) (.fork (leaf 0x12a23442883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xf25dd3b8)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc8589310)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11d633270)) (leaf 0x3dc3f8778ea1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x43)) (.fork (leaf 0x1fa1f43d875) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe75c738c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xbbd70238)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10fe18268)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d638c35863)) (.fork (leaf 0x15a23445885) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfb5ef25c)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd45a1340)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a492)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 0 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 24 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(prev h 18 7 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 31 2 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 34 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278274bce8f1d263a147448e5b1d1a34ac5408e9d150629a474d8a5514763a5c4d389b91d3227244ec89ec9d3b29bc53688cd14213a6e5378a6d148623545224e999d0a3a2472d8d2b14de29b451d8a3d145228ac50e8a071d2e269c4dc89c913b227a44f089e301ee15f44384e97945628a45378a6d133e268407c857f10e13a4e7478e9314d53a3e52e8e5d14bd3a4e7498e8d1d22296452d8a43148a3a3c4f58a0b1a4a28ec74aca2911a228aa692cd2514413a3e5228a4313c223244f14e919d1a3a444f84e8d9d1a34ac4ed4e8d9d1a396c4e54e8d9d123a344dd4e939d0a3a4a744ce851d1226a2742ce851d062652742ce851d163a044bf898112ea25dc4b38953129a229c4a74e939d263a247468e911a56396c5208d25144228fc5158a29135226ec4e589db13e2282c4f589ed13c2278c4ec89c91372269c4cf89a101f6160c4384d259d223a147418e891d1a396c6958dcb1a4a3a1c4f7897f1412265451189a9140a26ec4f589cb13b53a467488d2b13b93a467488e5b13993a467468e9113793a367448e8d13593a267448e83132d3a267428e8913093a167458e8512d13a2e4b08e5712c53a1e7438a109d273a4c6958e5b1d223a347418e89144a289c5088dcb141234944f789dd139a26f44d6899713063a1e4ba88ad12ed349650889e1118a278a6e5ca1113ee232c4fc4e939d263a347488d2b1cb63a0c7428a0d141e27dc4fc8dcb132e26b44de89cd13ba27bc4f889e113b6272c4dd89a9132a34944b4897f018e25d2692c9611a4a258a6e5ce891d0a260c4c2897712d2372c4b14e939d2634ac72d8e911d1a3a0c7448e851d0227cc4fa89e113ba27344de89ab135a267c4cb8983130a25d44b58015129a254a746ce831d1a2662741c98d1cb2263a749cd2b1d26277a695c9d11cc6274a749ce5b1d26273a72dc9c11cb6270a749ce911d2626fa748ce911d1a26bc4d8899f13322634695898e9d273a4c74889b29d273a4c741899c9d273a4c743898a9d273a4c74589729d273a4c747895e9d27346c68c894a9d233a0c746899a9d073a1c74189889d0f3a2c74389709d173a3c745895c9d1f346468b89489d1b3a0c74489869d073a1c741896e9d0f3a2c743895a9d17345c68a89469d133a0c742896c9d073a1c74189589d0f345468989449d0b3a0c74089569d07344c68889429d03344468789409cff33944458ce29ce739cc5ed4e7d9ce62f6273dce7317ad39e67398bd49cef39cc5e94e7597a239ce43f8bce9ce3002447f800a9cdf002447e800a9cdb002447d800a9cd7001447a80069cd3001447980069ccf001447880069ccb002446c800a9cc7001446180069cc3000445e80029cbf000445d80029cbb000445c80029cb7000445b80029cb3000445880029caf000445480029cab2234440889c9ca7222c43f889a9ca3220444688989c9f21fc44588969c9b1e440054e4b8f1e002a724c78d0015391e3c5800a9c8b1e240054e438f0e002a720c785001538fe3b2800a9c7b1d8c0054e3b8ec2002a71cc75f001538de3ae800a9c6b1d6c0054e338eae002a718c755001538be3a9800a9c5b002c3a880089c57002c3a780089c53002c3a680089c4f1ccc0034e258e62001a711c72f000d388639680069c3f1c5c0034e1d8e2a001a70dc713000d386638880069c2f1c3c0034e158e1a001a709c709000d384638380069c1f1c140034e0d800e1c0c0024e0b800e1c040024e098de6000a703c6f10005381631380029c0718940014e018b66002a6ffc5b1001537f62d7800a9bf716b40054df98b56002a6fbc5a9001537d62d3800a9be716940054df18b46002a6f7c59b000537b62cc80029bd714940034de98a46001a6f3c521000d379628f80069bc714740034de18a36001a6efc519000d377628b80029bb7000c28a80009bb3000c28980009baf13e40014dd589ee000a6e9c4f50005374626b80029b9f13540014dcd89a6000a6e5c4d10005372626780029b8f0ff40044dc587f600226e1c3f9001137061fb80089b7f0fd40044dbd87ba00226ddc3db001136e61ec80089b6f0f5c0044db587aa00226d9c3d1001136c61e780089b5f0f340044dad879600226d5c3c9001136a600483c70015369e1be80049b4b0dec0024da386f200126d0c3770009367e1ba80049b3b0dcc0024d9b86e200126ccc36f0009365e1a480049b2b0d1c0024d93868a00126c8c3430009363e1a080049b1b0cfc0024d8b867a00126c4c33b0009361e19c80049b0b0cd40024d83866600126c0c331000935fe19780049afb0cb40024d7b865600126bcc329000935de0028327000d35d60028325000d35ce0028323000d35c60028321000d35be002831f000d35b618380009ad70c140004d69860600026b3c3010001359617f80009ac70bf40004d6185f600026afc1c1000135760df80009ab706f40004d59837600026abc12d0011355609580089aa704a40044d51823600026a7c1190001353608b80009a9704540004d49822600026a3c1110001351604480049a87021c0024d41810a001269fc083000934f604080049a7701fc0024d3980fa000269bc07b000134d603c80009a67000403b80029a63014c0004d2f80a20002696c04f000134ae02680009a53012c0004d2780920002692c0290001348e01380009a4300940004d1f8046) (q (ReplayFast.packedGroup 6 0x3f563da87b11ca93f4e10b88789ebb175c7ae4fd18c5a22227e7c245093e3f36131828a9f971edc3d98e549f9304e42e488729f8f1de44444f5f90f23d7c3364fc58e4a0db44414fc3911e21a47614fbd9f7a31f27e0cfbd18fd3efe7de8c809f773eec6624fbd98f239a463d4fbb998239bc6614f698c123da27c5cf8b19213ee67c58c929f6f3e2c64a4fb599420ecc6514fb38fc21f8c7d8c1f910ed3ebe6ef8e509f5b21cc0e38ec89f5739b41e94fa9843a21e27c6c6790cfe21e47c688769f4f21dc20c81f89f4b0b144414fa3888e07aa7d0c18110e53e7e2b880ef10f53e761ae83531c9d3e6e44487a90f9e221c37c8f9986c2220a7cbc35b069e393a76dc87b10f2192476d4f958bc2056443c4f93831a100c0d94f9190ea06e41158ed69f1f21dc7c6c1d71dad3e2e6468e6b191d3e2643984e51f0f16e42ff4f8588423e0e3f388769e6718447994dc790fa04941434dbf90ea36fc6e381b69f030fac3c088729eff20744474f7d8fa21f3c71d8e411ca93dee437809d028600727bcc7df0e6e1c2a7bbc85f11213da63018e549e6b3a8c29a8531020601944374f59903624e440b4d3b9a763dac6c083ba9edb39b43cf8f6c9c4b224442d8e2510c13d56131825d11c609947aa8f591e6a221c7b48f769ec31a547b04f77824a0a1a7bac5070dc93dce38f87191ca13da67ac82811ed2071c34988749ed3224443c87ed10ca1f847b1881f104623dc43985c71ede17d42b28f689ee300d4275886e9edf18d44444f6d8d6a1d627b5cea9077636446cc8e4e9ed321cc2e38e6d0d2a1a4c4388875039622242fa879d0eb21f3c363888300860c6406880cf1d520eec69d80991b220e0c7274f638ee2222279acf5504ca09741318f5911c63cd47b18887024a0a1a7b3c7d111113d9608f82869c3f387c7284f6190e2048c1434f639eb20a047b181c70d2621d27b1c89110ca1f8443c87ed10e63ca47b18f611caa208c73785df11ee19b4333864111121ed431a87d110b621843b387d70bee389436087a30aae221c44188850632010c1dd80d1019e0dfc69d8ea69ec7224441288610f62222279acf59112221943f088790fda207440f8f351ec63d94439877b11113d960e3869310e93d8e448886510f21fb44308f6310e63d947b04f6390f21fb47b18f651ec13d8e4968883007e3d8a7b2c7b111113d8e496888307da38d443c87ed02fe3d8c72a87b111113d8e43c863f0bce19b279ac8790fda1f84432881f104a3d8479a8125110d3cd64398287038e1a4c43a4f619e521dbc72a4f59912221943f088790fda0a0c7ac8f61103a207c496888311121df43b4877b10e63cd44128e550c7e19b42f3803f02fd3cd6439889110f221843d88e550c7e19b401f8f349ec312b44434f5f9e523d762ef8e549eb7025c4384f5990f2224443287e10fda3d6440f877111113d6625688869eaf1dbc3bb8e549eab19cc43e825d10f13d4e302860d1ca93d46265886e9e9f1fd43f78879088622427a6c09703f13d2e1c8838d10e2143c4424f4980623d1e04e80ce9e8b17042da8e549e8717dc2fa8df10b8239527a0c887071e0efa79fc875036e3cf60c3818d1ca53cee01f88829e733a8c04b865c9e6f01bc4424f3590e6179c0bf818111b61a4c43a4f338c26062472a8f319cde394a797c359069a393a796c8890f6a1da43eb4f2b83fe21da794c8790bae18fc3364f2787d6116a792c88f103a24cc40d4f23858e220a790c7e5084a21da78fcd0d1a393ab67568c569e3b3ab462a4f1b9d5a314a78ccead18a13aae7558b1a9e2f3aac58c4f159d562c5a789ceab16293c467558b129e1f3aac5884e939d262a9a74bce9715213c3674b8a8e9e173a5c5464f099d2e2a2a783ce9715113a3e7478a689e0b3a3c5334f039d1e2992780ce8f14c53bfe7478a609d233a4452b4efd9d222952746ce8d14713bee7468a369d133a245014ef99d122802752cea513cd3bde75289e49a5734ac4eb4ef59a56275272dce5b138d3bce72d89c49d0b3a144db4e9f9d3e2692778ce9f13453a0e74189929ddf3a0c4c84e8b9d16259a776ce8b12c93a0674089549dd73a044a94ee99a1e24fa773c8810da93b9644086ba9dc7222c2374ee1911611b276fc88b08d53b7643f82a29db7222c0f44ed990fe004276bc20310ed3b56437801d113e007a769c02110dd3b4631e86451d9f086c43c4ecd84ba086a765c7e1103d3b260c288729d8f222c44787e308513b1637b87b90fb13b0e44786790fda2062760c87d04a20a2a6c3c3bb1b0e0efa75fc0b9012e0d540694ebd8bf63aee2ec85e31ca93ae6441829506220b0275bc7e10fc607fa75ac7a50f4e21d409a8eb3838e06c2758c0b5005a035a757c877012e07fa756cc4d1cc2313a755cb0d1cbe2c3a754c3bd110d349659681e3165d3a467468a3d1d223492753c0bb017a21e4727854b1d43399c7284e8d9d123a347504e919d1a3a445054e899d4a3a244f44e8d9d123a344f64ea593c2278c751c09b10e214f4050886e9d43281c50e8a1f1b962802744ce891a562762744ce891cb62722744ce851d1226e2742ce9f1d0a269a74fc99f13423a6674c88710a121444437806d10e93a66034807110de143443a4e939d2e3a4c5494e97950a39945434e939d263a447468a8114da3a7474b8a211412282c4fb89eb018a) (ReplayFast.packedGroup 6 0x43cc241847f08fa222444386950d3221d488d8873224621e43f6877b109a0d8c43584812022049487e512589da137444a512384ba049414551218fda224288fce3d1ca93b367668878a23b06d443a511b90ee071c09a828d0446410288cc25d0519445e6c68e4ea22b0974132889110f21fb442f51139bee3952888c7a31109443e44381250775443618c87d9123641aa879d0f3110d442e2e78f6ca213047c883c097019d441643986751fd5440e0488e4ea1e7210c87950ff8b963db2879c84d111e0dac23f847d08b222241f490f310e6120487f88750c5a1f3c7ff908302461a6443850ff88fe11f4447836b21e621cc22c83e907be0f8c87f4fe9910a01ac7f451018b8e16dc7ea50ff88fa120487f90fd024621c287fc47f09061a54347887710f6119c72990f983be43e287ec88907760c643e786351fad43ee0a1886ea1f304c482050f7898e21ba87ac26d0d4621e2879c88f07ce1162878c8791caa3d74325866c9dfb18c44444e918b8616f47d84eeb877e221a740c2c9059e224a74ec53320bd3a3e3bd8f8110e6071c0be4ea190e202e4057909f0212039c2ba8ea11c9d3a0e27284eb09d2220c04b812106c2033a74fc1d703c621e433b87ed1d373d743364e879d0e2862749ce931d2f3a5c74d8e891d4a34ac72d8e851d3e3a0c745897b12ea3a3c53e8a6d1df203244fb4e9b9d363a347478a7d1d3a286274dce8f14fe3c1453e8e9b14a13a1e7438dcb1df2286a743ce871d1625ec7418e9f1d0a396c6958ea51b9627f2745ce8b1d023ba449e893b1dd62534450894e9d1f3a3c7488efb145628a477e8a4311a22912877c88921de21d458f8631163943be58e9055163d43b6876887b0d222e7a876d073173d43ae875887b10fa2ebc1328baca1d743ac4488baf0d3a2eb2875cbaf206a2eb2874cc6f1cce31c2873c88721ce21c464c8393192d439e64c873d192d439665d8e6d1979438e66488891f02331a870cccd1ce2333a86eccf919f6437486fc83110f5437667d901919f1431667390c5111e3e1467450c599ce1f8c67450c199da33bc860900fa01e2242860d0c1218a223a86dc1d703fd43667279045074e416286bc5291ca135f64388107020623046be50d591121de43ec4d7d87760efc6c38d7d1b46393a869cbdd0d562f7a83ac0b3016a224a6b8c8711aee35d46b8824b20e943460a181b2a19f19ac43c50cd89d221ba865c28910f943267358e50a18f190c0f38878a18b33b421b8ceea187341468350c199da3d3c67750bf847621ea85ecd431c9d426604b9098a17721f42568286a1730abc44950b782a2055c7294fff862a3ffa830d05520c2413a85ad04f12361f62859c4051ca542c643b81f91dae108c0ed8e4ea107129c84150af834a07dc7f150ad91121dec84350ab895a12944479093a1262242854c9f70a8a27e2853ca95028e2a5a852c4951121428e55485e1155541ee037907aa14322247c09086a13f0e0c1c58e4ea13b0eb4837509b86c2426601f80cea12f130c437509584c60974132889110f2424e3f69084a12322448079084a11f1dec439508d858622947914f818efa3e04447508b9d063a7a844c1e103f5421e3eb8888a0b721c4032905aa10b2184448508386be0eea7bcc6b31ef142065ee86b717bd41fe5fa8bf705520acc449507da0d641e283dc8851d32019437586a910dd407e80f8888a0f30eb41a583c2a0ef075c76b507590e240ec7278091021141ce123887ca0e30e441c98923109d41be1a58ea8a0db0efc1dd8357208941ae830904ea0a7414c82650699b163fe2833c87b2076393c0f08234a0cb02440549044a0c721c47f18107015240ea830c3191112407c441505f8a7e150c728505d80ce416e0528fe2a0b3218c448505783be04bc0fd5055839621f2829c88512121bb2828c89110ba249c431504f8fa62222826c6e91109412e42e8890a0933f8c823c0a510dd41161d283ab1c9d410e43c866d12221992820c20110ed40fe790844f1eb1406e80d80b901a140f643b808d1e5540ee06f80e31c9d40e637c876b0fb5406e7fe80cf117e406a81bc87703ae080281ac27110f940ce0378102a063223c43487eb104140be447886b104140b643e812304a20a1a815c0eb1f3e393a814c249026a3b5a76ec88310de1abc6c18edd1d8e0a9420a842ca04f21bc26689070989403e80787fb10f1409643c81e70435408e4448fd50fa21f4c3b487991ca940861788884a03f1f5c49587d2a03b057c729501b813e393a80cc82b08d2224280bc88f0ef63d3c40f50158782221a809c2f31109404640f888ea01f3d3c21f888ea01b0434438500b8dfe0c4c4414d3d9b02367469e8e4ea01321e47fc864503ce21ea803c88f0e4a3f92802c817111d400e3bf877b11060d444475001910e0eac7548ffb1fff1bf44424ffd81a2228c0694ffb910e0c547544ff9843221e27fbc88f0fd23b2a7fac7810ef63fce22d888e9fe308e443d4fef8f462222759c875026e3aca7f6c8730286051c4378feb89ca17d2790c41b1e42223a7f4c88506220a541784fe7910a0bcc47782f69aab21d40d881b91aaa370c7294fe5911e1de440b4fe3820621c27f0c0990116393a7efcea30aba3dc40674fdd84d60974136889110f620a44304ecb911e19f47654fdb8f4a22227ecc2c111053f5e2548255050d))) (q (ReplayFast.packedGroup 6 0x3c32785ca771e15458e8b18f089e0f29cc7844ef39de63c1a8b1cef314e93c165298f04a1cb29447824f03949e3c0a780ca4d1e053eee7dd8f009dff29247804ef39de63bfa7ddca4b1de73bcc5164e879de628c2744ce891d0d3be677c8e869de73bcc50950e3942e3bce77989faa1173bcc4ff4e8b9d16422a8c8d19121153c7e6848f1ea18b342c78f4eed92763bb273fc93d1dd943068608e7f2189438687090e31f7632e48725167a2ce458a8b4d16922c943a687490e6a2cf459c7db5169a2d23ee2874d0e91f15459e8b38c8aa2d345a464450e9a1d2321a8b3d1671f7d45a68b48fc0a1d343a47de516798da459a8b4cc6b22d143a663490e89ceb2efc73a516fa2de457a8b8d17122d545ce8b9916ca30b46148c050eda1da43aa8bfd17f171a460a8c3cb65230d3aae75591609e2f3c5c8bd4f159e2a45f2789cf1323193c46788918ea1df43bc57c8f0e9e0f29c47834eff948e3bfa742ce851d493bce7798ef69d0b3a146954ef39de63bd2742ce851cb53bce77989b51de225e47774eed9dda3ba44a850dfa032437a839d0730d2221ea8a5c20d22953e1e01f8f869afb35f444351518ba645428a1d1431111446e88d8888a15f07d4857506da0da221a7becf7d11113d8634b8f609ed73dac44351a5a34a21d2885c775221541262879048a23308fc88c50fd8a6243f2915d0db10ed44561319114a2a71e948a9513389de44ca82bd05710ed41e683c8886a13b427444350ab895e42aa7f6c1351fd940fe7c0903e9ef3399c7bc5029a05221da841d083110d3f5e7eb887c9f273e4c43a4ec59d8a2222793cf27111d34ee69d8886a4533e041f752279d3201ca6e4cdc910e548960ff88769dbb36c476e4fcf9f9e21f2911ce610611488673883fea43f08f443d521d846e21ea72fce5f0c51486e3118874a4331f644444e5d9cba167290bc68710f548560d98874a4270b0c441521188b2223a907c85b1121483642c8890a417007c4375209830621ca903c17d10e548163338878a407206444752019042223a8ffc66510f147f63378878a3f719b443c51f98cd221e272cce5909f547de3738884a3eb39c43c951f39cc6149a753c0b11d4d47c67378766a3df08d443d51ed893a22428f5c6ed110947a67368758a3cf131443751e583fa21da8f1c1b710e947860dc8874a3bf06c443a51dd851e21f28edc28d10f947662fe8872a3af117c4474f599eb2223a8eac28710f9474e145887ca3a317dc43951cf8bfe21ca8e6c5f510e5472e2fc8872a393165c43851c7899a21ba8e2c4c910dd361e6c38886a387041c43851c18bf621ca8dfc10910e146f60858870a3770bd444251b98776221a8dbce67066d46d617c8884a3670f0c44351b1820a21c28d7c01d10dd46b63ea8888a3571b3c44151a98d9a220a71ece4b1c793cce0c88f32a34f07743248878a34b093c0a181b0a25f071c89751a38ee240428d0c0b1011a034a8cfc6e51109467604e8033019d37266e48dcf0bf5466e05780b91c9d4666733870aa32f0974135887b105222428cac25d0d1e21ea889c7b90f76225271ece3d2225464e4398671201f3d742fe4f4f9e9e403a745ce8b12f94646745897aa1df43bc590518fa1de2c8a8c6d0ef1649462e5bd8b7ea3132dec5c0518796f62df2876d0ed174546168768ba4a30743b45d050eba1d62eca8c0d0eb176945fe8758bb0a1d343a463950e7a1ce326a8bed0ef164d45ee8778b28a2f32dec5c1517796f62e128bacb7b170d45ce8768ba6a2e343b45d4516fa1da2eaa8b6d0eb176d45ae8758bb8a2d343a463a5167a1d231da8b2d0e71939458e8738c9ea1cb439465f50e3a1c6332a870d0e119a145868778b2aa2bf43ac5dd50dda1ba33f274bce97154543168628ceaa1834304678515d9d2e2a92749ce93157d456e30786071ca94566097813d1ca5455e6cb8d8901a53d3e21b8f4f111d3e1e01980431f0e21ba8aac8750f4e1e8c79b81b2a2a721d43d387a31e6e06c28a8c6ad0f421d628a7c4b9096a22528a6c03f00821b328a5c87b017208448a4d03b04713c867908419102d451e438838701c604228a2c6ff221d450e3e791410c6a21ca8a0c889038e446c43a513f90ee02a4795513d8b8a21ba89dc8911c2a386442f513988ba223a89bc367110d44d643b8eaf012e081c0694f819f022222899c4e909e621bc04a80cea26334bc449512d90e617dc6f885f4a24f1164447511b8f4a3bf43e750f388fa1204879911b10e2449c8969055038e2224439886b0ef62224443836302460eec18c831122221f3a896d12d223621c423e902d110d423e4449055038e423c3e7512f90e64154444877b0be944b688d887121e611f424188770d1221ec7aa811f051544ae3f69010a2531f3c4445127909a449a7e8ce3f2021449e88d912706da21d47e8869310ed3f46438811f10ea11f423f84810906426404b88731fc63a447e88e990c46247c349887b1e56088c145512790ea446c43890f308fa11fc480848109061c9c443812311120f044358da1224e1a4c346828b10f6125411191151ae23cac1d680a91c9d41264388e990a164122893c69310ed446e425911aa1fb21dc751852f21f607e2891cfd52159441643985c52209446e44390f308fa11fc24186950d321a3c43a887b223621cc89188790cee1a3c43d84631122) (q (ReplayFast.packedGroup 6 0x4b4e1498faaa5a3184c3088e549f933f240a38876a36f0a448db508da11a220a718d1cd225a38c2967cadd22b62b6a966c975008225da965cb2d218e2cba964caab02aa2aa285cc2a721714b1e62d8fff18b140767ff91289f2b3e5480e52c5802a00647ec4dbd90e6057c6db8dbd23a213c490952c38a024b067a9921aa57f28ac0728a28a57b2fdc1588bf49b773fe46dd8fa89c6338c47ea4edf8b76174c7ea51238b8216d48914df39be637c48fd529ba536421a70fcde31c3d491e9238edea5773ffc18891290ef2220a95cc7791f854ade6fc9204a56b4a4444250f790de43dc48491c6a22f46cc9098da1222d4ace3f690cea5633d748e852afa0be1fcc867527d966e43bc73d8b51230e46245f4917f21da301c73c8c1b17ce3a946018e75182e304c93e52ad8d5246a2955d1bf045e4892954c1d92081435e29b90d6a54f10ec7f952a58f2e3952951cca1251e328a94fce9900de019484b86a911093ef672a8fd51f793e2e44787231fc93ef63f49084a51f1d1c94752339b2e3ea294ec3e507c2394a8f3d1e70d6e4a72743ccdb0f7a3362745d0e71d163c047858a9f1d0e3c1c56591831e2648b47848aa1156e2b4474b8f05157a2b4c8728aed1f7e48cc7de8ae91e222d0459e8f8b16b22d545a8917522ee45e48c48e7722e245848769237253d4a863b88f6ca53f39f473d8e7917da2fa45f38c0518022ff460d8c1718263a9493ecc33185e49f272fcdfb097237fc25a914f2226397a94ed027238e01047ec529b925e3d9a94cd25108f14a5e443901511d23baa94acfff23714a4e37c88849f772cfc7888b5925032cec8c08b5522e245b473e9161250135364438d4d01b23eea923d24704f14a46441872311061aa43bc84e724e54a3e3a28e50a50339ec5f68be925014a36842880524314a2e1d883b511254a260f98ecea50f30943688c22a50b301c601923b24fd4a0e3b487e920214a066038c0124ff306c60b8c31185a49f6787918f18c2317c91f8e5b196234aa79bc8871e6e21c293dcfd511213cde7ff86f91e6e35f293cce990c42485293bcfd5210949d601b886ea4e71be48d44e85811e029c7274ef1887a44e27ddcf2f2029458e6088c2a9f6f3044613515f97c62fe2779cef317fd39d65f18bfea2ff45fc73a5189969a46228c3cb4d230d43be8778b329f173e2c59c516b958e2b828c1cac715cd45ee54d8aaea2cb459455a4f0795362ad277fceff1e0d45f68be8ef39de645ec8c1916b22be3ef67de8f8b9f163ee67dc8fb721cf439c8b2d1651d0f3a1c8b151518ee64542743ce871f75446688c887c9d173a2c7785191a3223a1277cd1911df13a268c88e88a4e34644778517da32245f2779d1911de545ee8c8917aa30746448c1516ba32245aa8afd19122bd3ef68c88fbc9f1746447c54fb9a3223ee27dbd1911f6d439e8c890e6a2cb46448b25163a322458a7ddd1911f75422e8c8908aa1c746448714e87a3223a1a920d191248149be3a58740a4db1d2c36e526b8e961af2934c74b0b41499e3e086daa4cb1ff439552638ffa17ba930c27d0741497e13e8430a4bb0edc1cf525b876e0c7292cc3b701e9495e1db80c2a4ab0edc0235253882a0fc2928c415032d493e20a8012a49b105403a524b882a104a924c4470855491e23b8474a48b11dc0a7524390661b5a746c47308e13a267448e8c9de33a2451952419d12490277ccef91de1422e8458a2ea1c7438c5174e859d0a28ba920d08b14693bc67428a349d0f3a1474350dda1ba3402860ccdd218143868708cd69a5734ac66b5167a2ce3bc277bcef71de148fe8b38caaa47b3bdc6554ead986e3ab2752cc371d4948ee61a8ea4a473302c60f52379812307a91acc0b184139ce7398bf2a2df39cc5f84e779cee2fc28bad17522dd43ae875916ea4672d145ae523196862d72917cb4316bd3aae5788eaaa1cb2bcc7554fc195e63f02749ce9315b13c167498ad69df73bec7824e8d9d1a4392916cefb21c9422e8458a149d0b3a1450a50e39d0a438a774cd031a0d3bb64a68eec9ddf253c7764e7f929a39fa77ac94f1cfd45a68b48ef49de345a46564e5ba2d2329a874d0e919493bd68748ca89d0b3a144fe4e899d0a3a22845ce852115437667b90dca183338486050e1996e4382695ccb521c1459e63391669def31948b34ead98963ab2752cc491d593c766238f1c9e1f311478e4f1b98863c6a8c7cc411e353c6661f8f18a31b30f478c517da2fa2fea779cef317c945f67798be09ce72f347394e77979639ca73ecbc91cf939ee5e38e7a9cf32f1473c517ba2f639da73acbc11ced3bce7798e74a2f73bcc5e1516f973a45ba8b8cb9b22e145ce5cc9172a2c32e5c8b95185972a4612876cb932309460e8c190eca2ff2e3c8764ef39de645fa8c1cef3172145d65bc9174a1d72ddc8ba517796ea45da8c0cb7322ed45e65b89178a2db2dbc8bc518996da46228c5cb6b231145ae8b5918aa30f2d9c8c54ef39de6461a8b5cb691de73bcc5a5515f969e3bce7798b309f7b3bcc59a4eab96123aaa7e0cb0b1d553c5e5838f169f7f2c1478b4f1596063c52788cb011e293c4e57f8f129f173e2c78850ef95f63c42779cef321dd3e2e57e8ef39de62b7a7dccae31de73bcc5624fb795923bce7798aaca1cf2ac4779cef3153145967798a9c9e1b29ec7864f0994f2) (ReplayFast.packedGroup 6 0x3f5425d8e7ea64f223c97a88730cee21e443e928d10ea4bd444788730cee4c74993868f26514cc6447871920614cb68099021264b34c46b08892a65321f444481c30392415444788730cee21e433e8877123a21ec98092f103ae3fc485f930b1a5e06640ce819b031a21bc76b80a326521ce44438885265e04944418edd23a613a48099021094a3a047ff932511214ca644788730cfa21dc33b887910f6075c85f81991dae028c04b808d1d464c2c437818d033606747f88d2f25e24c0443e88890386072482a891d2652474c44384a511224cb48e48507110a4cbc4418edd09d2404c8108e811ffe4c967d4908f1ece1e747ea85b926494cbe442887906224cac8108dbb1b62394a996c879111e03a42b680ef0ae640ac7cb919b1ff23ea46dd80d11e9e364c7298d21240236c46d688931ee63c8c1878882a657221405a80b31d02224c18591baa653049444352ff912244ec818532790f221f4946887d23ba0494443531d911e4bd4439867d10ee21d443e931d264e21c408f809725fd4c9e43e88730cee21e4993825d0d1e21ea993c8730fc619dc43c867d10ee1a3c97853258bb24702991c4e923813a0605a80b31d02466a98ec88f10ea4bd496e886f10e619dc43c867d10ee4c748ee932310e2025c8d48fe2a64721f48ee825d0d1e21ea98fc4e109b6444a98ec87d024a221a98ccdbb1ca54bd643a888f10fa4bd40e3931910ee4c748ee8f550d1221ea98ec125110d4c6643a887d25ea071c98c91dd263a4c7c444825d10f604d4347868910e2025c76b82072643034c98b900711054c7e97a9319263a21f443a81c723ba47544728891026a223c43c87ed1efe40444968883007e3a3c444531d90fa21d40e391dd026a223c7d9809710e24c7412e868f10f54c7643a887d038e47748ea888910ea04d44478fb3012e21c496e888710f2239444890f525c61fb443a81351f663a8c3f187e120821f740e3868f106e21ec855821f1d3e078c7ea91e123f637cc74c931b9bf6179c8e380411d914c6643e8125110d4a3612e868f10f5452e7aa821f20513b46448826310f54c3e43e8125110d4c363478870a5eb21f497a930d261e21dc98a900904ba1a2443d500990e2223c43b87e110e621d48ee88890ef6405c76590051f8a40247f180cf00ca06940cd8f7110de455493d8886a01321dc04c8f390cc24024768868922954c5634a8876a61f4c3443e92f510e621d4447930f262a21c482d809710de46fc7f18d2700de017c442873712621cd44438e8311121dec93d919704ba09b4135826710f622448d490051f8a44ec34480cf01a639447508d1f040e3b5c0a3910b23964a347ea8e3d0c9e485a946c889110e4a3482586fd251646ca8d4c06f2352221293dc87311121dec43e91dd23a6415489784a5215a44b42e5927aa62b24549875311910e0d8483c91b3074e393a987d30d10fa4bd44398875111e4c3c448931110e2416c04b886f1fc601bc442931523ba465c8d4884f0f46222298bc0d3115603528d4c0970fc61f8475b9135040e3f1406a8f711156220c3c186a923521be44445315911e41547f781a5111242b47d9877b20224c4e428884ea62321f4988825d0d1e21ea988c89110e6223c8ee888711121dec988901720221fb482a88730d2a1a3c43d92f103ae3fc485f8ecf1ff24c2c0c68199033a066c05c886f1dae3974751809701463e548cd902b1b6236948e485071fcd4c4644787e30fc21a3c978530fa61a21f497a826b23a6129444352f190f6075c9789036a61b21f40928886a61702740a18ed6a6133f242dc92d91dad4c1e12e887aa60b15cc2b68e50a5eb21cc447887925ea4c1444887ed20221dec44450cb805a224a982d2f510f221cc43a888f10fa22243bd900520223f1444387f1024a129498288770d2a1a2497b887b04c6432c8478fff23714c1643e84a5024a47548e981c91aba098c137887b0d1e21c404b80cf01a646fc7f18d1f1a4e224c1d79014a6071a2443d52f790e21e543d1879d110a3954037863f1fc63ce679c80952279397643991d9120a4742974c87125d2397497b4f7b90de00cc14a806b1ef54c0643d81df030e42fa7e5c7950f3a3d7297ac87910e6223c97a8fcb11221fb4901877b11113f2e97a887d111e1f8443b88450fba21e4439887511121dec9018f4f0fda221c09284a523aa474c82a826325b6421c43d85d71f961a3c8f6887120ca4bfe7d992e1834a3f8a974c56925d14bd6447887510fa4b74437883710921f7c42287dd10f221cc7e288090ffe4bd44488887024a4b8444492fd20aa477435190931eee44ec9718fd50f6a1f347ae85b921e2472c72884e91c461d144419053062246ca97ec8890fba21cc96d908725f7175c7ea52f9a1ea477297bd2f711294b763f08877013a4b7297bc8710a5a13f48e452f5911e20247e2887d10f221d444384a525c14bce86090dca5e3066485f52ef812e40ca96bcc2d25ad4bb65ee829717bd4bae56e818f15b54ba62b58894a5cf0a5403591aea5cb1dec44452e39112129444888250f6242aa970c87d0fba21cc6e3910f20aa4b6c4448f5d0f2a3ffc8a152dfa286475296ec1431f654b6e3f0887710e647648e88fc9120a3ecc96cc09d10dd4b5e8c78cb118be396a812d05510e93b46768902510f54b56438903b237d3cd679a853110e1)))) (q (q (ReplayFast.packedGroup 6 0x1f747d98eb71f8a051c11080cf10f63dc441491cb25f6424a8d4c87710e2025c7f191bf10ea416c4378a45111e1dec53691a922154c764128e54a5eb21d443e92f5263a071c444907b23ba0494443507b9c421a5443e907b024a221a83dc87510ee04d4710887d038e33cc44790c519fe475447288911dd23a1c87a90dd20f621e449286771ada4c348ef8eb523c2337c860891519aa370c57b887510ee429c74b8ac31e0a29bc9668a431d123c245508abd15a643945b0887d21ea04d45a481c7111e2ef4347887b17163494975914b044a087c0c3923115da3a8c046809d014628a4820929d21d63efc43792710fc636bc4418c0d1dba2cfc780884f1ca63b1c443877917ba2d647858825104e39bc21692c725d2480473b9181153e492c7e28f7322e22ae42078c83195e39f45678bed15d248e47888b3b16aa45b48b08e7b17d2301c60d8de90a0e30ec7528de717ce39e4876918b16a22cdc7898ae515962acc55590b71551379e6018c1718663c3c630923f1a5632c472d8c5f231e30b46178c251846304c1688bfd1c9e2fdc15b8bf49bd347246f48de71bc6409c8ff8df1216e39547648e3300823d42986ce21122a21dc43e8e2110ea071c8ea88e51122223c83d8879124a43d46b6930d013a3a8c74c8677026a4724347887b1ba21f8c3ee87df106e410484a8f7703c63f5470f91ff1be24c6a70fce271c3d374643b887d1c4221d40e391d511ca2244447907b10f2249487a8d6d261a023405186771d323a8c347887b110e4ba47438cf319fe431477490dd19be43049638b8b16c22d246928af71586429c74b8a6f259a290c7448f0915422af456992eb15da3efc59f8b59230245c478290e5246243ac5de8e7d1ce6472404e886f026a28446e888b519a6478c112821f031a061c5149041253a49c44418c0d1dba3c043bc8bdd1e1648045f68a9f1f8a43546e692391572320c6578c3b109e2b3c4138ae91ee63c446f38de3167639fc4fc8b5521ce45948b68acd230645ac8b08f1324f94ba66508ca3074e0eb47274dcd912243d43ce883b212a3ddc7ea8e271ee637a46f38de3204e37c48ff50d58ef2472443787a3109e209c37c86a91d8a43547b987bb10a637a46f38de31ea247fc6e684e325d14a7601f929d240d374644287a31ba221f443a81c723aa239444888850f46213c4138bbd17162d845a4887710f6349457b888f10f219dc56190a71d2e4b347448f0915422af456992eb15da3efc59f8b59230245c473e908117da335461c8e8719e633fc8628ee921ba337c86090f525c64b1c78290e5246243ac7398925026a38845088883181e00fc1b092391d1e3b2464180d12402348c6578dd51ffe46cc9888d91194640ac7278a291b3e490e9388c231e0248ec7858a9f15722b3c5748f1116762d548b691611cf62fa46038c1b18623c3c630923f1a5632c472d8c5f231e30b460b8c0317ce39e4876918b16a22cdc7898ae51596380e5598f0715563bfc32f89f92321375643a887d038e21dc09a8883007e481c7648db710f60f9479f888f1d1e22143d1825f10f2467c826912924321acc35a8e091baa380c7ea8e650bce4a740b08dc102ce3b9c92f86d92486499c76392650c7215ec82087290c6e08847058dd90af13eee2f38e54a61b245443a8135111e3ecc74c81c7110e426c441877924023f147a4886f261a21ec8a591e3116a1e9c6e888849adb21d443b8135012e454c76b8d6d021e47847c88d4b1a863e8a6b6ce9900de0194442886f0e72221c99393299106374637c8dd78d52467a83dc25d0d1e21ea710c87510fa071c4478871023e47548ee88e5112243d48a68879124a19dc3398877026a025c82d9153237e3f8c7d98ed710de352c6a1806f0442221443d88290c92424c7bb884f0f721ec43da87bb1c421cdc443932711061de499886f90d524804728907b1f8a15d406980cf242e151c0208dd723fe46ac6fb8e3d1ba239b47d191e30c2e186c30c926d24c63b9c2f68dc1216d3e8e6af8d5704ee3b6c7d1827aa64f0d8484c514d90e2047c12e887b0d1221c443b8135012e416c7f18ed710de01bc1038885262e034c06a88831f8a1de437c86a922994c7697a8a6f15ee21d4679888f218a2ef443e8cff10e62b0433e891d0cee21dc5a4887916c6429c74b8f05263a4c9c4388a45023e025c82d8fe310de01bc02f8059110a30e4840932920aa070c0d2819b03563fbc894888919be3b5c56d8cd3110e32bc7ff86f903ba075c75592c71d06220c6078b2f171225dc1b0931724623a2464191b91d6246cc059820d21d63c2425288931ad24a2c6b6907f155239dc5508ee91846328c66c8abb156e48dc86e923b21822b4c5678aed15d23efc7dd532990ee21d443e8871023e416c04b8fe3237e2914537910b111149ce7b88976a21733cc67f90c510fa047c8ee91d511ca3ba486e825d171221ec448826704d209b48cb887500de22144378877012e223c5de87a325fe3a1c66a884f0e6a1cdc4438e511d0615d466f8a2b2182442c98b80d311063f143549272a21721dc43788871d0625dc43a806f110a420461c805900be3a6404b90a716922bdc05a80bb0422081c4fc8aa91dae051c0cf910b15b64ca4354929f1bc24712994c893110e4b1c657889110de28444418c0f06c241fc1878c8323664a2c651904b1d16) (q (ReplayFast.packedGroup 6 0x87c8a58225030e41040468097014628a494e8e531dba290c974922d24e2380c6068bdd1e123c045658e7715423c2c5728abd153e3c4c5698ab9166e2bb45678b511f7e2ba48c58b3f1e2243b45ac8b3b1cf246045aa8be722e245b473e916117da39ec91c8be9180e306c7528de6a49b21f497a812724f621d40e391dd1112223c8ea88e51122453443c87ed10ee3cec9008fc5202219dc7108f4921ea4bf409a8d231a522d2469290a71d2e2b0c7828af725d63aac9188b61250237bc4148b8b21d6209c1308cf319fe431477490dd1d0e221c66f90c125c621bc9668a6d177a284439c8507210239dc2c58581148628ac74492711e123c045508f0b157a2a7c5698ab915da2b3c7df8ae9167e3c445ac8b3b23022d548b8916d1cfa45845f68e7b17d2301c91a8e0315962b947898b3716a2462c8768e7917ce300c60e924d23c206340c3929d11063b1437c86a9243244a48cf86ef0f76377431b82df0c7649a4936859f1bb63b9a926c887258e21dc4478fc51e9221bc09a88b5034630e4752932918723354657888710ee223c7e28f49190600fc84d9227240e02340518c0f07ca4ba460b924d1866077c787929d18c248fc6e08d2b18464b5a701d2711e023c2c54f8e02a44f1b2c364919ea49b221c82091ef1d8e349c216842f249a496491380f3062e368c8d94d2984be4a04130888710de21d443b8135038e223c8f191df1a52087c8a5818d030e410404680a3253a220c76e92f7110a018c8da52f79d32221c39c86f90d52467c17180632366224c1d483a31c9d4a06130888710ea21dc09a81c70f4e1e8c75a91e3110a34a46af8063043e06340c39041253a3b748dac893061a46cc6b491b49a4700ac0688d231d913a3e443889325160c348d94f3b826a1de479d8e8ea29b09748a6868f10f54bf6347887aa4f721f497a812710ea223c43988890ef649ec3f0867d1d9640147e292fd250221e43f892f7211e386c94a8886a5ef4bdc439528190fa21d497e9055111e21cc444877b24f619f43f090051f8a3b2c97a81272502474c9779087110e12944488851220237bc897887120123dc488352ef90fa21d497a888910e6223c3bd927b0cfa1f848028ecb25024bf482a8fc5202e049c7f787950f3a221497793151e8e198c75d8e3f251239540678f7122594bbe43a887125de402297ed27b10fa4bd409392fd23b94bde34a92f6a5fb223c43e8f550d1221ea940c88f1eaa1a2443d527b90e6223c444877b10fa4bd4093887510ee46a493d91dd23a6415494088790cee4b6c7e58e1b25fa224425288869c37223c80893098fda4c2296dc88f25b63d1c7e29004a50321f443a887725ea049c44491a924f6477444792810fc61a3c978532390e619dc7ae8e5ca613221c2528890a65730941688c22a50321d443e92f5024e22248d4927b23a64a042528886a65f21cc3bd86771f963972813c52d0a763942940c87d25ea049c43b8875111246a493d91dd10e6223c3bd88912502075c985886f204e20a498092f1217e3fc40cc819d033606346978ed7011a028c997879d0b96423c7b691e9110a1ae48059020a65f2244412887703ae4c2c43781c303924154439888f0ef64cbc7a787ed0fd221447fc8ecd1caa4a6c9958ebb26124c8c441532f8386072482a8873111e1dec093901124024cbc33b8fc50f46423c4438fff2366368c70d502790ea21f494092f5024e22248d4927b23ba070c0e48def1fde1e9c3ca879d204e1a3c7404e1b9c9e466c7f3cd8f1ff13a06442887703ae224482a8873111e1dec98092f1217e3fc40cc819b031a34bc76b80a3265e3d3c3f688571ff23d9c740900b23754cbe4428877261621bc4488873111e1dec8088677110e4cbc4418edd09d240847f38fff1d023d9c7d48fd51d764c248e04def8b12213a813c88910ea21f494092f5024e46a493d91dd10ee075c98588910386072482a888f0b12161c3478585109e4c0497890bf1fe23fbc3d381990336063469788851dae028c8138f4f0fda3fe4740932b1dba404a813c877261621bc4488873111e1dec80890850cee3f544439309265e220c27490271bf64702940c87d25ea049c44491a90d1e21ea93dc87d24f6098c347887a9e8f21cc72e91d110de3dc47a3527b90fa21cc447877b112243d493d88790cee1fb480892030fba1f7c96e886f250237bc6f2c827104a3d748fd92051bca386c7284def912221e43f688730cee43d43bd9115212a44ec6f787b10f6a3f547ae90f11be647ec90291cb1ca238046fe8e1f263e388c72cc4fd1cb14a06347887aa4f721f412e868f10f546a6560887510ee429c74b8f0510fa2d244398a6d15ee33cc44790c5177a33fc4388a4520b6025c43791bf1fc6349c037805f110a30e43d1908119aa46a48ee8ec1038606940cd908f19be3b5c56d8887195e3ffc37c8eab258e12944418c0f11223ba41b093171d0e437464180cf2366352468f90c11ee241fc449928b12ee49ec6b48ca31d1219dc6118f0910f22d8c55081dd03ae083455e8b2f17122aa45699231156e2bb48758acf1f7e39dc5748b3f246e3c445ac923b250146a6438887510ee025c7f1806f110a1e8c447887d2352423c14188871ffe1be47cc910ea35321dc4388097237e21f4439888f0ef62b0443a91d511ca224487a91a910f219dc3f690112406) (ReplayFast.packedGroup 6 0x2d5292ed0f1208247bc7638d9d085e49741cd514b911e3f1443a8135038e09847aa887921e2452c8148fb123c647840f08d7f1b5e0bac0808ec7085e495c92e839b073235cc092909b1a46034c44180c10a8e3dca80dc88f10fa2244347887b1eaa2d24692928d10f21fb45c58b61259a2ef4508901b0f4e1e943d18eb51586334c43a8af7110a30ec45982e105ba0b9c85381c7026a4bac79d8a4318b2308c5ee8e9723c640bc8088e891e0a452c1128187031a3f147558d81011a28a494e8c83246249c460690eb1e0239dc7868887195e2a8409292e9157a29b45698f0b1c062bb454f8acb1f7e2ae45728b3f159e3c4c5ac8ae9166e46047888b5122e22cec8c58e7d16aa43b45f6916d1cf248e48b08be7247639ec5f4927e9e93497c43e92f521e2223c438811f012e3d247d98135027621d443788890f4a221c993838f1106221435486f90a16467a7a4c871012e21f408f925f11224bd4878888f110e4c9c1c78883110a22243bc87a30df244a442791411052475443d83b91eaa3d2443786a9233e3a6430e900d10ea04d47c8527f980e300c93f50f18e7a1cec438913b910e37961c78884a4bf21f444890f510e64bd4447925f232a21e43f6867725ee1f743ef88890ef6480c6f288730ef61f7c3ee919510f219dc44887ed0d1e21ec87a9093222a44ec34c87b51faa1ec443a90f11be6175c96e8e5123f6472c4378e230e86389c6fe8e011cb24c7a8dac82521294bde447887d232a21e433b88910fda40443bd88889d17497c4398845203540f60ed903ca03721f4448888f251a21e43f6867720221dec44451a1823e025c06991a1017a427a92fc87d112243d4439888f10e2025c92f901b0fba3adc745888925ee21e43f6867721261ec47ea8f5d0c9a47ea97bc87324be21c404b888f10fa406c75b87e10fc6047c89a81db110e453e1a7909e9d1720a44128e9f10f5406e08f889121ea223c44383930706213c8cb8827104a21e43f68677249a40447e287770ede034c7ae90f11d4e481292fc87111121e8c442838f110d469643a80652349401e75d8e711f2949ce9398974a49b493444752f5a5ea1a64803887d24be4bd4438811f23ba474c80d869310ed4c668cd9318a037406c44884a5110d406e438811f012e3f8c74c91bf11121e940e38efd111e3cb4346887b1ae2038c6ed88830ef2407c88d88871f2e3d24067886f008205cc76f8fb3243645448ad8fd5217e37fc0eb91c510f21b1480d5007a5ea223c80386991d154866815856d1cd23942745c7e110ee21f4438811f012e3adc8df82210d1a21ea6b5c5471dcf152c7285007a4be4bd480386991dcd45467369150a00f1a4c43b4ec58ed21fc48084ee790e221f4444926910f23b9c4478887264e220c3bc8ec511ca475488d91451f8a401c492902e9d8b223c444887110fa3b9c443932711061de460692c7195e025c7f18e99237e349c6a58a450f4a49a443c8a6d19aa337c9668cf3218a2ef45088cff11223ba487a8e870fda1a3480d90dd2182404443d8b8b1f8a19dc339825f257e08841128c831e92034c0678ac3169240a49128ed715b621bc020803b005605ac57a8edd027e04f48a8889315522f7454b8ec5110a30ec747830d19463ddc90791b3104e3f546b58f7309762fd42a38e7f13f23a2a762c86f1d8a21e444486f90d52486489491c50f763f543178e011bf6453c2a491fea03721c444787ed0d1a40bc43d87791ae2038c6ed8882a40340144929200a29b3e7406752d780b601844494ddb9f3a426292fd2f5111e21f443988890c5a1e943bd925f210e376c43c86770d324b5a6edd2f510e622246ed862d0d324532922c5bf25b23a428a6c87d10e2047c8a691dca4bf376c439888f11121dec97a887d1dce47748e9925f10f219dc80887ed11221294443525f8d3221cc3168ee7229b21c443986930d1a21dc43d809703ae46fc7f190bf229a3cac76b80e31a6a354c6ac81d10b8636cc0ea81d324be4914763814d1af6005c80d4ee7824a221a6edc873111e22243bd92f50f4a18b443e8ddb1dce21e433b90870d324b5e3f088770fba1f8c4398871023e025c7f18fb31d223a640d791d91c7a486a773c87d04ba1a3443d4ddb90e6223c3bd887d24d221e433b90110fda2244131868d10f549b61888884a4d309746eec68d10f5379e05e8e4e9c433f141b08e21240548b644788730cee40448ec87f11e8949367bf891d24014a063cd87ad1ca94bf63f492009c431e0c441514da17e068476b527ba1ea224297ac88f10fa21d497a812724f6071c8ee914d1eaa1a2443d514d90fa4bd4093887524f6071c8ea91dd11ca224444490f5111e21dc09a914d10f21fb471087e30fba1f7c96e8fb3208221bc0468097014621c497e81e3043e478c8f087a71d3222d444287392502221c9718d29a65237be43c803f06c23b240688fbb23fe151c05e90c98a9643247274fbb8bd23eea940c88f25fa21e44488e9f25c6221a97ec68f10f5388643e888f10ea49ec97a888910ee3cec09381c723aa47744728891229a21e43f68b61214e3a5c09a8b491d0e33cc67f90c51dd243749668a6d15ee2ef4508920120223f1433b8e2119063d245618f05110e32bc9638cdf21824bf469292eb1a464a047558cd51bde48c44148b8b21d634a49268885187622d47c9840723c2))) (q (q (ReplayFast.packedGroup 6 0x47c7d191b5211e3fc47658d819fc6043c347822110f53fc67958ed708a2051c0678f71225d3b2e444806f034a22147d886fd08a246e28dac11f10e6025c75f8fa31ede21d434c868d24d246fc7f1887b10f23a6413182651ae2038c11088911e563b5c3f6841f08a2170c72780d3019e486c05e8f71240a47342eb8f631eae38f48da4fa38cee21e49348875211e22244438fff06ca46e275fc4ad110d447604b887310fa047c4908875261e2214037840b25ea0e141ca911d1ede22243bd8ebf10f219dc7e58f4723b211447e48fb09d7f025c75f919b1c9e034c228903ca23b21f408f91d5223a113425184551e56224489a80d3043e350487a8d4f1f454bd64908875012e21cc08f8fe3021e4a34347887910f60884112930b223a21bc7b7932f11114c3e3d18888a4bf21f492f930f10ee4bd486391dd023e1a5443850c7838e1a4c43a52f590fa4bd40928886a5eb4c3c43b92f50d2a21c297ac88f261e21dc439867d0fc2497c97a8689218e3b2a7bec8730f2a1e7472a85b72325432e01e90ca9d97223c439867d0fc247747b788890ef63b2c8028fc5019e3dc489e91cd225a220c2e38f7d22771be489d50c790f603f479c90c71fe144f64398f71006644f48e6530fa61e360443e925f25ea223c8ee81c7111221d434c8871110e4c9c1c78883110a1de437c91409b0321f46c08125110d48b661282d3184536066c0888f245a1f74439887d24be4bd48ee91d31ede2224856877b1b7619dc44384a50772224497d8f469b77497c8ee888f23a648b497a88791b7621c434787e10fc64bc434c88749b77025c443838307160ee48cd80d29b0321149164d898d364c063f691faa45b21f49168125110d49864fb854713f148b697a90f1245a4984438869910ea1a54940884f10e621f492f888f23ba474c7b781c30392423c44490ad0f924c0444884a5110d4c06723930110f621cc44788512022362433b8d8110f236ec0eb8e6d217e3fc40c68d9d2631498697a90f1245a4a04427887310fa497c447811f1d8247744448f6f0ef642b493086931afe214444884a5110d35fe04b887b111e49348088fc50cee034c43c81d701723fc47578d7f2075498643e887324be047c8ee8f6f245a223c444877b215a025c76092f521e24a0442788751b12214444884a5110d362643d888f20223b2c33b887903ae42fc96dc1991dad48b6490887d245a0494443522da5ea497c916887525b621c48ee8f491b1136c68c590ec9b1321e434a868f10f64bc40eb8d7f217e3fc40cc8d9d1dae466c0468ff90882393a96dc8890f4622141c78886a45b248443e889110ea48b40928886a43315cc90c522da5ea497c91688710d1e21ec439887d111e47747b781c303923d2444488790f2a1e743bd81d71b7619f480b92db1d763b3a6ddd0f110e21a3c43d887903ae3fc46ce90bf031a0664439888f11121dec98092f11dae4c2c6bf808d10de466c7278ff91b763ea47a78d891b26394c75d924d01a236b46d88f711a4247040b185b902ce059472a8fd524c249547b391f1073a01147ff86c31e4548b67f78885071e221a92fc87d24be098c43d922d0d1221da916c87d24be098c43d88e5245a1a3443e8875038e475408f868f10e148b697a925f245a21f4131887b04d623947ce868d10e93e76447887910e619dc347887d25ba21bc438811f012e47547d98eb70b9a0694897900d1ee213a46ce8d43019e3e74441522da1e248b443e826310f623949408f6523aa047c34788709ecb071c43a87a5111148b6878887d04c621ec940826b10f22394347887d10e248b47b252819252213a916c8731ede21c404b811f111e19dc7f78885070a22cc8068f4910ea1eb43cd8f5d245a1e0c3b7888325024c5c7c38d3f22993d264398f6f111e19dc444877b1f964b6a92fc88f10fa497c43b8f550d1221ea92fd2f524be3d2480d869925ee0274437808d1b02223c448887d21e221148ca88790fda1a3c43d87df0fba1f843f190f510ea071c09a9041043e078c8f191e11d3222d44428889110e04946e392e31d3e34a297bc88f0fc21f8c7d881350d3221d280dc87d20360494443501ba4be4b3497a8f4910fa43c494688910d1e21ec4448cdf19e633fc8628ee921ba3a1c860901b25ee1a644278827111e21e43f688751e7640bc8a580ff14863a2404e886f011a36045c58b611eaa2d2469292eb15ee2b0c8538e971e0a3aac91890eb1f8a320c8088135038e33545de8a1114da3c245508abd15a62bb47df8b3f16b246048b88e7d1ce6221c96392e9195e4ca479f8c0d20520bac17282db05da380c8f0502995ee21d49758e971d123c245508abd15a62bb47df8b3f16b246048b88f051d5648c48758e7d1ce6477c8f182dd05ce0bbc701c22518462f7461d8a2917da49c4701923920513cfe43a81c7007e481c7d683e507c2355445a8f3ea65343c4442850721024ca45de8b8b111e21f443d8f551692349457b887525d62b0c8538e97259a290c7448f0915422af45698aed1f7e2cfc5ac918122e239f45f68c391e0a3aac91890eb1ce63f146418135038e33548788a11007e489c9038fad181e0f941f092391aaa3cfc0d1925d03be088494e8a291b82490a814cf0115963c2c5728a9f1e262cdc5a8918b21da39e45f3928515722fa45678e7b15d24584788916d1676) (ReplayFast.packedGroup 6 0x494643e811f2176221a730c8751cc2025c34988769cc321f408f88751cc20d944434f6d90ee04ec7d84e6190fa3d5c4418885261e034c067803b005600c4437850b1aae43c439c91bf110e42ec25681c51a9239826abc8850d52467c37c8888a607471443e811f24be071c85d8886a4a71ec48484f2397ba1abc5ef4e018ee61ab48f44ee7984a308c16a82cd11253d0e43b81351f613d5e01f8f56a38b471443b8f430d2621d27a1d25f1e86471443b89231dce497c8e28e0110fa047c43b88730d1221ec79192532606474c2568886a60721cc04a886f0b8a1a2443d887d11124c0c88e88791aae3d7c8c98f6d110e37949284f5f8eda3d7a929c877109e43c4928c87d023e222444384ad23a64754887825d04c641847ff887911221ec43da91291aae3d7e3ba8e549e471a2443d869510fa047c43980d3019e3dc468f8f231ebe474c25688869c6f2aac75d8aa89ebf213c344887b111221cc981826304ca447443c88910ce236ec2e385b70ca244047af8e551c6e421a791c87d023e43c47f191bf110e01bc02f80db095a22148e9825f1cc13b9e92f8ee706ca221a773d25f10fa047c987888511121e543ce91c51c0221dc4398ee7012a21bc2e28887071e12b48e9910f0622220c791930310f1355e338863f1e71397e5fb82ad17e93b9e43e811f261e22140378877110e0e3c34a8fe29c0321f408f88731ede475425688869ad739a481d4ff19d3243c496d52f18c5a22228e2d1c525e23fc443e811f24be35ac8e984ad110d35ae7a18657124621f46b58873012e047c0678f711c023e040698ee724223fcc20f821322ae222443c86711b76447442790f10d121a5496a887a9dcf12b44434e018ca647326b5c87310fa047c7b791d5095a221a791c8730ce2464c7ae890d239d471692f91c506ca221a981c25d2605471692f887d023e4bc48e291d3095a221a8e2c87d023e025c06980cf10e63dc49878885238a3dbc1418889012e195c3ca8873023e3c8c94688790ce236ea8e2c87d23aa12b444352f190fa047c92f92f123a612b44434dff9f02456a6c0d0ed18be39e48c78be7185e2ff46094ea78a8e3a9a776ce7f097a3bb2978c0971fe221cc43e925f25e23dbc1418d81084237fc1b28886a0731a3434c887b1e8b40ec98c4dff90e63ec46cb811f019e449c89a8f711f02456c43c4d979f92170c43a4d8190fa4bc47f8925f1b02365c1b288869b2f0a0c6ae88731ede025c08f80d3019e353c7b88d371a3e39846cb8884a5b7164c7f14d97a1e224547f1806f10ea49a434688791b2e21ea730d0f10e7246fc7f19015221e349c6b188929b03360443e92f11fe2497c4279281232e21e473092db06ca221a96dc87b050621cc7b78097023e034c0678f711b2e21d444492db2252456c8058fc91f623b5c20f81e11ed54b6e037887b012e3e047fa921122ae107c96d4d9790e61a6498c82211e563b5c20f85c32076456c6cb8f811fe5398643e887b04c62244413826504c244748cb82831aba22247308365110d398644288731ede025c08f80d3019e3dc473088751bfe16fc2e085b51e8a21bc7ea919d2072220a6ffc87510f221cc6dd915b12321dfc3b687751fea220c72a8f4f233a21bc285921b1bfe37f48e291ff0d6635aa730c88510e63dbc08f8e6125f621bc8ce88830efe1be48a14e6190e6025c0678f7101a6221443c8dbb22b624647c0877f0eda1dd47fa9211110639547a79157083e467481d886f1cc240342c8858d21ee425c70084bb0d663b9c8ff4e6190de221443c80971d32069402c8ed72196078c73091ff0a9615242a38e510d66467c8e286fb1cbd456e43991c1123247326a9c87b1dae47bc6a981931e62456a6c0c87d25e23fc492f930f110a22243d2887503920a0c6ae88731ede20ec8a652dba076043c1c28fa320ce078496d514da29a0d94443514d8f4a21d4037879d012e21cc08f80d3019e353c7b88d1f229a3f247d88ed722aa10746a082071b02355c10f8fa31db621ec6ca8d911b2e07b43478f331fe6494492993191a5e224c0ca8da91b8a0b2c9119228a29b21cc08f8f230d1e4a3443d887904c609947e591c11f3b1f148488ff49e471e9443a806f10e64c647f18d3f072a36747d1919b1b2e21e47fa8fcb238149566cb8ff29aff398c8cc8e50a633403445991bea5e321f408f925f23aa12b444352fb8b72172c72a8fd50eda421a6ddc873239e47343ba8f5c9d9721f408f91d5095a221a8dad1cf1236472a6d8cb511b6149167ea9086a4470c2c9114ff190fa047c92f8ff125ba474c2568886a5bb21dc43e8f550d1221ea7f8c87d023e497c7f892dd23a612b444352dd90fa3d54344887a9e870d944434ff1812e21cc43e811f24be3fc43f1880b101a3d0c7b792dd10ea49148e68f71019e0d9444352dd9f662034405887325ba051c43791cd234313a47b888831eaf0da40674f4390fa047c8ea84ad110d3fc643e811f24be3afc8e984ad110d3e8e1c283951c9d447641688251da13afe43e8873023e025c75f91d51ede44747d190f1109e4a048cb887b10f2098c132867711221fb44128ff110ea3d0c7b187831eae3d744418f8786d23e1c0674f4390e619dc41188f7019e3d1c7b885df1e853fc643c88910fda19dc04b811f1fe222240f1877b219e208c47b91a1110d3e8e43980971d7e)) (q (ReplayFast.packedGroup 6 0x12b44434fc5a34a22243d2887520aa1e8c442806f1eca21cc3ca879d012e09444478f491f8a1dec43c80d3019e02bc05c8f711f463f8c0879273225e3d1c8968d971caa3ecc7e8527391121e8c4428f6510e6223c3d28875039201bc0e187a704a219f44269013815e221405c8fa3016a02cc04b91c51b4e466c347887b03ae038479588931b06404c6b09020a34b469412891d4a1eb221c18892f5871e46e2690cd2111254696128888924be46927decfbd1121469644487a5234a223c2568886a34b094444487a710ea1e8c442806f234a21cc8a9814310de13946cb86810ef6472c7e5887923ba097443d8689110e0e3c97a50bba1ee12ec728525f8f4a21d409a9152a3f73eec8fd51a9a02224b47bf4e8b9b2e3ec2981c39711093afe9918878a4f740d493d4ecb9eba191c8fd51a5924221348d2888f04a23b2a8d2c25123aa094444491a511ca47728d2c87504a2454c09a87a7234a21bc41d8ebf10f64c0c8ee4ebf90ea454c09a88450d1e1a248ee8ebf1d1646a2730ce99235d47168e288710d32398443e925f2176049444350bb90ea21f40e390bb110d398643e8e61024a221a7c2c87d1cc2049444351279c7a47626e2c29d1fb13ff62e586b523d14a9e1ef92a6a55304c495452d987be10cc7f94f278eee3e727bdd32b1dce02b47274e619cc221d48e2869910e134ee69d80d09cc321cc8e2887110fa497c4448e611ede3dec793877f2286221c37c86ff095a0d94442910f23a60e248ca887925b22244131868f10f54b6634a8889203e1ec4439877f10ee4b648ad8fc925f645144378f6b1ff93c9e8e288710d2a21f48e2887124be221c25691d311060da47938dc51122098c347887a9e4f1ce479388849b8b497c43e88891d0e337c4398dc50ef633d467f90c5110e12b48e9888306d23fd424d8ee921ba43047a78877224e107420f8f8521ea2b048e28a4324e63a245368f0922ba429c5508abd15a62d246078f7b1cc23c144388bbd232a1a3c427887916c221ec5c58699223a428c7cf92eb04c2349457b8f5f156e3c0457690e51f7e39945678f0b24622cfc5748a9f21d62d647888ab323022cec565917116aa2b9473e916d1e2639cc8b08b371cf62d445f7918b247243b473c8beb258e41849078ea9213a0e9c727808d03c2451498b81991a7e47ba963ccaf1f024b1c6418c0f110633540e181c90f92214c651923f110a30ec976831117ce443c9428c231dce0b64753523f995e21ec4418877233a21bc6418c0f038607248408be7247e0c448878ea906fe0ba46c78e4f1fb202340f09145005a4c5c0cc8d9d23dd48fe6038c1b1806305c6198ead19aa30e482992851e1e308c630923f1a5632c472d8c5f231e30bc6098bfd257a41fc16b8e529b3b34fc7278da31b3a03b41e2830f1125371692f887d11124714439887711060da48ce886f110e12b48e98f7b1cc23dbc4389143210e3ffc3d892fb232a21e48ad8f71234234ec0684f9d8cee1fb43ee8822a5a7101c9694f7ba38a21c47bd869510ed36a65fb88e717e94c3e5ee82a117bd3dee8e288710d2a497c43e88731ef64c3c4428e61238a21c46d48887095a0d948e992d91f3a22441318dc510f545160468ed71a82034a6e2c68f10e13e7644488730efe3f2c7b791c11f921e9c3d2868f10f63e74437806b1b8a4c2a7cec26321ea2224439877f1f963dbc8e087950f3a16e47ce8e551faa20d441c88270fee3d9c8f8920f228a3fec35f86c11c3a0e241bf83ad204e35fc7274dc5843e48526d4d25f10fa47144388879110e12b48e9825d0d1e21ea96ccf7109d24b640674d2f90fa128c863c26b23a5490612e91d29f3f49c45158a290ae63e7a7edca2b0ae228a2755caab200e2aa2799cadd1e662b6a893cf810ef6449a7c9d2151f26061c7294f279e4e0c444434dff90e63ec49088d971bfd455e71f8e549e4f43c48dc4f7ba4be220c1b4887d261e221460788890f4e1e9457b87950f3a39840e181c910e63dbc66f91c5148621c467f883b0d2a1a3c43b8b4910f62e2c8538d25233a3dec793887916c24cbc67a91570146023475591d3095a221a969c3e3083a05149694eab98762ef444292ed158221cc9398e8914da3c248ae8f0525d63aac9188aa1157a2b4c5768fbf167e2d648ba8e77230245c473e8bed2472428c55b8acf15d23c4459d8b5522da458473d8be9180e306c7528c8319a6431443e8a1104c209941318fdb210a22447748c311dda3a1c86e8f0f248243047808f0b153e2acc5658ae51e262cdc5a8918b21da39e45f38c03182e30b48c78c63110e4b1c974831118be48fc72d90e1196643a462e918d1852304c5fe8e5f20fe393c02e82cf06fe46ea8abc88310f621dc4398f2710f23dec43e8369111246847ce91d3095a221a7cec8731ede0a0c1328263210a16e47ce915a9e4f21ec43e825d23a612b4443525193ee02ec4fc4e61a4be21f48ea84ad110d42d685a88889f3f284477c8f9f13ed3f6e9958ee71c9e00b405b80d09eaf30944768c229d4f00b47ec50ff8eea43fa7cfca111df249c44fc8a291f3e3a9a842c8911caa3f543fb9084a607097443c90950f8e4cba8e2d25f238a4c0c43a8f57012e1a4c43b4f5790fa047c7ab888310ea3f6c73092511112221c2568365071e033c8a2817922861de4793921122ae431c81c841f10ed) (ReplayFast.packedGroup 6 0x36446d08fe09edf21dc7aa868910f53e4e7c9812308ae025c067844f08a63e047b7817920593dbe04b825110e63dbc2e28e8a9edf21cc0918097019e3dc4128902d1d823dbc8e6915b0cfa44d443c514184a21a4c7d84f938246113c2298f811f2609448a0887525ea400c43984e51e923dbc8978fed0b8a025c7d84f4988a640b47c9500388a63e4c8a08875038e40b297ac68123aa071c43951419f024504439868125e945067c9845708a60f9c441888910d645048164f9390ee1a4c091845310ea094c7c981c723a93e4e12988770cfe048c43984e50b8a44bc8ea52f590e64bc482a4de58dfe1be46f291b8a28322247c091410dfe1be4443888502464bd276dc7ed20be433a927c7e30842223a7b8cf71008221ca922c8890f4a491276ccf5d1d763b32696c251012e46fa76ac88f0e3619e43f98f249beb219c4485247a48e09da981ce990a164c0c7f150cb9a9e432a87dc8910fda483a737c877083241027c2c7af23d13fde61286d318453bee8c68f191f6f3d5c7db4e95847e40da749cea30cb63d0a8d3c1e3234e21ea782ce971e0a2b0c5608e93155223745554e899e8e3a245228a431d2a3bea7abcc391eae30ea7c4cc83226e3212721c88919aa1e9c6694e979d2e4b36966886f1c8621cc54b814115294b369668875152e175454a4e43952a365c54b52cd952a3f2454b4f4792ee3d1c44192cd10e613cc4ba4f4792ee010c4ba4e9395763a4a77dd2711df53c8e55585e715514bb69768f231105383e7088e0f212d4b6e74c92daa0ab21cc27285bf2399469690488af1d913cce9758f3310f5455e439888f0d0244b48e8915720213af63f59202a65b02d4059919b1b064cb27e8c8890f4a3f4443c88891d7a46941288875038e41544398f471c863e243d190df107a3f2c4428ff71f021dec7af91d71e9e3e1473790fb1d82473c93d8df29f133d1c72191a510ea071c43990551fa221e444487a71d7a09447f7888500de437c41e8fcb1fee1dec3bf8f5f111e220c732841d1f0a39bc87d8f89239e21bc6cb85b71bea029414a91551dae3b549058d2d1a8a3b6492781ed1db608ac7c9810f1f46400c21c8ff49fef469443a81c71fa221e444482511e8e20f486f90551fee3e127a3d1a510ea071c43988891d7a3d1c7a48f810ef61dfc908888f06d2220a7a4cf47234a21d40e390551fa221e444482511e923fdc43c809720163ec43ce87950cae464a805c8731b2e050c805915a9e9321d47e88879234a071c82a88891fee3f4443c91a5038e09447a44f4790ea3fbc442806f234a071c43990551fa221e44448ebd04a21e547e58f470ef61dfc7af888f1106399480990fb0cea3e248e7886f1b2e195c6fa80a5052a455476b8ed5241634b46a28ed9249e07b476d821f23a5404e8d281c710e63f4443c88891f96415480980971f0d3d1e8d281c710e63f4443c88891f96072482a81c31d7a09447fb8f49202647647a3865708a245348e95013a34a071c43981c920aa070c7e8887911123af412886772026474a692c8eb23ad429e39390f49fa322243d28fd0a2bb00fc1b080d6a0f341e48e04fd191121e8c4428fd1071e221a7e8c25110ea3af4760825d11121e8c442806f10f6025c939c68f1fc5404e44787a3110a0944329914c9d233d747c450478b7e411c7484f7d97ba0a745ef5149a29221ea737c6751d82465c43c50d98cc6401c76750799bf643da693cfe31a4e46fa805d1a110dd38fe06780d51b1635047274ebda34a3d9475e4fc5971608cc5c44ebd911221cc75e877b111e12b44434ff9814a3ec287dc06f09ca43ec7fc4ebda34a21cc7b78ebd1f8a221c2528e3f11213fde3d288750f46221403788731f9619d48e88fed1ff138fe44487a510ea1e8c442806f0f2a1e744398251095a12941c7888f0d023fb47fc912d23a239547ea8e3f1fee3d9c90190111f62402c89b8723106a02a404891b31106416483c90d89ff313bc44184e51ff13af68d28f65111221cc75e877b111e12b44434ebd91123af43d288749d7b46944398f6f1f8a22243ce87951d7a220c2778e6f23a244b472a8e3f110e12b44478723240539be4398fc50d02223c25688869d7b469444487a3110a01bc4398f6f1f8a3af443c8fcb0cea3fb472e91d11ff321bc0528ff89d7b025c75e91a511121e8c442806f10e61e743ca8f6f1f8a39bc7f68ff9225a474472a8e3f240612b44434e6f90e63f14340888f095a221a75ed1a511121e543ce88731ede3f141418ebd014a07c44378e6f1cba3f2c75d8ecf0892405c3f1888e9cdf244c44784ad110d3af68d288890f46221403788731ede3f141288ebd071e221a7fcc4f109ca21bc14a91ae9d7b1e8c44287950f3a1e9443987a71fc63af47f68ff9111e112420e868f10f6075c7c78f931cde39547be85b71d9a3aec8ec4ff990e611343f18887202212947f4889110de1fa4272912d1ca93af643989130cea242c33d888f08921a3c43d81d71f1e3b346cb8ebc9f8b3f1425688869f8b3f148d28f6510e62224447877b1ff2401442387e120253fe68d28f6510e6223c33e884d202746941288f6511121e9443a8f491f8a07240e18283108a21e444487a3110a1e9443a806f10e6025c3d3924d1e9e404c0698ff903ae21ec44383b90d1e3f8a809c885012e02bc05c8fa31fc6404c0874fc59f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ffc89b8dd09ea344dc3918887110612ac1c68f50a6374694441512b90d244aa905c36123393b4e76988a5241546a68d4888e9ba30e448dc4f3f8ef640426c8cda31b223cfa7a8c3112371378e6de8ecea53f4a7c44150cba62e432c067503584ea40d443c86a3112142de94a85bd1dad3eee7dd90b6a41b1c6438e871b21334264441514d89422242739cb631d122adc74b8acf15de3efc59f8b59230245c4782923121d639f47398bed24e23c0497b8ab315962bac7888b3b16aa45b48b08e7b17d2301c91a91911dfe45ec8c18f13166e2d448c590ed1cf22f9c6018c1d1d4a3c2a979c12125e6427c1a7914ca5e7221c77591b906b641128f2c8df23c94a9644487b51faa4a943b891289d0f223c1f38ff29dd322447748e8725e544fe89f9102a297452c43e4f7791223ddc49b920c9bd304744494fbb9ce23eea8fdd1fb10f1487e85f8da7243d370e6078da918194c363bf88829adb477411391e29c6b38d4827507b926a3f427d1c87120c63e8c1ca80911e89442e6a6927b23a53bc6447834d1de13e6625b88949c3f4734740cefd23a94a2698a80a3011a466c7cb80d0a62b033c06a80af1f2d40967238f769bb7025c98b8d411bb53bf677e9024a607141498150c7893e431a804c7792251362e06a8d8b1e7d4bbe3d388889bdf37bc4394e979d2e2b52801ce9715a53a267449002a52b1754437814b0ba221da6a6c12710f936f60a98dbca3cf479c437507da0fa221a86ccf4f21b140e68399038a5f74bec4445123922e448a69dc4e51a753dbe8398f6ea6074c0c4385145a28a21da6a3cd471a994b0e96188749e9b3d3443b4fcd9f9a21f2921d243111d4be683992f8a5534aa443b513d807e44f26c4cd8910f143e687c8876a34313948d052d9a5b2223a985d30b10ed40763d3901ca2ab1e948aa4f098fc63c228d2d1a510e5386e490884e9d2b3a5443b5319a63221c293ccfc924f14a6e94d88889ddb3bb4437531f88ca123272cc6b123d13e0e37e91aca36b46d44394d818ef63d62952c79f254949fe6098c1524fe303a96ec365226e3d627bac7a30df23dd2785d2711e023c2c96e887916c649448b6919122c23bfc73d8f0726522fa45728c011e26305c59b8c3316a23c3c8c58d8122cd434e98790d31109495e92b8870a49f493c7c150e9a1d232ca713c35f11053e4659691a7165d3d16438824b1e89362e0678d8b01a935e606780d51af2362c79f51bda37a21c26e0c7e30fc2370293fcc0d1b52457a92bc24b25a94b1e9638887213e495c77583a51e5d3c3643c905f23f13dce82d886ea0bb21c41c7905ca56f21e43f692b72565348e78e916718be426e8c78f1b1eae30a282dc87104b2416a6b9c13b029647628ded1bd119e3f8a92bc887236623e48dc52438fd61c6c7bf4dc1a082231c8f2529d875a4a72959d2b310f14a761d3928f1cc6393a831c8710496418a92ed0df217d489e4138e50a0bb41744384e0390de04ec0338037052a02948d74fe79b223f9a7bac8850d523dd2814c88922523e2689d8f889d27493c7494f3f9a7e393a994cacb159a2b04964917a9f7b22444348fbca297071c8ea4d299ee20342798cf4f041e47e2696c871023e34b27fdca2b14523f6c815887aa59f4b3c7fd8f30a3c327dc05889f8a5ef3c2c96e5013910e21c412881232025409e56e860b15b53f3611f8fcca2cf31848b38e5b204d406e0f08ed69a77221c7b884e911060d8469d80cea4471e9444452ed90ee04ec7fc530fa61e4bb44374d7fa2ce45a4813ccb11a5538765558fbb15514b2e5968b2f2596191443d4ffb95ba2b6c6cec60b032621ea900d201111d47f643c91fd124e47e2753c86b111135ae6b58e509f2b3e54554529388124a4c444523f80ca21bc2e2929ea017402c80652c7910e0d348a6c3ab1d513e1e447834d086a3fca809c38f1af93d2e7a59048a3270e3c7f1500b871640ea7a4c82720bd365e7518d970cb23ec2983c88f0f061c8c8024f9d9ffe2222859c401216545067518d970cb23b5a7ffcfff110d3c267c0844f200943963458fcf10f53fae43986811fd545f63528e50a50b027406b4f898dfe46e296fd2df10f94bc644383a520293e4e227845302463e4c43792f110ea094c7b78f9f90ee050c7fc4f479e8e3e7a721ce431f124a128b4cf8922d14b369668f4722f93ee67a392cd1f71439e9668f4721cd3c1678290e49f833c147e051919e8e464277ccf471df1422e7a3908aa1c73d1c8714f07a59a3c1a744ce891e1149c67a392709def3e2477b4ef3a59a3d1c77951679f12459a870ce4321c145ee966917a9a57390c695523d9f1248f272dcf891cb543a67c490e8a5bb4b3454f5003a59a2a8274bce9715793dbe344887b1eaa474a7fccff910ed4bc6839812308a64bc4439888910d61e947b791d4a5e33e4c091844f08ae114c7c092f1111221ac3d291292006220c1f183df07ce21bc09191d325e2222443587a52252400c4418fff215a411c8dc839307224b7434091d9239a1a4c43b80a522823cac09991a71ca639c47ce87dd1eba21e434693069f3b1a0493d928124d2213c43d887904c63d744488f9d10a2155c86752dda33a4b72801cde51111411e82385bd10ed3dbe444812308ae114c7c083e7039e220c6f29128a14b21a480a90a523a53e4e7c9845320e6048c7b791d29d17) (q (ReplayFast.packedGroup 6 0x129409188911f1a355c43c86790fda15847bf4d57912221ec447887d04a209740eb91dd02d2355c33c87ed0ac23dfa6abc87b1d9a3d3c2b0855f1e493e3644788771d463b5c7c681d710f21fb42b08f7e9bb721dc43e8251238a047c86f92ab21e2366c70d924f1d6e4bb41178ddb10de4c6480688831d32355a955c87d023e21dc12892ab237e08bc07182291dae47740b980cf1af6362a92fc8891b6e21dc43e825110e63a8c43a81351dae071c749858d111e3a9c92f8d4b1f5e4a0443d81d71f1a221c6db887710fa09444398ea3026a3b5c8d381c71d261294091889125f23cd27d7c87d04a221d47d78123110d3ebe70890f110e621f40e38e93026a223c7518f0520b640cc43788850a521cd49488e51234a3b5410288789a9736dc43b887d04a221cc43a81c724be3a8c09a8ed71d2616344478ea7238a047c79d90df1b7e3c14427927b091e088c8788e1125fe3b8c6968d27206611ec6a18da71a96221492c87351f5e03c29aec88518763b9c721535b95563eec55453599e024bda995d32b1c853b768dd810f2042369476e829f0062362a9abd32711053b26444877924c94ab6437803f1ee2459495688829b6f36dc43e84ad110d36de8398873111e1a4c344887d10ea21ec08f81c71eaa47728a6c86d111e219c8a6526193ee27e405e9260a40f01944398875026e00c49038db71d91481e4398031240d4b5612192d4a6ab21f412b91d4a19300ac05a80d4a4c327dc4fc926123c243229a7ceff269d4d4e6d190bca6a3351472752f1910e0e0c9784d4d9a9a45fa9a7d17f22f635366a691869e074bdc7808f03148a4d367ed9190a697463c99a53499dfe45ea7becea30a6a14c44378f7d110a019c839887d110e44c60919192a29b4534443511ba23622226a3cd4722613df67be88889b27220c1a88d931fe53bbe9a18c03268d3bd64378ef51dde00340078892a68f39d460c927f18664d1a957c879255e39429a3cead1a4546368c69340a2f345b48bc8b6316a2428c9a2917b23063c4a918ce7b267139ce56e92d115b536c69a18f131cf24d146d850d39e264d126a3c0dd1a8d461673c9342a363403446991b09c17382c5145173a3063c4c9a28b51231645cc73d93391c864d0c73c90ed230a2e248c392eb1a9b45ac8774ed39da621ba965c879104e4b2a7bed0731ef93a1e447835f1d0d41c693288829ad73d7430052cb9ca2417c9654f3590f2223c95987ed0a9e3c927bec8871d4614d429585390a623df443e812310de1e8c349868910ea21ec0328f3504c640341c5889110ce35ac83852cb8ff2433a933d267259635348698e72a4ff434c93f52f79a9a4bda785d2cb1a9a434c9338f0aa2cf499c8b352cda596353486992cc9f7335347dc50e79a9a439a77fcd4d1dfd45be869916ea2bf434c8af4ef7a4ce3bda779d2cb1a9a3bca73ad0d31ce948f6933923c9cef434c73b50efa59643ba7e0cfc1259648c2917d2cb1f8248ba9a2d2cb166d4d0e8698be6a683499c62e4e979d2e2bb2744ce8915714cfe74b8aeea67b4b2c59d533ba5962cfa99cd0d317d14cde8698beca66b499c62f5333a4ce31826f0ce89156d489e15f82bb235d446e66f8ee8a007305c5fe8c332005349669291389c1728ac95f8e0a9f57105c1f1829b080a05247d54d6b8d12209c6b5887a9c6b3bf471a911aa017402c7f15207826e481a6c9cd9321193df648785390a5621f47be9227110e12b4252888f11223a9c39a87e124863942913c87d121e14e42958887095612b4252888f11221e8c75387e1109e490c9134f7d90fa047c8e950d58ba616ec72a4e43a4ce301c6018c1d18623c3c75691671c86317c6e190d4a10321dc04b8ed6a27f44fc7954eaf83ae3aba919d2331d9d4c3e390905e9f2b3e5455550039826348e9338d22a04f3e7487891b89e0b21f40e391dc9df7458c77d506d9d12353496590d324ce2adc5678ae91e222cec5aa916d1df23c0497b8ab315962b947898b3716a2462c8b98e7b17d221ec5c592bf21da464473c8eff17ce45ec601916b182e43bc61991871d5a45fc73a8c131a4730bc691506fa0de427c836506f875641ba7d1ce990a163e8c4424f91894a221a74dce9b10f13f0674b8fc11f2221ec782902715ed3e4674b8fc11e0a4bac57a4e979d123a5c55b8f9110f2400c9648ac09f233a2474b8ab72006428c56152cba5963e4443b50d3a1a6220c987908111093f065768fc09c5738b471588731eba46d28d1c88f10d61f748d14e899d1235365378d4d14d942068408f7d10dd4b9e973886ea17342e479e4e459eba38f472291ac9bb30e440874e0b8aee21ea6d4cc07183630746068da918013b4641788271da135567518d54a20702a4881526591121be43d19128a4cf316c7ce8c589b3f437c8e253119e9e1fb47f94dd58d1a3f3443d527da49e10649404d558a623ec26d5cfc90cae3ec28efc871071e40ca94ac86f0066035a819c871049e40ca803d00723814aee95d88889f933f2494a8874a64f04849934db79b6e477c6d58d54a2cb1de43bd8883007e21ca6e6cefd23a93d6e74c85051eb63f8a7b6c877013a3db286acbfd231e30646164fff9f02202c9085241a48221f26e8c41911c2374443e81ad11123f8c7ff848523a5374643e887511123ffc8e984ab110d3ffe438888f050621ac7e8908f110e) (ReplayFast.packedGroup 6 0x3bf46cb8f7d10ee09448bc914d2282221c09191dd04ba33cc2528cdf218a12ac67f8ee9111e1a043bd8ebd0c5a2bdc5de8ea3249e384c3ee8e931f663adc87e8f9f1582051410591df10de3ccc7558b63110a30e42948e0b21ad3af6447871b1d79382e5c48d971efa2d247e08e971f7e4cec5ac91751cee37845678ae91e224cf45aa917722e239f499b916d22c239ec99c8c07246a45e49518a451c164a1c9388f0125ee2acc5658ae51e264d145a8918b21da39e49a18caf1c8545067008db710ea18b44444e019c02365c6db888f0d0245e48a68f7d10ee21f41288ea322821c6c7e2811f110e3f4425590ad11121dec8088851109e4aae878858f20b640cc95551419c02365c7be8ea310ee21f41288db7111e1a048a691410ef622228a0c88f200a3fb47d94e019b2e36dc447868122f2453443a8e0110f21fb48a0855d11121dec3d291a3224642b43d88d6aa283223c8bc8e0110f2365c6db914d1d861dec4444e0190ea223c6cb8f7d10ee21f41288db71d46380443785bf2282047c73f8d7f10f6075c12e8ed702ee47728a0c8751b6e380443785bf1b2e240c43e8f7d10ee223c3409179229a0944751914110f6075c12e8ed71e563adc6d98f59249a1ddc7a787ed259e3b340b691cea2831a3443a4e0190fa365c7be88771b6e223c1288ea31c0221ec0eb8ed7228204ec8368e7f8d0215748e6877b111141b67008d971efa21dc43e82511d4621ec0eb91791b6e223c3408eb71eb21dec4444e018d1a21d28bcc87d11221294443532984a2047c8ee52cf83ae43627e2c877249e20247f68fb0a5572214437873521ad45fe3ce879522ad3ff63ee8ffca0af04d47a64d979b2e223c43e84ad110d4d3e8c8934e9fbf20943ca884ea23f3dc42748fd89b2f16346cb887d023e447c7ef887720ae45347e8917f04962d2467f92bf218a36dc7518bbd238a437c2488da7109e43c496d91bd237e35c495580db04663f14117823104523cac76b914115b647742268db31dfa42bc4448cdf19e6486c57a877b1dd24b3c33b8b6310f23a5c9388a451e024bdc7448ac1159e2ba478b933b16b23c4499e8b5522ee45c473e93371f8245d473b811f1fa222243bd8efd215a34d475190f11a4e284492891911dfe3c1c994917915ca45847898e7b268a4ce45a88c07246a462c8768e792686300c60e8887195e3e5c98a80d31ee2347c00b91c110de38f47fe8e0123d2221461d8c0f09823a948368c171cfe328c619909b1de63a3c6ad8aa8a59f401496791cc9b2f21f408f8fdf10ee415c8a68fd122fe092c6db8ea3249e1f7475b8fb31d5e365c43c86771d1a40d48ee8efd02ee2224856877b0f62403a746c8791d3e4b8c443506d980e306c8368aab15523aac0ae815b1ffa4d727efd14d22fe21f4121811f1eaa3f7c77e91dc9fbf415c8a6917f10fa3d5408f82430fc236dc33e8ea323ba22243bd8887095a4b7480280cf1fbe05ec32a91cca23f21f42558886a29b4534444517f90fa45fc44784ad110d45fe43e917f095a221a8bfc88919e645fc43d9057105241cc88f887d023e4714248858d0d1221dc6d38ee11d1a12cc23d92591fa22d243468af719fe2ef452290c5142236dc7518cdf09623ba48ef8885187232bc6c4867710f24b8442790f11c221cd4696905b1a4e21bc7fe90311cc6377c7cb80f11a92034a818c87924a21dec5c4887b254639443f592ff20623854998920d0d061a1470b9059181e2b0456e8a2b17ee1ec471b9266a5c321dc9278fb3207a3e5c06991350172477484f92e09b13447c2c6887b22fe1a2443b887d023e3a8c8ef88851b6e1dec82b882920e647142488da71dc211ec92c8fd11b12213c9909005202243c470887351c3234b46938e511a7e35246d14d898b1a21f4839887b223e45fc8e2868910ee369c82b8db71d46493c3ee8eb71b2e469c77788791b121a6c9718f5c9ddf21dc7cf886f023e3a0c81e912f1f2e44d48ee4da79b36369c696517f90fa12ac4435187a1de43b48c38e7922fe3bba967d1371fbd447e43d868d10e9368e6ef80f09aff1a3443a4efb8efe13a48ad4ffd8eee1eac7fe4eaf84963aba84dcf0f1e3a3d5c6164ef3a6664b347798c15185e426c77d9335268235fa6cccd991b4646fa720d1291ece44b48e88e410f3a447a82bc89110fa1294443522b90ee09647d84db790fa36dc25588869f1b21f443c825d03ae477492b816924654696439887d038e3c1410291a49b6f21f46db84ad110d497e43e84ad110d3a9e43b887d04a2471486f868d1c3621ec87892aa9b6f222475188731b6e223c43e8ea70b1a497c911868d10f6376c95f8b8b19fe21dc1288f8d249e384c42488371d263adc7d987dd25da48ac82b8dab234e04f4967887926b62ef45b08db716922b0c2c68a4524e23c0497b8e89159e4cfc57a8fbf26762d648c091711cfa4cdc5748f11267a2d548b691611cf64ce46038ab315962b94789934516a2462c8768e792686300c60e8fc121d639dc91a888f10f219e4854886f0a524314679887d110e32bc25281231122337c9518ee9268e45fc8c390ef22d645ec77f90e31cfe3bb42a88561097e13047ea92b323fa3f0c82892f91c721de49478efd1caa220c90d906b1c9a0d848fb838f23653e3675188731b6e223c43e8ea70b1a497c911868d10f6376c43b8251110e))) (q (ReplayFast.packedGroup 6 0x129444887ed23463dfc3908f8b1f1a4044346887b02460944878883f1c06221439a904920be3944828864b23fa37c46fb921aa0a345347ab90e31d9a21e433c88750f4a21f444384a511221fb48d18f7f0e4220fc87891370246094472a8fd520464b8c83590510dea1bec36f869f0d4246cc94e91f501523d4c69388951cae4a2a701cf810e4244dc4488887110621e433c88752576380c83e87c91dbe156c7ad92c1243541f68d98891110e220c828907d07620ed494e906305224b5c0178fd89d9b21d4766869310ed3b3643e88751d9a49a477e93289d9b21f476684a5110d3b3643a914d21c622446e5887d110e22243d2868d10f6090c766907703ae048c7ab925f10e61dec8919017215a44a4808905523b21ec4428886f1db2386c8f486990dc24174442507790ea1a4c43b525f9eae497c89b887d110e22248a690e31d9a3e2c441889110ea372c346887b048649a409190771f0249147c691dd038a073404b8eaf007e457405c80af213e495c6c18d271fb20c3c83a507791121e94346887b03ae3e2c8439129202221447ce8f4f0fda386c76791dd0d321a4c878817102d205bc6b891b320ee3f9c05491172291497e43e914d21c63b3443a88910d1a21ec12192691efe3d3c3f6924510ee075c92f8ece9f1b1a6443a4ecd90fa21d4871888711121a3443d824324d2048c7ab867f0d0219e4489887723ba21cc34c81d7038a073404b925f1d5e42049198fa91d9a05cc0ba80cb015e3d3c84f902f1f1a349c3bc8d8320ea220c1878fd8a4bf497c43b52458d2621d292fd32902d24202871c87d21c622442528886a1c721f43f0887704a2493c7ab8875229a438c43d925f1dfa491408f87ff1fa23e4444491dd24f609748a088271c4a44543e68699109218747118f7d209945063f0887704a2025c8a05245a4be3bf4871887b10fa1f8443b82510fbe3d5c8a6924510f219e47618887024622243e5876923ba42547a4931ca28321e43ef905f0cf21f849279140a63b1f8443b82510fba453408f91dd24f6425495b931ca48b1f8443b924f21c63abc43d525fa1c61f8443b87dd1eae21f443a914d24be047c4048fd1210e44a49228f9d1c0e1a6443c87231106221c3ff8809023e244c89b887b0fc221dc12887dd249e21d47fc886f0b76415404b855b22ba00fc7a68eb72282469c0ba91f9242638f46ca8fa324353fe643b92ed1ff221cc2eb8d729c0f1f8443b887b249e3aba92fc889229a3d5c92f88791d863e043f6867921c621ec43e87e110ee09443ee924f10ea36dc3d292b90ef6220c43992ed10de221c0918e070d32025c2b1855522ca45741b092251b5635048d391f9256637b475e8f9d24263f646ca8fa3213e495c14c90969d7b21e443a904f20464b042f2921b0a063af2780ce971f7e4cec5ac918122e239f499b92711e024bdc7448acf15d23c4499e8b5522da458473d9339180e306c8c88eff1e0e2b2c5728f13268a2d448c590ed1cf24d0c6018c171866426c7e090eb22de48e47528eed1e463bca960d04f204638f46fe91fc9c0f21f409184a50fc221dc128924f0ef621cc976886f10ea1f743b488830f4a3e0443c87ed1eae19e443d914d1b6e1a6441b809722ca45741b092251b5615148d3856723f24acc26f84d90d3e1a8475e904f20d641449098e071b2a22547d192c09d7b21d471e911309fe486a92fc7e110ee493c8718eaf10f53fae439877b1fd5438e34688749b9721f425588869efb21ec43b811f012e3df4795508ba116372c8714d818d0236027abcf5724be223a7abc8751eae025c34988769eaf3d5c43a914d1d7a1a3434c89210d26376c43d4ebd90fa12ac44352fd911e1da497e4f5790fa3d5c44784ad110d3d5e56088731eae21f408f8a1115ea21d48a690c51b6e41cc75e80971c2633fc91186930d1a1a645a4887b171629145de91c51f824afc86f8da724e2386c78090f125b64bdc7f191bf1a4e35c474480db045208bc1188acf23ba3b5c79590b715b64cfc57488891dfa34d42268fbf1e221dec856921b19e64cec99e91291c0a392c5ac8b5522ea45dc73b91711cfa4cdc4438caf094a3e5c448911b22123cb47b8801722b647047079097238e21bc5b18df71c7a1b846e48dd322da454461d861522c2220c607861b0c3239ec91c926f24c64ce439f85eb180e38346ad8c1b254641fc7854e1390fa12ac4434ebd90ea1a4c43b5127a26e44227abcf5724be223a7abcf5710ea187c8938873229a212c3f0868d0d3221dc43d80971bb5380611191c4a24f3d5c43a862d11113d5e43a914d1eae248c422868d0d3221dc43d8097224e497c6ed888ea24f21d47ab868d249e248c43b887b1d5e41cc8a691c510fa025c79588451b561a6408f822f201a3a6490d8879224e223c2568886a24f21cc44487dd215a19dc3bd91269eaf21f425588869d5b02648cd4ea59d4a3ab47ab8c30a657221461d932aa573223c39192b8a03f22247ea901e9e173a947854d9790e61dec9914db790fa36dc2568886a2f33f2409a91b49efb4c6411091dc9b6f22246db8f7d10f2223c8bc87ed1b2e1a048a6877b0ac2480a8a0c87723ba3cac93d91a725653df6444887d1b2e3df443b91411c023bf46db888f0d0245e48a682511d461dec75e88870956048c8ee8fd104ba21ec70992ab2501384e43e8db71c02) (q (ReplayFast.packedGroup 6 0x221c25591c51fa2437c9834e63a48621f47c88f5710ee09648a6811f1cc6221c25284ad09562244444888f0d021dec7e89309202221e48ca91dd1dfa46948564e6390fa047c43b92431f223d5c12c88731e0a398c4478889232a3cec98488789cc712b444351a590a24c1e2ca884ea48721f49218891094a221a921c87d248612b444352439eae21f492188891dfa4c1c08f8877012e46947318f9104b24534447877b200a404489b87ed019e21e47b8912f1f923b5c91581d71ba221ec7e890ad25021ec487892fb1ee5490e43e9243095a221a921c889234a398c7c8914d111e1dec80887ed10f221dc43e811f1eae09648ee92431f22453412e887b1a5a4a0425588869a5b21f408f8f5710ee09648ee825d10f609a444788e524f64c1c04b91a51cc63e448a690f11a5a349c8198885110e12ac44491c526421dec8cb87351b4e3b8405792ff08f63a8492c80f0a487047c8a68fd0a60f21f498384ad110d4c1e43e811f10ee025c8d28e631f223d5c8a6888f260e490c8d48883110e0d847e888891b021dec390856520224c2443c8eb123be4ca477e912f215a1ec442892fb109e21bc878905aa3bf21dc7ab888723be22142528f9104b245346db927b04ce09a48cb884f21e23fc439a905b1a4e3f8c728886f00be43fc449830f23664a2c8258fd50b7212ec8e351a98956221a8d2c87d234a12b444351a590ee21f44398f57026a096404b8ed7234e071c994927b023e398c7c8914d111e469443c92b30fda3dfc8d491370ab642628d2c87710fa21cc7ab813504b2025c76b81c72652415c08f8f91229a46941038205110648247c08f09110e4b7439180d29cc721f473184ad110d398e7ab887d1cc6222477e8fad10ee453408f8fd1012e3b347c882591b6e223c3408677211e42b48e28879110e1ec486f8da723be213c98a888521e23fc47b886e120b6425c97d886e9cc721f473184ad110d398e43e88772652239493d8fad229a047c7e880971d9a3e447ab8259111e1a0433b891d238a21e444390df1b4e097413491df109e21ec7708889110a43c439b873508f64bfc6968d271ca249642ba8e6301e13eb643e84ab110d3b3643e8ecd095a221a766c8891d9a21f408f8877229a3d5c43981c726523f44472927b026a096404b8ed7111e3e4444391df110a3eb44899137241a3a9c8e2932701a6451486f8da7044636fc7718883040e353c427887b08f61c7c92390f10e6a49647288d331a5a15d40784fad90e621f47ab888f10ee3cec08f914d038e4ca409a8259012e3b5c7c8920110f24694102926911063eb490386f925593b3643e84ab110d36a660d8da9181d3e467c8888f10fa12b4443519380de464a812c8910fda409487d505790ee096482b51cb9f9204d48e54f9190fa3e4425288869f2321dc7c88f5704b2493c04b8fb11f923e7c4378f431d9a3abc43c87dd111222443f68677012e21f408f914d0ef646d48d08f71224e480a8dac677112221f47ab914d225e46d471593291eba3f5493d882521253abe43e8f91229a21dc9278ecd1eae096404b8fb11d5e41e443d8fc9110e12ac77791c50d1e369a83ccf5710ee09649278f9f10de3b3444490791d06221a83ccecd123a3e4492788771d5e21ec7ab8259112221f404b8fb11f923e7c4378f43023e45346db87dd1fa2221c83c9329226a0ee41b0929f24e541e67e48f57229a36dc77e81a5215a3f5483c88850d1e44c27c8c88910fa3e44766887d1f66453443b811f1fa2221c44887ed0d02493c7ab82591f3e21bc272917923ba3c1477e8e30a2f31f747ab927b25c63d7482a91791b8141568d3820b1d353ece444887d1f223b343bd8f57249e21dc12c887d10f23e7c43784e516c61a045de8b491f821f74757809717123ecc7a190eb1f92051456090551cee44bc7998eab15ee4ca474b8de11f7e2b3c99d8ae916b23c448c0933d22e22d5473e916d266e458473d9339180e48d476688771eae1dec3408259012e3ecc7f6862b0c66493c7a18f9f10de13947e491cb028a2244757887b1052453408f8fd1255236dc6e5927b0fbe1f74448886f09ca4534862888518724a4487b8dfb1b9e3ef47ea8e711fee3f7485a904b1ca648ec40086f90dea4af46798887195e303c60084ab1836305c67f8c31213630b488d918f266a459c65092a30e923e626e5d24f10ee3abc43d8f5704b2025c0379273071e221a82ac62d20a938c63bd8e3121593b16346887a9d9b493c7ab887704b221cc09a8f4c9e1f3c3c99950e39cfa4cda7c6c827104a3e328fdd2e323f53d5e43e8f57111e12b44434f5790fa3d5c25688869eaf3d5c43e887521c63b3443c888926121dec4398ec50d2621da984c679229a4c248084ec59eae3b3443c867921c64534762887510fa09447ab8ecd10f219e4871914d110e129409188910d1a1fb443d8f7f2022468c3908dcb1dfa1f2c8ee909524f6209c88e8f8da0be4adc72a4dcba29a438c43e8887094a22447668f5710f219e43f691a31efe372c93d92e31caa156c95b4dcb90ea372c8a68f5721c63b3443c86790f4a3b5443e8887094a22443f691a31efe1c847c6868d10f6048c1288db723ba380c70d8fdf104e395482f8e510c9647f46f88dfb1bee025c8f9921b01ca3a648d84e0390fa07340e28875229a3d5c8718ecd10f219e43d28ed5110e) (ReplayFast.packedGroup 6 0x410c86788731f76220c82f8fa11ef249d2813cd3710fa3e4443b888702463b0493d902d1dfa4314228844b249e452c97a888910e621ac7fa8fd1211e3fb481490871f3a409c44191b91d524a0442790f5070621ec768911d232e22147e688791d46224476b93130fda469c793930f219d34de7c88877110e21f40918ec1205a3bf4862845122123dc469b8fc902e64c5c43a887310fa49a443c92e522b54c5e43b8f91110e40b443e90c508a2442469b817310e63f247b88efd0246493c8978813123a3f4496f9029215a4c5c4414d3790fa431422888772212221c091809701a6347c7c8902d1a6e3b0493d841f228a3b5c7b591a7040e455443a8ffd10ca200c4098891219e4bc46f34ffda38a088c6ee51559f3a221c43e812310ee3e44816888910d645548474ea39112221c43b8ea3014a4194881886f112239a42728ffd1ef24c1c97d90bb1fa945564438f9122aa1e8c8a98d59033622141c7830d1a8e043a862d0c51b5e493c4438f9110ee2224435887d205a048c77e8ec1227e3a0443a926910f219e47c5888322d221cc76a80a901223b1c890842d249648aa8b4c88910d61dec8029011226e45a276ad24f10ee4314444886b1f22221c816887d02463b0489f92ef1d0221d493488790cf23e2c4418ed524f63bf46d790a71f9205d409d886f1af6221491590391eae142c7bc84111122435c728905f24921fb495992b71d8e468c6f58fd506ae41ac8f350a790ee4314444886b1f22221c816887d02463b0489f924f25de3a0443a926910f219e493d8daf1dae469c8538885245640e47ab8411112249249598ec71cce417a853c87710d619e47c5888310ea44840f0868d10f53a0643b8f91110e40b477e887d024622248a581a725ea21cc3bd8e80a27f4bbc92791c5012e437c42790f1122a3f8c8df81ab0452377443a4e81911221ac80890051f16220c43b8e81227e429a740c88910d63e2c44190051d0240427abced11ead4b46968887aa14f44dc444886b1f22429c44287a3253644a47ce902720de3afc427516991121dec43588871f2221dc3d28121215a44a4813884f1baa3afe42888909d0344dc444886b1f2221dc85388850f464a6c8948f9d204e4a04427887b10a2078483788909dbb3e446ea8876a24319e44438f910622429c83791211e4940e67c88dd510ed35ee4438f9121ea0d2c6bd9038a18b4314444886b249e221c7c881211dba1dec3409011200a3e2c89b888321ea22147408f3791121e8c443812110ee025c7c8929b22523e748139281109e21ec42888911baa4bcc43a81e11fda3b5a76ec887024243147c88edd1dfa475276ec873110e048443b8097111221ac9278f9110fa3f44760914b24f621d493488790cf23e2c441836122ba43d42a288851dba409c4278dd5223a224479687ed256e468c72a4edd90ea22244358887024221dc7e88f91209e375444892b7254943164438f9102423a0444490c50ef621ac443812110ee21f47e88097249e3e4489490871dba4c5c4418ec920523cdc442834f1af640e443a53179f3a221c0908877012e3e4498b920b06c243d44379027237222147fe884f07060e2c723919b1d7d3cde443812110ee3f4489488891f2240a489d8f37226e4804760919510f1431644381211f2221cc76e8efd23a93b76444888710ee4c9c441877910d6048443e8fd1012e493c7c891291d9240a47ce913b110a44dc76e920100de21e443a92691d813c7e78f914d21893c6e43b8097023e3dc471f8f2aa2c7458c78d518d996246348b44d2d89de1dfc8ad531f88024c7a7b9cfd51c7a37f482150dba1b621da863d0c710f93b2e43c8ecb1ca937464fb89f923c2379a78bcf1710e94cf67249052a5a34b440ca53198d324c6299dc77110454c6698c9224a66b04d434588749f7f21f443b825b1f223f44981c8752606373478bc91f243534ae28590d5243549fe43b80a5006e3b5c1028fa09ceb39d493f513f81223b5a6bbc8771aee076c89f51a5958221cc5729183234a3e549a452b1a56221ca870c68d10e94b5e1d192d6a4ef3e3493b525586aa495406b4f199dae4c661109318a62721dc7d88ed7249e4c4c82a52539f021dec90852b19ebe4ac281ac263206a447492988909f6f21dc12580e3044240ec20f913ea3af22446dd8e1f0f623f7c88e909123ad41a643c888f087a41a47f951258d421a7c8924f1b9e363bdc6589169231a3edc78c51d7a49e3e0440591d6a47b057c76750e99cb64634874923d21c13bde77b8d2aa68348f46954f199e324d0299fd33f1e2d3a5e74b8fbea6674cfc7df4e899d122b42783ce89159d37866f08ace9dff3bfc7834f1d9e3a4cca78dcf1b26693c5e78b933a9f7f3efc99d4f159e2a4cf2788cf11267938c671888729f1b19e47c651fba3f621e292bd25710e139067208888a14b45348524d939b26223a837d06f110d44fe89f88769cc7398c4395193a32621c2984d309111d36066c0888e9df73bec43952f3a5e6221a793c8651e4d48ae977840c9e773e7418d4f798a6e3de28d8d1b110e13496692888e9fff493c7ff503da07a21da8d2cadd03222b6a801c883181e397c8015257a13e495a983c8271ead398e3ba85cb2399490e444877f24c94a76650929d19453d5e39a884e9ef31c847bc4f919f223d5c43b8259229a21f49218e63023e)))) (q (q (ReplayFast.packedGroup 6 0x22247c88887205a05cc91293030f4a4452814c889027621bc09a8fc9110e40a478b93350ef23a647a5888324da35f288ac87d1f2221dc44381231d8249ec8168ed10722096c6ea88410d1a224443d9241222a4aec8818eeaa6073e4443b8ed104b622243d2888710fa048c981887b24824c62912cf9110ee096c3d288870246442404b835b244a4c0c71f887b0d32451a7dfc88910d63e6c43b8f91110e21f409181f71da21064927813b10de04d47e4825b1f7e21ec7e79241112221e43f692011efe3f1c33c93569f373b4443b825b1f363d32881c88710ee0e9c1d691029f373b4443b8f9b1b9a22243bd886b1e41373643b8097110e3734091887c9b9b3e6c43b8ed10832108c9279355110e0e4412d8f9110fa452c4448ec11b9a3c947f28891207e1fb47ac886910f21de47e89241110621ec94b927f10de3efc76f868b20d53f967cd888910d621dc768825b1f224d5420c8423249e221c1c88fe511064a5c1d590e5217941ae85e906b1b0d3e6e444886b10fa3e4443b888702463b048168efd1da24d5412d8fd11f3619e443c9241210221ea814c8892252421c7ce8edf1e2e3a642828d7ca2bb38cc8cc50819112221c0918ed1072221dc12d8f91012e42040ed820722ba220c3bc902922523e5c7ce8eeb0d1636627cdcf9110ee221c43e81231d823b4420c8fd1205a3bf444481c5249e4d541c8825b264e025c4418ed70ef240a49009129069e3e6c43c8f9d2162221486482691dd64b5c9a952f583ca394a9aad35510d622229aac88710fa048c76883911f224d548dc92f510ea21dc7e8887d10ee3b4412d88871f22025c6e383611f623cac77e908f11060694444892b24ca4d4c4425355a6aa21ac4445355910e21dc7688f9110ea21f40918f9d1fa2423c9aa52f590ee3b4420c8489249e096c7c88875110e21f4091914b10e60e4476091d51aba3bf40e4888910d61dec8178fd122523c849008f4f1f3a4bd443c91b91dd609a404b836111064994442806f1fda4d4c8dd90211b4a4cb46b48d311af234847e950bd9dae46fc6cc90bc9da341cc768511ba2363c7a774cee91e3d430e8618f1ea2873e748a150b9831642e27f6c38f00de043a768ced11fda4bb4439904720ae1a0443e8f9110ee221c0918ec124f640b477e9223111221ac7f5877b215a21bc70f80a51f3e3cac8d39065112235fc3d8887b1d3e490443c92b30aae3c9a832cfed10ee221c43e81231f223752976c87d1f2221dc44381231d8249ec8168efd1fda488c82b8ed125da452c437888910d6419443c931920de469c8208fc90d324c044488f2d0fda4aec7a088851ef2142c90d8dfd24ee1f749504f4191221fb433c886b110e048c7c88877071e3d0480991b91b0e3a6489b910324360e9c6fe8f77204a395441b933aa57721e43f6888910d63bf479686791f3a4aec7b1904f110a468c3d88f731a554c067c88dd510ed41be76890571fda3e44443887d024621dc911902d1dfa3b048a592ed10de419498c88790cf22224435927b20de224479692b30a7e4c04346869910f64abc4428f792522417c9658e6b222a427488152af90f219e444892b30a7e1fb4435888702463e4443b838f1e82404c8dc8d871d3244dc8818e6b074e4abc81290fb0fbe4354411921b0ee23dca980c88910d63e749808edf209d41be43b887d1f22221c0918dd4a63321e433c888910d64bb44378f91110e21f4091887722963b0493d902d1dfa488c7d88f2b1f921a648d393011baa1a34448887b25664c640f082210a7e22148df8f792522427c965909d22294c0643c888910d63e7495d92df209e22143b8850b2436375471e930111214196934887c9fdb415c76888871f2221dc43a8f9f10de21f481681231dfa071c97a887311121394435877b1cc63f4496f8fed210e44b47ce8fb11faa0244448906520de3d0495a50579da2221c7c88877012e04847d88f2b20ae40b476081a921c221ac44450e1a38a088c870887aa6a7221c0908877012e3e441c792bb1e8246e46c3810f06b64d4a82bd05710d6222282bced110ea3e7c437905710e621dc04b8fb11f923cac44381211f2221f48168ec1238a3f448478efd034a22241118f9d0ef621ec69d915b10f240f489a914f24e53b46768886b11113b4643b8ed103ee3f2469b887d110e048c81388752446493c7c88ec124d221e433c927b205a3bf4862844f08a2107c4448f6323723aa4878838f1c364a044428dd50d32447443d8ec91122220c7968fbb10de04ec8468dbb1b1a00e481d8fd9003646c27ddc8791ef24a847c64f6391123f2443a8efd1f3a4aec8279129110a201c9728f630d1a21cc43d813b1f9a21bc448850b1ee6486a72cce5920bd3b4643e8877110e048c81388752446493c7c88ec124d221e469b927b205a3bf4862844f08a210744448ed11dae0244052886f1f7646e475492c721e20e3c84f88911fbe22141d68f2d0fda34ac86a920f25423dca7ddc877014a21bc4438123244649a443c867924f63bf47ce92bb1f76413c8948885100e3d5c7bc905f1dba48144488df925493b4643b88870246488c93488790cf249ec77e8f91234e3eec8dc8ea921e20e3c70d9281110a3754768887b1d9222440f092b3213e417c6c68f79211a21ba7ddc88910f219e493d8efd1f3a4aec8948885100e4b947b187791eae) (q (ReplayFast.packedGroup 6 0x3b4444788911f223f3443d841f1c7640541d5868f217938ee448887710fa0944768888f1dae21d444381231f2238ec43780652186220c7698d45213e4b1c7c382b9057a46ba861d0c310ea224471d886f00ca3e44443887d02464bc443b82511da2223c76b8f6510e6107c899913b244e3b4c7c39350a2773b444478f9110ee21f412888870246475477e8f6510ea2224439877f112234bc43c867523a221bc0328fcd10f63b5c8d391932276350c347900ca27721dc43e8251110e048c768888f112234bc43c8f6510e6176c2ee85df20f63e448ea8efd10ea22243bf913b235a43c47e6887b110a072420f841d1d8249ec84f92c7208a39a47c384351b6a47b486f868f2362391471486a723d646ac70487bf0f8649ac77282b7056a48a2722c8890efe46b443d88851eba3914724921723d615dc2ba917ca18721d44488e3b10de01947c8888710fa048c9788bbd10ee3b444478fcd171209446978b6116922bdc7b28ac110e621e48518de126662d648c0917121c63f048758e7710f6106467f8cf521864374760826f1f6a464c61c8cdf23aa072420f841d1aba32bc5088fbf01a645148ce92f3016e374477c8f871b2a30347818bf524722acc6028acb18362bac7528f1116aa45b48b092311802305c6198f0f1b6a3364860934119621a3c72d91b1269630b49928c229b6b36d46b29229a4523cec92d83f29c7743c443b887d04a2221c0918ed1111e34bc43c8ed72326221483d88891eca21cc20e924f1f22475477e91a121fe38ec44192d91c7e3a4473892f51ca63fd40f2909f258e400499e8f829d2321cc33a8e91256138fe7c8888710fa048c978887704a23b444478ed7083e3efc71f914525e60af47c34e3b90ee21f412888871da2223c09188891eca21cc8c98885249e43fc8d090f11a5e21e476b91a720f63e44760927b23aa3bf43bf913b1df646b482985b91c9239549588f5d1c7619d48ff8fbf017a034a8c9c87710ea025c443887710fa09440918f911d823b5c8c98fed04421a3c43d507b90ee21f4443812320f622227b2c8771da2223c20c841f083a493c7c8887d04a2221c09191d51dfa3b048a58f6510ea222479b887b1f9a22444338f191f9207dc0f7813b02ea1a644378f45110a142c90d92d522223a9c86f834d06be3edc44191511aa54b56768887d110e048c7c88d8f25a93a9e7688f91111e21dc43e8251110e048c8ea8f1902ea3fcc79b887b1f9a2244760924f08323d948a58875111249a443c93111f923bf409d886f083e07dc34c8f45110a142c90d88671d4e05cc93d90f10706444486f8dd7209e3e7474392131aea36e48338d9d22b1413e4428889209e467c35a8f729baf221c43e81231f2237946eb4f4590ee3b4443e888702463e441c78d8f1e893c6643b80971da2223c7c8887710fa0944443812323aa3bf420c88891e6e21ec7e6889110ce493c7b28ec1229621d493486991e322214838887924f63b5c75391a703c2088492b91bf201a4c447f990f11d0e3a648219035233e413c8948e351c5e395471e8df124353c6643b887d1f22221c09182511d82025c78c4f3790ee21f41288f91110e048c8a5868d10e9375e442850b1bad49a6934887ca22343c41c79111109d4bd6768888f110e21dc21a843325ea427a92bc34d06b2495a6c7c88f110e0d347f98d8f20293efe43b8ed1111e107c4438f9106ca4bc47df525399be22247688cf5195e221c1c58391213e4ba467f90031dd1389e3bf8e2724a541c67c083e720e14956768888f110e21dc20c88732486220c1af924f11121e8c427841f1f2249547c090a122523cdc7238f9d219e3a6c7b585591cc64a5292ac88f06be3e1c7f9925511223d3c0198fdf10de43fc74d4e879da2223c44383831e5e427c7c88f9d22763aa44418d8f1d0d3b464438f9110ee3b4412d83911f3644dc9aa8815101e24b4402888310fa048c8dc90f511123e7497288850ee23f44439902d1d82452c9938efd24f621d482490c7214a375444850a5a09e21d444490a52045431e43b888710fa048c7c88f9b226e4d54496888321ea22144078ed1072222247e891b91f3a40b477e904f04b64b94439914b10ea3b043b887691f02431c920889110f61ec48148f6924fe34ac43750a59ee637cc90d5355a6aa3bf444388771f2240b29aac887024221dc04b9355111221f44438f9b226e3b441c88f9123723e7443b825b214a3f4489453559112221c7cd91371da20e447c891b910ee096c9aa848d10d640729aac88910fa221c7cd91371da20e447c891b91f3a21dc21193551ea222143d1886b22514d56444935510e621f44438f9b226e3e447688391202a46e46b18f9d10ee096c6e38d391d8244240698d511aba3dc468f8d911126376402c805510ea21bc3d285bf225220448e653559f2221dc4438ed11112096c8a588751f3644dc1c891b91f3a1e9443591289f7f45147274f9b90ee025c7cd88731f7e1dec4444fbf9f3621cc7df88790cee221c43e812326aa3b441c8887704b63e449128f5910861a644259201104635c48a38f931e9e3cbc2304f599f3621cc33b888710fa048c7688877249e10647ac8fcf112148969aa868d10f53efe443887d02464d54768887704b63e44920868d10f53b0e4328ec29f374d547cd8fbf111221ac43b8fc9026a04ec4378ed110fa) (ReplayFast.packedGroup 6 0x3cfa849c8e51122223c8a6927b21261ed43d88283050a09fc999879d0f8a3ef489593091cca19cc8e288770cee1e8c442879d25de21cc91188751d6a04d402e91e31b7e35b46af92d125323b8a999c915109d4a36438928d10f13a26938935921163bfc744933316b246048b890e31f8243ac73b90e7159a2bac7888b5522da45849188c07246a36a456091a522e6434c9168b511f2a462c7dc9186a60b28ac9828a289f9b21f409284a51f99406e43b808d2035460e124930a9df33be49ac8ab315962b948c192eb26924d3443d52c990f209cc0598fa8a53b353473a5021910a0e2418882912041370e60c8c171b862ff27dacfb5253a224271bcb8b268d3886710888e9a9b21ec5c592eb1a994d3e6dc908c9ff74a749a3cef926b23c1c5748f1116aa45b48b0923115662b2c57290d316a2462c876918518063a5c5ac918122e2438c7e091751cee301c91a8da91d4a400c9a38ffb269d47968f28fb09aab093c6aa5219a43228a28b1ccaf22c536c699f8870a6571e8c3d2932b15ee36c281bc249206d3dd644287391ee94c7e1c0931ea1d33ae48e84f1d985a4d2c78e888718524ba4874530d91123e74188930d1ecd434643a806b21a1387670e8e3710f24b24439535da6564d7405f8e4e9b53301c6d451c3a5de1e943d18875110a090479e806b24293ab60678ead01a13a2e0688e8b019d48fe272803910dd402637c90089d731394277886f110600e475c4f299e523f52866d33f00ca433491f4e85849a019474252899f023e748944f719ee24a22941d283111d398614e8e609d0b3a141c180e323853a160328e85201545968b2913ca67f21dc04b933ea03f2224433901ea67f4cfc443887d02463e4443b8ed1111e3b0412891d51f3e21d479792231bfe220c1af8d25252e48448dc888909323e046fa91429bff3b44447888706ca21dc768887d04a24cfc7d88f91110e048c8ea921102ea37fa797cf9f10ee3b44447887d04a24cfc7d88f2b234e3f2444381231f223b0493d91d51dfa0e0c1c58f2f227248447a782091f0205d443c887322b63c6c4858559219d3cbe43a8f2f03c237726ffc87310ee3b4443e8251267e3cac7c888870246475477e8ec1227244cc1048dff10f13e7e43b8ed1111e21f4128933f1f623f2444381231f22475477e914b1f3e0694439888910de389c8d0915b10f249047788d7710f6427c939533f90ee025c99f907b10ee3b44447887d110e048c8c99223083e3e4412891d51dfa3644441835f237222247ce88670d1a44a434c887b1f024b526c8ced1111e221c1b28d91111221dc43e88870246464c7c88ec124d2379443c4d91a67e221c43e81231f22405443b8ed1111e464c20f825101a6364434c91bea67f21dc04b888923263b444478f9110ee21f412888870246475499f8ed703523d9443990b70832488c83d924f0d1a21ec92088791baa0e3c44290f11d8249ec77e886722224c1c86f91c50cea34b48eb888323420d9427684dd10de00e47c28f810eda1dd42f99311258648142ab854d0a82417c8899199221a37127c2c87710fa09447b288731da2223c8c9933f216e3e44443812323aa3bf420c922320f6493c346887b248221e4433911121be471469688831baa43c4760927b0cea475c8d0886f00723b5c09983651fbe06a41c788850706107c20e914323b23aa47ae8f85053a3f647d283df1b1a4b7c72990670dc6367490d533f977a464c43b887d110e048c3468b8b1f22094443d924116c22d247b28ac10d32291495f927126b221cc43c90a315662b2c76091d50442087c8068adb035a2b9457a90d316a2462c876918511122ef48c988771da2223c20c887d110e048c83d868d17163e44128887b24822d845a48f6515821a6452292bf24e24d64783887310f2428c5598acb15d64cfc5ac918122e2438c7e090eb1cee3b0410f8adb15ca3c545aa916d22c248c4603923518063074752838303c23cbc6ea88671ffa494c6f2cf6510e619d443b907b10ce21f444381232326488c7c8825123aa3bf43bf8de5226634b489687db0b823f5283dc87710fa221c09188911f2237548c9cf6510e621dc768888f1f2221f412888870246475477e8ec110ea464c7e481f7034a050c43791a120f642bc08791950d1e21e443d915b1f6e3e046c7507b90ee3b44447841910fa09444438875111241ec44888672326050c4378f6510e6493c1c79111110a437c87f8e3b238941ee7b2887310ee3b44447887d110e048c8c981f710ea050c43791a102623e4412891d50332069c7e4907b111210747608d5d1dfa34bc43c8efb22b6220c7c0877506be4b647f990f51ca6124c24b84991ce2488475492971d2235847ce90f121960b5c829519390ee025c8c94e3b90ee3b44447841910ce3d9443984e5249e3e4443e8251110e048c8ea8efd1d8243c48888fdf232e3a4443c5193a326221443b8ed1111e106483d887d04a2221c091887511123d94439841f1f223b0493d91d51dfa3b5c8d38e3b10ce490c441835f24fa40548dc906122861ec47c08ff50eea363c7a78209217a3a6c43c868f0cea380443d527d9eca21cc768888f1f2221dc43e8251110e048c8ea8efd0832469c83d8889249e3b0493d90f1222249f486f919710f6471443c81e10cea495484f4e3b9da2223c443836510ee21f412888870246))) (q (q (ReplayFast.packedGroup 6 0x4bbc3d1879d0f2a21149978e1d10f2075c6f088832662447c8a28fc9034a0664810921f23363ea47b89006a28b2e2c43d92eb16922d8c43c92511422220c1b0887703ae3b5c8a280a325d232bc9a3511f910621e4442887725d621f40a282931d2a109c6d6911ea66321cc447877b09ca45fa88fc879110a220c1888b631c3a21f42568ac110e62d245de925106c2406c88f92e922ae284465793469bc32ef46d88b8b25722bdc43a887b25d63a5c438869516922d6443e92f9038e3bf44449177095a223c43792fb265e2d8c8c0917121c648bc8ba8e7715821e543ce8e1d1bc22ba47888b5522da45849188c07246a21dc43c81d70f4630ec4428845095633fc2528cf3223621cc3bd828310ce070c0e48a4309d24cc48ab8a1124a23be48698b51231643b48c28e551d763b647d49233016a370c7a78145205e3a5438f8427195e3ed49ae4dc3977a36c45c58b6310e21a545a492b915ee21d443d92eb10fa071c5608e1d1bc22ba47888b5522da45849188a4310f2494477c90d316a2462c87691851806370c43b81d710e63aec96481c303923ea405a8ee7185a4d2c74b8b59230245c48718da918663c3c91791751cee301c91a8ea51112223c3bd90d9205e1c7c982919126924a748c64e5590e613a4444888f0ef647042dc8fd51caa3d9c97e87e923e1463643c8ebb1f524b2405a8ee7195e30a48c68ef6a5f721f48bb84ab19fe4ae443a92f9094a12b4679911b038e21cc444888f0ef621bc4338ac11dfa21c434a8b4910ee290c6d8887b25d62e2c57b8bbd20e642b43d892fb1fd628448e29019195e4ccc92787df0fba38747ea93231dda21e45b19251206e436c81e814501464ba490c8ffb20123dd461d8e889b3f222443388250f6242b4843888f1c4e493c20c9332a2ef21f46d8887b10e21a5443b891525f23bf495c8875038e21bc8bb8d9f1c5a21e48398125248145de438886f10fa4ae443a92f9038e3bf434a8877122a36c443d907322ee38b443c812524814a9e953888ea2ef2ef46d88b8b25722bdc43a887b25d63a5c438869516922d6443e92f9038e2b04444879d0f2a38746f08ae91e222d548bb917121c6213467f87a31876221441d91191cce21bc43388730386072477e922f22ea39dc43b8a4320e628448e281251f9a474c920927b04c208a443c8b6114523d1c72e908522da4d6467a85b91dda4584559911b1df6422c9188acb1106303c9a48da915ca48e48b58d4d21a63a948778b51231243b48c28c031b8639d46198c2f1e1e458c8af92cd1cbe27dc8f08f7b1e394466437887d257221d497c888910ce071c56088731dfa2ef46d88b8b15ee21ec9758e97245e21c434a8b4916b245d473b8877148641cc88c8a11024a3f348e9924124f621e45b090a31e8e46046f0935922e22ba455990e31e222b2c5aa8ae522da434c8b08b512462462c6d48c0721da48d48c28ea51806370c6198e5d111e33d41b28d9f0f461e743ca884d1076221461d908519fe471478785b91dda446c1148efb1452220c607908b2692353473a8c2f22c64b3493080a3083e0e248db4d9f90fa1a5443b8db110f641cc092924110f2397444783651112219c43989151a763e0471393111b3610646cf4d3b824a21cc4449129210e3e743d88d3b25f6456a72ec1251112219c439877b0cee4cbc72e9129210e175c7ce8fd51a76398a88cc86f10fa4ae443a92f9038e3bf4438869510ee24546d8887b20e638b443c81252481428643b841d028a40da91ec879087648f2716c87309ca222443386751cc63a447168795104a1ec480f90ad210e4284441888f06be389c9888d9aa5f34be488c508990ee024c844511990e21a5443b90731b6221ec88c887910fa4a343f6888f095a371a946d07310fa4a3444784ad1b8d4a3643e81251b6221ec83988710d2a21dc88c928d10ca21e433b919723aa371c43c867710ca21dc6d8887b257221d443e907325c622243bd8fbd23463b0c9278f5d1d3e48142ab91cb2081465e43e81251b8e47548ee88890956465c79f528d90ca21c434a887720e636c443d911910f24ae443a887d10e64a340928dc723aa3c1444484ab232e471480c9092a51b21c434a887710fa41cc6d8887b223221e433c812510e21a5443b887d10e64ae443a813520e636c443d911910f24754782928d229536c634786891b614ae634c86931b61475643e84ad23a94a3694688892082468c95c91a723f64c6a97cc87d20e649ec97c88d723b5446643e825d2232235c8ee4d9ba49e3ef420c884ea30721dc0eb9182a3e31b048f85219a43228aa6d0cda11b3640528cbc88914224a344728891177a0a0c142927b04fe4534521887119fe471486f9197110e32bc25690ab25c6337c4478cf30f6a3ba43f087dd0fbe1fb443b8b49210a41544398ac31eda388409a8f432082023405191a70416088c9308def1d8a2d8443d8b89181a2bdc7ed8e731e013886438869910e941565a48877111e21c433b90551c42410479580a3013a3ed4930886f1a521a6443a4d299eba1dec33b8e1d1422290c43891cb026a05142748d291582365c79982150c5a2d847658af71c6d465e438887904ba1a3c43d528d91124a342568886a51b4a3492788e5112249ec13f914d10e2223c3f684872126437c8cb91c50cf24a0c79291a30e423e327dec88f0cee) (ReplayFast.packedGroup 6 0x21dc97c8fcd11214be6438869510ee36c443d92b910ea21f483992f9038e2224439886722ee050c716812523064c2c04e920b10f23ec4441924f0efe3e9c447867722553e9e43e8125095a3e9c70091d29c5b4ae443a88710d2a21dc8bb814310fa4be44448867038e21cc77e89151c5a3e043bd877f0eea223c44184ad06be389c7f98fff083a10647a78fdf1ebe4c2443c86751eba470c999930d10aa37cc9028559239d4c3683992b91b6221d443d88710d2a4be477e887d038e222443388771c5a21cc3bf877b111e12b4713841f1f02220c1af8ff31e9e106448a8fff1fbe3d7c3ba9177083a4c2443c8f5d0286470c999930d104e437c33a8f7520c2364c8468db91e7a442c74d91a71b35442e43c86751e9e21c443d887d24f6442c8e990bf243a469c0f88f3120563c3474e91c923320334730530d90fa4c3493d812523a54c3643988790cea37cc9028557239d470e444877b111e1dfc441835f1f0236c443d887d0f461f148e18885261a4d3a984d2b910ea1a5443b81431b6221ec43e9309254e470a716d2b910ea21c434a887722ee050c43e92f91112219c0e388730386072477e8db110f641cc71691d90d024acc12e81d71d2a3b5c6c2809322524bbc3d18795110a360489b872311063fa4188837f1cda393c8e891c3088a44ac6f14d818f462214439868110ce360478484511f9643a2894d2b910ea1a5443b81431b6221ec43e8e9510e61a0444488672252421c7ce901110463c844289332a0231ec495c88750d2a21dc0a18db110f621f474a81d704ba219c4399073226e1c8c4418e6d202212b4737844f24824ccc846811d21be42e485f50118d2a21dc6d8887b03ae21f412e868110ce4ae443a90732256404480b8ecf10a236f49998f3d08fe42fa736c88310e639b420e829b1b5a455c91f8fd8a5674ae443a887d25f2071c43991d90d0238b4438869510ee45dc0a1888910ce2454839887922561fb42568823226e1c843918883256639b49698fab083a0f8c4428fdf208211847f793071eba469c82f8f30a567476443e92b910ea4be444488671c5a071c439868110f21fb4411872311061c8489b912b095a21c434a887722ee050c0e181c91dfa36c443d907323a2421c8a187bd25663cf4962844f211243e482091e51ca6469c0558edb266643cc859931f242a488472780150032015c7d28d671b1a0aac6f48ea8a58b21f434a887710f21fb495c8875038e21cc34081431112219c6d8887b20e642346cd91a703be3b6c9998fa721664b1490a4edb90f221544138eda9b374ae443a887d038e21cc444869510ee24546d8907320823b5c6cd90df217e47bc1408ea92372363469e52b3a57221d4438869510fa4be40e3887310f2220c25688770fda1a048bb888910ce245483983df211a36e42308d9b10aa209c82f92b3234e4c2a8e8d2b910ea21dc0a188731b6221ec43e87a31f96470c44291d107be3ae28ecd2b910ea21c434a887722ee050c43e92f9038e21cc4448efd1b6221ec44791d90f4622147e590a110f219d48e884ef06ca220c75c92d307be470a850d2b910ea36c48c1887a9f9721f443b92b910ea050c6d8887b1f9621e412e81d7214248f48e151d990fa21c434a8877111e38b495c887522ee050c97c888910ce071c77e8db110f641cc8ec8d9f22b6470443c825d03ae4284737923d24b9367e95c887510e21a548bb8db110f6460c8ec88710d2a21dc97c8efd10fa4ae443a81c710e6223c2568d9f1112219c84391291c5a45dc0a18db110f641cc43c867523a23d747198fd51106490c442806b219e4ccc20c8e6f25260e3490a822d0919433e4388695122a4ae443a907310aa209c428887910ee4c2c8d390cf1d3a417c2ad91989fab4ae443a887d111e21c48bb869510ee050c6d8887b20e60d7c7ce84ad10ee3f5420f8125203600cc7b592849fab21dc04e91e4a3b321f495c887525f222244338efd210e1ee444784ad10e21a5443b8e2d22ee050c0e38873122a36c443d9073121613bc1b28883261221e48ec85f11faa4ccc20c8e6f1f56355487c92112272469c1ef8f4f1e62410c79e8e532166154c93d912508ce49e490e856f23913f5643c8855104e21446f992051faa3a742ab915d20bd4c2643e869510ee223c6d8887b257221d4839825d03ae42849538e6f24bb3cf492e9332a3b34ae443a887d25f2071c439890b1dfa47642778883247e223c444886710e21a5443b84ad1b3e421c71691771eea050c6d8907310f23d749848419266621544138851013a21e443b8ed725ce469c4428e59219d4c2643d8877028602748f24e2da57221d4438869510ee45dc0a18db110f6493c04e91e49eeb222443388731eea1394716877b0d024c244228e309c5b3dd495c88750d2a21dc0a18873111224546d8887b10fa41cc44784ad1c5a21e412e81d71d2a42847c7924f083e024c9848f810efe41a44418e4f06be487c9538f3ca6131a5443b89151b6221ec95c887510fa460c43c8f751c5a12b49844f759b6221ec95c88750d2a460c43c907310ee21f498581251112219c439920b11063dd477d85b90b96407c977884d21a208b48e2517790fa4ae443a92f91112219c0e38ac110e63bf4438869510ee290c6d88b8b10f62bdc5de907310de45dc25588d7094a12b41418cff111e33cc3bd911b25f6)) (q (ReplayFast.packedGroup 5 0x1594897917f220242b26dbd2f9267e3acc95c887510fa36c443d8f5520e647740e388730cfa22247b78db7229a248c34a88870956471480c911125d6220c8669133237a44bc3288f38a5d72ef46d88b8b25722bdc43a887b25d63a5c97c933f0d2a291495f927126b221f47598f5520e647740e38ac11e0e2ba47888b5b1b423dbc8a6892310e6222444384a511223ef45b1918122e2438c91791751cee284443c925123223bfc5658ae521a62d5c8b691612462301c91a84ab238a40648888cdf19e633fc7748caf0ef619f477e9165220e3a2c7568b47194246cc99591429b433acc97c933f10fa3dbc25688869d674be499f8db110f64ae443a887d20e6223c759886f1b42210c42684a9023e3f5c8e992411f9e3bf40e3888924f621e444888730b8a19c477d888306d2221c1c88d3b21063e043ba906126223ca26d0cda1111e21f444384ad25f2048c759886f267e36c443d92b910ea41cc1b28f6123a649044448efd038e49ec13188791cc6441443988910f6220947fa886721213686447887d110e12b497c81231d6621bc99f89230d2a36c443d92b910ea41cc1b28f6123a649044448efd038e098c43c8873112217144338efb238a220c80c8da1045243d488891bf110a443c7f087a32512363a759d2f910fa047c759888f10fa41cc8e984ad110d3ace4438eb3111236c443d887d04c62244433825d16c221e412f82611c824ae443a92f900ca33d4447933f0d2a291449192bf25d62e2c57b8bbd20e6048c2568e851ec23e241af8efd0392071c6d48fe3201a43c424582291fbe33fc8e2911b1cc63a5c91790eb1cee397c607923724e24d645608f0715d23c445ad918122e2438c6028c1b1d4a21cc8518ab315962b948698b5722da45849188c010ce235d46b792e9195e400c8c290ed23162d445a98b4721de195c8b58dbb269248fc8458ef501ae0c3c7b54da9812a4be2759cbbd25722bdc43a8db110f64bac74b922f171621f412e8b6121d639dc44488791c824be40328cf5111e4cfc34a8a45257e49c49ac90731d6621cc56090a31e0e2acc5748acb1e222b945ad90d323022d5c8b8916d21c645849188da9180e48d4752888702463a147c492151ade35d472f8c0f168e4ba46008b51182e462c61990ed230a2ff4609809510fa048c1318fe3072233fc88d8caf1a45485643a8065014a050c806822524293906444888f1106221c7c4c87d25f24cfc34a8db110f64ae443a9073024612b47428f6123a649041a68efd038e098c43c8f8910e62244338877f2266219c72052f9a5f2221a7dec88f0fda3ef2731c87309ca19d47318e90a5f336c443d88710d2a) (ReplayFast.packedGroup 2 0x25f221f408f8db110f64be499f887d1d663d5449192b910ea41cc7b791dd229a22240e388730cfa1dec6db8455226e40126dbcdb71d6641cc6d8887b25f24cfc43e8f5523ba3dbc4438eb311124ae443a887d038e21cc3bd92f9267e19f477e914d124612b425290051122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000100000001200000000000000000010000000000000100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000100000001200000000000000000010000000000000100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000100000001200000000000000000010000000000000100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 112, 189, 192, 224, 253] 0x2000000100000001200000000000000000010000000000000100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
