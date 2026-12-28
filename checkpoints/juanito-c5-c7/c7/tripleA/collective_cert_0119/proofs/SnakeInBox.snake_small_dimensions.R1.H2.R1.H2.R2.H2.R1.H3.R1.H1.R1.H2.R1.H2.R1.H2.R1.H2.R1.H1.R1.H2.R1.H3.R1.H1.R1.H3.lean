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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x7f07e)) (.fork (leaf 0x108175) (leaf 0x14a864))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12a8a4)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xbf57723a)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11862926c)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822e450899)) (leaf 0xfe1ec2f83f)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1015fb260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xd7da8248)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13e84c)) (leaf 0x1f23dc748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13a26c0e81b)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xf75e725a)) (leaf 0x1822f45c8a1))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xccd92242)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13b8c6)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb4561234)) (leaf 0x14e23c43883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x10c611420)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe05b924c)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1438d6)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(filled h 62 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 23 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 67 [65, 71, 83] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21dc3a869) (leaf 0x14e86c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf15db3b4)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc5d84306)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11fe38270)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4688cd)) (leaf 0x12621c42883)) (.fork (.fork (leaf 0xa212422809) (leaf 0x1328b4)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x140850)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1aa34c2a853)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd2d9e33a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12ce524a2)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba56d2d8)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13583a)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe5dc4386)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14fe9828c)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 18 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 2 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 65 [66, 67, 73] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 9 7 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 2 7 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x9211404805)) (.fork (leaf 0xf21dc2b837) (leaf 0x14c868))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x12b826)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xc257d23c)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11c63126e)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d45e8b5)) (leaf 0x1021fc3e841)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x104e02262)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd9dac248)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15687c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf95eb3d4)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xd0599244)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12a64d276)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11b886)) (leaf 0x3285509a11822c4100a)) (.fork (.fork (leaf 0x104151) (leaf 0x10e615428)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe2dbe24e)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x149e8c288)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 5 2 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 64 [63, 62, 32] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 9 2 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 69 [70, 65, 77, 85, 101, 5] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x420740c815)) (.fork (leaf 0x1f21e43a859) (leaf 0x150870))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf45e13c0)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc958b240)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13a844)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xb155b2b4)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10a60d264)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12689c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13ee764ea)) (leaf 0x1fa3ec5e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d638c35863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x63e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xfddf425e)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd55a3246)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xbc5712e0)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x114e2226a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1298a2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1546a128e)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 7 2 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 0 3 (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(finish h)⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 28 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x790da1ac35061092)) (.fork (leaf 0xfe1e43b837) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc157b2f4)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11a62d26e)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2ec568ab)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x105145) (leaf 0x1035ff260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd8daa248)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x133e6027c)) (leaf 0x1f23a46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x620b414825)) (.fork (leaf 0xfa1ec3583b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf85e925a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xced96242)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12964b276)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb5d642c6)) (leaf 0x19224444885)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10d613424)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12781e)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x144858)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 1 5 (by decide))⟩,(up h 68 [66, 72, 100] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x15e23c1780f)) (.fork (leaf 0x1021e43a859) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf35df258)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xc7d8830e)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x121e3c272)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x119802)) (leaf 0x14624c42883)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10960b264)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xdcdb2362)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13b66f280)) (leaf 0x3f43f07d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1021f43085d)) (.fork (leaf 0x1fa2043e875) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfcdf225c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xd45a1246)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x12de544a6)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xbb56f238)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x113e2026a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1478de)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 39 6 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 3 2 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xb21240c809)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf05d93b0)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xc3d802fe)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11e635468)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fa3ec5e8bb)) (leaf 0x1021f43c841)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x106605262)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdadae24a)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xa213424845)) (.fork (leaf 0x104a07) (leaf 0x1578fe))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfadee25c)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xd1d9c336)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12be50278)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xb85692d0)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x110619268)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x128820)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x14ce9228a)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 18 3 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 64 [62, 60, 32] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 2 3 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13225c0c817)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x152874))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xf5de4258)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xcb58f240)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x125e44274)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb355f2bc)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x133836)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdf5b724c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x141e7c284)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x19231444885)) (leaf 0x3f04007d0f41d03605c)) (.fork (.fork (leaf 0x9a12422805) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd65a5246)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x130e5a27a)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x11d80a)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13683c)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea5cd252)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1576a7290)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 0 7 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 126] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x670ae13c24045086)) (.fork (leaf 0xfe1e43b867) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc057923a)) (leaf 0x114195)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13783e)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822f45089d)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1025fd260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd85a9248)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13365f27c)) (leaf 0x1f23dc6c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1422741081d)) (.fork (leaf 0xfe1f43d83b) (leaf 0x154878))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf7de825a)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xcdd94242)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x128e4a276)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xb4d622c2)) (leaf 0x13222443885)) (.fork (.fork (leaf 0xa213424811) (leaf 0x10ce12422)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe0dba24c)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x145e84286)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 4 5 (by decide))⟩,(bitC h 9 1 3 (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 11 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(prev h 1 3 (by decide))⟩,(up h 68 [67, 66, 76] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x12223c0880f)) (.fork (leaf 0x1f22043c877) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd3b8)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc6d8630a)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x139842)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023fc788ef)) (leaf 0x12622c42883)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x108e0a264)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xdc5b1360)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13a66d280)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1b634c2d853)) (.fork (leaf 0x1021f43a86d) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfc5f125c)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x123896)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d6534a4)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11c888)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11361f26a)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x150e9a28c)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 6 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 65 [66, 69, 73] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3a05406805)) (.fork (leaf 0xfe1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xefdd8256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc357f2fc)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11de34270)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fe3dc5f8b7)) (leaf 0x1021fc30841)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x105603404)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x12581a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12e8ac)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xd159b244)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13c848)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb7d68236)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10f617268)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xe3dc024e)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1458da)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 18 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 64 [63, 48, 32] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 24 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 9 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x151872))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf4de23c2)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xca58d240)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124e42274)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb255d2b8)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10ae0e264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xdedb624c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x142854)) (leaf 0x1fa3b45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1021f43c875)) (leaf 0x3f04007d0f41d02e03c)) (.fork (.fork (leaf 0x18220420821) (leaf 0xfedf625e)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd5da4246)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13065927a)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xbd5732e4)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11562326a)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe95cb252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1488e0)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 19 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 7 4 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 0 5 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(low h 62 [61, 64, 58, 46, 30, 126] (by decide))⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0xf21dc33857) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xee5d5254)) (leaf 0x1822f45d83d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x11e88c)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b62f26e)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3b45e8ad)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x131832)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xd95ab248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13466127c)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf8dea25a)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x122814)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x129e4c276)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb6d662ca)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x10de14426)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe1dbc24e)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x148e8a288)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 1 7 (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3a06c0a813)) (.fork (leaf 0xf21d434859) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf3de03be)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x120810)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122e3e272)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb0559232)) (leaf 0x14621441803)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x109e0c264)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdd5b3364)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13be704de)) (leaf 0x1141fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x2bd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12f82e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xd4da2246)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13d8ca)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xbbd702de)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11462126a)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe7dc838e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x153ea028e)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 0 1 (by decide))⟩,(up h 65 [66, 81, 1] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 36 1 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 46 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xd212414809)) (.fork (leaf 0xee19c2b837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf0dda3b2)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc4581300)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x11f637270)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23a4688c9)) (leaf 0x1021e430841)) (.fork (.fork (leaf 0xa212423845) (leaf 0x107607262)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdb5af35c)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x137e6827e)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc216428849)) (.fork (leaf 0x1021f43d86d) (leaf 0x158880))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfb5ef25c)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd259d338)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xb956b2d4)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11161b268)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe55c3250)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14685c)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 18 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 64 [60, 48, 32] (by decide))⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 12 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 2 5 (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 27 6 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x14226410819)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12d8aa)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x121812)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x126e46274)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x11a884)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10be10266)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdfdb824c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x142e7e284)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x17a2d44e895)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xca15424845) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x124898)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13165b27a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbe57523a)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11762726c)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xeb5cf252)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x15aeae55a)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 2 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 4 1 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2702e03c04005006)) (.fork (leaf 0x10c175) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xec5d1254)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbfd7823a)) (leaf 0x3283505a09c13025449014)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x118e2a26c)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23645c899)) (leaf 0x1fe1fc3d85f)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x101dfc260)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd7da834e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13e8cc)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xc21741081d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf75e73cc)) (leaf 0x1822f45c841))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xcd593242)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x128649276)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb45612c0)) (leaf 0x14e25c47887)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10ce12266)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe05b9370)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x145683286)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 4 4 (by decide))⟩,(low h 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,(up h 63 [61, 47, 127] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 11 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 20 3 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 1 2 (by decide))⟩,(up h 67 [71, 75, 83] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xba1340e80d)) (.fork (leaf 0x1f21e43b875) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc6585308)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11fe3846e)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e4788e9)) (leaf 0x14621c42883)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x108609264)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1408d0)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1fa1f43d875) (leaf 0x2b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfbdf03de)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x123816)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12d653278)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11c808)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1358ba)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe65c5250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x15069928c)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 6 3 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11221404805)) (.fork (leaf 0x1ee1e43b837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x12b8a6)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc2d7e23c)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xb215424819) (leaf 0x138840)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23dc5c8b7)) (leaf 0x1021fc3c861)) (.fork (.fork (leaf 0xae12423807) (leaf 0x105603262)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd9dac356)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xda19431825) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xfa1d41e835)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12e82c)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd0d9a244)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12a64d498)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb7567236)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0x106151) (leaf 0x134838)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe35bf24e)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14585a)) (leaf 0x2023f47c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 64 [63, 60, 48] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 2 1 (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1322540c815)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf4de2258)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc9d8c240)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13a8c4)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xb1d5c2b6)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10a60d418)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xde5b524c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13f6774ec)) (leaf 0x1fa3d45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xf21d434865)) (leaf 0x3f04007d0f41b02e03c)) (.fork (.fork (leaf 0x18220420831) (leaf 0xfe5f525e)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd55a3344)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12fe584ae)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbcd722e2)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x114e22442)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe8dca252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1546a1540)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 7 3 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 0 4 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(low h 62 [61, 64, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 10 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 16 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xeddd4254)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11e80c)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11ae2e26e)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822f4588ad)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x103e00260)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd8daa352)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x133e604be)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7a0ec1682b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf85e93d0)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xcf597242)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12964b494)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb65652c8)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xc214424811) (leaf 0x10de14266)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12789e)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1448d8)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 11 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 1 6 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x19e23c2780f)) (.fork (leaf 0x1f22043c875) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xc8589310)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12263d272)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x119882)) (leaf 0x12621441803)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10960b414)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xdd5b324a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13be70280)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1021fc3085f)) (.fork (leaf 0xfa1d43685d) (leaf 0x2bb))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfcdf23e2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd45a1340)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13d84a)) (leaf 0x3e83f07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbbd70238)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xea15429815) (leaf 0x113e2043e)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x15369f28e)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 65 [66, 73, 1] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 39 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 10 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 3 3 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1322240c809)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf0dda256)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc458123c)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11ee36270)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1a2334648c5)) (leaf 0x1021f430841)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x106e06262)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdb5af24a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13766727e)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19231c24847)) (.fork (leaf 0x1021f43d875) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xfadee3da)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd259d244)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12c651278)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xb8d6a2d2)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x110e1a268)) (leaf 0x3b83f0700dd1b43504e05c))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1288a0)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x10716d) (leaf 0x14d69328a)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 5 6 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 64 [62, 48, 32] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 9 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 2 4 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 5 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xc216410819)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12d82a)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xcbd90240)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x126645274)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x11a804)) (leaf 0x11e22443883)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1338b6)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdf5b736c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14267d284)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a31446885)) (leaf 0x2003e87a0e81b02e03c)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1005f925e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd65a5348)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11d88a)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x116e2626c)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xeadce252)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x157ea8290)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 7 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 67 [68, 65, 71] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 30] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xfe1e43b857) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xecdd23a2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc0d7a2f2)) (leaf 0x117195)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1378be)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x17a2d4568a5)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x102dfe260)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd85a9350)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13365f4bc)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c628c31823)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf7de83ce)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xce595242)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x128e4a492)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb55632c4)) (leaf 0x13224444885)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10d613266)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe0dba372)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 9 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 11 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 1 4 (by decide))⟩,(up h 68 [66, 72, 76] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1021e43a869) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c8a8)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc758730c)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12163b272)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x2023fc7c8f7)) (leaf 0x14622c42883)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x108e0a412)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xdcdb224a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13ae6e280)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1021e430859)) (.fork (leaf 0x1021f43a85d) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd3da0246)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x12de54278)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbad6e238)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11361f43c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe75c7250)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14785e)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 25 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 10 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 3 1 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 28 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11e21c07807)) (.fork (leaf 0xfe1dc33837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf05d9256)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc3d8023c)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11e635270)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822fc5e8bb)) (leaf 0x1021f43c861)) (.fork (.fork (leaf 0xce12423807) (leaf 0x105e04262)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x12589a)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x10317b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfa5ed25c)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd1d9c244)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb8569236)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10fe18268)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe45c124e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x14c69128a)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 5 5 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 31 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 64 [62, 60, 48] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x13a2540e815)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf55e3258)) (leaf 0x1822fc5e8b9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xcad8e240)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x125643274)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb2d5e2ba)) (leaf 0x3104a08c11021441004)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ae0e41a)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdedb636a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1428d4)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1021fc3e87b)) (leaf 0x3f04007d0f41d03603c)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd5da4346)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1306594b0)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xbdd742e6)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x115623444)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe9dcc252)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x156ea6290)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 94, 92] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 7 5 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 0 6 (by decide))⟩,(low h 66 [65, 68, 70, 74, 98, 2] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(low h 62 [61, 64, 58, 54, 30, 126] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x10a20c02803)) (.fork (leaf 0xf21dc33837) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xeedd63aa)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xc1d7c23c)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11be3026e)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1822f45c8b5)) (leaf 0x1021fc3e861)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1318b2)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd95ab354)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1346614c0)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x7a0ec1a833)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0xf8dea3d2)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x122894)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x129e4c496)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x11b806)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x10e615266)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xe25bd24e)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14968b288)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 5 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩,(up h 64 [63, 62, 48] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1a624c29813)) (.fork (leaf 0x1f21e43a869) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf45e1258)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x120890)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12363f272)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb0d5a2b2)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x109e0c416)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12681c)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13e6754e8)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce38c33863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12f8ae)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd4da2342)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12f65727a)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xbc571238)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x114621440)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x153ea053e)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 0 2 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 10 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 3 4 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x11e22c0780b)) (.fork (leaf 0x106a0b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf15db256)) (leaf 0x1822f45683d))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xc4d82302)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11f63746c)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f23a46c8c9)) (leaf 0x20220430841)) (.fork (.fork (leaf 0xd214424845) (leaf 0x132834)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdbdb024a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13866927e)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19a32c2684b)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x158900))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfb5ef3dc)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd2d9e244)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12ce52278)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb9d6c2d6)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x111e1c268)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe5dc4250)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1468dc)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 5 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 9 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 2 6 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x153876))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf6de625a)) (leaf 0x1822f45c8b1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x121892)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13b846)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb3d60234)) (leaf 0x18e23c44887)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10c611266)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdfdb836e)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x143856)) (leaf 0x1fe3dc7787f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1722dc4c897)) (leaf 0xfe1ec3b85f)) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd75a7248)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13165b4b4)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xbed7623a)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x117e2826c)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12a824)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x15b6af55c)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 1 1 (by decide))⟩,(up h 67 [68, 71, 99] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 63 [61, 59, 47] (by decide))⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 4 2 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27c26eecddd1bb6375c4f589d91bd2378c4c6897512ee258c4ab809f1299378e6ef8ddd1b9e374c63f8dd71b9a27ac6f489ed13aa379c4e089a71bc6244c4928de5126a25144ac4de993b6276441e897c9bcf276c4ec89af108a26c26f2cdcf1ba631fc6e689db13b2269c4d48995132e26244b98de31226249449a894512aa25344a780d30a861f826f1c997132a276c4ec890b121a03542a287e09bbb377c6ee89d69bbf27246d489ca9bbb37746eb8ddb138a271c4d789b11bbe255c4bb8c79134e37864ca8841132d31e663c898c9bbf26c44d7894d106e253a6edcdd71bb625726ebcdd71b9a251a6ebcdd718fe24da6ebcdd31bae249a6eecdcf1bb9374e6e78dd31229373e6e78dd11201373e6e78dd91b9623ac47688e311ca235446088bb102622f26eecddd1ba6375c6ed8dcd18fe26b463c898d1356265c4ca8915124e24dc4a3895d12ee255c4ac894d129e251449a89251226242c48680d70a8e1f8263ccddb1b9e37446e98dd718fe37346948c791baa256c47589751202263c48a8971124e255c49b89469bb7376c6e689489bb7376c63f89389bb7375c6ed89289baf374c6eb89189ba7374c6e889029ba7373c6e988f09b9f37646e788d69bb3233c6d188d09bab37544be4ddd9bba373463f8ddb1bae37446e98991132625f4694897518f2256c4a489391252246448188ef1bab238c40d88e498f325f44a68833129d34a64be8963107225926eecddd1bae376c6e68c7f1ba2373c4bc897b12c625946948903123224a449c894912b625744a68947126e249c48a890118f2235c47580a111c531e64678c7911a134a66e98dcf11de23c447288d71a5223426eecddd1b9a31fc6ed8dd71ba2374c6e78dcb12be25844a68949127224a448b89191216240c47788f111c6236400688bb1181375e6e88dd71209374647c8da511f537766e68ddd1295373649e8daf127d377663f8ddd127531fe4968da7125d37766ed8ddd1255376e6ed8dd712362474485890511f231fc47d4ddd9bba376c48f4ddd9bba37344844ddd9bba374447b4ddd9bba37544704ddd9bba37644664ddd98de31b445c4ddb9b9a375c4834dcd9ba2373447a4dd19baa374446f4dd59bb237544654dd998da31ac45b4dd79b9a374c4794dcd9ba2373446e4dd19baa37444644dd598d631a445a4dd39b9a373c46d4dcd9ba237344634dd198d2319c4594dcf9b9a372c4624dcd98ce31944584dcb98ca318c4574dc9986e1fe461a4dbf9b7e2cba6e3cdbf165937166df8b2a9b8736fc5944dc1964e36fe3f68b249b7b0024438800a9b770024437800a9b730024436800a9b6f001443280069b6b001443180069b67001443080069b630024423800a9b5f001441780069b5b000441580029b57000441480029b53000441380029b4f000441280029b4b000440f80029b47000440b80029b431fec3f7880c9b3f1fe43f6880a9b3b1fbc3fd88089b371fb43fc88069b331c540054d978e26002a6cac7110015364e387800a9b231c340054d8f8e16002a6c6c7090015362e383800a9b131c140054d878dee002a6c2c6f50015360e379800a9b031bbc0054d7f8dda002a6bec00b0dd600226bdc00b0dd200226bcc00b0dce00226bbc6c9000d35d636380069ae71b140034d718d86001a6b7c6c1000d35b635f80069ad71a9c0034d698d4a001a6b3c6a3000d359635080069ac71a7c0034d618d36001a6afc699000d357634b80069ab71a540034d598d26001a6abc0070d2200126aac0070d1e00126a9c683000535462b9800a9a9f15c40054d4d8ade002a6a5c56d001535262b5800a9a8f15a40054d458ace002a6a1c565001535062b1800a9a7f15840054d3d89da001a69dc4eb000d34e627480069a6f139c0034d3589ca001a699c4e3000d34c626780029a5f130c0014d2d8982000a695c4bf000534a625e80029a4f12ec0014d25878e0022691c3c5001134861e180089a3f0f040044d1d877e002268dc3bd001134661dd80089a2f0ea40044d15874e0022689c3a5001134461d180089a1f0e840044d0d873e0022685c39d001134261cd80089a0f0e5c0044d05872a0022681c393001134061c8800899ff0e3c0044cfd871a002267dc38b001133e61c4800899ef00241c3800a99eb00241c2800a99e700241c1800a99e30cb40024cef86560012676c329000933ae193800499d30c940024ce786460012672c2ff0009338e17e800499c30bec0024cdf85f2001266ec2f70009336e17a800499b30bcc0024cd785e2001266ac2ef0009334e175800499a30ba40024ccf85ce0012666c2e50009332e171800499930b840024cc7800a0b7c0034cc5800a0b740034cc3800a0b6c0034cc1800a0b640034cbf800a0b5c0034cbd800a0b540034cbb8576000265cc2b9000132de15b8000996b0ad40004cb383560002658c1a9000132be0d38000995b06940004cab83460002654c1150011329e0898008994b03e40004ca381ee0002650c0f50001327e0798000993b03c40004c9b81de000264cc0ed0001325e0328004992b018c0024c9380c20012648c05f0009323e02e8004991b016c0024c8b80b20012644c0550001321e0298000990b01440004c83809e0002640c035000131fe019800098fb00c40004c7b805e000263cc01b000131de00c800098eb005c0004c73802a) (q (ReplayFast.packedGroup 6 0x6e43f44fa7869e0d5c6cd4fa58fd217ac43f85e29f4707ac3f34fa19ca210bc7524f07891e3c1a7cfc7e700d239727cec1071f1603927cdc0bf018e366a7ccc7eb0446325c1134f97828a04e46cf4f958e4a1cac7c9c4730ffd3e463f381b903d53e3e13186270fd53e362ac8f371f170d043fa4f8984d63e1e31787e89f0b012c06f4f838ffa1f343b887949f031aac3588d9c9dc303347708d9a9eff08bc08e8e0a9efb18c431687e90272071c7744f7b827e050c4014f798fd23d34101808d027e200a7bbc7e101c220c40714f758fbe12e443c84b09eb73d6c3be87e89ee71fa40e582029ee31fdc797874f0ea21be438e8da09edf1d5444e87509edb15643f087f51ed7010c1a080de9ed30c546cd4f679ece114c4004f678f3e1e9c3ff844d0fd53d961be87f49ec70ac43f94f61900218943d287c89ebf0c6c3fa4f5d8f261ff27adce8108261ff27acc0e90fc133366668ce9191a366a7abc7fd0d6e3ce27aac78b0ff93d4e7978f211cc93d3e3fa835718f23d3c7a8c68b0fe53d3e3fa82c918f13d3610087e89e9710e443984349e9310d43fe4f47844a1faa74fce9f0ffd3d162d385af0fca1f8c08f81989e870d043fa4f4190021f3c3b9862d0f913cfe121834108dd39461f68e510ff93cf63f287e101c6083c0ce4f3b8fca06640d08ca71a3e367a79cc7fd0e021e2a79bc0df0fc13cd603980671b353cce15187f09e6308b412b82769e5f1cc43968da09e5b07fc3f44f2b8e761cf46d04f298ffe09041f584749e4f1ffc12383eb08ed3c963ef84d71e47193c2574f218e661cbc6d04f1f909a11d278ec7031e313c6e09187e29e3305943f14f178d6e0c843f84f1583fa1fa2767cecf0fc537fe3fe87cd1bfd3c4e23c87fe9e173c2c5e14f099e123032788cf0b17893c3e7858bc69e1b3c246074f0b977e36d45e04f09981236ec6054f07869e0cc41be4ec19d822f5a782cec117b13c0e7608bda9e032f9c1b08be89dff3abc7024efd86720bb277dc75f0ec23be60f187e69def1f9c1238ee49dbf3a043b98edf10013bd63ff87e703ca086423a4ef39b720e62775ceeb0fc61fc41dc82a69de333c46cd4eef8fb21fda776c48f10013bae38087f69dd308143f44ee78db21b5c3ff83490fe53b963f383eb03c53b7e6da8ede9dc7059c3f14ee18a7603443f54edf86ae0c0276ec75f0ece3b6e23787fe9db31f543e787dd0ffe200476bc44508e53b5615387f09da70c4c1848d9a9da30c643f84ecf8e06059a766ce550f16360c37e8da09d970c441838d9a99ab200466a8cd709113b2623a87fe9d8f1d7c3b38ec588e21ffa706c7eb0fd216f47064ec38fca068410a8e0a9d832f4c6db8bd49d7f0fcc75ec7690fcd398e2c98e629d771f9468c8d21033d3ae63f28d1b1a46067a75bc1b9045e07ba75ac3b70fc53ace3c887fc9d631b343688d9c9d5f06dc3f14ead8eba1b3c34e4eab8f8e2002754cdef09f213dc753c0df00861f7a752c78f114e1e2a751c03d006e200a750c7e1001e004406f4e9f87d211ba74acdb90e3e3a5274ec8010f8635d43e44e9b9a2a367a74cc4d70ced3a5e35786a91b393a5632c86f09d2731e41bb8cdf19ce366a748c7e3076a3a3e01581629d1b1d3c3fb4e8b8fd216cc2c085ea9d1336742da85090bd13a1e03887e09d0b144c2f44e83896e1f7a740c7790eea1fa420d88009cff111423a4e7d8bfa1f8c3f3811d1cf701c40f14e79804201dc0544e778fea0cfc1bd4e75888e1e9c4004e738fca067c738c17502f6367a737c1230af21f92736c7e501ae083c0d04e6b80561fc2734cdef00e21762733c04b0fe5399624588009cc716540bb8da11b76367a730c30f060a366a72fc7f70e621be43aa4e5d83d21f9a72dc489100139661db84349caf0f5c39587e49cab1ff43c888a30f1d394e15487f09ca31d9c1fd87e69c9f31846384df79bee2e7a726cdf71739392e6fb8b9a9c9337dc5cc4df59bea29ea723cdf514f139166fa8a769c8737d453a4e419bea29ca71fcdf514e137766ee8a0e9bc7378c4fd4e3d9bc627e271dcde313ed38e66f189f49c6f378c4f94ddf9bbe275271acddf13a538ce6ef89d09c63377c4e74e2f9bbe27326edcddb138538b66ed89c09baf375c4d24e2b9bae268a6e9cdd312dd38a66e9896c9be337c44a94e279be225426e6cdcd128538966e6894098ff31fc4994e2398fe24c26e7cdcf124537ae6f589109c4337ac4874dd19ba223fa70fcdd111f937666ec88d49c3b37644694dcb9b96230a70dcdcb1181386663188ac9c2f1fec3d44e158ff61daa709c7ef0cb938463fc84549c1f1fb41434e0d8ff20732705c1ed0fcd38262d885b91c0f080c3f44e0582da1f8a701c7f90ffa1d841ff4e018d0e1cd43ab4dff8ffa17ec3b9878c9bfb0ddc66a837a9bf71fc413c82c3054537e63f3807103d137de5ca8dad172d37d65368dab14dd31e61bc87f49bb7375c4d48ddb18f137ce04980950fd2366c28c8ded9b6636726ebcdd31bae37b26edcdd71bb625da6e9cdf11ba625526ebcdd31bae25626f8c94d129e37be03a87e109fe01e43ef4ded92e626244c58d2912d9374e6e98dcd1289374e6e98c7f1269374e6e78dd31249373e6f58dcf122537ae485890d1bcb37943f084d909c21f7c02487e49bcb011c02687df09ba1f926eecde31bba27f26f1c9ef1b62) (ReplayFast.packedGroup 6 0x3f246cd83531f6140563ff87e10fce11d46758d9b202701b40728c9703c93fd624b8ff4a023127424a87fd1d6f3adc400500f8fca04bc02181a09fcf012c7f3500d8fee3ad47f5500b902a038a804c7f30cf6226c33c500786660cec6cd50058632400e01580a89fff12bc3ef4d9981ae382a7d9c25704a2096440087e91d6f1dcc7fb4fb790023d6c7fb4fdb8f6e1ffa7e0c7eb1faa3f046c98d8d1b2e2214322863b0fc204347ed87e51f6e3adc7d9833f06761f9c3f98d99008601f409780e9034202e40618f9b0fee3ed47f18feb0d161fc47dd8ffe9ffb0a944088e529fff1fdc75a87e31fa33f443f84eb58e063ad43fe4fd1804606bc0da82a505160a4c4014ffb9ba237aa7fcc2911b3d36663f587e1067636341a08d970ffe0d0c3db833f0fca3edc0868d931b321f7c7fc8ffb1fa220047ad8fff0ffa3afc7fe8feb1d6a10da7fec7f30fc20c1418b8f9b0fe203a43278ffca0031ff418d84389fff1f9c3b087730fd206e46fc4fd18fc20cfc1a18fb91f8a1f9c08683611fa21ff43bf8fea9ffb379433c4ffb9b3236343f0833f06861f7c7dc8d931f8a0d046cb87ff0f6e1f9c3f28fb7021a3fdc1b08fd11ff61ff27e8c33b06661fac2498c791fa20c1442b8fcc9ff71f9c3f287611ff604743f14ffb83c61f9a7fcc0710fcd3fae3aa87f69f7b1f840218fbc9d6f19146c68d931d6e3f8c3f84eb78fd63f547e088850c8a18ec3f0810d1fb63adc3ff86190fce36346c98d971f963fac3f48ff91e820d8418c837e9ff3344c7e587fd062e0dfc1bb87f710d60d4c3aa8eb510023f5c3e483f11eb610da7f5c645110a1f840868fdb0fd63f547e0863b1d6e1ffc30c8fea9fef1f244004ff5862e0dda7f5c7eb0fc204346c98d8d1fd53ab632b8eac9fd71f843f287e71a263fac04087e31fe31f9c0dc8f7e9fd71f843f38f9b00e20392647c7e7023a3e8a75bc7e51f6e1f843f58fd51b1a364c6cb8eb7191e3f8c3f88fcb1a263e6c7cc80e501c600e401f8feb0fce18647f8837706f611bc18b836106ba0d8c0c881950ffa1fdc3aa8f410e061fa43f1825d1ef63fce401801f02d13fc63f58f9b091e125c3fe8f410fd22144110844b1e693fbe598865b16653fb659f8b41051e0a6c4014feb9f321fac7eb8fe106a621441bd87e9091e125c7a087fc9a273f2c7ef4c8f8fd63f546478fe306321fc27f3c7f31bca010c33e8f6f8c9e1f7a647cc8f1fc61fc2647c7e10fd63f2c7ef837706fe3e6c22d835301ca323c1104eb78fca3edc3f087eb1faa36346c98d971b7a3adc3f386191f6a3f147f2848f092e1fdc3aa88010f921ff47b787031eb61dcc3f887e30fd20c341bf835d06c63f9c22d8ccf07ea334c7998e531f2e037c014801f0072200c6d5825d035e06b41138d13038e367a7f3c7e90fc61f943f087eb1b7a3f9c238807301be039401c803f042608647bd82029fd306bc4014fe78fc61f841e78f9700e61f8c3f080df032206540b54fe586ee0c343f88fe39ede1fda75bc7e101020fe475b8fe31f8a3ed27f1ccc1197e3b2c1bb4eb7891e125c40087c90ffa1dcc3f187e9023a3ada7edc8850fc2043431d86450fd63f547e08d8d1b26365c2c7861d0c2a1ffc3f383411fb6123c24b87f71f6a20043e487fd1ede3f143b987f10fd206e47ef8fe101020fe40f44fe18fc21fac7cd8fd7089608827efc35b06060dfa7edc7e1021a3f6c7e28fb49fbb06e47054fdb8fc21ffc1a087e706f60ddc6fe835306223f5e3f08f9b1fad3f663f0830d1f763f5e6cd806d01c93f5611c861f0fc93ece1a083430ffe22443db4f998fc21fac7cd8f989fa71f841a087eb061a3eec7ccc0e5044608a42258c8f991e366a7d6c30318f13f3e1bd8377061a3e9a7e5cfc51f693f067e087eb1b1a364c6cb88850c8a18ec3f08fb1021a3f2c3f2858f0c3a18543ff87e70682111423a83f907d63f3c3fe8fad06f93f2e7e58d971b263ec43f58d8d1f6e3e6422287ff0c323f4c7da4fb99f723eca7e9c7e10fce3f4c3f584511f8a3f441bd83771bfa3e9c1868fc70fe2012c3f986890fed3f467e9833b1fa23b2c63c4fd38fd6070c05f82289fa31fac1ab8fa71f36070c1144f999f6e3f2c6cb8d931f621f843f58d8d04463e643fb8fb51ede3f143f88fbb18f20ddc19d8fa69f97364c6c68fb51b2e364c7d887eb10ae1f846c68fc51f961f942c7861d0c2a1ffc3f3834108ea0dec1fc8fce9f97364c6c68fc51b2e3ec43f588570fc23edc7e587e70c321ffc1a0847506f60ddc6fe8cc91f4e3e6c0728c8f04413f2e7e287eb1f62215c3f08fcb06660cec7e78c79060e3f363f58f9b1f9a366a7e7c7eb06ae3e9c7cd8fcd838608827e5c7eb0fc20dec1bb834f1f92039405f8eca9f9301b40408fa69f8f1f8479b80e301023e6a7e2c2cd0fee3dbc3f84fc18fd636346c98d97110a191431d87e11f62043411e848f092621ac3ff87f71f6a1ff430e86191ede1f943f387f10fc60b3408e8fc106860c641bf4fc18ffe1f843db87611f813f0e284850f1b393f063f3807103c61f9a7dfcde500963eca7dec07d1e6d3eee181830d1f353ee63f9887b0d013ede2ca817d0fd53ed63a887f69f6719ec3f94fb18f8a20027d7cf3700fa1f7a7d6c37b0fee21743f887010d1a1d4a7d5c7e100da03040724f87910a19327c7cf8f1f0d3ea6312862d0fd6))) (q (ReplayFast.packedGroup 6 0x157c7b64f8d8abe3e327cecf9d0fc13f3e7e787f49d9b3b343fe4e6d907e39b2749ce930fe9426684c87e29f5f137c7d75045a08a1f9a82ec25720b9423e392908e9fbf3f7c3fa4f3f9e7e1ffa8adc7010fed404624f90109f433ad47d04ead9b663ab27bfcf7f0fcd3fd67fa87f49dfb36cc77e4e019c021fda72cce590ff945666f78502a2af10cc3fe515583d21f9a7a5cf4b0ff93c1e78387f4a2a736dc1974dad9b5a0af28a8cdbd0791453e11487eaa29b088c3f5514b843e1faa8a4c1fb0fd136ae6d585a2a28f16843f251458eae1fda6d4cda90aa9450e30187eaa283066c3f2513f854a1fc289ec4330ff944ee3e18800a2731f04400513782d61f8a89ac1690fc544ce0b187e2a26317943f4512f8f1a1ff2896c7950ff944ae2ec87e6a25317b43f451278bd61fa2892c5e70fd1380e70187fea24719fc3f951219b7a1c5a6f9c0871be5447e6d480faa23b36d4180511b890e200288cc2210fd5445e2428800a22b123440051138cfa1fca888c6670fe1443e6dc86f0a21b12c43ef510b83ce1f9a6d3cda700ad44260cf87e4a20f06843f2510583321f92881c43d0ff9440621d87fc9d4b3a943fe50ff87021fd287ec4770ffd43ee2a987e0a1f312e43ef50f7896a1f7a6fecdfd0fe943d607187e0a1e703943f050f181ce1f82877c2b30fe543b61bb87f4a1d736cc17650e986fe1fd2873c0e10fc1439600987dea1c71d4c3fb50e18cca1fc286fc6630fe1361e33087f09b27364c6c34e638306398a86ec1bf0b7a1fa267fc7e520be06640bd817519fe367a86dc7e1068e3dda86cc7fd0ec6435e37e8f5ca1ab19dc3f94e759ece39d43f550d3810a02446cd4f5b9b661a7282dc7350e6e20126c3cd8720b53a067408f5a9b7736ec1d550d19b5606b26d2cda50cd613426eccdd911d1415682a8a80a19f415454150cda0aa2a12865cad315ad43265698ad8a18f2b4c56a5053a0a62bea862d05315f941468288b08a1874144585504fa09e2ee2826d04d17c1412e8258c04a093412460a5047a08e3072860d055150d42fe82a8a88a17b2b4c56d50bb95a62b7285ccad315bd42de8298afea16b414c58050b3a0a62c0a858d051161942be8288b0ea15b413c5dd50aba09e2ef2854d04d17c5429e8268be4a14b412c60350a3a092305a850d047183d427e82a8a8aa13b41445885025a04a313a6f1cde3141940ae8158c3ca04f409c6214ddd9bba289284dc58f0b12368284cc3ad028a05aa84bc119024e367a84acce519ae02ba740c40b1d021ff2849c3dd07c2367a848c7e50e4e1c8c733819aa11f1f9439387231cce0662846c7e500863cea845c4a709462012844c02b005a1982843c7e500960f4c0cc50858fd602440fc90839f360892840c7e3016607d40b6507f9ca20fac3c5507d8fc20cdc06380e4a0f71f9c0f18ee51ca21e2a83cc7f70e4a169c3a650778fce020472e507588721ff2839c57f0aee3682838c31d0fe93ad675a87f6a0df01bc054506d9902200a835c4330ff941a60d987e2a0cf1dcc7ae50658e9a1fda7d7c7e11bca136c7d750638ee62002830c07b1b35417e0ce87e4a0bb094412c88010fd21dcc3e3505b9a8e368282cc0430fc9415e2d985d89c5b200422287ea9bb701b46cd4e1b8382046c7d14dcb89661f7a6f4c25b0c661fa26efc37b0fe9374675a87e30366058a6f5c0cb1b35379e0f181eb00d23ea47d388009bab37544c24ddd9bba378e6f18de71ba637c46e68c7f1b9e37ac6e88dd911d2238c6ef89e713b238a405189629bcf379c6eb8ddf13ce37a44c24de79bbe27a471a89e71bce26f26eacdd51a5238a44c34dd59baa37644748dd11bd6373c63f8dcd1be234a44b44dd99bb2372c70c88ab1152386c45d880f1179377e6ef8ddb1c56265c4ca8e2d135e21044d850558fee41543f28a7f0b5629f282aca7d1d5e29fa829d0530ffe41543f2824f15f1414e82987eb0c262be282acaf920a618443f550539faa2be2828cb071f1e2c12827cbb51b662eda826c7f5209a1f845ef834317b941365ef8ee717b9412e6008db91805412660987f71d6a3042823cc191b7a306a812d0250fd6411c3ff8c4d1cea312a823cc4b189a409475fc7a30fd540966268f67189540ae61c902b0ffa40943ff8ebf187540ae61c8c3b204a1d843ff5027987e31048138f5b9eb62002813d02720561ff2822c1b903d1410e2778d9ca03b012c80e4ccb8fc2038c06f882d199541063fb87010ead332e1bb837b1bfa332c81fcced1b3540f674087731cb540ee0a48141100540e65988651166540de044808d100540d63f08cc7198a33041188fd6a0671fa466f8cdd03f540c62f487e8a05f366c66e843ea05b16dc0e587e8a05730fc2058c40a053316462d5027987e3a0462050259872394461d5023844e1faa810cc971b35400e0389002a03f04ec09b8802a03b0f4c0ce5017852e200a80cc7e3023a0fdc6c6cf9702d53f067e086051b193f1609e814b1b3d3d461648f509b2f0f3c6cf4d8d9f8218042c587e51b1a364c6cb87e70492191430487e1021a182c3ff83411f6a3f8c7e287f11fea1ff43f1811d2032123c7d88f411fbe1fa480b831906fd405e3f383532036020480b501b8fce078c70583f9037a366a80ccfc11b26363432286090c161f8408687ff06823ed47e28fe30fe20c641bb501780da) (q (ReplayFast.packedGroup 6 0x440e3fa80bf1f3639847b28cdd220546ce3fa8341088a200479791b31cdf1fd47dd8e6ea35b09f48754fd38fea3d9442e8ddea3231a243f94e6f9f9643b2805c7f50ab21f841a0855f20163e726dcc445100236e473787f50fc20d043f29199036a06bc8c887f32282010c01c87df0aee461c79783b31fa646b47798fcb1fc609f48748f9906b20d5466d8803003e44fa8b2c7d11e5e3ed2707c7f30fbe196c1508e0f059e459416951778fea327c05b9176a3671fc438086890eb1461e3f886b50fe2193c38084cb230d40ee80f903b1b3d46c664b8c91229146be3708d9ca35b1fdc450919b0df23a328d0c7f510ee46828d5cceb1b3546a63fa87e1068243b4665818f1fa5469e00f91a586ba0d8c40151a396da19b45b55161969e2d2c75f9160a3433e9c7b2519f9d6a44d28cec6f90ede3d728cdc04300961fcc3ef871b20e546663f0804b210e46448a0516196c62d7c5bc8b751be238fc5d48ba722c231fc5fc90a49ccf1fd473387e09c5b188c3168e2ca31b46343f151978fee1fd43f0870120ca399e7a886891cce332a8cac4410892464e40086250fd546460c4821d21e9463e2cd9104a31b3e5c89b518ba1aa444c6ac8d6f1b39462622288011e5e3fda8c3c6891b0d46162219178a3073abc3f18eff103a44da8c0c7e9225244c42d887731c5945fe6f290d4a2fb34f46ce517b80d601fc6cd51798fea3e9c8bbce611ec945d65ac8b729b9f2d645b74dc1966a2d0a6e1cb35168d42c68588dc29c47388c6e050c7a1623702864caa521913c3e78790c6a0932a9486350a9a1522a4a82ad055152538e65158a409e1328ac5234ec1940a285a71bca051439411e8238e369c5f38bc71b4e239c463c467888f0f9e1e3b04854d0a9214f429c7848f0d9e1a38e482390489f3b15647ce50479baa411a6eccdd91b9d38a66ec8e289ba737646e951639bb2458a711cdd91c453c466ec8f109e1f37647874ec19bb23b02854cdd92151429e6ec90a69e1337647844f0d9bb23c3271ccdd91c7141266ec9048a08f37648234ffb9bb23fea850cdd9214137566ec8dd4a2e718d43b651718e7e197a8b7c73f0b0d45b63d586dca2d709b4201516986ca02728b3c3e507b5459620f82889baf116422b4dd39ba6375a8b1cdd3133d38a671491629ff73fec4cd50a1a142266a6e7cdcf1335458e6e789a09bab373c6ea5025a04a3152813cc2f204d38866169026a14b429461350aba15638826e6cdcd1c4145868558bf09bef2dfc6fb4e2796fe389a75fcb7d1c4d38665a98b669c3f2d445b350b396a62da26dfcdbf167943368668b3ca17342e4859509fa172427a857d0af213d428e54e8ab49c6b2a7455b4df594a237d2782ca511e0937766ee8a389c5738ac71a4dd79bae428a7fdcffb1301373e6e78980a143373c8504e2598ae316a70ec8bb1c39372645d8dc8a097412c61250ada15a3892710d0ad17e531fe8568beca09f413c5f54e25a09e2fba6e7cdcf12d1374e6e78dd29ff7373c7fd502598924092813cc33204d42965fd90a4a1572eb48554dcd975642aa6fbcb931bed389e5c88df69c9b2e3c7264df1971a3932725cb8b1c9538fe5c48e4a9c932e1c72450cf970a39226dfcb231b7d43365908dbe9b8f2c7c6e350c1963a371a6e2cb1b1b89370e58c8dc2a17f2c5c6e14dc1962a3702859caf72165427e57a90b2a16b2bcc85a505195e242d285bcaef216d430e57690b6a18b2bac862505395d24312711ce2320a542c657290529c47388c57350b995a242e2857cacf217142ee56690baa13b2b2c85d50bd959242f2785cac72179432656290c8a1972b0c8644f119e22432a863cabf2195388e71190c69e232b04711ce2315453c3e5538e239c462a42760ce23152937d65348df49e0b29ac6fa4e4794ce391a781ca651c8d39165318e44a09b29847224e4394be390a720ca5d1c8542a68548e40a0ab29647204e239c464152854ca5b1c47388c51f50a79486388e7118a289e1328b4711ce2314293c3650c8e239c46280a71cce23140d38f64f28e3c9c77278c71d5049a09238e271bc9df1c71388e7118e36a093388c4f04e35937e38d2851c9bd1c6938ce4dd8e329c6326e47195047a08e38c2717c9b51c61388e7118e2ea08f26dc711ce2313313756711899c9ba7374c6ea4e299c523752711ce2312fd42864c18e239c46259a7fdce2312d537666ec8ffa9c9f3174727502b98be393a70ec8a91c3937264558e1ca04f409c6e4902aa14b4294850504ba096411a852d0a52145412e8259048a14b4294786504ba0963c22852cbff2149412e5fe904aa15742ac85350ada15a42a2827d04f209942ae8558f02a15b42b4782504fa09e3b02855d0ab17a142b68568bcea09f413c5e650aba1563c3a856d0ad1e21413e8278f0aa1572ecc85550ad976242b2827cbaf209d42ce859909ca16b42d485750b7a16e42c2862d0c52185414e8299050a18f2af48634df59bea427a723ce47217d391672290c09c87390c8664e419c82433a82ad05514ae38fa71bc9dd1c6d38be4d98e2e9b9f373c6f84e239c46389a6e7cdcf1b99388e7118e249b9f373c63f4e239c46248471088e71c3d387670e8e19117d3d9e7b38ebea2bf1d848aece510ffd3f567ea860d0fd5379e6f387e69fa70c0c7e94fd986063f62842c1f52109332e66587f49edb) (ReplayFast.packedGroup 6 0x3b663f483591ef640ca6b9c55f0fea15643f083411ae61ff43f291b70fc646a402587f3230e3f4c7548edd088a200476c844b1cea186431d8edb1b4a40d41fc81db03c2366c879835b19be33741098eab0ee63d326d2c63b0ffa15643f0804b0fe635a40218de510021fd42ae88810aae44ac6d28f2f224235c63b78ff69b4b012c3f980431bca20043fe8d4d1aa216ec87c910d0a62131432b8f551d661dc46ce86e11f621d0c82d87411b4a19ac6b88fbe9ff320047a085b31e5d3c8e2658f229ae718546b94fe59006368c82d51af8dc646ba7bacce51dd135ce2ac87e10fca35cc3ef806f1ed935ce32291b70ffa1fd43fb85590fc21f942af8341110211144008ea90fc646a402587f31ad2010c6f28ed908b6112473a863b1ae6086406b8f751e5e3fdc3b79121023a07ba7bac5590fc21fdc3f2804b0fe6461c3fa8fbb01ae010c6f28ed90aba22042ab8db11eea3f940f78d849fcb45f488690f90cb643ac7798fe51ff23e6a8bec3b3075e367a7bacdb10fee461c6f2811d0242367c1d78d851eea3d448be4d858fee20046d586851b093dd6886865b1ee93b3661587391851469e3f18d9f1f2e0ebc89a4d739f3a46dc3fe87f50fee15643f087e50abe0d04440844510021f8c8d4804b0fe635a48c38ed908b615742ab8e750c8a18ec6b9837306d63d4416091a71e5e45947fb8e8d0e361dfc3c08ecca34f1fdc3f087e50fc646a402587f3230e00e401f80431bca3aa42228801089639d48be91a707663bcc32d827d053a0a847ff910d0a3e13146a584a71b0a460482d8fd71f6e3b8c88e80971ef5469e3f087e51d52111473a91a71b0a14cc87c51a78fee1fcc8c387e3089236c46cf83af088a200422587e11cea02047eb8db50522469c7f28fff21f2195c25384a9094636ac82d8d9d0dbe3ec27f2c02d09963b528d3c7f30fc6383c32d8ee31ffe3e5c7e2851f230145f66f2811d1b0a14cc87c4d738c7619147ce91b70fea1fdc2ac87e10fca157c1a08881088a200475487e32352012c3f98d69230e010c6f28ed9089615742ab8e751ae63cbc7d88ff71fbe1dbc89080811fad35ce3fa87f70fc21f941a087e32352012c3f9918700863794754845b088a20042258e751ae645f48d383b31de6196c13e8fff221a13142538d8520b63f5c7ef8fb0a34f1f943fa87e106823aa43f187f700961fcc8c38039007e010c6f2844b088a112473a91a710021fd43f08fd9206a02040ec90e91b36337c66e83551fbe0d64755903b0ee63cb28bec7e31ae636c43fb87e100961fcc8c380431bca116c222880108921a146d5910d0cb645f46cf83b31de545f63f187e10086379422288010fea1fdc02587f30d0a36ac886865b230e112c1a083af1eea3f648d34d738fc2012c3f980431bca04748d34d698ec61bf474a51218c7619143fb88011e5e36847d88ff70e363f048908d6922ca3fac6b986750ce61dfc3c08f5b221a45f489551a7888a39d48d38d850a6643e28d3c7f7088a20043428dab0a6643e26d5cd4b094e353c251908b20b636aa6c2c7f71002354425384a32256416c7fb877f1d193dd67ba90f9005a3cca8d4c7e521ea08748a0884920bd43864508e8ca36f1fd42ac87e10682157c3248645110e18143f287eb088a112c40091b7092e438422f83d70fee46a46c291038fbe402c0218f6d199601fc7a8910319133ad48324d858fee1fd42bb857f1e5e45947f18f511fea1fc28d4c8870fca43841eb87f5236e125c30287eb0896111431d86450c9215643f083410abe39d48d491970fbe1fc48058f6d1fea0b3405f807f20ca46d43c18eaaa1c31fd48db84970c0a1fac22288010896221c3f28f1b0c76192430c85590fc20d042af8e751d3e3e643ef85770afe1fdc7978fb1236a02fc2af87f50ab21f841a086050fd646dc73a863b088a192444387e51e363e643ef85770afe20043fb8f2f1fee46643f9864521ea43847a891651d1a360c8cd50e18fea125c1a08ff521da1fc483886890996193c7f190e11b0e36148cd51b58fea366c730835b1ec93e663f285591f321f828dbc7e30c0a1fac22288010896112444387e51e3618ec32286490fea15643f083410abe39d43fe91b7236a0f5c1e791970fe23f4c8d487df2016010c7b6821d0432030c10980b9199645ec8838c8905820d6c81d8eab0ee640ca8d4c7f50fc20d041eb91970fe23f4c1e987f30fee1f8c3f5844510023c6c73a85770afe46cc79790f51e823ec47e5900d007e00e40c887e906ba0d8c8d48f7b226a09748d351b58ffa221c3f28f1b0c0a1fac2ac87e10fee46d42ac855f0fea1f841a088870fca3c6c30287eb23321fcc8db84451002112c2e6863b0c8a19242e58e750aee15fc8c38f2f1fa63ec47fb835b0dc235a43b790730e363f047e5912121da3f948388d9b1b5e367432b8f5b0cea45928dbc8870fca3c6c30287eb0ab21f8422e91b50ab2157c3fa87e10682221c3f28f1b0c0a1fac22e91990fe61fdc22d87e3088a200422584490b9a18ec32286490b9639d42bb857f230e3cbc7a08fb11fee3edc3f48d690ede368438d8fc1224245947f58fe31f96403468986750ce635cc3c08f5b1b3a36bc6cd830d21d246dc10e82190186084c88491411b72320c0d78f97234a452400f8c77227d46de2ac87e100e63e728dac7df1f33402c021821d2281)))) (q (q (ReplayFast.packedGroup 6 0x350c6a091a90fd6450c7d58d9b06b60d647d88fe900723f928d4cceb0fca1f848d48fd700720d647f451978fce1f841a088011f923e9c8798c971c15404e3fa87e106823f4c67587e702661f6473a9013232e20046c18c8f1f2206ec77c87eb0102182c6cd8edb19ba0d6c66d8d1b079e3ec48be8f971b3e1ce46dd4cd18fea1f841a087e70fca3ef43ef87fd19a23aa47288d229fcb1f943f090f5220a02f429f80c5035e3f926c1c8010fb21fa43b98f4118ee3cbc6c18d7f20c931de6a18d3f224d43868708fea9a6335cc3f385590fc236143f2813308b601c477c51499a8a3a0a6c2cd850fee1ff43ec8d730fce1fd42ac87e1068222042af8e750c76181c3f58449088a112c40091491ca2116c1fb83f91f323f5c3f88fd319be33741ad87e31d561dcc3f48e9583723a528a4cd850c0e1fac6b987e70fea15643f083410abe01c48054e959f2e3cb28dbcf5105864194750c7010fe144c63808dfe9a9335248984d858fee1ff43ec87f50ab21f841a088810abe1f946c28e5108b63e643f88eeb1d421fca691c7f50fc20d047cc87f1063243b2775c7f50fc2012c1618cca9d4318ec2af87f50ab21f841a08d8508b622043fb87fd0fb239447cc87f11fa633ac6b987e707f20fdc22f87e51f7a1f7c3f1811d1cea3a844008eeb00da075c6688d9b05820b2c66f835919ba0d6c75587730fd23cb47cb8f7b1a46422e01c91409dd73a84400863b0c8a157c3fa85590fc20d046c2845b11021fdc3fe87d91ca23e643f88fd308be35cc3f387e51f7a1f8c2ae85571cea43cc79b8c7b193e00fc7758f510582422c8db8f5d20ca3a34298852b0ede1c6c39a8e94a117200431d864511021ff43ec8f990fe21f7c3f1855d0aae1bf47378fe90fd21dcc7a08e550e6e1cd4298852b2116372a7f4ceb5023a3dec7679137003e3fa2775d0f30fce04747de87df0ffa334464b8e0a9d43157c3fa85590fc20d046b987e70fca361422d88810fee1ff43ec8e511f321fc47e983f90fc604747e48fa721e6325c7054cd18fea1f848768ddf1bfa332c6758d9b00960c347fcd1870fe5465e08e87d90fea1f841a08441088a1fac3058edb07ae0f3c8cb87f11fa63f3c1b48cb71f923e9c1af82cb21e63cdc77e8c7b03220a7c15090d1a07644d26d5c7e71f52323a74ac7df1b963a546d58da09b473e5c78a4d859ae61f9c2ac87e10fca1f8c0388d849b971f7c6e5887b21f139be4008d8322c9469e3b990309b0b1f9c08e8ef8a0271f9c80987e0a02b377c6fe90149deb3bd487951219c1644dc6548e9aa31f37948c751b78c9241fc8db4ef19ae61f9c3fa85590fc20d042af8f8d21ea01b40408ef0a3031fc4265917b8c9e361a7b6c7f50fc20d043f383eb1d52112c7308f65205e402e879821922a9455e3fa90ed1bbe33ac7304ea98fce1f8403690f3192e4552821c4fb208546de7aa91038f663b6a8d9c6070fd540be040902e9ae735cc22f845d0fea15643f083410abe192432286150c0a1f943f583d708961fdc8d987fd2206157c3fa85590fc20d048db8d7308ba117c32486450c2a1f941eb91b30ffa1fdc7548f9d21da3d448328eb522ad46ce30287eb088a20042258d730c2a1f941eb863b0c8a192422e87f50ab21f841a0855f1cea465c3f88fd30fc646cc3ef900b00863db48bd82190186084c665835b06aa0b2c75587731db146ce2ac855f11021fd43f08341236e35cc22e86490c2a1f941eb87e30c8a465c3f886050fd611144008e5f07a61fcc3fb844b079e3aa431d8d1b0aba155c73a8d69236637940ca8191008646048768fd9224236146d890f922fa147c8d351818fee1fd42ae88810aae3d447e5906522ca1cd475a8db11b5643e428f91a7805a469c89a8fc5230146ce8db8d730c2a1f941e987f30fee35a42ac855f11021fd43f0834108ba19241eb87e30c8a465c3f88fd30c0a1fac2228801079e3aa431d8d1b0aba155c73a8f8d21ea332c64f821d2366086406182131f7639bc7a882c1059636c481d87370e721cd48328d9f22fa36ac6d190d11ff2200c3bf801f052e3aac76a835b19a1368e0d78da310063a8401182971dd53fe60618c9f0fe21f9488390d1023a200c895801f052e3fe476a903319a333447cd4da3835e200c6d1801f052e201477584d30cb644326b9c6451ae53e763fa85590fc20d042af83170fe2132c6d28f8d21ea33c46468e609feb020483a8cdd1b3535ce3fa85590fc20d042af86150c0a1f943f58d730fbe010c8d487e29ae7157c3fa85590fc20d0430a87e51d5218143f591b71ae61fc42658da523521f8a6b9c6050fd6111440088810fea15643f083411ae6125c30c8edb1ca246dc2af86150fca3aa41f5912b08920f9c74f863b0c921fdc2ae85571cea0c5c7fa8fd31ea20b0c3f987e323520ed46f280431f3a45246c191651f96196439a87371ffe444c88684c51a6220126c1c8010e361c7c6d08f2f1d1a360c7fb51499b6216cc6cf87e9081e3d227ced02d0896111422483e7236e39d42118d691ff21fa47cb8f731e5a084c66f8f9d1916366a641c71b1b4136e65f391af17d13cae6158f2b185136966f2804b00863692791cf230fbd35ce6b986050fd5447608e91049b4b3ffc32787f29ae336847978d709ae718546b94f998ffa1ad479c4d738fca35cc3ef8f99023e1f8a6b9cd730fed) (q (ReplayFast.packedGroup 6 0x1fd43f892310fe61ca438d871f0e461ffc79f834107ee3e4c8768f651cea0b0416587e5047e09dc6f48ca5090235c46d887e3023a44148848eb9007245f4658903b1006007c0b752318fea0b0c19f90eca45f1ffc1f58f3ea45b08fc3fb87e324521ffc24d87f49ae335c440052298e4a48a2915c7fd212a0c2c7a452298fca04748475227a37a449a8ddcf1701513bc67ae889f1d65395e72b87f69e631f9408e9086a2070d1c3f952238236382a6f4cf891bd1488611f92210c3622343ff80710c0e1fac911827709361fd2911c27124461fcc39487f6a4471ffc1a383d523d6084c7c9522180e208fc3f292210f6a0f5c91182770fc6047488491031e4e3b9410886050fd5440e11f87e5023a01c432187fd2206200479887eb0c0a47e41fc87f71cd61fd477883411e2e3e4c90691a0a2071ff411f87e5023a442432182770fee39ac3fa834122063e4c7ae82110ee61fac3f486050c1246ea912cf171eca02bc67590d2a447488424d87f49f0b0d1c7c252218ffe1f9411f87f7211e04743f151fb876247ea90fc7e5079a05ec82f521d8412382a90dc7e502ea046c8835219a126399290bc40d1e91350e3f581c71a8548569068d9aa42705ec81150f99a9e43e2908cb4110b62cfa907cb31050a2cca906c0691c16324c057520b932e14ec4ca5209952e2aa2731ca3d1cc628ea903c963012625926d3c0271b4d48165b6885f16d5480e6e484ab1c3948065988655166547fe3fb8da11e5e1bec8a251fda27e216476a51fb875a367a8fcc7e7023a3be27b4c30b1ed1479601591e4a3ef10447a651f596820a5459f51f3a3c63e6c87a51ed9bca47548f651f19b9212b470e51ef9f3647aa8f6c5511e6d47ae7ac882321e547a67cd9118a3cf00e40618f58a3cb0c7c05451e3866a0d146cd4da7858a369a8f0c0871b35474e34491d2a3bf2db41558b6aa3bb434c05751db8ee6449a8ecc9630a2625928e8c53d23a1475e3ff88991fb5475677386d50fc2474e3fa8d39867e1fca742ce850fd134d669a8d392285474677085391b6a36728e7cf55112644b27adc6531eb547360158ed30151472e01d8041100537a66f48800a37b160c8de4e6b823a1c047358dd0a2931f7c32791491e4947263b987f5092a20028e3c4f109fa36728e2ccdd1e99470e5098fc5142147065f38be906a60d6c6cd51bf805645f489951bd8b023682801c319200546ee3f087e7023a01c47de8f371c161f7c02581f30fe63f9405780b30fe23c5c38086890c9e42227c1c7fd0d523e0a8dccc2b212630a2691c0af1fca3d5c3f84e858b7e3a126ddc80104ae1faa65dccbb21d13f96057881901653eae29e85391b393a9e27a8ea6a3531fac0e08d4382ea408a737ce212049465e0c39022a0272cc413d8b329dd728f40be8a3aa0231fdc24a88010f321cb480850159a7234cc8184e958432381a757c5a91d5e1f92704ce091ee61faa880c7e11f3643ca77ac6251f521fac1318e069a8b048408b8f9722fa3c626bfc5950b2636827fecffd0fe13bc63f3807120f53e7688482171f4537ee0118dfa99171f9c3f4844b03723e4470583f707f23e5c7748e07191633946cd4ff591c600b44724d83951a40b45474ea996da2dac754866910093c866158f21185136ae5098147142140be3f58175038e453a7b6c7df1bca012c7ff865b0fe53bce1fa827d1de546b61fa91aca02f0a3480b508b8fca05e484551039ca2440a8d8cf5120c940ce81991b11b3532268738189229d455e4cb80c913293aa65b6867116d546165a08299167d35ce7a68d171dd1361632487f70abe15646c28d73230a1fd43f08341092e1f9c1f58ea922ae3d442d3861d0c0e3b6c3f58e5719123db28c2cd730fce36141f587f70fea15643f083410abe1f943f1811d1d523bdc040918510021f442af85590fc21fd41a08d730fce361424b83eb0fca1f8c754811d1dee40bc7de87df0fee36ac8c38d830fe616bc8434dab8abe1fd42ac87e1068235cc3f38fbd0fbe361424b83eb0fc63aa408e8ef7205e1fc42658081230a20046d587f722ae3d446f78e751fea41c41828f9d1de2379402587f30c9e46047418eb51afe351477a91009feb3d946758ff49b07157c2ac87e10fea0d046b987e71b0a125c1f587e50fc63aa408e8ef7205e1fc43fb91571ea23ef43ef91870e021fcc83283d30f6a3b6a817c7f5062e3f4c1da8ceb205d46163fa849723093bd67978fb6a33320043fe87d90ee63d043a28f5c9a6336047974d859b0a1fdc3fe87d91ae61f9c3fa85590fc20d04440855f1cea191431d8d310c3a181c2cc87eb08921114225880123321f8c77a8e5107ee0fe47cc8fd70fe237f47e982c31fb23d4466e835b19b6337c3f98d831d563b7c74a4ef58fce04a43fa87e11f223bd43f4807d01021dcc3ef901518ee15ec7a89164a333111440087e70fc20d0473a845b0fc604a48058f9100fa1fa43ef8f4119a315d42bd8f2e9a6336143fb87fd0fb235cc3f387f50ab21f841a088810abe1f940998d3119a21fcc1e991991dd61fac3f8860b0d6a1c0483f8eda99a334c46b987e70fca157c3fa85590fc20d047de87df0c7619146c287f70ffa1f642ae88810aae461c7e987e319a23d44809845f07f2465c29a907ea32f0b2c1608f5119d61f841a087e70fca04cc3ec8e751afe465c2418d831cde) (ReplayFast.packedGroup 6 0x386e70d87e69f0b09347c24f6d80863db28d8ce57236142463929090a2bf457c9295279a4f21f9a715cfd51c55488691087e2a3d747ac3f0518f9e36463a870d0e10fed35a62bf8d68a3e347c43ef529f86623e4c6758f64a53b103c6cf50e3a1c622948324c838e3e320a94dc71f1e5d4a3e5ad8b5d251e2d5a752c31b20e23a9294cc3310672434a792d23f00563c943f852978d123a626b2ce970f2d437e86f8d651b0d40e690790390fe53a3e3f1811d1d1d4a3694687e09d7b3ad421691cea48b491475e52959e5a3a04896529390023e2472d5291951a437454751ef8fc208c48f74cd981523364059526d8fd206e49364da39b461fa2943c7d5250e495483c527fa4fe1f82947cb5524223702946c23122014a2e400835f04d2396a930d2610fea401c93e8ddf069e398288fc35f223d49063f3924124f14a265d390aaa50f1c043fb4d498fd21dcc6a491a6a3b7476c3f45285818237aa941ce4d21562e9c940ce3f1c9648145b84fbd8fc209147de527fa1e220fc79b527d8fea43a443590eca4f71dc43568eb2a4f33e8c41a910a9b5f0d6c6d751a7a34e1fa26d7c353235e36bc6cd4fc78fc208c47e35257a4ae3aaa729c7df0fe2394c89f827b099a3ffa93bc7df024a0114011827900fa43928e2ccdf238937ee6fd87f0a4eb1ff418d913c9d331fcc3278e98a2231fdc83291d31c7937869228de0992332446cd4d2b9b0e34ac8884d7190021f346b852739a2e34547325271a1a63b4c055526f8bf2419a8b0c7f522c21fda928d23f01553b864cb899524163b843f54e3b9c764942936d0d31e9949ae51e858d147542ae5d490ab18fe49aa809c1c31c15499611592649c271fc43f9827b1c2543be3f3812521dd483e90790130fbd49ae5fc90a4a4d3284c8de8a10a0df00848374d83951a2a3c6c185b90fd5473e8e787fca4cf1fa48948895224946461e991910fed49961288276a4c7325c8795259a4b23d62930c7f5060a497e1ab8c78a4bb1ff418284071e91496e19f8f36a4b30cec7cd52578f363f0a92acf510fed348631186250fd210244004d978796365a804c7f30a1a142c7e188050d96134c3359008994f329c6904f519ea21fd277ec3f91df9416630b861520b21f82929ceb5085e3d5271ec68d21d93c7e3ff8f1f1e2537d63ff86231c5a1fac11b8ec89e23169c3fb4ff58fea0d3c7b251619ea243b2912c7e7025e43ba90ad215244a4582856d225215932c66588ff51e21429e7fa8cb1214d3c366588ff51e1937766ee8df49e0b37747824dd99fea3762714cff51c513fee7fa8ffaa1433fd48504dd59fea375271bccb11c6d411e7fa90469ba7374c71e51639fea458a6e6d2251b9942ae91290aa9d8332c476050a5a42a4292825d215209531fe9128c7ea09f48948274f0f99623fd47874e239fea32c471150a99fea32c4854525199622822927ccb11415378e6f18a22a1df43bc3f3524d99be33ac79a524b9e5e3faa69cc68d0d1234e48765249824a1f8a923c5ff21ba06e47d487e90ee63f0c8185245a2be0fcc3fe52439d02109489752418afa04b43ef523f805a1f8a91ece510f5e39d4764523b9d021dcc78a4feb87ae3faa917c7fd0d5a17ec3bb8e54a46b48d43ff51039bca136c8818f369d373a043b98e64a27720043b9913a9a43348474d51cb96da19bc5b551a1822e04846cf4dcfa40a373a715ce750f623e4a6f0cdef0bae47e286ec1c521ba1faa6eecde3144e37726e9cff51ba626c44d78de11c5548165c09205170548965e49071179548563fb8c231cae30826f1cde3196332c43ef87e3140204b44ff4cb199621f94500857d13fd32c64ff8f1b14013fd67fa87e29c57458c7155201942616045085013a02648043f85237a1a646ca91ac3eb1db5488689b881d1c09398e7758e630fd548b611f922d24421fdc72b92350fd248dc39287290ffe1fcc1a38cb11f2a0fac72887fd242a1c043f892250bf648e472a87731002111430387eaa44b1fdc91b87250ffe08fc9108e570e521fcc65883eb0ffa48b491a87e9068e3e5490a87010fe21f8c80187f4a42b08fc3f181b1242a0fac3fe8e510bf63e64912907ea42b0fac3fe83f91ca20d1c038921520fe3d7478b87730fea43b47b280af0152200415f8ca318e646848e58c9101d548563fe85f5112644b478b8f65015e02a46758cdf02ba485291bd22d0fca06cc3f1523580e248d432187f71cae4884916823f246e1c9439487ff0fe632c41a383eb1ca20fe47ca87fd1f321fc491c8e550fc606cc13787f5058648bc91d8dfd0c2a406a91dce8102a2074c8698206a4731ae49185237a45a1f940d987e2a44b1ae491887f0a46b190c3fb8e57244208fc03892350e4a1ca43ff87f319620d1c1f58e5107f23e543fe87e3244a3ce43f890030fe948d691687e503661f8a8d9c02b063202d27d9cb3105062cca841d0830fd539ae79b8c7b21e532c63ff83471db548be3f28cf1089643cc30787eaa44309cc91650ef80fa3be27b1cf6310b243ba919d0f71a6e3ffa916c23f245a1fdc72b92330ffe48841f5922ea44308fc910922d0ffa17fc3fb92330ffe395c6588277245e41fc3a087f506823e4c73a8e6b1f6646ca735c7fd0fc639ac3f2522f8ffe3d0c76d4e579cae1c9c3ff4cb1996248cc91787f4a46708fc91487e2996308fc3fe86b90d6a))) (q (q (ReplayFast.packedGroup 6 0x31c7d38d9b2603101c72d5027a04e1ffa6ddc7a10f3636ea97fc3d11ce141e63fb87d720f1376e0408ddaa5fb36cc6cd52fb8fee1a243919064a433486440052f9a1563b32944cfa7222939365ba8b711c9a392c94452f7879643f297acba324aa2e82979ce810ee63d22911c1c124454a8e26b92a30fc94bc66758f929d4f1f846f78ea6a4a71ff42fc92d0a36f46dc3fb4f1b9e36494c3f25003820a400a977c8971c5a1fac7c48c8aa5db126c3fa52eb9a1e441467c8f3a9c7b1a2471e87f3067a1fd2974c7010fe200ac3f14eed8fc201c483e81b91cba49141f583f90ffa3d748698d231f323bb43f8515d968a38fc5b08b749ea33b9c7a8927ca48b49148ae524f8196493a973d02f0fe14b961e584491f25416e3de87bb1b5336a482d52e38f9a419a8ddd1770a6248fc8dd4e5187d61ff472887d90fed4b860bb8d9ea5af1fd418392d4a4cb1fd41a08e0f020a0c1c94652b39cd6200a707c7f5020a383c05752d988860cc47c952dd8fc20d04082924f21e53bc677887fc9c1f1fd43f0834121e632447b24c899cae1c8c7c94c9199da337c648502f8fc63e5c9104f179d724062728c3eb0ffa17f442981db03be0fe40f083f71ca218542e785c70c2e18142e987e50fc21fac78b845f08b61184222844b10021fd481791412212379402587f319124a3487990350426383c7dd8d8525b93eee76592a1015d383e2258e2d238a383c96dceb31d023d32707d0711ec9322675787eb0fc245dc08580d50c9a3e24644502f8c0a1fac78b821d0fc618143f58f17088a2004224846108be185c3f086150fca174c2e385cf07d61ff42fe885303b6077c0f083f721e6439c8bb8de500961fcc96e8e2d1f121fa48178c8920323e5c77a8d0b1b3d4b763f187e525be39cc8ed8f6f1c093c5e30287eb0c2a1f9430c86170b8e0fac3fe85fd10a6076c0ef81e107ee3c5c75a92dd223239c43fa87eb1e8e3e2488c87e30fc20d048738e0f03123e4c89b848f23b6200296ec3eb0ffa1fdc78b87010fe21f8c37e8eb50c0a1fac30b87e10c2a1f942e385fd10a6076c0ef83f903c20fdc72880c7018602fc05c8f9b25ba4b6c01f80d5239a1fd47dd92d925aa3acc40086b325664994290903125ae3fa2959c7eb10a63e2431690230fd205ec0c49018a4cb20043f186050fd618543f285c70bfa49943268eaf23064aec8ed83cb1ce549963f181b3093644dc93292b2a5bf3abc0d9864ca5bb0d043fa52db8fea078430b86050fd649fc08287e09e2f1fdc30287eb0c2e1f8430a87e50c320fac3fe85fd10a6076c0ef83f903c239447aa8f5d1d023c5c7cc90710fe21fd41a092d922ee042c96d8801091e3e4c70780bf01aa3e9c9498e5b0c9a083c75791069c1f439c0c79118a5b70fac3fe8e510fea1f841a087f71f321fc47ae87eb0fca214c1fc87730fd21f8c96d8e0f1f36439a707c7e90fc20fac7288f550fea03f408483411f321fc48388f5d1d021fac3f2885307ee4b6c87380c3255a0b041aa90ff08ca4504738820f1c1e381a96dc7eb10a60fdc06a91191ce205ec0c483af20314b6630b87e10fea0d0474086050fd618543f2928d24fe43cc735803f01721f8c96a88010ee64ab496bc2c106aa43a2956c7e91ef6381c796825d0132200a96ac7f5091e0d5c7b24eed8fc21fd41a081050fc641f494691b321a6337c3f48fd30ee63bb278bc3eb1ca21ff42fe8f550c0a1fac30b87e10c2a1f942e985cf03c23c5c3f192d50fe200ac95652d59e2e1f843fa8341020a3ef493f80a90fbe48fc6d252ad815204143fa52a1a1a64a8495652d38fb21fda968c7fd0ee61f3c7594f8984c63e243f4863310013d363f490d31e99332e6658cb71ec941be18d906e9f8b008405451bda37a3f12967c7e510923f548a0525f8926200288fc0b901fa447a965c1052596401c183925ea59b0c4487552cb8fea377c87683111f4d4b2677181f501654b1e427910a99071fdc3988f2f19061bf483252c58ffa0ed47a452c3805602b2960c701254939be30e87fe9d9b20047128ecd1cdd4afe3f381b9208a475683b8dda9ec71fcc68f8d251ec54a9672b92a4a273200475588a522713b9e77391d50fc14af608c81c103dd46ae66e91aaa37b36f48de52bb9f2e3f148935227a44e1fa295cce71220d4ad672b8729256a1fca8a7d02319e2453a95bcb5724222d5288eceaf0b4e1f943f1804b2239478e3f08fc723c60d1403691eea56b1ffc19e8edaa56720043f490311d163f0c7978e9ca5631f8c26584cd0fe20ed489952af894a20127ffcda51e6d3dbe0158f6f0fe13ade2228eb6a327110c22591929edf48fc0108f6f1ffd363e6c78eaaa55b366c8698095234d476e0a5814523b542260108f6f21114aae3e78eed0fe9440e26a9102a5531d1474e4f3f8ffe126c79f52a78e024192952d19120c94a8e1e987f2a543021c8d3524f816633646484e579cae1fda813c3411d91412e82590269bc7378c51b4dd39ba6493a929c57d0fbe04d42bc87e6a3ab47541a587fea2ef041c2ad87e09c1f05143f14d139a261fd294fd29f0fe947ce8f987e0991711246454d459a8a1f8a643cc871c1d3b661aa8ed8a207440c3f0520da41a1f9a77ac62d1de946fe8df87e2a06733b48194c99993245da8b2d1650fed3c960108f249cf739ec3f3527ba4f61ff2798c24b1e61) (ReplayFast.packedGroup 6 0x1fac30b8fd524d63fbc3ff804b068e341c10e8f769a0f3f5498687e70c2a49ac3f286050fd63fbc3ff90871a0e39c4922817102f2012c30b888f068e3e4c43a87fd0fb2477c3f490db017e031c05c8ed31eba1dcc400848f0fe93b4e75a870125d21fc476991fd202e04046d351df9fde1ffc1a38fd51f2621d43fe87d9261a1f9c30a926b0fca18143f590871a0e491430b817b111e1f8c7cb91df0e923d7474087fd0096436c10a820f1c0e1dcc400848f0fe9477e98687e70c0a18543f287eb0c2e3fbc3ff83471faa3e4c3f190871a0e49ac0bd8f9710ea1ff43ec92451e36012c44790db042a083c78e8f5d1d02477c7034f1da5d23c7284bce9d1b39477e3b985e10bb62004734849124694c3698687e2a3ab475472e4d999f1e1932833c1b91bf148d67c3864d22ee3e12986d30d1faa3fbc3ff83471e621ca4303861b0c2a16742cc87eb037248d48338ec5248a0fac1fb83f91b32477c7cb909719c202447965097a12e1faa8efcfef0ffe0d1c9868f310e52181c30a923520ce3f54762924507d60fdc1fc8d990fd6165c51e859f14a616642ce861b23be425c670ce810ffa1f646da841919c2335c75f85ff1f323d743fa87f11d6a1d041618dfb24ee3a748218e529d7f01c484a81050fe9477e3ff83471e62181c7ea8ec507f2186c3f581b923be3cb40489096a3bf3c149708dd31bc6360c81c87ff068e181c30a8fd51d8a0fe45718aa1149a3c0c54d8ab11b56287c30d89b10fd6455c8b18e311c76286c51a8a49209a2a6455690bb20a22aec78590c31b8e2cec851909f1b7e477c84bc071220204143fa51dfa072477c3ff83470c0e18547ea8ec5248a0fac1fb83f91b321ff43f581b91706186c88e8cc3212e09441308b131b8a2ce45a790b31d7e38fc2ff80711c16054c96e87f49c7f1ff43ec902b188a1ffc32691771c7e1c047764e3fa5ea331462987f116ae47d45b18b4916f22d7c3fa8bf51be22dd48e08e3f18622e9c97c5097998649b43f54d998ffa1f643f581b91faa3e3c31b90231e8e031c7cd8f751f2e49b47408ce119ae3d747788eb50fe247f47b181531b313dd67ba8e06a0cf48d49868fef0ffe3cc430387eb037218547ea84450892112c40090671f1e4bbc09390971f2e35cc77a841d257e0fe486950678c0e1fac3ff84450896112473a81b90c361c743908fd520ce1ff46b88db11dc249141fb83f908b63e5c6cf8fb721a63cb27dbc7fd088a20043e8844b1cea3a047db841d0e82366c7ae806d0bfe4992833c7ff07d63b8291ad30d1fde1ffc79886070fd606e430a8fd5246a419c1f58df8a0cf181c3f581b90c2a3f5483392451bf148d67f787ff1e62181c2cc859d0e3a1c843948fd5068e3b147c9924507d61ff43ec9235261e3ad438086f90e821fc46d09277262220047a0913b24a635d46b193132086385c83886b30f5a1fd46ce91711bf612a4709910ca46b18b4400848f0fe94c367ea911d1fde1ffc1a387e9261a1f94390871d0c0e186c30a87eb246a4bb4716862d1f26200424787f4a5db1ff43ec87e90bf21f8c3ff92ed248a419c7c9930f0e021be43a087f11b424c444008f41227635249298d7526261acc7e15313a0061fd2988c48f0fe94c3e92287fd0bf23d743b98801091e1fd2833c7fd0fb217e473a84451e8220043a09066a5db1ff43ec87e90bf21ffc76d8ec500e2402c97691770c9948d63ff9235092e1fd2986cfef0ffe167c79887e2a6170cfc3fa4fef8c3a1f947ea86190fce012c882811d0fc5483e5ad9283a5ea4a0a935c7e50096417a95ac725256937ae6e992e11b0640e497a8a1f146629248268a99155a3c2c7148e311c76286c5178a451c822a5c55490cb216e371459c87eb15c6455c8298dd9217e38bc59b8ec1169638e45af905516f641246fb90c71b862d6c941cb77250532563f581c31c9b1fac05f8f469f5b3eb48038fce9f5b0d5c7d64e1f9ba63c146f18d8320724bd45268f0315362ac471a909f219a289c5108a331492413454c8aad217641448608b3b1c3238dc5178a451c822a5c55490bd2186371459c8b4f16c61f8c6ee9053217e2cdc5a58b5f16f637dc70f8b45240a2d6c7264ddd9b063772770c24b0c2a181c3f581b91bf138766ea8dd91c3a265c4ca8ee1192a37ac3f04e1f9ba6378c78292f52072360c8518a4d1e062a6c558909f219a387c5138a21146629248268a99155a42ec82890c116762d345b18e270fc638dc5178a451c822a5c55490bd2186371459c8b4916be2dec6f890ab174e38fc5bb8b5b168a2cdc85f90531bbb432c8648ab920aa36ac948cec11c7147f68fe87f09e0b378c78292910fd637749358a54a523378c7828ddd1dd6294a6f1cdd3144e378a6c1cd8325221f9a81cd0390fe2483c7f787f29e0b293478253098fea123c7d38fd29fef352c6a88fa4a1af1ff43e9875b21ad3b5e3ff848f1dad3ece15f82c71005374e6e992e193b645dc4ec5185a5ea2d5c5a78b630fe21f9c6c18a9f1d7e485459b8b79217e37c482990ab21962e9c5548e3f152e2dd47208b5f148a2d2451e8a3b230a4b82904d2f50fce360c54f8a451c8a2a645568f0b2186371459c9215166e42fc8298e392196390c9044fef9fde3ecc3ef4f6b8fc201bc7b54d919b2a36447fb53078a821faa908cb4f16c62d945aa921116914c165568f0aa607)) (q (ReplayFast.packedGroup 6 0x92c1a090150fe204146ad8fa9214e3e1c86e87010fd2469c3b9930f1a663d7489791271cf63a5c6b087b320e234bc74e915901521cdc39885050a0e054c8b791730b0a35e470a50a78fea123c40090590fce37bc3f1824b068240543f881051ab63ea486e897d0ffa1c045aa8c3109362c4c955902b188a2a847828a271d5e169c79887e514aa2e0408e8de123f2369c83d8f571de23e0c691846907f22fd43ef920d0ee64a8462991c10fd22aec6db8cc31d9a36ac0dc92071d2e471c9428e1d1ca62b847148d37136243cc7198e2f146642bc6e48cef25c238dc7608fb7219a429c5b58a2f1e123c0c7219055149639146b88d75155643248248ee11562414c8588aad213a4c447859051218643046e28eed25f24c8a6adc7e7091e200424d87fd25564554705924507f204747ab8ef11a461f940548e810ee6169c0a987e90c0e3bd404887eb1f0e4a3280ac7f5091e200424d87fd255641643f387e32006405486e8fa91ab606e43f58607202a41643f387fd25561fd424d848f0fc6400c86e88011f52356c2ff824b0fca378493d92a90a5a1932954d0590fce37bc3f187e5023a092c77c83f908ca400c7a287df208636dc91b4d5b8ffa17fc40087e91ab6469c3b98d610a3614747e1912f1d3a1d1432650158ffa1fd43f190590fce400c2ff848f1002126c955824b1bde455492283f924f6356c70581250fbe410c6db9237820a48da6adc8010ffa17fc93d87e924a61dcc316852b1ab63d7480a92a90c9937767c782710c9944963f486fd1d9e1e0489251ad8c7e46b4974907aa35b3abc31f915f2265482666f809a9be71f7c8bdc02b247e4ba48bd87f0a0b3416430c87ff092e1fd282cd0590c321ffa82ccc450ffa1fdc99985d3153e21f44d885d10b8617247ea902b19c225f451387e31bde1fd4082849b091e0d045898c3110023cdc87986190c0a185482c8c530fd62b8c3f28a550fbe3b348ab907d017e3bac7c28ea70a023b2c3f98b811b7235a45fa8df30fe22d547788f391d2e1dcc8d192089be7378c7818d711562289c8b18e3125c2374c5198a49209a3b8455690bb20a243047768f05213e433440087fd12fa1f8c0158fe501621fa43168773234e4a847ae91271be646b48de91a31d3a28443a287431906286c6ee52098fd22aec9038dab2411377651791f11bba3fec71753338fb61ff499987ff0f96497a999c7db0ffa125c3fa4f458b4e1f940218f449b4f010c6d352138892484a6d3c7e30fca047c0108da725d638126d3c7e30042369a71dc7e5008638ea80ec7e5049a4072998c7e31e322124771532f892e419438087fca65b0f441e68f96a6571f8c78c913302423e5a994c24524514c9e3f283ad0762468495c4fe59fca02148e64f159e2a214479653258fc600740a18f18a647386497a53218ee63bc298fcced20413fd63fa83331fe94c7681d9136a6371fd4082835f0106401c7b25319a18e485482453179c6238cc4d89315a4163762976ce2f1d814c2e8bb930b1e6d497e92f87f4a60320042229300a4ef49dc3fb506d9d8a21d47c94c99993241b2709c7eb1c26420a70bce39217e415498890491696431c70b4e138392366a8b8c34104763b5a70bcb652627370c5b0928f25072dec6fb9282a30b46143f44ea39e6e43cc05c8ea2a19f433c93251fd9b8a4be26bfca3d1afe28ea942c997250a26526eeca270fc629147208d75155242f46ee90c320a6371485f92f9262247f2851ce411ae9387e6ec8e2f1c3d326605d8c98996342fc98850c59eb2210c8735209953e38a471892e11ba628cc7db8a1b145e292c7238d7115623c1484e90b9219a1fac57191571dd641446ec90c11c5e3bb47608e1924114c1e9838994a16f3c247208d751552432c85b8dc525f242ac98890bf20a6431457090491dd6485671c9054a24b46f4892504b80864412827c7e90f364612670cfd519c131fe75a9064a58b1ff418b92c4a503370c5b0928f16ea4a045b892dd219e31fc9328bf9209e2fdc618904aa5534aa46ce51859b3a3f0c8c24e3b8fca3abc883811f0fc54c167709304a30b1dec8185039a0724612904d03924114a3e81c928ea5c34b8471d52f5a5ea48526c1cd8325c232c2853d2e1214d3c369708f0ca08f4b848234e2fa5c238ba6dfd0391b7d370681c8dc09b9b4bd46e64dc3a072370a787d2e11b063c3a711cd8325c2388a866d039219942a69708d83215141566c190549e0b3c146c190a29c6b360c7828e349aeb360c54b5311a0722cda932d2f51749378e6f18a4c9ba7374c5104fb79bc6293a770cd83153135c66c18a9aa5f340e459c4eeda0722cea96ed2f5174d38fe97a8ba89ca7374c50f527798623b326fdc0231dc5483e5af8b4516f6483a983c99722ae4c1a670c4f90fbe41643fa8def09ee33841a081051e6d3afe3f28eaf23064bac8994ce18c321ffa981c801017e4c0a92cd2591e6d369e08f9132a02f18143f551fd969e42cc8554ed39d9234047c950e58fbe0a0409590e4a0c301a4830515d8af615d46d050aba5ea2d3c5a58b6516f237c46fb90ab242a2e9c95b915ca1b71f9408e8e729fdf3fbc3fb51df9f2e3dd2683c1b924d71f9c0388e0aa61b1f9c7ea812725dd3fbe7f787ff068e3f5498687e70c2a185c30287e524d61fac0258d071d8a08747bb4d07a61a1f9c30286150fca) (ReplayFast.packedGroup 6 0x37bc3f387ff0fca091408e8e0b1f521fa42fb92b921ba378496f864d1c761f7c27784fb230a413c7ed86cb0fe6012c76190c4a5730474122922923d645dc96f5201a14e124c3fa4fd1a14e3f4424b87f49fa341643f387e31fa2400c3fa4fd1a14e1ffc9488fd520b21f9c3f18def0c3a1f948fc842b188e182c3f58f7f07e210a452a8ae30a9e40ac6288aa116aa3f443fa8e1f9dd6127408287f718622c4c0578ecd17ea070c8e0810522ae26c470f9007240147ae39190910fe608548f54fd1a14e124c3fa5291a6661fda900c9b1251a43cc70f821b15c534de3f387e3048a047499881f51c15429e82c87e31bde429c3ff92851a6d4b4671892e0a6431ff42fc9320a62f38a498b52858c1618743f58ff10fc934de7ea8d369c77169c71d87e4a617012c9854d379a6e14bc85387fd0ffe1f5482c861d0fca4a143f387e3023a1fa42fc92d1248a39ea71dc0431c76085486252d19d5e1fdc8e78f391d6a3a3c3f852859a6e14bc3f190590fce429c3ff861d0fca1ff43f485f9250a37849685285a14e1ffc82c861d0fca1f8c3f3811d250a491473d528196963c148578de31e0635c4558909d20a236fc5a790b318621fdc85592811c42431c790904924024a4482a4dc78fee1c0497d5285a14e1ffc30e87e50a9e1fd43fe87d50fee1fa469b85f9239e3acc79c92850a5a371a872c7f10fca04743ef802300863ef486290e506e20dbc199833b018602fc05c913f1b360a447e892b89b8f1fcc3f88e810fd21fdc69b922f0fea200424a8b13214e1ff43ff87d510d641643f3861d0fca182c52a854f17ea17e46ee864d0bba371c77386cb20861f7c0828fbc9b8f2b8c55c8aa10fd63bac51389b122ae458c71892e11426286c5178a451c8235d455490cb20a642fc98887f70ffe1fcc3918de31e0635c4558909d20a2374c5198a49209a3b845568f0b2186371c7768dc525f22d3c3f4922f1e0a42bc6df90b318a231148159029204a200478087e71bde3f6c7b391a9222e35dc3ef80431d6a1f8c3f3811d0ffa39ec974810523663a3c7678c75035e34540a6814f22d63ef4872833b1c0535de5c087f318621fdc82191a31aee42ac9558fb8a50b37bc025833f020a3cda955ce210e8630aa69bc7fd0fd217e485387ff0faa41643f387e31bde34dc95592850fea400c08287f11de21dcc400886b0fee3d5c3808d2301524bec63987f3067e43a48db928724521f940d78849009642440758c8119363eca6e4cec31eb14a1682c87e7214e1ffc95587e31bc218743f252ab848a08c43f286070fd534de75787e320b21f9c3fe87e90bf2429c3ff87d50fee169c3f282451bc234dc3b98ef11eba1fc475a8e8e9a6f1fdc2d38eaf0fc641643f387e5048a369c3ef8def023a382c85387ff265247e46f08a5518621ff43f485f90faa40ac6288c451542200481490250a9e182c32389b10fd62b8c58991570382070c77587f517ea400c082886b1e021fc45aa8d231de23d5c7408cd71a0246e47108e1f200e43cc84ac2192129387e8b18e3125c225f404a8ce312ca2cfc70f5095900243cc93e820b24aa445c849904099af169c3f282451d5e442488e9105042a1fcc6f290f30d12193c77390d4a14f429c3fb526d9f1e18948418f75198602440a9926d19ae02b266cccd9212a054c7965045a08a181c3f550a78ffa41643f390a70bf21fa469b81b90fd6181c955532f8e521a2499752ab8ffa4aac3fa849b250a123c40090590fce34dc2a78c31205631146f787e30682429c2ff81050bf21fa40dc87eb1b9211a46298ecd037a0fe48e090150fe21c049228f8316262a847828abb15c242bc8668a271b56394c5198fb716aa092c3f28a551e0635c4558909d20a243047768e191f8a3ef43ef87fd0fe21c04955912d0bf21fa40dc87eb1f5243742ff824b0fc643cc7c287f30d124384327917b0f72320c6c38d2b0166493c32091430992024c2c8905a9f8b36ac7298a3312fa481c7148def20e202bc7e28bf50122434c3ef8e1d1b6e38cc8e392e1136243cc7c28a1b1c5e33bc5c08a2f1d824c126e4c7e7049639f430387e49a6f1ff485385ff0bf21fa482c87e7049637bc3f187f5020a40543f88701091e20041a092ab22aa382c92283f9024a04747c187df0fca4a5469b86070fd54a5605780b320e2054c94a4d379bde0244869928d1b6e471a942ca270fc61ff485385f90fd236ac7298a331f6e17fc4be92071c521fd40828abb202a1fc43808b55091e2004618849b16260d04955902b20b21f9c1258c4515423c146f78eaf0b4e3cc43f28a550fe62e0408e8de123f23fc46d38f030d12382c8408f8308d20fe457087df1ae206f48bd8c53238242bc55890711d9a433484e80af17ea414404890d321824a1470e8db71dda38cc74b91c71c324b8469b89b121e6286c6e48cef145e3c34982cb6b149642dc8269304a14f1ff480a87f10e021fd4247880120b21f9c12592ab0fc637bc85386b51f3241fc6ff91550fd206e46f087eb0c0e1f92853c7fd202a1fc438087f5091e20041a0849b20b21f9c12592ab0fc637bc0828d5b1f52429c7c3864d1e6e379469981b90fd6181c3f2811d1bc247e47c28fbd20f63bc469183f90fe61f7c8dd90d30d1243843278c831b6e1ee474b8d351a8248ca699c7f509361ff4955848f100241643f38def0fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ecc3f4862d2392494c80887730df21bf43598da11a5235247ed8d6d22713ece3f387f5093601c43f19067a50a1ffa6bfcaa91afd35b66b68fc2a3ab2d8c9088b56a39b45dc081864c99831fdc3fa8105067e03ac06382151d9642448db927ca4b7012c92d4d8f90021dcc6c7913a9a2b1f9c1228d14a55743747d491a69e573cac6d092ab1c4138fe92292370fce09143f1811d1cf53f661618fd8a503378c7818d711562427482890c11dda2d3c5a58b6516f24a046f8cdf11c7d49c68608eec9a531e6c3cc8d289fcb225c96f4d7fa19635fa850c0db22094a0e5ad9282a407480c3ef4d4f8fbe1f946e584db1a9d47262fd933323923d72694cfc31a92368270bc07d024a385a6a7cd4f228d3fee7fd8d29214141660e89058a46f1f9491b861d0ffd48de91b849b0fe947de04891f6997f32fc0158fe500ce49c2902c07321a548de3f29333111648da6fbc5a70fed389e7138df7240a2de265fccbf198201cc8e64e1784623f728ecd1d91b3a258c28c8964a46f1f9491b861d0ffd48de91b84970fe948de91b8f1b0fca1ff430e87ff0c0e1fac30a8e1723aa17fc8338fd51f66397c3f18f430c9a37743168fa925de1fa49208f471fba0fdc1fc8f9b00fa3dd43ef8f971b7a45727a1c7e50c0e185491b861b1f66385c3fb861d0ffe47548338fd50c763d0c03887eb22ee1fd41a09035091e3c6c3fe85ff1faa41f47ee8d8121ba382a6c0c7fd0ee631dc89887f122ee469c29085091d663604797913b1d3a344c97e91849e871fac78d87e9037249aa91bd06700e248da898c7fd0d6a44c291bd2370fca1ff430e87ff23aa17fc7a1864d0fea0d048bb87e31c2e3ecc72f87f70c0e1fac30a861b20ce3f5493f8de5228e3f048228d4721ba35348aa8da10dfa4c3a6a3c7fd0ee63e948d38d470a42368437e8dfea08b1ff42ff864d1faa429c0dc90451c164914987812524a61bf429890f91b4148de8338071246d420e3f490232106347c8ef52378fca1ff430386150c361fac3f187e920ce06e48ea85ff1e8619348bb861d0ffe1fd43fb8fd522aa41f492283f91f3248dc3f84f438fc61fdc3f2861d0ffe181c30a8e1723aa419c7ea8fb31f1e18b47d48f431bf233140698f4708b649e2662cf8f0fd233143f587fd0bfe1f948aa8e0b248a0fdc1fc845b024a3e6464d8f4720461f7c3f88f7501aa3e5c7b1818509b6451a6fcce1720ce3f547c787e50c2a1f8c7d4862d0c3a1ffc3038f431f66186c03887e90fd6455493f90f307ee0fe422d8de51f36408c8a38df91ee9419e3f286150fcd47568ea87e50c3a1ffc24b87f49bf306147cb51d58fca18748ea80710ffa1f943ff824b0c36185430387eb1bf217e43f187e90372419c70583f908ce336408287f499b31fa40dc907d251a434c66c4df98fca181c3f586150c3647543ff824b00e21ff470b8df90fd218b4326917720fa1f8c3fa83411ab640143fb927f206a11943f88ecb22aa4cbc05790dd0fe64a8415792cc9bf31f9430387eb0c2a1ffc8ea8e1720ce11943f18df91ab61fd28eac7e50c2a1f9a7d9c7e51f6618748ea4ef58c5a3bd43f451d58ffe125c3fa52798fd21f9c1258f8f1f52464c8ca927923aa049c8ef4fb38fca18747d987fd0bfe395c70b87e50ffe3f5494a87e90c5a1dcc3268d850fea0d043fb8ec50e4249149878eb30e8e14846a48f70a52b1f8c3f28e171f664a5430387eb0c2a1ff42ff8fd50ffe395c0dc91ef0c9a37743168cc50fea0d043fb87290fe63fbc96d907720e21ad41fc845b0fe2326c7a382c31eea47140a890e901a6382a662c7eb198a331c726845b257d4b6e3f581b920ee49141fc92db1986326a83bc7eb1f2241dc0a88f75193547be3f187e51f664a5430387eb0c361ff42ff8fd50ffe395c8bb8d850fea0d043fb8ec5248a0fe47cc87f100e241f491b52958fca18543f34fb38fca18747d9526d9bca152c7e34fb38ffe3ecc24b87f49deb103c0a28ef49b17402c3f54fb39f6601c43ff824b1cae385c3f287fd0fea04143fb87290fe6362c3f18df9200a1fc43808d5b0bf21fa49369067037249141fc926b252a024430d91eea4db1f9430387ea9ab71ff43ff87f700e2041480287f10e020d0412586071ab63e1c3f581b921e61fa410c930f1d89362e30a87e49bf318b46fc4d899b12362c7a04df98fd201c412586251f521fac6fc926b07f2116c9364fb38fca18543f34c9b8fd608ec7c78d9b2326420a943c35b1e69385e40087e50fea123c30e87fea37346e46d88f209aff1fac5708d7f20a6385a955d1cb215545ae61491b908fa46a27eccfd921d1345608e8e7a9aef378c7818d7115623c1484e90b9219a394c8b18e3125c2286c51a8a49209a3b845568f0b2186371497c8b4f216628bc5228e411aea2aa48659053217e4c445a590ab16ca4c4c863904920aa38e47608e2f1bb2258c4b285150a2e3aa2862c7990e323f6a875d0eb22014cce99987f6a09f1f9c09883f71df137863f3922508ce3ef2878d0f3104243c2911d2230fcd412e63a8802a0cf08c483352498fca091475792492095339e6738ced21e54a463f382451df148068bb88970c993f463f3824523f141660f89220a5933ad497492c8a14f429c82c84970fe941663ff861d0fea1ffc3058def0fc6416494287eb0a9e429c7e8920110024a4424e87f70a5a) (q (ReplayFast.packedGroup 6 0x477298bcb810fe64c2c91b90d70fc63454917846918a61f9c038811d1dee31143fe83f908ce3ecc5898ff115c22a847828a271b56394c5198fb7240e25f43f5931725c2286c5178a4b1c8e35c4558909f219a091470581bd21ba1fdc71f9333205618243038897136237848788a55209a3b8455690bb20a243047768f6125923abc8d6863f210241c469192a100561fd45fa809103ee3c1c6778b552382387455d927716d638647178f0b1d8242da964d2370fce091486b80710fee1f8c68a922f26163fc43f586091bc23d847d98b1315c22a845138dab1ca628cc7db920712fa4c5c9708a1b145e292c7238d711562181c52a904d1dc22ab485d905121823bb44d8811d1c163bdc3fe92c908d2314c62283f9209e3c1484f90cd037a4ccc815930f15763c2c8618dc525f22d3c85987f517ea123c80191c121c249dc3f887310d1237dc6418e6323e229146ea8e411c5e35d47608d7e9ec3200424787f4a61704143fa4df78dfa1c7c832522f8fce01c491b87e31fe21fac30587fe9a0f341c3f350d7a1ae1ffc91784970fe948be3fb922f1d5e48dc3f38e3f1bee1fa498585f726661ff47cc87730fe23d7475a8e8ea34f1ffc1fb83cf1d8948be6fb87e9261618b486b87ff0fee17dc7d98e3f0fce48dc99990a70c9a3e1c8bb87f5091e125c1a087fd1f3248bc9298fbd0ee61acc3f890710a6214847ae91a71a921be437e8da11e5e3d846c48d8f1f963a743f58d1321d236749368daf1a7a020477e827f1d054c2e86b87ff1002123c3fa50d7a46e435c2348d150fc5435e86b860b0fd5435e86b8645261648dc3f382450fee435c3f1811d241e4ac43fa8eaf245216b42d38df70fd2347431685f71c7e4ccc853862100e204142948d151b4e3a447bf8dc924b6109c1f787df0fe243746f287f3226e1ac4344864f2062499c80891851d0634b48de84a51a761bfc82d9144a617435c32292370fce09143fb90d70fc6047490792b10fea3abc91485a71a3a37dc3f485f71c7e4ccc853860b0a6e18843f58071020a369c7488dc924b61f7c3f88de50fe61a24808864f1f861b3c86a52b18fc6169c757802d256244cc77f87df00864baa907d0d71d5e48dc3f387f71bee1fa468e85f71c7e4ccc3fe8f990ee61fc47ae8eb51d1d47d63f88b5723ea483a86bcfb31bee1fa468e862d0bee4ccc32687f51c7e435c8bb860b0fd63e1c3fb92370fce091485387e3023a4a4403885231a2a4c2c7bf842707de1fcc86e81c3257240c49338d2919c64bec7f186ff0f7246f47978fdb1dc634fc8f68f6e99c71f8c43387f11d2200ac8d981af036a4cc463a8ce3011644fc1b882c1256534a6803928ca5231f9c08e808107e24a4286bd1770fd218b43fb85f70ffa494c3b990710d6614847ae90d71a921be47978da11a521c648628f411ea2459268ec8011a3a38c430587ea9a3b123c3fa4e31900238c424987f49c6318843fa8e310fee169c757880110d637dc3f485f7266638fc7cc87f1246e1f9c3f1811d048a01c40828e8f230646cc7bf92231b923ad41d783b322fa31d40e18039007e3d7486d844f1d763a0468e911704ce0994105880321e20b046d68ce3200d38c67188535266637dc3f48e3120e21ff440087f510d617dc3fb8e3f1f321fc491b87e70fc604741228ddd00e204142948d150056488c8f191b31efe1fcc86e81c323d63b547ae90e120ca3a0492a8f5124fa3f6c8038f6719c6445c89f83b321253b5675a8ed5224938c66fb87e90bee4ccc3fb8e3f1f321fc43f392371eaa3ad47188eaf1d1d38c631093331bee1fa43f187fd0bee1fdc71f8f990fea3acc7aa8eb517ea1bf440087f1205640a46288c45204a48dc3f382451c6245dc03883190a464ba468a91b326623dfc86e8ed5237a18ec8944ed587fa34147998ed506e2338c88051e3848a012c19f91e319863f62718cfb316262a8491b8eeb1bc6289c8ab9163136238c49708dd3146629247238d7115623c146fb8ab9213a42e48668f0116ae1fc43f18c310fee1fa42fb87e7048a4ccc853864d1bba188c31586290bbe177430e8ae30a6e284c52a905100e2041418c923f1d1e345450d904d2182496c8729331016a06bc5178ee11dda1fcc5c084c5098e31d45228aad1c323aa47208f0b1aea430c5548dc521964be482990bf26224bd49408e211c5e30ac614916b1e423fec1f18d0523e23a8c1b88f32a0231ffc3cd91529bef37dc3f387e300e2404284cc7eb213244dc8c68eb91ce23cec06b9118a02348dc3f3811d048a3fc477287eb0c161ffa833cbe71b5e2fa28a9c6cb1fb534967738fda9f431acc7564df79bee1f8c3f387ff00e24a126fbcdf71002123c3fa4df78fce01c46fb4cf5a05e33d47394df79bee1ff42ff8e3f246e1f9c12293330fc604748fc8e0b1f521fd43fb8f990fe200ac8d98d3703ea3e84910853525bd37de3fe85ff266638fc3fa87f71f321fc41ba836d01fa04241a09177246e1f9c122904f1f661f8c08e8ff123f2382c3f5846507f2116c7d481bd24024b7c6fb9183205e44248828ebb02fe349406a8f7b1b5a454c1458d9a9f6738fc3f3933304ea1fd424a849d10021ff43fb8fb300e2419c3f485f924a61dcc8388f5d23934ba405450678fce01c43fa849b20ce1f8a7d9c2750fce4ccc3fa849b0ffe48b43fb849d0ffa12544008e3f0bfe) (ReplayFast.packedGroup 6 0x144c6db8d64a2f31fd47d9880119923fd48bc511d8fd23abc3f2811d00e2447488287f31bca3f9c32790951be643546b78cd70f0a3a5c3f586231d0932ae3fa8fb321221c8c8478cab03121fcc19f82bf193203aa8c5c7e700e21ffc2fc92850fd138363058e0ca46748cc8c54e0d8fd6188410c90f2a2eb1ffc30e9175020a1fd28bac7e70fca1f8c08e924522ea38343ff87f70fa639e47cc87f11a0248649108cc1010201b40eb8e030802459c99691dd22d2347c68d8e6d0fd54cb699692390fd1330666092190fce1f943f1811d248a45d470687ff0fee1f4c73c8f990fe2340472b8e0b1cee1fcc6548cb322be44cc01187df1f423eb472a87ea99671acc72a8fad0fd532a63ff87f70fa61fcc84a87e71c1643747cc87f124421f8c72b87f51f66495416082cb19523ad437e9133003e008c3ef8fa11c7e200468c8cb31fb63f4c735835f1ef640ec6de8639244d3f6e3ff8ee71fb63ee431c92851b2a489a659c8010fea0b2c1608e571d0233247e98e6b06be3dec81d88030fd2346c6598e9a9a3334648904ca98fea1ffc3fb87d31f321fc416582c124aa425465487e71cae3ecc7aa8f5d228a1acc7408e3f1002424c6648fd31cd643cc1af8f7b20761fa468d8e9b0416418a664c7ff1dce0d9c7ed8f67222939de3fa8fb3067e0b0c918804b1cee03ac6fe8cc9263d33066608e789b771ffc6dd9152a43339e47578cc0a2d3182c3ff4e798fc61ffc3fb87d30fea041492291751c1a1f9c0388d011cae3ecc80187f11de21c047ab91111a7239e475790410fbe45a43f990950c9e3a043f387e5023a382c30592850fd61fa49118dc90ee6379486a8ee721e608641059218a2d31f943fa862124b538363ff87e70bf21f8c3f480712509395630587fe9f5b3ecc3f381c31c7e3eb2831d0630fd53eb67d688009c7f38fc80892470fd5418e30587fea47317ec3fa8fb3058648e47d690631ca931d694287fea2eb1fd408287e700e245d43ff87f70fa649147d987e319823abc2d385ff0fca3e6408e87f11c16488488491b31d1e324c6878c7503ea32a475a83b322be45f486d87e91c1a3d7465385291d72073c74087731d3644548b48ca1241133063ff87f70fa649142ff8f990fe2330430e87e499831ffc3fb87d31f661fd418c810524621fcc84a87230fc600ac3f38071236617fc08e8e0b192633043f4860b0a221fac95591e710024c6c965925505820b2c8328eb51d9e3a3c656904a99831f8c94287fea2eb1fd408287e700e21ffc3fb87d3248a3ecc3f190030fe21c048ba87e9239e4c8483888011cf234e43ef90790fca0474705920d19821fcc6e38723212a335c30587ea99831f9c03887f70fa644740258cc10c161faa8bac7e70fc601c494287fe9be337c45bb91749c9f393c999902a9f6f29247db4dd39436374a8bad1751c95440e77c8e5d22063c6c8564fa59e5e364c6a68fa4a15b42b430d861d0fd643cc10c8ec8a19f337c6729292a15b42b43f24d119a22446a856c889228d457626d915d228d48be400922f24314a3e3f387e90496341a78bc7e51fca3c5a929d24507d6494a6f9c0211be542863f387e5048a04748508fd09b87370c9474fe3a1263f8a736d0231cda44626e6ce71212136661288d98a01f18748074e4b9c9637345fc90ad219e373c724500f8fca1f9c118900f025e4872852d23f0a4e023c05950d7a44a1f7a917c4171b3d3ece3f39333246e3ecc3fb922f21ae09143f487f300e242941e9911d0fea125c24787fd100217e43169234a14b1f9c0389237048a1ffc86b87f300961fd419f81050c423cda6e6cdcd2149392672492649f6f3edc7234de39bc63c0a760cfb71e05374e6e98a349c6f374c5194e539ca628ca717ce2f1c6d411e8238ec09c97392c96e4e479c8e35c2781cf031ae139167228ee0a09b41347704e339c664b82707ce0f0fc134a669487e09d7f169c75f4da79b4e1f9298dc08b26353eb67d687f4a5df3f54977529fa53e1ffa645c8551915321e92a8c869bef37dc3fb525ba4b61f827eecfdd0fcd4b6696c87fea5974b2c3fa4ea789e63a9a972d2e50ffd4c2e77386daa3bb395c1ec5317a4aa0b3a7d0c4fb1f4138fe30587fe9e2b3c543f450f1a1e21f82942c619250945c68b887fea0db41b43ff511f84ce447a75ed2451d79490e99992429f0b3e143f050d7a45e1fa43f390d700e238fc91b93330fc6047498b8ef723b94c5e3f390d700e21fdc98b87e3246e091408e8e0b1a2a169c52a8aa1266640ac3ff8c510fea400c5aa909526161ff462392910852124c30587eb15c6387a84ac6210ffd4c2e3ff930b0c161faa985d2370fce091486b80710fea4c2c92d922f0fd24ccc3fb93170fc6400c3f88e3f1a2a10ac990880110d617e47788e811eae3abc2d38da70fbe193c34487ff0e46047470592231b92335c6f28d0121aa3b9c84a90f0a62f1f9c0389237048a4c5c3fe87e3023a3b943ff8621246e1f9c12290d700e24c5c3fe87e3023a3b943ff87f50926182c57187eb26664c2c8f28d15085231445aa8e0b2522311c550902b1c3e187452a5317a45e1fa486b8e3f0fce48dc99987e31a2a10ac98b91dd8fea400c24787f12642200298bc7e321ae1f9c99987ff0fea400c6e387f0a61704143fa522f8fce01c491b87e31fe21fac917930b262e18247c24ecb9d96))) (q (q (ReplayFast.packedGroup 6 0x400c3f88cd91e721fda66cc7e722ea1fd46398ecb0682092c2fc81dd07f2186c3038cd90fd531ce8ba87e7049631cc73d4fdd8c9a18749778ec8a5a71fd43f3835306b6376a639c7e700e21fd40828c730fce45d476587f50682092c3fb87e707d60fe49228f390fe24b4c40092530fd23f7430387eaa5a74c243f38e0b0386181c3f54f398fb23ce2639c7e722ea3b2c12585f90fd2341c30387ea9d971fd40828ecaa39f4bbc96f4ecb8fc61f9c8ba824b1d961f9408e8e7a9d971f9c3f28ecb023a1f8a765c7e30fea3b2c8ba83411f6643b48e78c7325a6456c18c87f0a5a71f9c8ba92d320fd31ce7d987f522ea0d047658dfd1bbe31cc3f287e7049617fc2fc90030fd201c493587f12036456c8408ceb23223e4a8e7c7e31d5e3ecc3fa917506823b2c87687f7239e456c18c87f0a39f1f643f3917507d649147d987f506823b2c6fe8ddf18e61f94125907f239e17fc3f4900300e21fc480d92c125e13b2e96987e522ea1f9c1258ecb0fc6047473d4c818fca00e48838c8121cd3b2e3fa81051d953fce7f987e29d971f943f38ecb0bfe457c3f18d3703663a3c86b4f178fce0fe41258f170322062c22f8f8d1fca3f3278bc7f506821f9c1258fb322e23e4c3f58d851fc934de3f387e50fea45d476585ff0fc60fac9228eb31d02457c1fc83f718e60d041258fb30fee3e643f882c31fa61fcc69b806d03ae3f2472788010fd23c5c7c98c8907963e5c7968c9120323abc0c88fcb0f7a3e1c87a4f178fd21f9c3f287e3023a17fc8af91750496361478b928f0fd534de8ba85ff0fce0fac9228f990fe2457c83f87e722ea092c3f1811d1c161fd41a092e9236634dc6498e4f0fd13b2e76587e70fea1f8c8018ea10fed3b2e3f3807122ea0fac1fc924524aa31cc3f2824b0fea473c3f487e31fe2047480187eb1c161fc40de8ecb21023abc67887f6a1031f943f1811d00e23cc484090890fe533c63fa83410fce092c7d991b11f2633c430490f299cf382c8798ce7204131ce3fa810518e53bde10b910898e73ecc3fa9175068231cc6fe8ddf0fce1f8c77b90030fca04741258cf5244a3e8c8fc87df1f92376c4008db719d611ec1e987f31f42491c30587ea99eb3ecc3fa9175068231cc6fe8ddf0fce1f8c77b90030bfe1f943ea846d07ee182c3f58cf50fd2393c03681c31efd33d63f587e70fca1f8c08e917504961fd47f88cf51bb606d41a68c969def1f948ba87f122b61f9c3f1811d0faa092c77b907f1cf53bde3f387e30bf21fa4038928498e71f8c3fa810518e5393e1fc92531c9d31ce7d98c730fea45d41a08fd30fca0b0c3f9885d05960b043ea860b0fd63bdc2ff87e71f7a3abc64b907b1d6a3a3a83dc7e91f661fd48ba83411fa61f943fb85ff0fce04743ea824b20fe41ec9128fa31bde02047e487df1d7e4aac7568daf24ad325e3f387e5023a1fac8ba824b1f223fa483f4fbd9f6631cc3fa917506823f4c3f287f705861fcc39182cb05821f5430587eb1dee1f9c08e9255049618848328fbd0fbe3e847f487e9192e02047e488010ee618b46d787b11d553fa63fa91750fca1fdc3f3811d0fd6092c7c8846d07f2118c8458fe904be0d441ac8e1298e71fc43ea860b0fd63bdc2ff87e50fce45d412587f70e0241fc6394ef78fce1f9408e917504961fd480180711a0e1fc477b8efb0fd2473c38087f6a1af45d43f38f310fe617fc3f287f121ae1fda64bc7e71c163be487983f924a6325c727d30910013c1e3fa83410fce092c7e48f0725aa406a86bc7e722ea092c380918720fe435a8bacfd522e949de93b8e4e9d9b3b347275029a052393a712ce251c9d495e3ea862d0ee6495a7f9d03b1fe538ee326860b0c4238ec3f5511f8a4a372a90ac79d0c4a3aaa823d049208e4852672c33f009603aa72dc7f30da63a62657c7e50c42496a75fc7e523063abc3f3806d01021fd47d988011f923fd47e98d9b01ba441c75f8217195e05e4104801f1006396c672911e98e71f9c63980711df145d68ba861d0ffd45d68ba87e51a2a1f8a8bad175020a1fd28bac7ff0fce45d4639861d0fc931ce08e87e2a2eb1ffc30e917500e21f9a8bac7ff22ea108c2188c730fee1f8c84785ff0faa10bc3f383f1248a1fd47d98e0b236e43b463c8ee7067e475c3f98621250a1fac3f481c31a523a4c9308cdb1dbe200471f8fa10d661f7c3cb87011ff946de70587ff22ea108c2188c730fee1f8c84787d5085e1f9c1f883ef248a1fd47d991b70fe642546e391371d76476c8bc8cc924c5476e86e85ff0ffe1f5471f8fa923b63e8484687de9d773aec8904dc78ffe1f543fb924522ea108c2188c730fc6423c8db87f324aa1f9c70590dd0fca17fc21783f107de3abc6fb8dc720ca3ed43f8878318ea182c3f5922303863b0c71f8fa90e5a3e849138dfb0fbd3b0e400909322f146de3f287d50fea0cfc02591b701d63abc761860b0fd5423e3f285ff0faa49143fa8fb30fce1c8c84790910fe606d40c4833f246218846658f650fe23cdc87a86b50e02075c7e48c9f19da32043cb88011bb6182c3b992ad0fd531ce3fa810522ea1f8c83787df0fce400c3f8843100e202a401280af18e61ffc3ea842f07e20fbc21192451f661fdc3808d3920f21f9408e8e0b241a4374749918b19564444757913703ea1fa488e8d1922f23ea49558fbb0ee6) (ReplayFast.packedGroup 6 0x4b4c90a88009e2f1fd40828f169d731f8c3f387e5023a473c75c902e9e2f45d478b845f08c61f9c12587f519b23e143fb8e7507f20fdc3c0907106823ecc7b2929f1f2a40d471686070c361fac2228fd706b644e281ac7f519b23e1444f87f10f0e3ecc83891750682169c3f3824b1eca1f8c8018d850f121fa4303861b0fd640d42248d991fae46ac66f8da29f2b1f9c8ba87f519b23e1444f87f10fc6400c1258f171b0a1e1c3c48eb50fca04748e78e8e9e2f1f9c8ba83f907ee3e143fb87e30dfa1be466c889f0fe21e1c3c487f520e20d041258fb31e2e169c7ca923122ee042c900861d0c9a3e4c7c78c95210618b44008fb51f4e36c487f911b1b421cbc7e550838fd61fa40dc9082a4631fd48ba83411f661f9c12587f71e2e3e542d383f919b23e1444f87f10fc6400c37e86f90f021e1c3c4907121da48c492a8fcb0fe63ebc88f90690c0e186c3f59035261220047b8862d0e5a3e940dc8e170fbe457484d8d931a9a408c2f785211b313e967d28c77228d41a688f8fb30fea33648388f85113e1fc491887f30f0e1fdc78b85a722ea0d043f3824b1f2a43b47e592551eca0fe43f190030dfa1e043c4906919ce37bc03e8fc90fbe20046688f710c5a3fda673c7e70fee1fd47d991750682169c1258ce71f26065c30d8f36a0d31f9c7c287e3023a447c78b917507ee336444f87f120d2495c8ba87e7023a1fd466c90711f660d047b28f071f0a1e049698787100218b47158eaaa23f1fd48ba83410fce092c78b8fb319b241c47c2889f0fe248c43f987870fee169c7ca90ed1f9649541fc83f70fc6400c37e87890fd2447c303861b0c3a1fac81a8f930372385c98490830fbe20046cc8cd11ee214c42958d4ea23f1f9c7c287e30fd21fd466c8fb322ea0d0478b83f7113e1fc4125811d0c3a3e4c92bc3cb032640ba834d1750fce3e143fb87e30fea33648388fb306823d9408e8f071002092c78b85a707f20fdc44f87f10f0e1e246738f93079641a278bc7f5020a3c5a7dac7f70fea20047d390ff2236495416190930fe632247da4f178fce3e143f28cd9113e1fc475a8f171d5e3a3a78bcf1724ad3fde7fb911f1a913c5e03887e6a4af1f948ba8fb30fea0d043f3824b24ae3e4c1e587f719b241c47c2889f0fe248c43f98c8921da49543f1811d07ee400c37e87810f0e1e2478b880122ca41a43f4862d18ee3fdc6a485210a3a14943268dcb00463742834c7e70fc604748178e0b20d206447d48f871e6d3c5e7c287e30fce45d43f28fb30fea0d0492b8cd920e2227c3f88f6520061e1c3c48eb5069e0d5c78b8e8ea4af1fdc7d987f522ea0d043f3824b19b241c47c2889f0fe248c43f98c8921da0b2c7b28cb724aa1f941fc87e320061acc37e87810f0e1e246738fc925a6200490a8fe924ae4592673c7f71f661fd48ba83410fce092c66c90711f0a227c3f892310fe6322487692551eca1f8c08e90030d661bf43c087870f12339c4008daf22ca48543f58ff124af1fa492b862d1a91339e3fa8cd920e23ecc8ba83411eca1f9c12583570c42339a7c2c7e700e23e143fb91750fce092c2d387e50fc604747658ef8a4931f8c68a87e49d971fd408287f71f0a18fc3f3917507d649141fc83f70fc6169c3f2811d1d5e092c7658e7508be492488287df007e00e479887eb1fe211148cc87e89e631fdc2d387e30fce45d41258eaf0fca047475c8e750fea33648388fb306823d948768cb71e621fcc31f8e6b230e40bc3f4919906be40ec8c14ecb8fea33648388fb322ea0d047b287e71f0a1fdc2d387e30fb218fc1f592451eba0fe43f2811d04963b2c3f58ff10fd21dcc4008fa70386382a765c7f71f661fd48ba83410fce169c3f18cd920e23d941fc83f70fca39ac35a87f11d961fa43b9880125aa1f9c1fc811d0fea0d04125860919cd3b2e3fa8fb322ea0d043f387e30fca0474757824b205e0f2c3058f929cd733648388fb322ea1f9c12586091c1d3e163fa81051f0948b63e793209f0b3e143fa8cd920e245d41a08fb321da49543f387f70fb248b48324f858fce01c43f187f519b241c47d9917506823d9487687e704963e143f2861b0c0e3cdc8798e6b0fd632147658445043a402c1098219100249141fc83eb1fc21f3c9378ed89d971fd466c907122ea0d047d990ed0fce092c7654f858fea33648388fb322ea0d0487687e7049604747c287e90bf2494c97792550fea1fdc3ec91b120ca3e1c32687b51b0a4ab476d52538fea3364838917506823ecc87687e704963b2a956c3f91c1d3b2e92a87f70fb246c483287b51f253e163f3811d0fea3364838917506823ecc87692551eca092c7f88ef91e0e382c3f583f910023ea430487cf1f0a383c3f988830c9a1fdc8328d85191133663f187f5020a33643f38ecb0fea45d41a0824b1f66187430d86071d921fac038900a99b31fd40828cd898e7200420a83572229336666c87d90fed3366765888b248a1f9c8ba83eb19b217fc7598e8104963b2c63981dd07f2046409387f506823ecc95692531002187430d860721e61fac7cd80bf22e211141ab8e4f1cae44547f187f0a55b49143f3917507d633642ff8eb31d02092c7658c7303ba04943ef81d307f21fd41a08fb30c36181c79b90f31cd61fac05c8f9b1bfa321495682bf05823fe43fb4cd98fce45d41f592450fea)) (q (ReplayFast.packedGroup 6 0x123c8b882611e3e3b4c9728e5707a639346a187f3245e367c82084170fe23994945917d1f9e4c2465c83df05963f2c6698eaf19023fca717c7d91b7e1ffc8138dbd07963d1476387df233a41ca953c689254d3ece6c28fb29c9b1fac0e48e4c9b7f186481351078096441a71bc0d7016936366c687e29c673c1457190af0fd6455c8b18dd91c6638dc7608ab1213a41446df92711c3238bc5178a4b209a2ab478590c323fa48446f551d99ca63b04558909d20a249c478290b9219a29248268aad1e16430c8fe8b4f2166458c7fd8e33143628bc52290a31552432c8298cb1169642ac5b293132346431c8ec90469d132f9c5f486e10dc63a227b3c619204d441e11a9106a3e736c47975107a20e47ca737d2eb2265441e039834524fd487e3f282350096487c8d091069eb3345c8d051f3a3e63e6c0338f58a207057c05450ef891e421c40087f31e5e41027b6ceb524aa4192883c7e5046a441a8ffcbe7234a2fa28b6d16d0d7946768ce87fca0831a2482052ff846a00e406180ea994b3d948768cb7194a200a883c04b220e4bfc8824d518d12372c6a891fea46f0414853923724b23db487551f7a3ee1fa292cd0f51e6a496287ac333018e43d2744ce890fd14bae9758e04a2eb3abc83251119d5e444298ed31d0fc546ae83a91ab1ec9409e7ea87e700e2409a975c15925d53ece716864ca04f1fd408287e3204e3ecc8ba87f50ffe0d0476d8e570fee43bc8fc87df0fca169c88150278fc645d477c87e7023a18743f251758fc61f9c8ba87fd07d6409c3ff87f70fae39bc3f2811d1c163d9c84882170c161faa7b3c7ff1ece49146928e0ca04f409c68387d70fed3d263fe87f5060a3d2466e8f64a04f45d43fe87e70ffe0fac8134d079a0e409c68a861d0fc934563f18d071a29409e3fa8fb3204d341e3fa81050fce01c468387eb0fee1f9c8ba87fd07d61ffc92487e31d5e169c3f29329023a16b42d283f1248a1fd47d98e0b1fe2070c3f49003256217dc32386450c72188471d8caf1a5237243ef87f31b6a330c1828de523a643cc8da8f6522c2082c064930319ba40449628f4920861fc475a864f228a46047008e831f021ac480484a1094a36a28e9c7f30ffe1f9c3f1932922ea1ff477391d321aa193c3f883b51d1d400e3f391750ffa1f9408e8e0b03860fac3ff93290fea400c83790950fe21f7c773833f23a63a643f98dc90c9e45fa683c7e722ea1ff41f5860b0ffd49263f391750ffa0fac73787f5020a49243f150958fce45d43fe83eb07e21fd47d98071063602bc7b28c91212a43ca924d1750ffa1f9c1f892490fd61fdc3f28d071bfa0fac3ff862100e24a326fec7e7023a45d43fe83eb0ffe0fbc3fa8fb31bfa0c1492a8f651b9a33747a44d079a0e1fdc3f292490fd634e42fb92850fce04748ba87fd07d61ffc1f792450fea3ecc7738333067e1fcc31087231efe075c86e81c31e9e401c73091d3036618f492e8dcd04ee3724807880125e636ec6f287df2062435432b8fc29eff1fd419987eb0fce04748ba87fd07d61ffc1f78fb31efe01b406c8ddb1cc2474c88c8dcd242e39c27a7c7e722ea1ff41f587ff0fea1fdc19f87f30e460ccc3f28d390bee3ecc86e81c3200e398492e88010c5a19347a791d3a2ea1ff43fa83331cc2401c7d9925523a631e43f88cdd25893d3e3fb87e722ea1ff41f587ff0fca04741f78fb31b9a4bcc2919030a4bb1fd492e8f4f18fd34e63f3811d22ea1ff41f587ff07e20fbc3fa8fb3200641bc038831b0fe21f7c05780a91a7248347498025003a3734655922b1f36401c9468ce51cb549263f391750ffa0fac30587fea50b1f943f391750ffa0fac3ff9285249218843f391750ffa3ecc3fa83ef07e21f943f581b923d24b143f88ff1023a0fac3ff87f71cce37347e38f489b9b31fc1d68dcc9f8f1f9c3f581b90fca45d43fe83f107de1fd4182842d1f363f1c84c8189223149263f391750ffa0fac30587fe9a0f1f8c8ba87e70ffa0fac3f287e9023a1ffc3058d070fd547a63f5840f082239c48f452858fce45d43fe83eb0ffe1fd47d983330c164a143f5806d03ae376c06c8e61082244647a4817b02ea47ea8bac7f5020a45d492492b51c5a1f9c12587f519b23e143fb8e751e2e1e0483883411f663d947e48fd10c0e186c6c54fd19f0a1fdc3f18f1722ea33643c092491cea4ad471687f520e23ecc1a08f651f923f443f24fc98fea1f9c7e492d322714ad63f3917504961fd466c8f85113e1fc43fb87e3200649246c28f170f0e1e243f492b51d5e169c3f28eb91fd20f3c85052b58fce3e143f187e922ea092c3fa8cd9113e1fc480192491b0a3c5c3c38789256a042c900864d0fd63e3c8c99195261a06e48ef92bea56b1f9c8ba824b1f0a1fdc3f18f170fd243bc3ef92491cea33643c087870fea41c41a08fb31eca33ac7f492b5239e440c0408fc925a640d49868eaaa39f3fa43f38f850fc645d412587f519b2227c3f890032492361478b87870f120d047d9811d191e3f448e78fdd20b209da7f4c7e722ea092c3fa8cd91f0a227c3f887e3200649246c28f170f0e1e241a08fb30fca3ae47f483cf1db5492678b8fb30fea45d41a087e704963b2430e8f1724913fa63fa8cd91f0a227c3f8907122ea0d047d990ed05963d9465b87e70fc63c5c3c087870fca3fa408e8fd11e0e) (ReplayFast.packedGroup 6 0x36fc3ff8449265600ac01293251cea04148138f1b18fa422c88490871f1e085c0b887f3238a40dc8c38f35015d31f64008f1b0aee15fc8849137220a3cbc63e813f234a3ec2921d0270bfa0c6c18c87f11eae1fda94ec7e9240e2aec52a87e51f9e20047ea91010fea04145fa8b131b7e314c3ff9027253a490c72b83cf07a60f2c3fb87f30fc636ac7cb8ceb214e125c62292770c0a1fac775861713623dac3ef8d69262e1c048c8904122ea1cb43988f2f1e3244dc5139073247e00ac844811d1b962d548c386af153e12a44be8db91c654c5e3f8802b266133ae6df87ff07961fa41e78f9707a61fcc3fb8e570fea0d040828ec91eca43b48b08e7519d632dc9988df3247e0094015802125d21fc498b87df2222193c35482d1226e375c78d81951c2248cc26b92591eee32f466e8213043240ca921d29d0fd2481c55d8a550fca3f3c4008fd5220236fc3ff87f5068204145fa8b1318a6409c76d8ec5214e125c62292770c0a185c3f589b108963bac22487e31b5649fc038806700e63cd454f91c124863abc9958a270056029c3f88b5512fa38ca921d0270c0a2b8c55d8a550fca1fac7758de30c2e26c48ab916325a21fa46d58dd314924134559909d20a249c471a90af219a2ab478590c323fa2d3c85987f52382286c0828dbf0ffe3dac3ef844b0fee125c85392070bfa0d045fa8a27145e29148518aa92196414c6588b4b16ca389c98991f5218e1c0482490551c724bb46ec897d1b0a1ad47cc84cb1b32490c7a685cd1b4a08647bb527f8c0a1fac224844b0fca185c7b5927f21e6496c6f2821d0fe6320c757932b22123c6c7b74c839bca320c3f8802b23664cc499590d31f2e21247794c838fbe1fdc380868921c2320c2bb8f231ede02a294ec7e90fca44043fa8dbf0ffe41c418c87f1253a0f4c1e591910fee1fcc38092c10fc63abc8448f18a53b1fd418383111faa36fc3ff8341020a409c76286050c2e1fac2258e649f9f3f3c94e8eb51b7e1ffc3fa8341020a4b5c780848f1faa409c88085fd17ea2c4c62987e514aa405c9228e5122be10bc67d8a9f20e231147ae8f6521da3fd465b835f24aa3cd48b88e5708be0f4c1e59065228a1fdc61887f317021f8c5138eaf0b4a16b43df91c32052394c8128ec11562468468187eb15c6455c77592ff1492413455690bb20a249c46d387df1ad246e4710861713623cdc642819520763b4c8c18ab9230e25f46bb51a19d6a409c2fe8f5d24aa395c8a287bf1b7e1ffc3f287f70fea0d0408287e90c0a185c79b81951da545c66df87f5204e45c430287eaa02f36fc3ff87f50682123c7ea90171d914a76813861525393f3e30a9026a53b36fc3ff87f50682041496b848f1faa409c3f2929d1eca43b47fa8cb706be3cd468187eb1dae4b9497f83cf0c2e3f3c79b50d1807e06540c890d09a071814813529d9b7e1ffc3fa848f1faa409c88085fd06360c643f890170ffe0d0476492451eae1fda80bcdbf0ffe409c2229016a20336fc3ff87f5068204143fe849706363d948808fd5253a0fa468188010fa21fda94ecec90fee1f44400847f20e9440681391010c2a1f92880c7f5020a36fc3ff83410ffa0c6c24b90ed24aa3d948808eb5253a395c1e583cf07a641943f183ad23f646847a98eaf1e2236fc3ff824d0fc6369c65b831b0682041403983e9259a321c05a8eff25d6328c01c803f203d3d4e6df87ff253a0f4c3f987f5020a0d043fe831b092e43b492a91011d6a395c8328eaf0fee3c4412687e31b4e1f7c1da87f10c9e0f2c8fd8db1228a3d948138f530c0a340c3f58801264e1cc43968f2f1bca41cc86a910f1abe491491e8daf20ea3a0489c4f538ffe0f4c3f987fd076a1fc432783cb23f636c43fb83cf0fea125c18d8f651f1e3d4c7648df520ea46ac3f4847f1a4202144008da30fd53d4e72b8eb5248a108422f8f530afe443a94ed027111e1ff48808dbf0ffe1fd424b8341049a0c6c082929f253a3a7c9178f65204e185430286171a061fac40092e51cca337c3f183ad23f639347be92dea20336fc3ff824d0fea04141a087fd0636125c8768f65196e409c88083cb079e181430b87eb24ea3d241f48e6524b20d4401c8fcf807e06540c8931ca20336fc3ff824d0fea1ff424b831b020a4a7c1a08e9f204e3d2479a86050fd6185c880522f8c9248bc3fa81051b7e1ffc1a087fd0636125c8768e571f9e19147b64fcfa04e3f3c30a87e49f9f36fc3ff87f50ffa125c93a83e9245e340408283411e920c6c8768fd51eca32dc81383cb0c0a185c3f5910124b23cd401c803f032a06441a8931c9a07409c30287eb0c2e1fd418d8dbf0ffe125c1a0810525ae3fd4732cf35220148be813922f0c2a1f92917c7f5020a1ff418d8dbf0ffe125c1a08f65245e09348368e6525161f8c0b08d02a51702ac92680a89a071ff41d687f51b7e1ffc1a0824d20da4a7481386050c2a340c3f54e659b7e1ffc3fa87fd092e0d04126831b020a4a7c74f922f1b7e1ffc12687f50ffa0c6c6df87ff092e0d040828f491e6a1534707522f8ffa36fc3ff83411faa1ffc6c2906c9a0711247264f198fc644cc78c8d031f2d425e40085b30b6a3cbc84b4e4d8fca468473951f3a3e645f275bce751d6d4a763ff849707ce3b6a6fbcdf722c9368e6d18f7d25393b4e3f587e50fea1ffc3f183411002)))) (q (q (ReplayFast.packedGroup 6 0xd0481386170c0a1fac22590f3089204147b587df1dd6455c571862d197e44c46c287f125be00ac6a291be997f481c6f189b122c64b446e98a49209a2acc50d8ffb25da28c452290a3155e42ec8289271155242f486191fd169e38e482a90c920a632c45a58b651c6a427c86690b3020a25f465f92051b061fc491f90c71b4a4c4c76ecf3700e6419a76dd027100236fc3ff862d1d6e1cc43fa81051ed61f7c39690730682112c87987731cea3aac2fe8edb1dba3d9472886e306b6441c73287f31b6635a48d790971d4e44aa94eca550fca3f3c4008fd522021fd40828bf5162636fc62987ff204e1fa455d9207253a3ad43f18dab144e389472b8cf907a60f2c3fb87f31702181430b87eb15c626c47b591571dd61f7c6b48ec122fa3c146d88eaf24953b067298ec114924134559909d20a249c471a90af219a458c9688a1b145e29148518aaf1e16430c8fe8b4f21661f7c61887f710021fc45aa9187208248444be8f2f1c4e36c48f891fb1b3e3c3c8548c451a1a431c5558ecd167e37048658b4920a62d7c6588b7b1b8637c2782c81d1e09389652a87e90fc636ac5138e531d8238d494e8eb515761f947e78e2510023f5481391010bfa36fc3ff87f5068204145fa8b1318a649347c9906d1d8a3b1c8538c451ca2457c67d8ea51eba1fdc6189277204a2a7c7408d671562427485c90cd0c0a185c3f58ae313623dac8ab8eeb20a21f7c8b18a4924e24b448268a1b155a28bc7858a452186428c8fe8aa9169e432c8599053196237ac4248159036a06bc8458f15206e0244046910723fe2e048558b6b196a32ea6f5cae315762a7c52a87e50fd63bac51387e91b5626c48ab916325a2286c5178a4521462aa486590531962394c7608ab1213a41449388e3521724334524904d155a3c2c86191fd169e42cc75a90271d8e3d743b78e81020a37ac78d815522563c54704902d0122023479e825d220e00e401f818d0fe62e048ff91191ad23cac8558f9b0b76468c6f64deb8fca1fac7758a270fd229548459109220a39cc0b8803f028a37ac702524d8fee1fa43f1929d1d6a1f947e788011faa409c8808dbf0ffe1fd41a081050c0a185c3f58f6b089611243ef924d08b643cc8698eaf02c205649028f75259e012c3f98d69230e47cc87050d3a1e61fa43f2810521a63ddc902804b0fe6461c1d98f04a1e7041418883071cc949366df87ff204e18143f584490c2e1fa475a85fd0fea0d040828edb1dba10bc67d8ea51eba3e5c7b28e811e2a493487982131d29481605492050155434e3f4815b02be442410882171c0e3ba468580a121a6393467e92cc9e0b35148174f759b7e1ffc81386050c2e1fac225821d0422085c8798f751e694a763f487e51f9e20047ea9027220217f46df87ff0fea0d04082929d248a3c1472b84651a020f4c1e587f70fe61f8c9218f9722c24cc491f802b00424ba46f987f10fbe45d48a286a90c9e35a489b872d1e36065491984d71e6e37bc6a88e689e0b409c6df87ff253a394454f8f05248a1fa49038abb14aa1f947e78e2510023f5488085fd0fea0d040828bf51626314c3f18dab2486289c7298ec11562427485c90cd253e3e4c83690a7188a1fdc61890251d9a467430286170fd62b8c4d88f6b22ae3bac82887df22c6292493892d1209a286c5568a2f1e16291486190a323fa2aa45a790cb2166414c6588b4b16ca389c6de912b254e21240da81af211637ac998814323fe4c4c863904920aa38e49768dd91ff625f48f88f9923ea441c3f98b811ad23caa953d0270fd640b44d887e90fca04149538f7326624cac0bd902320be44640fc8e369ee71f9491f802b25d2054c3f88f5d1b4a3a0479e8f72a54f1f943f58eeb144e29548459133221200940b88dea9b7b2aec8138dbf0ffe394454f8a550fd236ac5138e531d822ac484e8ae320a249c478290b9219a1f943f58eeb149241345568f0b218647f45a790b31362455c8b192d1143628bc52290a31552432c8298cb116962d9471381051ed61f7c92285fd068241b43fb919d1e3615dc2bf907321163d147978dbd254e06d40d78deb2662050c7cb91ff07ea341484280ab1f323ccc8fa8fcb233649626f5cabb0fd236ac7298ec115624274571905124e229248268aad1e16430c8fe8b4f0fd6455c8b192d1143628bc52290a31552432c8298cb116962d9478290b9219a42cc903801d005647fc3f88b551bd63e644be52a79e361f9488481750fee1f946df87ff204e441484391bf23361fcc95387f09e8b1f946df87ff0fee0d048368f93204e17f47578f451c5e4cac88287df0056466c2bf90ef0fe14a7e3fa91011faa3f3c94e92450fc6490c3fb90270c0a1fac30b87f5020a36fc3ff834108b63d948768cb724aa4a7c3f492450fca20042fe93251ffe21240da81af211640dc65293311ef602d2652cf6521da32dc3f49037248a00749748157194a3c5491d84231eb93ffe3fa81050fca36fc3ff8f6b0fbe11241a08f6521da32dc3f490270bfa4cac91f802500564ba43f88fff1eee00e46d28def21e6383c10980b904323a7c7bc8e811eb93dde7bb821d20bd3ffe91f902719c2029c7ff5325820a1f946df87ff204e185c7b587df0c0a1fac3f4880106823c6c2e585770afe4c948458f2f1d5e06d4746927f25d23b3c7bdcf3506b23dea992c7e90fca) (q (ReplayFast.packedGroup 6 0x388c9058ae29d67491481f8eb29e273e4c4298f12a54717fc71e4edb9db6265a882d10509aa4a8a882cde509aa441277fceff19f6200277fc48f0fe933ee13887e710ea1ff492293331d6a3d743b987e90fca047474087e11f1e3e1c30487eb19f621447f88d0f1e5a028477f4cfb9f1221d492293331d6a3d7467d87fd08ca342440087730fd209447c38eaf24ea436c30b87e69a13123c3fa4fab932e3eac4ca4ca7994e342489b50138fce01a4809510ba216214c7054e3d9c7a223c3f34e299c524b4450d8a2f148a3c2477592ed262a1faa941cb4d168a2d8c9414ee98fd2097c0448ee8a56f2d845af92b71689484e11b92129c7b1ff47a387f4a5cf0f2c96092e699ff1f940d98cfe9ebf0ed43f887f71ebe38f2881c42d22053cfe79f9100a1ff43fc41d8ddea52736fc31087e0a6331fac5718eeb2631469e3ff83cf234e21a487e4d119a224a4a73fc7ff046639fa909d2130fd54c063ff84971f1e18b49808df49def3bdc87e52c7a58e3be276dd1d113294c0619c833110023e9c9808d9a9e8f3d1c76d811d0fc53b6e3f292758c361854830d0270fc13d1e7a3888f207e3f5477c4f479e8e1f94038861b0fc13d1e7a387ff1b7e18843f0514fa29e41827a3d03f092e3d1c3f485f10bf21f8c81392750fc23b6c8fd86210c123c9c3f54edba07e091c81387e11c3618243f54f47911e40fc8138f470fc218243f54f4784663e4281fc3eb0ffe36fc31087e0a38b127408882769f533e3c7d388010c5a3ea431291c5207e3d1a94ec10f01fe200a7e7c13d0fc547565a791d49e4f1ffc1e584491e4d436e3f2822f21b5452e7a3884b22954a5e94b87f29a873e3c31686251a861fa2880d1011f9e1f643fb4fcfa04e18543fb87e31f9e200494e862d22021dcc52a87e51faa409c2fe8dbf0ffe1fd41a081051626314c76d8e57079e0f4c1e58c310fe62e0430286170fd62b8c7b587df1ad23c6c75b90a7092e11946228ecd201a3abc2d285ad1e5e44ec8208e9d0fe245f48ab919d25c63acc6d08eb50e96358c6c88e8f1f72356489551579dd6378c8e189b122ae458c9688dd3149241345598a1b144e28bc52290a3155e42ec82892711c6a427c8668e5720822d5c70c87f10056409c3ef8d690fea04145fa87650b8a175495d8a9f155242f486191fd225e3ad437c932b226a368455c819523963b7481c512f8fea0c6485387df020a44bc8a28d6324aa354c6ce90e91fbe0d4c3728daf24b23cd49668de5246e196c8868d27255d3cbe813860515c61fac6df87ff07960f3c8e18617144e3abc1e987f30fea04147b587df1ad218b43b985fd06822fd479787450b6645f4971912f257644c43b285d520e22a7c8f8923f24a23814054819500e643d495051f1a3e21f7c7759157020a36946e590f51a9632fc893500d9b7e1ffc1e987f3204e1fd40828f6b0fbe35a41e583cf1cae2004316834125821fc418c802b22fa3cbc89d900d1f96344c874925906c60d7401c90d0a2fb1fc46df87ff07960f3c3168773204e17f46d885b322fa4aec98b4eb78fca1fac75b8dbf0ffe0f4c3f98e57100218b43fa8341020a3b2489d90410fe20c640158fd321da45841ad8fcb228a49647578eb5032a44ca764cdbf0ffe1fd41a08ec9248a04143f283d30fe6409c7b587df1ad21fac1e583cf0c5a1dcc2fe8f2f0b664aec734907d1e6e43cc0ca819122c23b3c3a292e3085e44da767ce5720ca4ba47674f1b9b7e1ffc1e987f3204e1fd408286171ed61f7c6b486050fd60f2c1e78e57100218b43b985fd06823c6c2e685c10aee4aec797913b20821fc418c802b233e125c9718eb5226a3abc0c88d1324b1467e3fa90ed22c23f2c8a28eaf233d3ade6df87ff07a61fcc81387f5020a3dac3ef8d69100218b43b983411cea117422f8eb708963aac39687311e5e43cc8398f6506b6496479a8e651bca43ac6d9865b235e3a9c254910c9ab3356484b4edb8fc63f3c400929d0c5a44043b987e51faa409c2fe8dbf0ffe1fd41a081050c0a185c3f58f6b0fbe3b6c7c9906d1d8a3b1c85390d91ca2467475992e3264241c475a92e9220e44ac78d857720e631dc7978d8f1b123d1479951078fe24ba475a87f520e204146df87ff1ed61f7c400862d0ee60d0481385b50b663cbc6d0913b1d3a36246c88d631b3a3ccc6ac874b1f720b0c7ef910698ef4ba475a87f520e204143f28dbf0ffe409c30b8f6b0fbe18143f588010c5a1dcc2fe83411e36170463b907320623cbc6c78d891b2235ac2948e9d1e663abc3a5918f210e44147df91131aba4c2c8b686ba9e671fc43fa81051a263f2c8748f3306a6333c7324edb94aa1f9481386050fd6185c7ea87f5020a36fc3ff8f6b0fbe1f8c7e78801253a18b488087730bfa0d045fa8b1318a639d475b844b1d561cb439890f320e63b6c24b8c4521b230c47668f2f0b6649a48cc92e31cd23ecc8e45269a04e18143f58eeb1b7e1ffc3168eb70e5a17f43b9849721b249a430b89b122ae04147b58f2f23e23fec97687df08960d04879873120e62b8c853916325a2286c5188a452146378c71a8dd314924134559909f219a2abc85d905124e2289c71c90551b62116c3b285d5153e2aa485e90c323fa2d3c85990c920a632c45a58b651b0a2ae482490c726262f9c744906706b64a2c039923f246d36165138dbf0ffe) (ReplayFast.packedGroup 6 0x1f7c3f18a271cde46fc01692e9014e1fc4952897d0d12193c94b864721be3b9c2a48eb10da22c4c73f89972406476493b5301823a1f8a7d1d2930ffe49d482b8e3d0c2e1fd477b83d30fe60f2c72b8fa3252638f430b8fd50ffe123c400822f1c361ff4999930120ae3e4496387e91bde01dc3ef87e31cde46fc882802d1e4a4ba43f8914925c634c48204ef7845e1fd43ff8ef710d23b147ce8fa3823a1f8a77bc22f1dee04743f14fd5a52638f430b905724ea1ffc11784971c363f5477b811d0fc53bde77b8fa29fab4a4c3ff84970636365c7ea87e2a6671ffc11793330fea38a4400844521fa1fdc3ec87fd2002101470d8d969c7b1f8471e864b220138f63fb8e3d0fc2409c0ea929320ae49d43ff822f20461ff46538d570fe24b0432391009aaf0f2c1178d56a0471f8481186472201408e71e81c3204608bc3f08e7d00e24a4c3ff91cd20fa3da494990270ffe07543f18f89093244027c4c1c120ae49d494987ff045e3bdc7ea8d969c7b1f84117807103de04743f150238fc218f48805057a0ae408c88087e0a047408c3f481b915764a4c3ff8e3d0ffa418493a8617110a3e2464783f907ee49146229027135e2a8482b8b1314aa314c7c78def03ba3abc951897d0fc6289c03b8069240e06bc0da8dab2426097c13092770fea47045fa8e52a4271f8c3f492131b3e3e5c6b98e070142342c7714eaf8ffe3abc92283f70ffa3bbc3f481b91b32484c6cf87e31f2e381c7408d0b1de24cc401587f09f1f1fa47f887e2a0474a4c3ff8e3d0ffa418493a8617110a3e246478eef07f2409c82b8eaf045e458432690231f1e18b47169197038634443fa88011f1e1ffc117848f1f523f3c76b5197a32e442a688c46b08ce3b9c82b8eaf22c21ff4777864d0c5a38b47c783f907ee491411781c303a634448a6914119d237946cd8cd5219e452c81e8eb31de21f8c3f892c30d66474429790faa29720047d387f49a2320047388d111f4e1fd2811c1d722c21ffc1fb90571d5e08bc3268f8f0c5a38b490988012046452c6cf818b199a123c3fa4ccd90023c4c6888ccd06ae1fd2647c7fd20ae3abc3ff822f2602323c3f187f70fb219343168e2d23f23ad49749331234e1fd28fcc7ff0ffa323c82b8eaf26021f8c3fb87d90c9a18b44008e2d1f1e08bc8fc807b023a446c1e78feb0fea424c2478de6a237415c75787fd0fee1f64326862d10021ffc716822f21fa123c3fa4de79bce446a647c22f0fd206e464787e2a34f20047c787ff234e123c97b92729f9f34446cb4e3d9f12221430b9061252638f47e78f470fe94c0611791610fd21f8c0dc8c8e9e8f40fc82b8eaf045e3d1c3268f8f26021fa40dc8f911cba47dc8a74fcf8fb21fda71ed03f0ffe08bc71e93330fea38a48008801080a11146cb90fc9c7b38f482b8eaf0c9a3f3c3fa9301a07e08bc98081c31f3d3f3e81f822f0fd206e464787e29f13185c117811b03823e243fe903f1f453e26777811b20ae418430b88851d5e4a4c3ff822f1f1220047e7864d1f1e18b46a18c8b0fc53f3e94987ff20c23abc82b8f8903823f3c30b9027135e2a84589927514aa314c11791612546488c70d87e9157625f43f18a271bde01dc03d8069248a40fc90381391dd206bc0da8c4524ee1fd48e08bf51ca53e26117844523523e241308f8722c21fa2737d27520c24a4c3ff87e3023a08bc8998e051cde3ad468790db0fd239148b092451ca240fc1fb83f920261ff47398e7108ca11ac22f8d971dde1fdc0e0813702763af47ae92e322323a044008c7b0fea3e9c87f91151eca32e494e4e45a4ea4a4c3ff811d045e39147398d97257a3a1c70d4e45a4ea4a4c3ff811d045e0f3c8848ca70fc2185c7d18217234e1fd2653cca700e23bdc0f750dba4ea4a4c3ff811d045e06e409c8d9721b60fdc7c881ef1d0f185c7434e298fa21fda729ce531dd629247148e45155a3c2c57190c323fa428c55490cb20a632c45a58fb71566427485a92711c6a42e48668b4f216647543ef9313256e4c646ea92ed240637644cb8d551db6152474b8f5a9c73090c081913c9bab37549768e3920aa4124711513da0ae09da7ead0610fd60f2c67b91fb25263f5408e83eb087e103489e87e100e207bc0e187f52202401c8e2820d1e5144f61e58cf723f60fac21f840f0fd2458444283eb0fee047421f913d080a345c3ec88011dea4b7c89b51c5a38a415e93a87e503661f8a8c4ce75231149ce7cb8d9f0fd238b4939530784ae3b427b3cf672201329e7b391009aaf1f8c03892bd237d3d9e3fa849b1ecd3b4683087ea9f171a247c58ed10fe93f3e5088fcf14253a463f181b31d2135566aa8d569bef1f3c6fb50f3a1e61f82737ce6f0fc533ce6798ca6a5c74b8c3fe5041a0821fda73ece7d1c7939a6734902699c333843f34f139e261ffa885d10b0fcd484e90987eaa297452c3f552c7a58e1f9a87fd0ff0fe948b691687fc9e7f3cfc3fa4ebda0e23af26abcd57260d45862fc8e3c9f173e2c8b051c3a3861f8a670cce120ad3d9e7b387fea60f4c1c7d587e099c313dc67087e0a0af17cc82b514f830e453a95bd2b716ae3bac6f18e351562427c8668e190fe2431c94192ed1fda37644cb80cf1329431e95b93132506431c82490551c7228f451d818102e63fb2830c6090c0a41826dfcdbf0ffe090c8804e23a18e))) (q (q (ReplayFast.packedGroup 5 0x3e4a6bdcd7b0fc6126471c93071002040c93a87e50fa209443f48de904864a4c7c58eb525e635f49728c8920ca37dc8b286ff1cb21fc40158e911eb24cc2644c71f2312322275aceb518fe4a6c8704d7d86821fd26bdd2750fca090c8138d7b1afa36c483987e30fbe369e0d98da69b63409c24c8e3904a21fa42d98db11afa35e408192750fca190c98388011bd2090c3f181b30fa2369c7409127244e40c46a58f5f266244dc707811d258241ac92283e919c2185c73480af245641f48f052c180561fc4949842325823cfa707d0270fd216cc21f924507d20fac6708e690c2e383a7afc7df093238e49838801020649d43f287d10366094c12a824325263ad47af83ad076a47ec1d88e8d243e365c73887f125ca112439c87f319fe3b9c8a8864f1bca037401c803f22460ab487b90a510053a0681385b31b621f94740877325e641d47a583ad248a0fac6cb8ce11cd2440c7394fa39f4604743f14fa38fea3e8c81f87fd0fee4a4c3ff8e5107f20fdc9229057045e33cc72b83d30796119422f87f322c2486c67b8d0f1de246fc3f84ef18ffa1f64778922d20823a04400909320264a22687cd0f0fc61fa40dc8d8d1fe23e5c68580a11e5945863ec92930ffe458431f92e70fd1486e7d187f70fc640fc3fe87d9248a415c90d90711eae1fc48af802b2265486e82b822f24ea33cc94987ff1b2e486c83081c11f46117c1fb8e712232394481f9223191a46a464e87f708d611941e583f9248a31ec0528e6e98f731ec3f190ed1eca321465b8c9119da3e9c98e901f1b36200475a8cdd25c63cb2679d2930ffe33cc7d1903f091e200482b822f24ea44240bd83f71ce61ff43fb92451a1e3e3c77f87e925d24b8a77fc3f70fc6123c400903f1ca2409c9228d8d1dfe40ba7c7d0571f464a4c3ff83f724ea08bc7398d0f0fc644240bd8e511f1d33ce82b822f24ea44240bd92930ffe3e8c1fb8e731ca21f8c6878cf31f1f45843f48f8f037236347cb80a11a163cb2679d29324ea1ffc7d18e5107f240fc3fe83f720ae08bc73987f7221205ec6798d0f25b24914789902f0fd24ba4971502f8fc606e48178d8d1f2e1fc4685922d1c0d3c4e94992750ffe3e8c72883f9207e0fdc82b822f1ce61fdc884817b19e64b64922820904223c4c63987e3205e36347cb87f11a1648b494c8f2c98e7343c3fe87e925d24b8a96cc7ff045e200422292d918e6404c6cd4fa39f461fda687d1331a1e38127d1cfa325261ffc93a90571c7a185c3fa8fd51dee0f4c5c087f307960f3c72b822f1c3631143fe8bf526662a8452a906115c6314c77593011f224b1c80987e9157201ec03b91c32382) (ReplayFast.packedGroup 3 0x395c3fb8f8b1ad24b8c9228f1f23123a2c78e864721c54b8e94987ff1b7e1f8c93a87e5220206cc89e8ed10fea38e480e87f3204e369c3ef8f930fee35a40858f8b1af6395c98388011bd21fa43b985f525c63c74745864722c93e4e88092930ffe36fc3fa9275260e20043f287cf1c72042c1a090271da23e4c73a844b0426417430b90f321e24a1c7b2513d9b7e418489e87ea9c734a4c71c87fea60f4a4c3ff910109224c1c71c513d8fea44040858251227935ee6bd8ed09b4f1f946d387e29af7191c6bd831b0fe940763f29293203935ee93a87e5093238e412192930fc606cc6bd87f3203b0d1c1e9901d0422)) (q (ReplayFast.packedGroup 1 0x1ff43fb8d7b220136fe94987ff1b7e1f8c93a87e5220206cc89e8ed10fea38e480e87f31bd2042c1a0930710021fa43b990270bea369c3e787df1f26) (ReplayFast.packedGroup 0 0x12750fca41843f58f670c2e3e8c3f34f678fc23d9c94987ff1b7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000002200001000000000000010000000000000100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000002200001000000000000010000000000000100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000002200001000000000000010000000000000100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 112, 168, 189, 193, 224] 0x100000002200001000000000000010000000000000100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
