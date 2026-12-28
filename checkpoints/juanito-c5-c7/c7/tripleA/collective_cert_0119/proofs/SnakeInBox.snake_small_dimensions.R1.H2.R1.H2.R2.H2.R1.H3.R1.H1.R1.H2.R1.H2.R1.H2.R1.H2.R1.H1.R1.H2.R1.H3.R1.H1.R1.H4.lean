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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x7c078)) (.fork (leaf 0x1f22043c875) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x129822)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbbd702de)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11462126a)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xf21d434865)) (leaf 0x3004004087e0f81e038040)) (.fork (.fork (leaf 0x18a12422805) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd4da2246)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12fe5827a)) (leaf 0x1f23dc6c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13225c0c817)) (.fork (leaf 0xfa1ec3685d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf3de03be)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x120810)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12363f272)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xb0559232)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b3364)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x143856)) (leaf 0x1fe3ec7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(filled h 59 (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(low h 64 [63, 62, 60, 56, 32, 128] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 19 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 0 1 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb21240c809)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x152874))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xeedd63aa)) (leaf 0x1822f45683d))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x11e88c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x11c63126e)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4588ad)) (leaf 0x15226444885)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1035ff260)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd95ab248)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13f8ce)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1021fc2083f)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x10413f) (leaf 0xf85e925a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x122814)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x129e4c276)) (leaf 0x3e83f07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb6d662ca)) (leaf 0x10f195)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10d613424)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14785e)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 34 6 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 1 7 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 26 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12a824)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xbe57523a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11862926c)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1722dc4c897)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0xce12423807) (leaf 0xffdf825e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x124898)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13e8cc)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15229c14827)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf5de43c6)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x121812)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x126e4648a)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11a884)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x133836)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdfdb836e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14585a)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 19 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 33 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19e23c2780f)) (.fork (leaf 0x10317b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xf15db256)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xc4581300)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11f63746c)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fa3ec5e8bb)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x106605262)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xdb5af35c)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13be70280)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ae34c2b853)) (leaf 0x1021fc3e841)) (.fork (.fork (leaf 0x18220420831) (leaf 0xfadee25c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd259d338)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12ce52278)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb956b2d4)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x110619268)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe5dc4250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x157ea8290)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(prev h 12 3 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 64 [63, 62, 32] (by decide))⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 2 5 (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe9dcc252)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbd5732e4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13683c)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x13225444885)) (leaf 0x14624c42883)) (.fork (.fork (leaf 0x107145) (leaf 0xfddf425e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd5da4246)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xda19431825) (leaf 0x130e5a4b2)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc21741081d)) (.fork (leaf 0x1fa2043e85d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf4de23c2)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xca58d240)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x125643274)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb255d2b8)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10a60d264)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xdedb624c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x144858)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 22 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 36 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 19 5 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 4 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xba1340e80d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf05d9256)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc357f2fc)) (leaf 0x1121a1)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11e635468)) (leaf 0x1e23b46686d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1fa3d45e8b5)) (leaf 0x15222442809)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x104e02262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12581a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xd219424829) (leaf 0x140850)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xf21a42c849)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf95eb3d4)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd159b244)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x13c848)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10e615428)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe45c124e)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1546a1540)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [120, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 20 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x9211404805)) (.fork (leaf 0xfe1f43d85b) (leaf 0x150870))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xecdd23a2)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc057923a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a62d26e)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1622b4548a5)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1015fb260)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd85a9248)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1346614c0)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1021fc3d86f) (leaf 0x63e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf75e725a)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xcdd94242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x128e4a276)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb4d622c2)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10c611420)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14685c)) (leaf 0x2023f47c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 4 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(finish h)⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 1 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 26 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x420740c815)) (.fork (leaf 0x1021f43d875) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xf25dd3b8)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xc6d8630a)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12163b272)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x2023fc788ef)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1328b4)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdc5b1360)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x142854)) (leaf 0x1fa3d4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1021fc3085f)) (leaf 0x1021f43c841)) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfbdf025c)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x123896)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12de54278)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x11c888)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1358ba)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe75c7250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x15eeb6294)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,(up h 64 [62, 60, 32] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x7f07e)) (.fork (leaf 0x1f21e43a859) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe8dca252)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbc5712e0)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x114e2226a)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1021fc3c877)) (leaf 0x14621c42883)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd55a3246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1306594b0)) (leaf 0x2023e46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021f43a85d) (leaf 0x158880))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf45e13c0)) (leaf 0x1822fc5e8b9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc958b240)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13a8c4)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb155b2b4)) (leaf 0x1a22844888f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x109e0c264)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12689c)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x145e84286)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 62 (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 19 4 (by decide))⟩,(up h 96 [95, 94, 92] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [71, 80, 104] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x11e22c0780b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x12b8a6)) (leaf 0x1fa3045e83d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc257d23c)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11de34270)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2ec5a8b3)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x131832)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd9dac248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x137e6827e)) (leaf 0x3f43f07d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c24847)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0x10ca17) (leaf 0xf8dea25a)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xd0599244)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12a64d276)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11b886)) (leaf 0x117195)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10de14426)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe35bf24e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x153ea028e)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 38 6 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 2 1 (by decide))⟩,(bitC h 9 1 5 (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 26 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x10a20c02803)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xec5d1254)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xbf57723a)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13783e)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1f23645c899)) (leaf 0x3104a08c11021441004)) (.fork (.fork (leaf 0xa212423845) (leaf 0x130830)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x133e604be)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x820f41882d)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x2bd))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12d8aa)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xccd92242)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13b8c6)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xb4561234)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10be10266)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14ce9228a)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,(low h 66 [65, 68, 70, 74, 98, 2] (by decide))⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 26 2 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x3a06c0a813)) (.fork (leaf 0x10817b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf1ddc256)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc5d84306)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11fe3846e)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a46c8c9)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x107607262)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdbdb035e)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13ee764ea)) (leaf 0x1fa3ec5e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1021e430859)) (leaf 0x1021fc30841)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd2d9e33a)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12d653278)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xba56d2d8)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11161b268)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe65c5250)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x14a864)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,(up h 64 [63, 48, 32] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 35 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xeadce252)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11d80a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11762726c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19a31446885)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xfedf625e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd65a5246)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13165b4b4)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c628c31823)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf55e33c4)) (leaf 0x1822f45c841))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xcb58f240)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126645274)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb355f2bc)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x10ae0e264)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdf5b724c)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 19 6 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 33 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13e23c0f80f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x154878))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf0dda256)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc3d802fe)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11ee3646a)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3dc5f8b7)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x105603404)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdadae24a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13ae6e280)) (leaf 0x1141fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc21742884d)) (leaf 0x1021fc3e879)) (.fork (.fork (leaf 0x1821041e831) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd1d9c336)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12c651278)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb85692d0)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10f617268)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1288a0)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1488e0)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 31 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 64 [63, 62, 60] (by decide))⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 2 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 27 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3a05406805)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x151872))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeddd4254)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xc157b2f4)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11b62f26e)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc548a7)) (leaf 0x13222443885)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1025fd260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd8daa248)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x134e624c2)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xfa1ec1e83b)) (leaf 0xfe1ec3b85f)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf7de825a)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xced96242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12964b276)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb5d642c6)) (leaf 0x3283505a09c13025449014)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x10ce12422)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x15069928c)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 68 [67, 66, 76] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,(up h 63 [61, 59, 47] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 5 (by decide))⟩,(low h 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 26 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf35df258)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc7d8830e)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12263d272)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x119802)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x108e0a264)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdcdb2362)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x14267d284)) (leaf 0x1fa3b45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c33863)) (leaf 0x1021e430841)) (.fork (.fork (leaf 0xaa12422805) (leaf 0xfc5f125c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xd45a1246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13d84a)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xbb56f238)) (leaf 0x13225444819)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11361f43c)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe7dc8250)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x14b8e6)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 32 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 64 [60, 48, 32] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 3 2 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x7e07c)) (.fork (leaf 0x1f21e43a869) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1298a2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xbc571238)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x114621440)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1021f43c875)) (leaf 0x102181)) (.fork (.fork (leaf 0xca13422805) (leaf 0xfcdf23e2)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd4da2342)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13065927a)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14226410819)) (.fork (leaf 0x1021f43a86d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf45e1258)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120890)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a844)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xb0d5a2b2)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10960b414)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12681c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10616d) (leaf 0x1438d6)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(filled h 61 (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 3 4 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(bitC h 63 0 0 (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1322240c809)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12b826)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc1d7c23c)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xf216424819) (leaf 0x138840)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fa3b45e8ad)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x103e00260)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd95ab354)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13766727e)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xa213424845)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0x10b13f) (leaf 0xf85e93d0)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x122894)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x129e4c496)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11b806)) (leaf 0x111195)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10de14266)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1478de)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 5 1 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 38 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 20 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 34 6 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 9 1 2 (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 26 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1201c02803)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xbed7623a)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x118e2a26c)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1822e450899)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1005f925e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd75a7248)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x2bb))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12d82a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x121892)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13b846)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb3d60234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1338b6)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe05b924c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1458da)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 11 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 1 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x3205c0a813)) (.fork (leaf 0x104a07) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf15db3b4)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xc4d82302)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe38270)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1e23a4688c9)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x106e06262)) (leaf 0x1181d9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdbdb024a)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13be704de)) (leaf 0x1fa3ec768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b634c2d853)) (leaf 0x1021fc3c861)) (.fork (.fork (leaf 0x18220420821) (leaf 0xfadee3da)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd2d9e244)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12ce524a2)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb9d6c2d6)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x110e1a268)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe5dc4386)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x15b6af55c)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 64 [63, 60, 48] (by decide))⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 9 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 2 6 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xea5cd252)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbdd742e6)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x116e2626c)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15229444885)) (leaf 0x14621441803)) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfe5f525e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd5da4346)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13165b27a)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1422741081d)) (.fork (leaf 0xfa1d43685d) (leaf 0x2b3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf55e3258)) (leaf 0x1822f45c8a1))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xcad8e240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x125e44274)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb2d5e2ba)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xc214424811) (leaf 0x10a60d418)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xdedb636a)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1448d8)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 65 [66, 81, 1] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 36 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 13 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x12223c0880f)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf05d93b0)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc3d8023c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11ee36270)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23dc5c8b7)) (leaf 0x15226448889)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x105603262)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x12589a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1408d0)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a32c2684b)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0x1822042083f) (leaf 0x12e82c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd1d9c244)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13c8c8)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb8569236)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x134838)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x128820)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1ee1e43b867) (leaf 0x148860)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 68 [72, 76, 84] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 39 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x11221404805)) (.fork (leaf 0xfe1f43d83b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xed5d3254)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc0d7a2f2)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11ae2e26e)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x17a2d4568a5)) (leaf 0x14e23c43883)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd85a9350)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x134e6227c)) (leaf 0x1fa3ec7587b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xfa1d41e835)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf75e73cc)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xce595242)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x128e4a492)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb55632c4)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x10ce12266)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1468dc)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 67 [65, 71, 83] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 11 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 34 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 1 4 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 26 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1322540c815)) (.fork (leaf 0x1021f43d86d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x12c828)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc758730c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121e3c272)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023fc7c8f7)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x108609264)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdcdb224a)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1428d4)) (leaf 0x1fa3d45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca38c32863)) (leaf 0x1021f430841)) (.fork (.fork (leaf 0x18a13424845) (leaf 0xfbdf03de)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd3da0246)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12de544a6)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xbad6e238)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11361f26a)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe75c738c)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14b866)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 64 [62, 48, 32] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 10 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 3 1 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1f22043c859) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe95cb252)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbcd722e2)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11562326a)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1021fc3e87b)) (leaf 0x14622c42883)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12f8ae)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xd55a3344)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x130e5a27a)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1fa2043e875) (leaf 0x158900))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0xf4de2258)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc9d8c240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x124e42274)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb1d5c2b6)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x109e0c416)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xde5b524c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x146685286)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 36 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 33 3 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x153876))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xefdd8256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc2d7e23c)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11e635270)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1822f45c8b5)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1318b2)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd9dac356)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13866927e)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0xc216428849)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf8dea3d2)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xd0d9a244)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12a64d498)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb7567236)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10e615266)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe3dc024e)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1546a128e)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 5 3 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 38 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 20 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 34 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 2 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 26 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3205404805)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xecdd2254)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbfd7823a)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1378be)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822f45089d)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0xd214424845) (leaf 0x1308b0)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd7da834e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13466127c)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x2bf))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf6de625a)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xcd593242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x128649276)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb45612c0)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10c611266)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe0dba24c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14d69328a)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 11 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 1 2 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 26 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1a624c29813)) (.fork (leaf 0x10c17b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xc6585308)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x139842)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4688cd)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x132834)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdc5b124a)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f6774ec)) (leaf 0x2023f4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1021f43085d)) (leaf 0x1021f43c861)) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x123816)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12d6534a4)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x11c808)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x111e1c268)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe6dc6250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14a8e4)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 6 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,(up h 64 [62, 60, 48] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 35 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xeb5cf252)) (leaf 0x1822f45d83d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x11d88a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x117e2826c)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d232454889)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xff5f725e)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13e84c)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x620b414825)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2b7))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf5de4258)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xcbd90240)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x126e46274)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11a804)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10ae0e41a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x149e8c288)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 33 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x15e23c1780f)) (.fork (leaf 0x10117b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf0dda3b2)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc458123c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11f637270)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1822fc5e8bb)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x10714b) (leaf 0x105e04262)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xdb5af24a)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13b66f280)) (leaf 0x1fa3ec7a8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1aa34c2a853)) (leaf 0x1021fc3e861)) (.fork (.fork (leaf 0x18210418821) (leaf 0xfa5ed25c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd259d244)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12c6514a0)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb8d6a2d2)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10fe18268)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe55c3250)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1576a7290)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 24 4 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 12 3 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 64 [63, 62, 48] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 2 4 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 27 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11e21c07807)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee5d5254)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11e80c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11be3026e)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1e23a4588a9)) (leaf 0x15226444887)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x102dfe260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd8daa352)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13f84e)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xfe1ec1f83b)) (leaf 0xfe1ec2f83f)) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xf7de83ce)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xcf597242)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12964b494)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb65652c8)) (leaf 0x10e195)) (.fork (.fork (leaf 0xb215429815) (leaf 0x10d613266)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe1dbc24e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x150e9a28c)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 68 [67, 76, 84] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 26 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x15787e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf3de0258)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x122e3e272)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x119882)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x108e0a412)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdd5b324a)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x142e7e284)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1d638c35863)) (leaf 0x20220430841)) (.fork (.fork (leaf 0xca12422805) (leaf 0xfc5f13e0)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xd45a1340)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13d8ca)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbbd70238)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x113e2026a)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe7dc838e)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x1626bd296)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 3 3 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36966d08da5127136866db8da1124d36de48f89211b6336c43f384bb09861f9403087e89b63017403287e5097e1fa26d7cda71b5e283a6d3ca011b06280a6d7cdaf1b5a36a44fe89eb1b6a369c4d08989131625dc4b580b312c1369e6bd8daf1b4236946bc8da918c627f46da89ff13ce36cc4e989bb1b4e249c49c8db1129225644b64db593da27ac42189909b6727b44f589c3109627126d8cda11b4a35e463189ed13d626ec4de89a9135626744c38da7124e24e44a4895912d225844b180df0a1a1f9a6d3c9ab135227b44f5891f1242038428787e69b5f35ec6d789e89af7276c6bd89dc9b5f36bc6d48dad13ae27644e189c51b4e25ac4c58c5f137636ae4d488471355317e62f89a09b4f27144e18961107e258a6d6cda91b5a25c26d4cda918c6256a6d4cda91af2252a6d4cda51b5224ea6d7cda11b5d36966d08da5125136866d08d77122936866d08da31b3a23fc48088f711f223a446a88cf103623426d7cdaf1b4a36a46d68c631af2270462f89a1137e26ac4d489291276252c4ad8971131625ac4b6896112c625644a48939124e247c49080e30a221f9a62fcdad1b4235dc6d28da91af2318c67f8c5f1b3e25bc47f8989122a268c4948985127625ac4a5895a9b5b36b4631895c9b5b36b46bc894c9b5b36a46d6893c9b5336946d4892c9b4b36946bb89169b4b36846d289049b43368c6d088ea9b47238c6ba88e49b3f367c4c84daf9b5e318c6bc8dad1b5235dc6d289a5134e264467f898918be25bc4ae894d127a24b448b89031b3f23dc41188f898bf26444b0883b12c533fe4c88977108225e26d7cdaf1b5236b46318d791aee36844c6898f12ee25e467f8917125a24f44a6895d12de25c44b0895b129624ec494891518be23ac47f80b511ed317e4718c5f11c933fe6d28da11206241447c88eb19fe23926d7cdaf18c635e46d68da91aee36946d08d9d12e625d44b0895d129a24f4495892d123e245c481890511ee23b400988cf11a936a66bb8da9123135de4868d77121d36be6318daf12bd318e4a88d8112a536be6bc8daf129d35e64a08d79128536be6d68daf127d36b66d68da9125e24c448f8919121a318c4874daf9b5e36b44994daf9b5e367c48e4daf9b5e368c4854daf9b5e369c47a4daf9b5e36ac4704daf98ae31544664dad9b3e36a448d4d9f9b46367c4844da39b4e368c4794da79b56369c46f4dab98aa314c4654da99b3e36944834d9f9b46367c4784da39b4e368c46e4da798a631444644da59b3e36844774d9f9b46367c46d4da398a2313c4634da19b3e367446c4d9f989e31344624d9d989a312c4614d9b983e1ff460e4d919b222d026cccd91167d365e6c88b3c9b2b364459d4d93967236463f88b369b1f002443f800a9b1b002443e800a9b17002443d800a9b13001443980069b0f001443880069b0b001443780069b070024426800a9b03001441b80069aff000441880029afb000441780029af7000441680029af3000441580029aef000441280029aeb000440f80029ae71ffc3f988109ae31ff43f8880e9adf1fcc3ff880c9adb1fc43fe880a9ad71c440054d698e1e002a6b3c70d00153596385800a9ac71c240054d618e0e002a6afc70500153576381800a9ab71b9c0054d598dca002a6abc6e300153556370800a9aa71b7c0054d518db6002a6a7c6d90015353636b800a9a971b540054d498da6002a6a3c6d10015351600586cf0011350e00586cd0011350600586cb001134fe35c80069a7b1adc0034d3b8d6a001a69cc6a3000d34de35080069a6b1a7c0034d338d3a001a698c699000d34be34b80069a5b001c34a80049a571a2c0014d298b26000a693c5910005349629e800a9a4714ec0054d218a72002a68fc5370015347629a800a9a3714cc0054d198a62002a68bc52f00153456296800a9a2714ac0054d118a36000a687c5190005343626580069a1713240034d09898e001a683c4c50005341625a80029a0712cc0014d018936000a67fc499000533f61da800899f70ecc0044cf98762002267bc3af001133d61d6800899e70e6c0044cf187320022677c397001133b61ca800899d70e4c0044ce987220022673c38f001133961c5800899c70e240044ce1870e002266fc385001133761c1800899b70e040044cd980120dfc0054cd780120df40054cd580120dec0054cd380120de40054cd186660012667c33100093336197800499970cb40024cc986560012663c32900093316193800499870bec0024cc185f2001265fc2f7000932f617a800499770bcc0024cb985e2001265bc2ef000932d6176800499670bac0024cb185ce0012657c2e5000932b6171800499570b840024ca985be0012653c2dd0009329616d80049947001416c80069943001416b8006993f001416a8006993b00141698006993700141688006993300141678006992f0aec0004c9585720002649c19f000132460ce8000991f04640044c8d822e0022645c115001132260898008990f03f40004c8581f60002641c0f90001320607b800098ff03d40004c7d80f6001263dc079000931e603b800498ef01d40024c7580e60012639c071000931c6037800498df01b40024c6d80d60002635c069000131a600080670005319e025800098cb01240004c63808e0002630c0450001317e014800098bb009c0004c5b804a) (q (ReplayFast.packedGroup 6 0x4f46b84f878e461cac7adc45110053cde79b80b910663d6a7c2c7eb0366078a7c1c66f0cea20227c0c25b0c5e1fba7bfc51f1e2e3df61a287f89ef709747bcc6370fd93dde03180e69eeb028403f80c29ee7089c0918dde9ee3050c0a388069edf1f9c074883901d53d367a687730fd93db63f681c303f13dae3fd8f090e8e1d243748f698e3235ca7b3c2b30fed3d963a688b30e913d8e0a98d709ec3147c3f387f91ebf01641a280e69ebb0c5c6b64f5b812635b27accf59084e20127acc7990f42200c21187ee9eaf200437c8e5f0f1d3d561b887f89ea709fc14187f50fee1bec76b4f51856a1fda7a5cf4b103237627a7c78f10013d3672f83ef10013d2e3f28c7118f200827a4c0f10fcd3d1e34982c50fe93d163f28c7118f200d46ec4f43995a33247a0cc711ad93cfe40086ab1e313cf618283091e771e1c4004f358ff20d6c62f8f351e731a443fb4f378176205c05f4f358ff20b2462f4f3383ee1fb2798c40f1102102a797c6fd0df23cb620588009e57085c3f74f298e421fea73dce7b10053c9e1a287f89e4b04ac09787e51e4712842b74f21900a1f543b486350f9d3c7e11e8345089938c61e88e3110013c763fb82c31e3709e41594f1990021bdc3c34f1781ce1f9a78ac08d00fa35b2789c31f0ff13c4616187f89e1f0a643fa4f0d8442093413a4f0b87761142784c7330e5e35ca783c1f50fd939962ae8e649e0b200c11c83cf08a53c0e4018241079e1152780c7e50972196c2464eff8e6a1cc46b94efd8d560c943fa4efb83e61fb26e6c8010fa6373277cc45710053bd677a8bc49def3bd45e34ef39de62ffa77acbc11b0e2f0a779cbfb1b1a2ff2778c803084208942294eef86aa0cd41b84ea39d462f52776cea317ad3bae5f0836317c53ba640087db0f0e3b9e3ab87591dcb076c3f54ee38fd609047664ec79cbe1da476388049dc311bc3fd88050b3618d432c4edf9b160e3276eccd11ad93b6e3ef87fa9db311bc4024ed78ff61a3c3908ed58b361d12769c1fb0fd93b4636286c310060d443fb4ecf9b0a0f341744ecd8fd60f3c0ed4ecb853e1fd2763cd871d8d3b2628480dd0fdd3b1e1ad82fc9d8b1d5c3ae8ec3889a200a760c7db0faa1f8c40188051d7f106c2284ebd8dfe1c0475dc29d0fe93ae618a83071ad93ade18d87f49d6b0c441818d6c9d67114c4014eb18eae1d74757c44f10053ab63f4889b0b1d378e3f787ed0b5a378a755c7e90fee1fec3938cf707813aa62b381510fd93a9e3f4819b0412377a752c7eb0366377a751cbd11b122f4a750c4a11d3f150c2bc4e9d87ae3a6e3af87ea9d33187c30687e902e61fba720c5831c813a5e12882749d2b1fa467a8cfb03313a4e0d9822703cd3a46312861b0c1a07840d987ee9d1f1e344004e8d8e8e1d146ab8d5d1ae53a2e3f280910256007a744c7550d7a1a6a743c7cd10093a166dd84d509a63a0e07380590fc93a063c588bb0f0d39fe3f38019003a039a73ec803195a39ee1e6844c9cf331bc7368cad06d539be6c5871d1cdd39de40287c91a7e1f3a676cced1ae139d625c86809ce700d425487e49ce3167c3fd4e6f8cc61b72736cc5f06d632f46628d6c9cd71d1c3fd4e6986e221b462f4e678fda1a9c3528d6f0b4e139c2ec4e658aca35ca731c6ef0dea35ca730c4950fc9397e3b7876b0fda0fcc4024e5d8836114a72dc08b03b53966256856e9caf0d141a087e709821fda72ac0910171394e2a5853f1ae539463f481330325393e20e87a1100939363f481991c9705b40b98d709c9336ec04585c29c8f018c3fb4e4590061c543cd87be9c8711a44024e418b0a05bc6b98d8d1ae138fe18783011ad938f63fd87330dd21d3271dc1e10fd538e623388049c6f1fb42ae85a50bb538d61df872b0fd138ce15087f49c631d741ee87ea9c5f312462c4d7f9afe2e9a716cd7f174938ae6bf8ba29b7f36fc5494e299b7e2a42713cdbf151d38966df8a8c9c4736fc5454e219b7e2a226d7cdaf1441369e6d38a0c9c3f369c5054e1d9b4e282270dcda7140d38666d38a049af735ec4f34e179af6279270acd7b13c5384e6bd89e09c2335ec4ef4dad9b5a2752707cdad13a536a66d489b89c1b36a44db4da59b4a260a705cda5130136f66de89669c1336f44b24c6398c6255a703cc6312a935e66bc89469c0b35e44a24da19b4224da6dbcdb71249380e6db89229aef35dc4894e019aee24426d1cda311d137fe6d188e69b3b367446b4dfd9b3a23526fdcc4b118137e63ff87a49bef1ffc3d14df58ffe1dd26f9c7ff0ec537c63ff87609bdf1fcc3334ded8ffe16ba6f5c7fd085937a63fe842a9bcf1fc41564de58fe20a1a6f1c7fd038937863f8800c9bbf07943f54ddd8fca007c40980209bb712842578dd980461f926ebc5a30b5637560fc87ec9ba709240fc4dd18dea1e3a6e7c8010bf21d5c3c34dcd900217b43b487889b970dac659836e9b9302ac045830b017d371e2af85691ae537163fa827905860a626e1c0a7005a03126e0c7eb011607826bfcb9f1afe2e826dfca851afa2a1a62fc36d0ff136b66d489bd1b5a317a6dcc0ad015e1fb46b684ed1b0a35ba6d4cda51b5236e26d6cda91b5a262a6d2cdbd1b4a25a26d4cda51b5225b26dec96112c636ee04787e709b602543f24db9930e26744cf8cff130136966d28c6312b136966d28d791291) (ReplayFast.packedGroup 6 0x30a48068f4d9e9a2012806d00d20222002816c1b303c134062668d6e9a07340c6808808a007018c8014ca98fce03ac073883506d60dbc6e58ca92057333c6b650299cbe1da471c50278b2e3e42812c14d028a201a811cb430cba2d12810c0a5014e201a80fcf991e6540763f38ca3194232741148fc8a0371fb465e8cbb03e140662ec87eca02f129c3f250159ada32ec20a4d899b1235ba809c5a903861fb2808cc2707ca30a2807cc41188540366138e5f1851402e6108e3118454026400831f081540061ef9000a00f08643f74fc381163f0a802c13f0276201a801c3bb032d40061f58fe69fff0a444034fb78282053c6b84f3985923ce27b2cfa7113e1d3a6b1c3b91ae13ed67da8d631ace193c30587e7021e183440183451f4e3d947db87f51b863fe44004ffd8fd6076c6ef83db036e35b27fdc08501da31ec0ee4dc388ee370a7fcc7fb0df23f927fbc47d08ea20047d2cfa510093fd63f4812b00b2066a7dac6551f693fce511856714493fc63fd86fd1fc93fbe40e80ea9fdb0cdc19f8d6c9bd70c6c7e1c03f01713eae24687e49fab038c6ef4fa9849a092412788050fda3e963b48fe69fb720147a68fe69f9b1efc4014fb58fde3f1c7da8d671ac635a444b864f0c8e1f9c7e687e91fb63e941a283470fd63ea404c8fd51fc93f7e14d88191c653f563fd86f910021fac09588030f7e3a740ed4d6b9aee36da7d4c7ef0fce0cfc6b183451ad2200c1a387bf06861fa47d4810f1ace35ac3f28fd51fbe3eac4028f4d1f86200474e8deb0ff63f9437e840c9fd738ac5ae8b9316e22e0a6f5c7f70fce0c0418c8f8d0fea03c432d8dea9fd3200418f840e9f871fac3ac87690fda06cc6e04fab8fce0d0c1a38fab1f6e1fac08783631f8620043bd8fe49bd736c43414fdf9ad6358c3f38343068e1f947d58d671f6e35a43f587e91f52043c7f383631f8620047ef8fe49f870cfc19b87ef08e6317c7e1830110be3efa7efc6f90ff53f5604587ea9fcb1d343fd4faf8fce01647d74fdb8c9e358c6b38fdb1eca1fd27edc7ef1f8e3ed444b864f0c8e1f9c0878fdb1006186c3f58d631ace35a47de8fe50fda3f54790836306360dca7eacfd51f7a200418c837306d61fec43c83570e9a1bf44028fc90f9e0f547a6840c9fcb359c6b1864f0c96225c3f3810f1f9a1fbc7e38fb50c8e3f6c401861b0fd63f547de8fe510020c641b983571f9202741ea8e909fcb359c6b18fbd0fce043c6b48fe506320dcc1b587fb10f21d34402877f0f9d3f963f587ef03661f9c3f4810f1ace358c7de8fa91ad2363c7f2831d06e60dac43c83571fbe08646f5842f001e120c2404fe58fde1fac0d987e710063f943ac8dc09fcf1f3c4024fe58f0e1be43fd4dc386320daa7efc7ef0fce043c6b38d631f7a3f7c1b0831b06e53a263308e889fbf1f9c3f487eb1faa3ee4026805304ae09544038fdf013a0c346e14fe3894212327f0c7eb03663dca7efc7e70fd63e3404580ec9fbb1fac0918f369fb7358c6b38f650fea3ef47ed836b063220043fd86f90e993f6e23b87fb0e9a1be44004fd9968619945a24fd796a62d541468293100d3f567de8fce9fa7196c3f24f659eca1fea7e6c8970c9e1fbc7e38fb51ac6359c30f861710063f3423b87fb0e9a1be44004fd18fce1fbc7c68fc90842084a7e7c35f05fe0dca7e6c7e7021e3f347db8fa69f9b1f9c40183450fd60dbc1b58dcb06ae0c447e4c7e71f1a3f227e5c7e7061a3eb47e4cd6d010a03b27e3c2310c421fa27d2c345068e200c45487be9f8b1f9c3f78f8d01da085410d842118e635b2653cfc1066a0cf47cb8d6d1f3b0bfc62f4fc186de0dac1868f969f7b3edc7d34fb59f6a1fbc6b18d671ad2225c32786470fce3e8c0878fbd0fd2160430f861710061fac1a2841b08a60f6c1e78fc110023e741b84fbd9f7a35a46b38fa30fde358c7d48ca70836200c30d8fc51f4d3eae7d58fa49f8b1f9c3f58fc50fde10947db8fc306de0dac6e58f97061a3ee43fa80630fee1a3c3fd4fc39f8a0cfc7e18eb518bd3f163f781bd019e086a7e1c7ef06b63e5c7c681bd0435329e7d48fbd1ad2359c7d187e70fde358c10a8f8b0ff63e9c7b28fb70fea3eb462f836b067e3e5a7decd671ac63e9c6b48d671f461fbc42f87e71ac63edc7de87e90b02187c30b88030fd60d14229836f07b63f027decd671ac63edc6b48fa30fde217c3f38fa91f7a1fac30d8803068a114c1b7836b1b96329c7cb8f8d01da31cc1094fbd9f6e1fbc7d1885f0fce3ef419b833f1f82317c1818fbf8fde3e347df8d6c9f831fbc1ad8f971f1a3efe0de82129f7b1fbc3f3836f06d60d547dd80ed019e3ad27ddc085013a3e5a7dcc7e71e2e03ac04e8f8c9f6f0b343fd8f650fe93ed66b18d671ad2193c3238fa308e61fec3a686f910013ece27384e91add3ec602d8faf81323c5a7d6c2ff061a3e327d5c7f7111a1a227d4c58502ea1fba7d3c7490ff53e9634287f69f471f2c4024fa19e2e3e7e04c87e49f3b0dbc3fd88670fea1bdc349874a9ef3225c32c4f819f023de27cdc803066a11327ccc62d0c6a1fbc0d987ec9f2f0d541ad8d6c9f2b1fb42ed88910ba53cde0f187ea9ddf11bc7774f7582223dd475a8f37015602ea7c9c7eb010238ea7c8c4ad0dfe15ba7c7c1091efa03b27c6c0cf01ae35b27c5c7ef042a31ec10c4f898292))) (q (ReplayFast.packedGroup 6 0x42fa81bd037206943068608eeca06f40dc75150c1a1822f3a81bd037179943068608ef6a06f40dc77a50c1976e430281bcbb5206d431e86390baa193432486150cba196431286cd0d921ad40ee81d9038a1b72b5486d4dbf9b7e42f2714ce2921a5389e71390d49c4b38948704e239c46438a81ed03d14de388270cc9ef1c3138464e38e109b4336846de4e059c0a38226d0cda118c538167028e069b4336846bc4e059c0a24d470188fb1c0137fe6ff8dfb11a53d667ac8e9ca2cf1d648b2ce3110053f1e7e3860f0fdd36de6db87ea9f970bfc7e550a783d6429a74fc03f1d3d32a665487f89ea73d4c3fd4f618a4a3d827bfc5251efd3e3e7c787e69f833f043fc4e8d9d1a1fea770c47b1dc1399e44a8e669cdb39b43fc50fba1f61fa27d0c4c11f4140b681687eaa15f1c8c8574ed59daa1fea847c4ad211d3f3e7e787f89e3f3c7c4014ff788fe3fda792c1231e493a266c28e889ee73dcc3f54dc39b861fe273cce790ff1340e6dd84dc9a4f349c6815163881220028b0c1e10fd53cc679888009ddf3bbc3fc515f84361fba8aec2150fdd456e10887eea2b3118c4024d7d9afa16528abc58f0fd1455630287eea2a706543f4515185361fd28a7c409100145363e48804a2971f1c402514980421f928a3c5d50fd945163c48800a2871e4440051418b861faa89fc5dd0fd944f62ed87eca277175c3f651399b1e1c4a6dcc0a31b7144de2328804a26b084c3f7513388c22012898c6870fed44be6c586dca25b123c3f2512b83be1faa894c1dd0fd537d672f8df4a24f06643f4512583361fa2891c1930fd144862098800a23f1034400511d88222002740ce811001446e1ba87f8a23311544015117892e1f9288ac4930fc9372e6e587f8a22703ac3f3511181da1f9a887c0ef0fcd443615b87f6a2170dac3fc51099b0a0ba2883c3730ff1441607487e6a207007c3f251018e961fea830c66d0fe9359e6b390609c8305dc72050ff837216b43f650fd8af23a8425480b8a1f708d40958192a10306a484050f98fce0d3c7b750f790021d6c87ac6f11e9d43ce34087f6a1e30244877c0330171393e7ac8e4f0fdd43b605080ab1ad943ae6c2869aa1d31cdc39c8808a0c335648304f4d8bbe39942bb4e5f9cbe3d32873cd8d073943966be81a09b47368c47e503da07a2a62871d03d1535438681e8a9ca1bf2bac57750dd95d62bc286dcaeb15d940ee81d8b0aa1b340ec5865039a0722c6286bd0391635435681e8a9ea1a740f455050d195d62bca867caeb15e943365758af6a19740ec58750c9a0762c42863d03b1625431681c8b1ca18740e458f5037a06e2ef2860d037177d40d681a8bdca17f40d45ef5033a0662fe2818d031180940be8178c0aa17b40f455150bba0722c82805d00b186d369e6d38a1ea0234044612500da01a30aa6d7cdaf147142e63fd87df1ff139662fa8e58a16f04740948d70a16b330c65a80be9cbf0f9472f88009d3f00cc0218e9f0fc942ce1e283c71ae142c63f487250e42391c0ca50af8fd21c943908e47032542b62438485101142ae01f80410cd942a63f480630776064a853c7ef015607bc852cf8d042d428e71883cf0f0d42863f3833b01ae03b284fc7eb03b63b347188786a0bf1a4c82f509d8ff61c8c2cc87449ca3153c2a387e50fd20164728509b8fd6027471d50998a9e1f9284bc40f100142562ad85451ae5424e19087f8a1231bf43fd508f894e12c43f2908d811202e2845cc67100d344e2b88d130add422620488009dab1be476a50878ff6167437c8744a10b1be4841c59b0add42062ce87fb0df215ba83fc6f920fb1da47a7507b8e8a1fea7d0c7e71b6212f47d050799e123fe2826c54f209941de7a790758ed22012839cd591ae541c66ac906f9a3e35ca836c0ab0fd941ae04b8d6ca0d33e6479b4dd39ba61fb2833c1970fd141961f38414a0c732e46b650619a3635ca82fc7f902220daa82ec54f0a8e154c3f287e900b2065282dc0590fd14166166874f113e3ef282bc5a50b854156402841b0fdd414e02d8f1ca0a30414827c08b0171322e7668c8b1c7541362f48f22a09702146b650498aaa39ba823c5510a823c22821c1bb2085411609587e4a087047c79b504189221f9281fc2530c7a1fb2707c36f0ff136b615182a7100d37f63f380cf010a03a26cec0db1ad936d625084a9094e1fd40458107063602e26bdc1b3037e1fb42f587691aef39942ed4db783b6078c0408f991b673e5c4024d9f9b3e26626d7cdaf1b4f369c6d98da51b7a318c6bc8da11b6e35dc6d188fd11ee35ec4fc89eb1c1602dc4bb4db39b6636a46bd89f91b6a26626d9cd7b13f6385c4fc8db3139d367e6cf8cff1c16266a6cfcd9f1b4623f46bb8db71b4235e46318dbd19fe25f26d1cda31b3a37ec45f88bd1bfa233c40a88d09af735ec6d68e0d135626a470789c3108e271281eca950b3a2a5a81dd03b100640f43f48247161140ee81d87ef0c2a2c2281ecb092076184c3f7503b9f8e2c2281ccb171f022c5281bcbb91b0a2eea81ac7f9206a1f9c5ed834717b140d65ed8ed117b140ce5fa8d8b17ed40c660187fb0dfa3002817cc071b1e3022805d00b0fde40bc4018c351c9e30ca817cc33186a402c74ec79f0fdd402e61a8f591865404661090111002402c4018e9d184540466108c2320161d64401500d984e) (q (ReplayFast.packedGroup 6 0x44b424e8d051011354e40287170e3a35cc7848e6b1aa63f9a8e8cd830b4a35c43f683e91e593e3e80984210836107c1e591b71c9e0ff469c91c30fda3e247b68f07040a32f47c78c6f1ad9473e250856f0af21bac3798d1d235a473638b8d72a39736c4031805923953b0676086070fdd472e7d5865b0fed47166b98f092389472640086a91e31471e3f6835d1ee2406a8e2c7671fcd470e4028f210b4a3c22760c6171d8146fe4038d7521d1469636491a49afb330c7694d0d89424212760c51f0fce1fa476087e501123d82760c5250ff2147c3f383450fd23a1420d8801100a46dc4498ec0a1d70ea41d18d709a4b1fec40290ad0d1a349269ecc150e76304a69cc75b0de239ba7d1c6470c9e1fec4028f091ae63e8c7f387171f6a44e469c91ad1fca34f433d86790ef61df4875912d1a1a4502856cd1f090e348c24290ad21d235f2692c7fb100a34942438485228243a47f3877b1cd53b063f487fb1d821f9c250859b0df242142bd91c100b246fa8e0c7e92226083c8a9884f20cd46fe3fd86f91b62018c7d591170fee198c68f8f091ff246f645b8e6aa2431f947f780591ec232a404d8f39224246ee848907aa373370c3fa51b58fd2147c8da87e6a36f181c3f7841b100a226c3f4864f0ff2147c3f383450a4a153c2a085510fca3fbc02c820f20ba10ec1df87fb19523ce48d651b59fde01641079152a2431fe40678f8d1c7e3d5465d9120a04b1fe41a2841b100a3c2481291af8ff23eb48d751b38ff23d544338e0ea3631a3c3fb51af9f7a442a7f7c7f90a3e1f9c1a285251fde3e3a8d6c7d71e123e9a85fc7f91902031c85f50258fea1bdc34787509de71fd435487f50cb61bdc2518ef2a00b40148128d70a3573a347a751a98ece1bb48a251a784fa35b28d2c6c71add46863fc88872341468e5bf867316f945be5b18b5f22da45ba8d0cf971ea9467e3b38f4ea3271f9c03190a92326454a8b7cb7516e22e1c5c18c631c122ebc5d6916f1c062fbc8174e478ff2391c3f3519d9c623b0a8cdc6270c6a4152763cec71d0d46663fd87f90fce1bdc83d8e479e721a3c7238ca8a32f105c20f9195900a18b43f751938306083c88951918c7218a482a518f883620147848fe69de71a3c83050338832386a686cd0d1add367e041809b1ad9386e3fc8f97217f38fc7aa5035900242d4776c30b223d3a8e5a38b569b2b2d1c5ad4e059c0a365286ad0d51b29364e86a8d92a1bb2af486e50db957a436a81ed03d1555430e51f8a58a18b28fc52f50d7942e28a270cca17145d38467088e189c0b381486b90c521863a8c7769035217e386c6cf90329f1f147c7c74d9f9b3e3bca6d0c61f1005368e6d18da09c17368c7054da59b46369281bcda3206d38166d18e04a1af368c86b50c59b464312861cda321853a8e6d18ea29ddb368c77650359b4640d285fcda3217d386e6d18e1aa067368c8194ef39b463bca6b5cda31ad540c66d190309b3f368c6cf518d8c861de28c5c6430ec9462632186b2a30f1cf433451858eee138a8c1c7ab0f5146063d584e0a2ff099421b517d87920aba8bdc3c9036145e61e4817ea2ef0f24008517587920a228b9c3f7027145c621984309b531e9c2d84da59b4a36a281bcda51365382e70590369ad735ac4d75031a06226ba6d0cda1135d40de6d089b49b3f36846cf500ba01630f2806cc17201940be8178c10a183430481b516fa1822f9a6bccd7917cd35fe5c68d7e9c0f2e34703516d9716381a8b5cb6716f145a65b28b789d3b2d9c5bd4d919b222d42863cd91169d36f66de8b4ea19b433486350d3a1a6431a6fdcab51599384e55a8ace9b7f29a46df50bb94d242ea6d7cdaf14a1385e6d78a4e9c1b383470b4da99b52384a6b5cd6b132936866d08994a06336848184e01987e310a6ffc8cf1bfd366e4678d9aa06f40dc5f44e03a06e2f926d0cda112f936966d08da49ad736846b5500b9862402a806cc1b201940be5f8902ea1832ecc8604d79976243026bfcb9d1afd381e5cd8d7e9c5b2e647164c63972e38b2715cb951c5538265c98e2a9b232cd46c84dbd966636426cccb311b3138865978d989b2f2cb46cb50e39656365a6cacb291b2943865938d949b272c946c950c7960e431a864cb052191432e58190caa0772c0486550d995fe4362702ce052075435657d903a9c0b381457e50cd95d24332869cae72199433e57290cea17b2b8c86750d195c2434281ccadf21a1437656e90dca1bf2b6c86e50d7a1ae437a86dcad721bd381670290daa1af2b64702ce051575431655f8e059c0a2aa2861ce05155936fe5408dbea1772a0c6df4e2994fe38a277aca7d1c51389e53d8e269def29e47134e2594ee3892711ca751c493a8e7518e22a07b29c47114e059c0a40f2751ca731c0b381452b4eed94b638167028a3ca06b2904702ce05144d42fe5158e059c0a285270dce051431387e4fb8e1e9c3b27d470e5033a066386a70cc9f11c3538167028e18a06738144f94e1793a2385a709c9cf1c2d38564e68e149de73bcc7094e119392384a702ce051c213bce4e58e059c0a26b26cfce05136136966d28d9e9c17382c6cf4e059c0a264a818c9971c0b38144bd4d6b9c0a25fa6d1cda31ad538be6228e2ea023311c7174dff917a37fa6cdc8bf1bfd40368068d9b202140be81790311de62fcc81950c1a182) (ReplayFast.packedGroup 6 0x442c872909321463fea6a9c5250ff2147c3f383451d821fac3f48faf0fca3eb409786470caa193c3fd88010fbe148c449851d1c9e11bc21d88051aa61fdc85480632326444c8a987ef19a233ec6488c671bd210d48bd917d18d206ac8bc8f3905860afc3fa86a90dee47248a28e6b1aa23a348df8d171a2a45528bcce4f11261fe428f87e7068a1fec40087df1f5a193c32a86470a4a3b043f587e91f5e1f94237843b1aa604bc3fb90a900c6444c668915319f6324463391931bd210d48bd917d18d245e48ba8f7f013a20147638f670fea1aa48e491a90cbe35446f28cd502fa34547da8d7298d31fdc40281af0df2150c2aa84a118d20b1c7848571221a3f947f38d5b1bce35846b94d538ff21fec23788011d821fac3f485250a3e1f9c1a28faf0fca3eb4323864f1c9e354a8dfc7e90fce444c89180cd0a1603540d191bea37b46f47f24ec78a3e149476087fb0fbe191c21c8ec70ff211bc402843b0fd219543f383451c9e444c76e912322a633447e782ff0356068c67d8c671d0e441c6f48e5f0ed2320465e835922e21fb47b882611a49354e40287df0df2150c2aa8d531e1222dc7f24fad9f5a1fec40087df1d821fac3fc851f0fce0d1444985251c9e191c30487ef083e106c2108805215a10f4718843907b20f6c8e48fc90fea372c8d98f39197a32ec1af90531d0e1da43f681b32241414e2cc87df20a61c9c76a50ad9f5a18243f78ec10fd61fe428f87e7068a14940459024a0a71fdc6868f910fca414c3fa4ec788421fac3fc87e7068a409404e8fc90836201420f8e4f1f96441c7638cbd19760d7c0e481291d0e1da43f691219f123c1a8e1c6f70fe9451e68e91469f5b1fec40087df0ff2147c3f38345112614943f48fad1c6210e48e487f518f6470c3fb4c7b8ff21f9c03182c31951470e32385250ff2147c3f383451f5a10e444987fb10021f7c71891c90fea46cc6668ec10fd60f6c1ec843d0fd23ebc3f28d0d0246393c8e1880518f602140e790e51ada0b041658cbd06ba32ec1af8e870ed21fb47838f891ee233ec657c04d22a531ee8e188050c8e193c29287f90a3e1f9c1a28fad0872224c3fd88010fbe38c421e8ec10fd61fa47d787e51a1a148c28e8c7b1e7232bc8908f4f20f639ac28084f70ece1c5c39b90ac995f1be44004c7ba2221fac0918faf0fca20048728c7b1bbd470e29287f90a3e1f9c1a28ec10fd61fa47d787e51f5a10e444987fb10021f7c71891c90fea46cc1ed8d0d02463eec7cb911118f6377a872c7f90fce442c7078dcb195233346b68063061a3bcc3fb4d758fd63e647ee50ad8fca410473790ad1ae546be7c48efa9a4b097c77d4fad9d821fac28f87e70a4a224c3fd88010fd21fe41a28faf0fca34340458faca0831f94820888d222d418e8839151199a418a6a9c8051aa646b27d1c76920313b1e3f587f90fce0d1472784211f963f247c291071f9e32e465e8ec70fd93eb63f581231dc93d8673285709ff71fac7fd87e6a243194c85191209dbb3b043f587f90a3e1f9c1a285251efe444c042809d1db941863fa84a30cb641827f7c7f90fce0d143f583cf1d0a108471f8f55202a4096888820d22c147063fc910b1c1e333471f4e858fd61f9c042911118f645828dbc1b51e6d340626b8d00a2433cec8ccc7bb1d85405604e9014a35346a44004ec19d8210f421d87f90a3e1f9c1a285250ca6193c30b86070fd21fbc1df84210ff6466440091210a4a1fe428f87e7068a46dc760843b087a194c32786170fd20efc8cc88010ff63a148da910b1e7241ec8489162a333181c3f7841b100a108476086170fd20efc323864f0ca610ec8db87f90a3e1f9c1a288930a4a393c8cc87f52366470481287e51fde01647b08d9f041a034c1028ca906be0d641658e870ed2471a812c51f0a4a224c3fc87e7068a46dc760843b0ca6185c3f483bf0c9e46643fa86070fde106c4028e3d07761fdc3fd84211d0a191c291851d1c9e34e48128db100b23eb48858fcb1f46349425091169f5b1fec3fc8f391da940968db8ec10c2e1fa41dd87f70ff634e428f852511261fe43f383450876194c1df91c10c9e46643fa91b30c0e1fbc20d880507723a143238cf50a4614747278f7f222632a4640820f204a083406982051f5a46bc79c82c10596360c80287390e761cdc83d8d7121d642b46ba90e52386201c3bd802f05223a1c75d835f195d35d60d18d75100e39fc01b82911d79470e0698c810fea1fa489290e50246201c8a0802f0522470c75d901b195f32bc7c64d758346201c6ba802f0522202475e84b70cca44b28e0c7fb0ff21f9c6868ed50fca3ce402c8ca89d83193c76051b58ff2147c3f383450a4a0c643fa84a323963dfc8898cd118e238fa8e7c09d212e32ec6b64ec18ff61fe47608477236e147c3f383450a4a186c30b86071d861fa43f783cb083e10848e787e500b23d848da8d9f2382006c00a8121060235c47aa8cb91cb21fd41cf8ebaa39f14943fc851f0fce0d1430b87e91d0a181c3f787fb236e473c3fa84a32396470472cc6fb1cb1473e30387ef0836201444987f90a3e1f9c1a28ec108ee186c7618e31236e149430b87e91d0a0f3c8a0841f079639ec32386530ff6148c28e8e4f0632370c8d98f3905861fdc8e791c1075636c402c8f8f23a2354c8d68fbd0cc61cdc39c8fab2262)))) (q (q (ReplayFast.packedGroup 6 0x47c8db5233873e0f7c7964e8d8fde07047465231a45235b273cce79017548be0b990069a47348c88b522d96aa21945a9522b96860a145a252298102377c63b80be9edb39cc2538f6d0171422684886f92111489e6ad8d72a44b25dc05689789ecb3d943fd5223805a02a405d522196fe21ac5be521f874a35c2824c6f32091487612487ed1f521d046fa521ba122447a90cc72f1fb5485e5a1865f16893aee8a888631d7548565bf8b7d05560a944035213874235c2908c7eb02463b927aec30b1eb9483e1f68f32a41b1bac3798d72a4172d541478b52a413478c7c69112a40f464c3f75205911e15e2901c1b31ba9480686c8bad21c238245a48b8516b22db26dcc4eb1b71366e6cd848b1bfd47fe7c691f4a3fb35242a687e8a3f715d444e856ea3f33c5c42380f2a3ef330c79651f59e9220a488851f38a8615546b98f090dd63f928f8c5790ade1bcc73251ef8af2227c2b951ed9f1a44d28f5cd6d037a38ea8f4c3230fe9479e05c905f21321fd28f2c4a71ce61fd419180b8a3c70ce41a58d6ca3c30c8c74f80b8a3bf15442a08d72a2eb00f48ba51318d1e44c284cce73006642642b751dda1da030a8edcb7f05522df28ecd0ed017d475e8768ed2a3ab25dc27589789f1f2b047c751d38fda43b479983f11ad9386e40188b11f9939c673888010bd61fec37c91791c35341676886c10fce44c63fc8fbd86861fda87dc7e900b243ea8e8cdc71b1e3d8a7c7d0df21b2438275ecf3b1156450a73fc03f1d7202e2890c05100ae201a829c04f00aa201a7e4c8010bd63d3c2bb876d1ca540fe81f88049b1313b46c48d6c9a4b1da46924e1b9002386c72a8efd1e7542b62f58e651a2934963fc8475100945c625387f49beb1be42f591791a294636320918d1be9390672091529f9f32ec7994e559a2a15c43f28e731ca936b65f08be306ae0d7c6b64fc386363f0a855c7e70fd6048c0458faf1e2e377c3f2806303d21fdc6f280bf01861fd477e86f70d1e196c8554f678fee44347b38277014e02946d690ec9ac330548598c129bcf02fc6f28f3f0fe93f9e402824d0fdd379605f8821018546a6048812b1bbd3b1e12487eea2eb00b44034e8389a23a0a68ac577111615c268bc7e5006609e402f8e8aa37f1fbc0dd8e8d82da401a8bcc7150e363992634d00d201545f60c090069bdb1fbc3f581bf1bd941665a1827b168931ee52a817514a5342637c87fa9fef1fec23a88050f2a1cbc7fb4d0b9a16342270dc7570fd615dc2b88d4911163b9c7b6c0910fc9342668490189baf375c7b687eea2f7096c7b651938fce3e34888519d8c5a3e643f7825b1ba935262a9812f0fd5398613b91089fbf3f7c3fa4d538ade344c6a9506190021da477091991e9d3b763f5808b213d46d6893820b1e6d371601b8dc4a2b320147bd9158a39f1fac3f6842103663e146ef83d907b63e247698dd51ff731bc6618d6c9de72a948098aa69d832dfc5be8ec10ce2202277fcc151dfe304a82ac62b0c7641526baca250296288a7ffc28b1ffd32be3f48171195d46667189198a02b3ce483d50338bfe15246864f639d523d8a7f7c5ff0a9e34328e0c5ff1a1a150c2aa8f0899e7054c6748cf30ae212bc8a84e85a20a060c8af50e5935603644d44ec196fe19dc5be4cf19e6633c47694f1b9e361fda644cc891ec53eb632987fb0a4a147c7d68ec121ca1fe43f3834508ee1fac1e78e8523823ce42cc861f0c123b0c3f78e3523763fba872cec10fd63eb41e787fb0ff2147c3f383450a4a1fa487281231d0a3b8c04e9033100a1f5c292851f0fce1fe41a28ec10fd63eb423b83cf0fd2439474281231dc640547d787e50ff635d47798ffb0fee16848544d758a4a1fe428f87e7068a3b043f58faf0fca3eb423b83cf21ca3a140918ee3202a1fd4251809d206620146ba87fb23823ce46dd8e4f239e424c18091b51dba36c403187f70cb6418473090911a9234648ce911ca39f3d5466691ce9ff7149428f87e70ff20d1476087eb1f5a11dc1e787e921ca3a140918ee3202a1fd43fd91c11e723ebc3f28ef30dee1fdc83d83bb0f7a3b0a80ac7f9063246cc1d58ccd202940ce3fc84772065439632987f90ff6149428f87e7068a3eb423b8ec10fd60f3c8728ffb23823ce47d787e50942166c449919322f6150c2aa8e1b100a3c2463d87f50df639aa63dc7f918f641643fb87290e423b0a70dc7f90a4a147c3f383451f5a11dc76087eb079e3fec20c8e1b013a3b928bdc59b0ff211dc2b790910df61fd418c9162a33b3c247ed51938ff21fec292851f0fce0d147d684771d821fac1e790e51ff6470479c8faf0fca166c4498d0d0df2150c2aa9193100a3c2473551938a4a1fe428f87e7068a3eb423b8ec10fd60f3c7fd84191c36027477250e58a4a1fe428f87e7068a3b043f58faf0fca1fec2cd8fad079e11dc449812f1e4a343484886fb0fea0c648b14d539aa23c227d6cfad0ff620043278d530c1216243f7841b100a1f7c83cc54b0a7e41e26a9cfad0ff620043ef8ec10fd61fe428f87e7068a224c29287e9025e354c87287f70776464c63d87ef0fea183435486f721463b0a873c73b21cd43963fd88010a4a1fe428f87e7068a3b043f587e91f5e1f946a98fad025e193c3ef88930df2150c2aa90e51e723b548d587bd0e524672872c7f90fce0d143f58faf0fca) (q (ReplayFast.packedGroup 6 0x481e38b90732379417e045905e9b9f06a42ce880122ce1be484091c91e76344c6a687f52356373c903505fa0be19343fd8e351d8e08dc62e87230e4e200c3fb924f079e38c440091c90fea373c37c8f3a9b9f1ab49224c5d8ff63b1c62e8dcf1d26424437c86fb229e1fd418c87f89d2731748e987e90b3a417c32687fb1c6a3b1c11b8f251d263b943f7861121f5373e62e91d30fd2167482f864d0ff638d4763823710021be47928e931dca1fbc6e78e950fee18449274e959e523c9c4014dcf900238d47618ec50e42373c8e487f721cf1ab492287f498bb1fa482f864d0ff608dc6ed83cf10061c843fb806318ba3c5c1a187f898bb188c4014ddba3a61fa40d481ad0b3a06943fd8e351d8e08dc40091670df247247ab8f3b1e4a1fd435687f9248a1fdc79488b70e3a46f440191ab07b20f6c1a28d831a263d6c8d9910b095e128416087e500b203cc8a991031bb63d146338c8119f60a5414b91a1100e35c44028c5d21cd417e32687fb1c6a3b1c11b808b20be1c8c45087270e321c7c40187f7249e0d3c1e78e3107b63e1c4008e95247e3c643fa8fc30ff13a561e788010df2492474a8d72a0bf022c32687fb1d8e474c11b87e90352167482f8ca51ce63c4c6e491e723d215bc8fe85b71dc9479e1e783d51006183431187210fde47fc3fb4f13a3a61fa4045905f194a39cc32687fb046e200437c8f13210247f42db8ee4a40f22dc3fb4ca58172030c65292069e2720048b38cab1e763bf405f92078156028487691e306761fdc7948802a0bf08dc76391d30fd206a42ce808b0c9a1fec71a905f1b92481c761871b0e2a3d1c8f485711a2615bc6b991fd1ab23b9478991e71cd53d1e73980b9063e1fe2903c3cf07aa200c3068623240d417e11b8ec723a61fa4045864d0ff638d482f8e911d85417e0d488010df206b42ce81a51c6a459c9248f3b1dfa02fc05c8e73210235348d588b720be1fdc3fa80631e8e3d9a92dc03f0636031288ac65b222949666da87e4a4af200c72791189e373c6c3fb525596860a045a252539cca494a920c5770ae234548fe9240a14b42943f752418fca016c9205253a3a23752928c7e509423a8468f91149e37016c78d4c619e2e3184888524f90060d3c761524da3ca1f92925cf8d22b949268b38d131ce602e477e9005880a3cea74ac3cf100238c48518f4f1dfa356c72a4ec784e2474a643c0991dc9411603184a1208a4902786c7230fd21c843fb806322f217a42b88f25248312b43fa84a10fca026425784a10fca09e4881510d9b8e15da7a8cf5110c644328e9c23723a649043fd8e351e1a200c64383cf21f5321e11b91d3248220042ff87fb1e1a200c71a8c8721f6428c37c8800a1f7200c7938ec29e1b38d411b8f0d04e938d671a87251005321e11b8c8704ea3c3492187f89e1b08dc39190af0e2a3c343f490fb1a921f942fd84a10b3647c43068ec6990f08dc40086ad0d521fe43fa92450fee1c9c38b871d0e42200c78f834507b23d6c8858f551c9e0b0416590fb0fca1fa411b85ff04ea40fc643845f238a360c92381232246449c74a804d21d6324c8028807005e05a2923c5431a1949163fc82c30686442a921c803079e3c7a920c2370ff64904786880308f61fe28e2d1c5100949063fd92410e46200c23d87f8a4834904401847b0ff14906920880108fa1fe2901d2030fdd490611b87fb0fd2474c857812b0fca47f43008d0c9d2f41042448d6e9e1b1c8c7864edd900242d41858f2c9e1b1fa409190aea1573bf405c50619e9e22d47474e359c6a1fea844c7e9024642a28eec5770ade399473991dd0fd947a637d91e9211139468fe8e511dc9487608f8ddea07f3dec81f51d3846e474c30e88a31006022c30487ef243a09d423d87f8a43b09ac90e87f70e4e1fea90ec803069e0ef48fa82051eb5474e04582370fd2474c3de83bf243a09d48308123224e42ac7818ecd0406181c3f750ab846e1fa4091808b0c9a200485588051e1a1fbc303921107b61fec37c87f91dba0d1477e8f5b24524682855c801046e1fa409191270c9a09d43fd86f90ff20d148cc8f5b1e9e080c3b487ef0fda181c30590aaa0c31fa48e983bf243a1ef483083cf1e3e1fe2830c237243a19443f491d3077e43ec3f2808b10021fec37c90611d2e3c343f687ef0c1648f43fb87170e3a42b2830c8010ff61be411b921d0caa19343f491d3077e1ef404588050ff20d1478f8f5b20c2428c1ed87ed247f3bf47aa80bf199a43b290ed1d308f61fe291ec34f1eed474e3f4808b046e200c8e98801247a09d430686230fde1fec39087250fee018c8fa820120cd48f640187e9011608dc3fd87210e361c9438a90af0fee43ec091812d023e04bc03187e520ce4794326860d0c4619441358e990af21fbc8fa91f11ae2371c10487ed07d237528e9c803046e474c13a860d0fde093491e87faa3a7200c3f4808b046e1fec3908725215e1fdc87d812300c61f94833923d10c2183431186510fde47d478b8df5019e035c104834b23a548f63f48803046e42bc09186f90e4a43ec3f2812f0e2a1c6c3d987b90116201491e87ef243a19343288649210a34546fa8d7b23ca371c7ab8dd4a47b18344015213874e484a91dc1fd1bbd481690285769d8f3b1c3f652398a863c2291bd0b31c8544be2aa8663225d48d61f38f2ca36f) (ReplayFast.packedGroup 6 0x3c1c72f9142a50320147bd8e38a4ff0c643fa527d954a43fc55351ff8fce08a48ff527b817232dc0614ca58fda06cc65251afa35e1fb293bd2770fcd3a8e5b4922d1d4549e611491929c573ebc3f251478fda1da48a38fa29b3b03446ce4e2d9c5a43045d68e091c5648845c04faf8fce08fc7d75277a21e211478b52758ff2441c43c910aa4e73cdc41e912a9b030d7c6c04fa39f461fb26c0c357234a36046b64fb98fce08a47dc4e338fca1fd4719915104f612947d54fb19f621f9a938c7e5024e016c01b82790132440a7e7ccbd1f9d37166e287f4a4df200418f914e9ceb1fdc32d8e74a4db1fec83d91311c3d36be8b38dae98eb31d46b6526b8636442a934ca43148a28ec6ba90d6a38b20143e991c4a4cf43b475c80baa4cb179c83e52638ff236fc3fd52618fce3c5c7a4834d1f19497e73980baa4bb363c6b8511da29e32d488e4ec993563b244d44f6792ee028c4bc4f139c3a4932652d0ed1e6544ee52a857d14a543065d790c11c0644ea78cc1bd1bbd394e6ad8e52a47f1fe473984a70fea0c6c73cce79017141662b888990ae537be3fa87f704f637ba915d22b20b21f9274ac0871ad944ee5f7902ea11b00c48464ef3954a2a9c77985ab0fdd3af675e8800a27f1fb489f88ad227547861dd8ec29f0715842b18f831cc9378e7b18a22a3630eec8d887faa39701643f2854f239537766ee8f48a2ef0d6c62f4de190020c041f08f2c9f431f7c3fd4e579cae3e82632c3431e2d377619f8f8ca3fb36ec8fe85bd1dc9346640086ff0d523cea6edcf390ff5390640286350fd9373e313862d0fda0f8c4024d63876e358a67ccdbb23fa16f46ef4c8f991e33e279ccf390ff1416e30c861720b61f9a8fcc6011e45395604880c49c3f1a4c8854e199006189c8cd87ef045e3aca6d1c7f906aa3d526dfcf39221545be05c92319ce64212643c7eb0256321a7e4cfc9246245ba70bce171b7d42ee70b90baa42f485c6d14e0ba42e382a6b5d2171ad540c690b90309f0f3e1c70c4da59b4a387a81bd217206d38167c392171c09430691890c0a1af3e1c86b502f9f9240ba6bcd2311af1380e9188e02a49b3e1c50d51dd9f0e28726d3cda7146d321e64387ea9e8f32f46668f14a1fb17f48424c5d8a9e42127dec6930d1e3ef48854d178bfe43fc0d98f990fda1da47d99018a2cf459c1eb88009ce317ec2fe85ef0bc6425c3f6808b1b8207b405f4dc79cca371c6e94f2988fa200484287faa0a717dc3f687691c6d468673980310ae132161df8fe49d8f3b1c401517580b60d3c78b4e439cbe1da47214c83990645d2676c8050ed2453267cccf919d9439e3f583cf1e6d383608d81251ae136ae72787b51eb536be6dd85c1242143fe0df90ff0fdd385e6d38e17147636bc51188511449369690b8da5138a270c6d58e0ca4432e3c9108b90a4632f248498bca9f931fec6078e351819369e6d38f87942247f4509521791f2485c3fa84b111ed485e47c804311ed36be51a8dae9c1b40dc7065059a0b2485c3fa51e7a1da496a82fc4a10a9215ba763c3cf1d85489e40086011a2615c49138f4ea3a708dc8e98ec70ff638d482f87ed23ce1c8c45087270e321c7c40187f7069e493c7c383cf10021be471883cf046e3f240d39231079e200471885ed2392439c8515231879e20041ed8e31069e022c91890a31e9e3bf43b487f922163d5405f80b9100a0afc6428c5b2342414c63a80f2a46320042f088ab22863bf47aa80bf0172333465e815b24613f267328fc8a3cf417c3f687fb1c6a3b1c8e982370fd206a42ce91e71abe3ca492b872122f21fdc73886f90df648344008d170fe93ca68f38d5f23a61fa40d4859d20be1fb43fd8e351d8e08dc79487f718ba45e473886f90df6483440087f51a2f1fa40458d170646178c2a190fc9ce3474c3f481a920be1fb43fd82371d8e38d48f38c5d22f216747868e710116178c7a38570a3cf1fec76391e723ba424437c86fb229e200419187f4a3bb479c8e987e90352167482f87ed0ff638d4763823723ba493478685e91006493c79287f70e2e1c747328d150aee1f9404c85b71d9949363f68e35011649347728e55249e1fdc38b871d0b6e3d3272ac71b0e2a16dc7a6524da3fa04ac92691faa3bb1fa482f87ed23a606a42ce87fb1c6a3b1c11b91dd1e1a200c7938ec2a3bb417c3f691d3035220042f5859d0ff638d476382371ce2022c4018ec3249e0cec1a687f70e2e1c748ee8e6523fa39547728efd0b7e3cea8f3d1d30fd206a42ce905f0fda1fec71a8ec7046e3ca43fb806323ce200c1e78e3107b20d3c4008f5b0df217ac79d8f4f0ed2201420d91f920be1fb48e988010bd61fec76390451b9d47e63f785eb0fd2022c77e91f90172395473985c90b9e15bc8aa91fd1a9a39028f3c7e91e521fdc03191d30352167482f87ed0ff608dc38a917923ce1be437d920d10021fd46c18ddb208a17a475085790fca47f42db8d19013209e48588ddf1bba45246328c7d1bc245dc0e38de30412188c8fa4ddba3a6417c3f687fb22f216746ed808b23c1479e8e981a920be1fb43fd91790b3a08dc7868e710116376c72a830b23cd376e82f85e30fd93ca68e987e90352167482f87ed0ff63ca438b88b70e3a200c1e78e3110021be42f590ad23561f9404c8ddb24913a4e434911c98bb200c727834f1eb5))) (q (ReplayFast.packedGroup 6 0x45ba730c3db1cc1496e3f3808b214206cc71d8ddf22ce0f3c1ed928f1e7620047a790ed1bce472492d87f4a5c32d647048b7317054b7e11d92aca5bb106c1129118a2cb1f9c044823d1e2d3ce67688f3924e93fee05c8ffb0175459e8b39164a5b73e342108f2a9ecb3c247b252a3a1261aa43fc87f508f60d0495152d98f823f9296bc7ef0ed2201420d8f2b18ea40a2945c7ef2516106c0c28f5aa5ab0edc20f8f5aa5a71f4c83e50aba17e140473990aa9c630f3c4008e310fbe1fea968c7f906063b62967c7f9068a4b24083830324f14b263fc8107259202fa966c31b21e14b2e3f38345020e4a5c88851498fda37547c48f630aed37666ec88192291420637c87fa99e734e43f24c8fa00e3cac6478c7508d54ade28292b6a0c3418440052c98ff21f9c1a2911118ea3d52742ce350e423d6a953c6f91e9d31d66678cbd18e94a8e161910a9c630f3c40085f310b607440eb83db03b238c430b85b70b66186430387e90fde4a8c21e8439087e106c21088050ff24a9c8a9912720b616743f28e8524f2444480e8205259233cc7d6865909424202679ceb5253202fa964c42123363f3c96492bf9d1e397c95f52c9a1263d52742c59d0fde1f9c85f810d01c219647bd8e84a54f1fe430387ef254610fc30c87e710b60764107810722214a8e1e788010ff61be43fd86070fde18643f386170fd2186c2db83cf100217cc42d81d103ae0f6c0ec8e311e763d3c72f92a32392424c3fa87f9068a4a9c85f810d259220142378f5b19e6033c0708f97250238e432c82010b3a4492679d105258b062c89a52c9879e200471887f90fce043485f83450ff63d3c3f787e910b60f6c3b492c9258a33cc7c69104a5931fec842859b208a19643fb92c78f8a46f2679c7ed0fce0f3c7188f3b0ff20404085810d068a47243fa90931e9e397c3f787e910b60f64962910501a63dc416083592236110c89191530b3a392c1008cf31ba94b1685f87ef10b603847958f7b0b361962953c6190fce1fe41a28e5f0c0e1fbc30b87e91f5e49e493b911118c21f9402980c91fde3b6440287691ee20b041ac91069ee31fb47b88dd51e0e095405888069db31fe4237835b1ea9496e3f387f9068a141c0839085214249e492d90ed197a1fb48d987691db14a8e1e78e31100217cc79d87fb10b6075c0ec8efd0c321f9c30b87e90b7216dc2f9859b254639cc84c90850fea058c63492a6a54702e408387f8a53343b494c92a29907379464180b8a5871f7c3fd52c190021da43ea8e8e9ef7096c7bd87ed0c7a201295fc7ed21da3cca95ecf390d1e46e295dcca9192a3d52846c31f211945de2e7919b1d5e38c41e78f4e9c3b166c84286f90aaa474468a50c588e620126c8cad31b4a28c46d38a4714ce3bd45598ac9217a432470b8dfb21a638846c88b4d206e38547898a2d1486298c77b8ab1158a40e481d90e316962d8c74e92171c22435c8628e23155e2b0486f90d921c22d245af8b771c0e3872707c1071c1e3fb41819176a5730c448844e0f8ff2383c88583111f2d4ade77e80bea56b215c89552b38ff61ccc78491cd0de241ea682c80107563cb2634c6f7253534f630f88029c0320147008d3d18d13d463f581b3205a33f684d904a99ef1fdc67b8cfd1ea14a6e71a929aa297201474388b922953b467688d050fcd3ede7c48fb722794ac6725912499a3401c668915ea45b2dac9168b68a55f47448f74d558ff6347c7848d731aaa3f92927ce350e46493a7dcc7e71f72478c1a5808523fd4ab640183bb06823b0a955cf091ced49761f4925c9d2b027c74a52a98b3615ba7e9c03f1fa61fd2953d1cb22453e9620d8fa49f573eac04b808121da3ad405d5195883210848ca4fab8172030c0508eb49fa739cc0188fd31f554a962539084a2df34348b752a39ada43b40578fa2a5431f5476c87f8a53f1fb487692671bca31cc7994e61862a025c1a48e609e3f200c23d8f1ea53b1bdc83d529ba36241ea94cc0a31f454a5e061927b18e938d671a87faa52b0d14759529380624a46739856e9b4f369c52651dd9b4e292a6d2cda523b936e64bb8979244a36e43f6528f8ab21f9409a85570fd534166828353100542fe08485210fcd33ce0a48cf2a50f1284943528da51a1fe2903c71d240d482690487e6a3e747cc3fd51cf883e473a8e3c359238d41e644c9078a47f128491f5229a4521faa8cec635233931fe63f90bea35b46b43fd4e5b9cb61faa8bad1750fcd42261219088a48711f492152478bfe491a62ec5f318b93db62568f6ca36f46dc3f55099807e4262821d0430fd5479625091e4a47b091491e5233a46620028d4d1a90fd5405671a9014a2f717148bd50278bfe409a686c5ff1a1942c639190b0a4e749cc3f54dab9f8e36aa8fad1f50fcd46667e39198a37b46f43fd4d398ab634e26cdcd9b0fc94a3619a8f5b199a3d52945c7ef049a106c80352898fca12e47d552878d2248fa880d101117241ea942c3231e5d473638e91cc9d472db45b78ea316d53a6e18f90931d01480619a833d21d949a62cd87d71ef149362cd87df1ef1387681b8e151c3a49343f68ad3244a40e490b903b1c22438c7c39269169629745ae8e2316e22abc5c48ac118c6437c90090c09e031f9426c84a71e01408e91590230fed49e693c87e6a2cf459c74d528390021bfc2fe8f3aa287) (q (ReplayFast.packedGroup 6 0x1fd4848873f058637149388e771a0238ca85ac08b216a041c3fc4d7590060d3c84486090c2e3f1c7579167079e0f641ed8ebb0c3a1fbc0d98d751ba63c1c05588010bfa476e40087df0b36196485f808b232535d685d91a71b4a369c779902310060d3c30486171f8e3abc8b383cf07b20f6c75d88010fbe2be455c8a651dea2acc5648d75146218744e287ef21ca40dc70a8f13145a29245308ef715622b1486790c915a640e481d8d99169a37ec86690c70366166c8ed8f8d1e5609242fe8659217e022c8c951dba046476c401834f0c12185c7e38eaf22ce0f3c1ec83db1d7620043f781b3172218742cd8c9f1faa092412c8b2321c62d2c5b18e9d22da4bbc2ff808b1bbe055c96587f8a5df20043ef9011185a200c32c90bf25de1bdc92d52efa5da328461d87f516d6482c5ba8b5d170e2dc43fc8bed18c62e0c6d68e0918322eb49774fd5993e32943f74ebb90021f7c3f781b31f8e3e0432290071e56035c7c68d7d1f12329472f8cbf196a3d3c83090910fea3aec67b81571fa935f66be8dd4a0fb48149158e991006422430487ef0c2e3f1c20d841f084220143eb907d0c8a4b9c09490b71f1246741fa83e91ea2459c7ab507d8c121fbc401841b0842107c72781b30c3a1c6438f8fc720fa20048e28d8324fa459c1ec83db08723e246b892cf21da3c1a967c801083620143eb84211c9e397c7ed83f50e7e35b47a780850bfe4b3a83ec803079e49f2902d22b1d32200c84486090fde06cc30b8fc7240a41f41e78dc0a0fb18243f781b30c2e3f1c83e91671b81481674c8803211218242c4858b0e321c7c3938fc7069e3abc7ad9167079e20043ef92051ffe424437b86e90e7e1fd46b992711b8e20147908ced258234fc69993031a0237e484986a70f5a1fe46b791871b8a12246f7912ca40b18d4402846f0ff148ae7e3859b1d32200c1a787ed22ee1fa438f87190c12187430b85890fde48ac902919b0c6a3d6c402846f0ff1481640087df0fda179c75e8803240a459c83e8f5b1ffe1bdc374873f0fea35cc6e388051e4233b48a392c11a7e4c0c3538fb2a6073f0c3fc4dc788de1fe27ffd1671002179c7a78769100a11bc3fc507d90021f7c2f38e4f08363c84402873f20f9481640087df0fda179c4018ec31d5e022c81292e51beb42fc32c522b90063b1c23b87f89d7b200c2f18e650aee1be44008ec708ee1fe28bbcfc71d32200c1a780630b1a448c844812b0fca45dc76384770ff145de2f18d491f8e166c401834f1002421468686f90fbe34542b2855d22ee3af48b391991a963abc6b98e4f110e35747904ebd9ce6022c4008ebd1dfa42ac82886589d333f1c3db861f0f72188c30d860d0fd2419c3f587ef00c605c474c816b22463524091812d0256392c3f287fb0b3648ac3f68df5240a2002915c7ef0fd6166c91588050e2a363438d8d7303663ffc2fd92471fb220047b183e91b8e494c8ce82010cb242fc88991e386861fe27ffc7ef0fd606cc2cd922b100a1c546c6871b1ae6022c6e08fff22f23d8c98083e924a63c1c10080ab0142478a980c08b100217f437c92491eae42fc082919d0cb13ffe2cd8fff100217f437c8d149fff1fbc045859b240a0fa41ea8fff040247d408387f89fff022c3f781b31baa3ccc65290a7198e035c882522b8fd648ac1ef92050fda06cc12c8f330116370405580a107aa3e348f1d1e32209481638a8d8d0e3635cc8bc85e324aa481468a87f52122022c739832323ca3aec08180ff1ffd4a169028d15250a1fd27ecc5fb1d4148ae38d8715100217f437c8df51eae44343f681b304b237528eec27323a5378e6f18a24a2772db4716d2ed1c59419e3f4806320cd432e6ed8ed12215382e6d291a71de6408c9768a31148e298477b8ab1158a40e47058e151e2628b45218a5d1c462abc56090df2196438c5a587ef15f2439486c921721c238445a490d716be430c5b8903d1712436c6bf8d931b2a2db4716cb851c59385e3f781bd1f831fbc0678f2a9f3b3e747f68fc09f3b0d6c7ce4d779aee1fb293ec2430c2e18243f781b31b813aee75d87f4a177369c85d927d0fde385c89d8a6ca4fb369c85d8e1718f629aa6d3cda51b4e28c493e87ed23ba35d451d527d9b4a369c7f98a309de73bcc93e87eaa047408c3fa922b1fb21fda85dca65217549566a28d411cca47ba87ac8010fb21d4c87a4ebf900611bc75f4da59b4a469e4f690bf13d53d1601c8f45234e440a7eccfd924aa1f9297fd20b1fae031c6b64f6580c601643fb87e520924af47b24f5f8fce02247af52fd868a03ca97dc7b124ad3c063f2854f1e014be61a19276a5ef08048894e3987c238e294ad295100547868f088029fcf1e743cb8fe6a13b1fec3ee909ca09702748254fb98fce183430f87ef0fd2018c7dc52f58ff61a3c979c72120f54bc630687eea46f48dc40252efa182380282cc7eb03664162976cbab1bb62ea282cc2271fb94a469489058a5d736ec26a8deaa5d3397c3b48f2ca0b336ec2b78e9b20b145968b287e4a0b313f405c52dfa5be200a729c56f1ca64162647cdd5191e3cca90ec1bb24394a3e3f2803301893dde3f382351eed3a0e3f38dbb1d054b0640085e7258146be3f690ed235d35266a4928f0fd13f0e0838fc2a5cf22bc8cd87ef1ef6473a972c47b0ff14b8e3478e1f0fee0d043fc516f8bfa) (ReplayFast.packedGroup 6 0x11dc83d86f7100142ae1119192a3af37940508e7e9dfb3bec42c8f069ddb0fb47764d898ed241827b3c30b062e3e328eac97712f247547b38d889b471fe419b8da29b23392c8af4d939b26364486d525b9c12334a728ce1121ad38b63fa8f1d8fee016c1a18f1ca3c742fc8f18f16a18b43143fc4e39900a106c71c50f9a1f21fea845ceaf11063d6a63fcc7f211536569298b5f1b293e3e7c79252a4970f7c1f08e4b24953a8e1a282331d7d36565bb8d9516e63a8c5c48d7f1c59417e8718e52a04f26ac6ce89a8a2ef388c9804de9a42e384263fc0cb18fd37ee8709252a20b3d2442491049b23430c81e4dd99bb21f92916cfc72459408e848907a9a0b200418c8d04a34f39942bd4ef39cbe3cba976d2ed1de6469c8118d909d47408c7514f13a34e3c4a860d2ed218138468d38e10a18f408c8634e059de6469c7024d95a04636526bcd2ed1af136f68118dbca07b3bcc81e50bba1763bcc6fd4e139de642ec70953019de62aba929d0231691369e6d38a649b4b36945194d5b9b4e299a886cef3156147767798ab29ca7408c5a54cfba0462d32669d2ed175932669768baea113369451850f99832380289dcb7116b22e2489d4ecf86263b3a749ce93212d3b7e1e583a504fe0ee40988ede9e97459c7594c798fca31e47a54ecf84fa3b3a970c7f908ee200a916c4d50fca416c3fc8dbb09a648b41a281071e2d48b630d88029bbb377478b506b810241aa7e4d2ed16c62d7c5bb8b8718c635fc8608fc9175a48b49704e999d321fea6b7c7ef2142035c85f8c931e5533967c48d7ca0cf06cc915c7eb0116377a74cce9910060d3c7e3922b0fd6185c30c86070fd2419c3f7806319ca3abc1078f6e99cb48ac3f586070c2e1fa43f786191f8e419c74c880300c60d3c672820f1edd32266a48f891912166c2bb4ce59f8e48ac3f58e991006459c453834f1eb6220c40087df19ca1fb437c8f4f0ed2201423787f899cb3a64401834f1f8e33947ad4e779cee35ba672ce991006220c40087df1f8e48ac3f58617215233948b38d490fd2181c3f790670c32229c2cd86f91eae3d3c0b9806321f2082410091490ed217442e688051c9211c48bf522b9d32200c1a78fc70b3648ac8448c991b1e334c67d8eaf1eb60f3c40087df0bfa394c3f490a920ce47740e9817322fe22bc3f74e53a2ce20042fe87df0df23d3c7ab871f0c121624729910d0fde15dc0d98d5b1ae6494c40085fd0fbe459c37c8f3b1f02092412c8659100a14049804cfb9f8e107c67d87ef0c12419a64ccfc70b363a64401834f193237a48bb902710020f3c7638eaf08f211b47d688050fae19644578f99232a1fbc67e86190c2e1fa4854906700c60754107910499fb33f471d5027a2ee3a646f48fc70b36200c37c90270e4e417a8bbce99245642246f491771f8e166c401834f0116394440087df0df2496c3f490a9025604b46a487e5210a15dc9528f630fea398477e8ec31d5e221c8ee880522fe3e047cc919523ad3bf67398d4910021be43ef808b22ce428c0e58f571dfa42ac8a4905119273e0432c525b90021be43ef8fc70c12187430b85890fde06cc92d8dc1217e04148b383d90cb23d5c7c091489ca3022c7e3859b10060d3c1e78ec71d5e394423c846d100a324c30486170fde49460d98dc099271f5c1e7808b1f8e1fa4854811f025a35c41f4917f1f0222bc7cc9195233a1fbc8a48ce9194a1be418b911ea2ff3de432c90bf247937a6401834f1f8e17f44008ec708ee1fe264cd177211248ac7e3859b1d32200c1a78c9f193217f42f786450c9a17ec40083cf1d8e0fb46e4830b011602ac6e08eaf08da03fc05e911f1ca23b940d98e4f1ce6424466f87ef1bd215d4304917f1ec6419c1318efb1926097a64ccca1193e45dc844922b1f8e166c74c8803069e3264393867d0cfe1fa4854811f0256352409687e51ae236348e69251011602ac80f8801210a4a9473987f51d7202f280fc8031d8e11e423688050fae407a8bbd0891f8e166c74c8803069e45dc3f4871f0e32162475e4c99a11248ac7e3859b1d32200c1a78c99079e3b1c1f68eaf08f211b440287d7203e3eb482f86591f023e648ce8f33196e447c8489241204e157c2b4871f1ed1407e1f68dc9015642fc32c8f81203d3266844922b1f8e166c74c88031002326482f808b1ca24214739927b020e1fe282fce991006422437c8fc70b360d3c82f90278fd23c94854505f8df2166c2c4905f204e1f943fa8f111e35326640086f90fbe428c7e38c990fde18243f490a91a92074c79290851ce602ac77e80bc993320043ef91671eae1be485183d9193e32641a7920504923292902c1b310021f7c7ab8c9f1932481404580ab194a379c7c08df4a40b20043ef8f570df249048e490931ec61fd43fc8d7d1e0e0b0c7c08cbd1bea441a844d22b1f8e166c74c8803069e422439386090c3a185c2c585890fde06cc902907d1d5e459c1e783d907b63aec6ba8f8920de32fc0558f06a0df20043ef87ef03663e3479582490bfa196485f808b2325445e37c84a11e9e15ec88b876720dd35d674c8803069e48ac84487270c12185c902907d1f8e3abc8b383cf07b20f6c75d88010fde06cc2c38a550b1a29ac2c4858b0c3a35d465f8f8d1e5609242fe91da997f397c40087df1b0e0fc465f8cb5216a17fc8e48f4f0ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x447a7b3d2611b5e35bc6fa901f252e187c83e87e90fd636ec8c288010452467c93b8f491da2035c0678f67017202fc7398ea70fda178c31a87eb045236ec3fd859b1eca40d41ea8d6d015e47c46a48cf923ea43fc7e6913f203215b496c4ea78fd21fac09181631d4d40d63f58dbb23fa409c8f84f658f2a1c547e652619bea407c6d787ed0c6a178c94b861f0fd246144008d6f0fd641f4114919f1b76220c22487fb23fa409c643859b0fca196485f87bd24c2479492a8f64a52f4614400880308ee1fe2930d0a124ee3d24930834d252e40d47398d309b5f35bc8c288010fd6407c83e925111060ffc6d781070ff136be3f5925107aa36ec1148ea523b236bc28a8dc99b923e3440181b3045249e47a48cc7030e183489a4daf9006187c3f44d6f8c364614400880308ee1fe28cfd19f020e1fe28cfc515233e166c3fd519f9b764614400919f0fd6459c6fa901f20fa08a46b78e3b1f3249443f685e30c3e1fa464387e523ca36bc8fe91fb2122351c6f98d0b1cbe447c43a87f8a33f186c6b75109a212464a698d09102ce420a6b7d1851002200c23b87f8a30b14548c281070ff146162fe8df5203e41f48c287eb045235bc4018dbb1a62187c3f4919f1a06100420391fd204e02e491887fa9a071fb42fe8769203e3d3c37c87faa33f36ec80f907d1ade200c30f87e90ff246142fe87eb045206cc7f091a919f21f946da90850ff5398e6b98e63233d34c6698859b0ff534c66b788030c3e1ee43fd8df5203e41f48c287eb04521fa46d7916724a21fb43b485fd1b761be46989145080e47f4643916f0fc934c66fa901f20fa46143f587e91a62459c92887ed0ed217f431a8d0b1a0613948c48d6f10061d4c6dd87f925f21fdc84986f90fda18d42fe90b91dae3c243578d37228d46166b7861b10054ade11680d302e2457a6b7cd6f08f61fe26b7cd6f08ee1fe26b7cdf5203e41f46b78447256e461492887eaa30b186c6b752b78bfa407c3f687690f763d3c37c87fa9adf14546b781070ff135be6b78df5256e407c83e87ed0c6a17f43b48d0b203e1fec2cd86f90cb23d3c8b38d311a06137c27291851b52462c2948df11a82352c76a8d070ff2149c2378d0f1a22452c7d186031bd935be80f907d256e1fac6dd92510366459c1ed84390ff6443e2fe82330b361be47a7910f217e49ec6b7510fa14243b46f352b7a56e041c3fc52b78c3217f46fa901f20fa08cc6dd90a1256e48f43fb85b50ff20d147af910f1e2e1f943fd80cf1b6234e42cd86f91d6a46f478480b91ce642642bd87f51a3e445295bc6170fd1407e80f87faa0fb41f43f7860d100611ec3fc507d8fde1834401907d08ee1fe2948c59b210647c484886fb0fda1fd41918de503da447a75dc40722dd41f683e81070ff141f640085fd0fde181c3f5860d100637d431685151f8e41f46dd923d0fee1fe41a28f5f221e1f943fd86f90b3646f432c8ebb20923cec7a78f090ed21f042a187ed1b6a4a4495b857b242202ac6b38d1d07b636748aa4ebb9b7618344018515247a1fdc3fd859b10021be48de8fc71ebe1f942fe86070fd636bc6da8d529e7f1fac64384451f5d443e8888827221d37ce6988df31e7e340a83ec7ef0c121fa26fac8051bea200423987f8a43b48743f54f1b8df6129c8fd4e9f8de648347328e9ea2073f9468a91fb1a2635946ac85551ae53d4e3f281311ea6440a6fac8051bea40448078f1b1b7617f43fc846f08e611d40838803187230b459187fb20161be42cd861b20fa14543068ebb1e763d3c69790931a6a4be43fb91bd0e423b5c76a86af1e721ac47e6918323023d646b28df71a5a340a75dc60d15f22ae485d8c7b1b4e187c5368ef523ba2b248668dbd21ca40dc28a89c51c2a3c4c6d287eb04521fec2cd86f918321fe40838eeb17da26446dd91671a621d4c3dc8daf24a23b5485c8a3b0fda2b446ed8a471fe642f45308a2d21923bdc5218e21221a297467d8ac51c4640e4980903b1582438c86f8e5321b22d8c8708e9d24a62d7c5bb8ebb0fea2dac18d9275067e3bfc8ea900c9dff1fec2cd86f90bfa304c77f83c5078e1cc46c1855d1ae242b474f87e500b23d4c7454ebb8ff64bd489887f700c649da97cc06325f141f630f87e8a25f1bd4396912e9fd73fac6695251845249428c6d18d0c7d37d680f87faa40b33146679110a0e741ec7358d130ae2357438d90729e37201478d846f0ff13c6e401860d0fdd3c463f5823f1dc949ee85f88af0cb1409e3f5823f2421435e86b920b204e384290ac7f7172248547e451f58e4242c43fb820923e947568ea8e0a9ed338547894d899002179c6c4524199ba42ca65bc60d0c3e1fbc7f087e8a3c7018c8f14ebd8ff61bdc97a5125a24a082407950619d4e3d2265acf810c5a42946be8c9f0156055c6528cb5017940b681690609d731fac6dd91671b5e40b43f490618c121fba79fd18b09c94146393868f20a1450e05f80c32126055c8a152a18fd611bc402847b10024a848b08ddf22ce0f6c0918f3f20c2379c3f480b91cbe1da42cc81570fda18248ce80ab0fde3de493c51e7820e479a862cf8104d619626b7ce5f1ade19648768f810ba23cca813d027242d37a66f490d6a03f1f84400901f10061f44862501f8fc2200423b87f8a3ab25dc4bc80af23a948be20f922ea0071fa41229002a0a3) (q (ReplayFast.packedGroup 6 0x1fd48428039093e12ac85c87ef1f8e42848ba87f70ff20d1472b8fcb24ee455c8838d671b1643a432c850121463b9400b910919723b2a874c7ef24ee3e0431a863b1f321f143f690e91e9e15fc8b390071dca465c6448017203644226f5c7e90c2e1faa672cce50fd2187c40184770ff14a8652e91769a0f05ec7c4510f97c6382a672c7e90c3e20042fe87e90c121fbc30b861d19ca200c121808b10024b9488787ed0c6a196485f90a11a0e1fe41a292a11bd61fec93b901d08861fd475a916120a202fc87f87f725320ac495c4d0799ca022c3f486090fde200c121861d25ca443c3f686350cb242fc8508b230c2e2ae485d8af915a2434c6de88010ed2271487290371c2a3c4c6d28c3b185a26446a9901114d6498451d8ff3148e28b46ad8a431dea298c8ee8ef71592443485e8ac5219240e4710903b19f6438c7298b631d3a1fe45f6846f068a1fec60c90791daa3fe493b9111203a1be470090851bb6341c6958db11d6a45147a785771ce6441c8ab866b22ce359c06087f516d6362c6a78cbd18ea2dd48848e6104fa44b46938d0f1a2225e47d18be31d0e43fc7058e4f2252294c75781791d5604dc8b983c2a21f1fa430486170c3a1fbc4018ce524a20f6c04581b30872459c400910f0ff533963f486170fd5354e3f48d530c3e33926dcc6351b721fb2672c80308ee1fe28cac7ed0fd6090c7c08f99232a465c9398cfd025233926a9c7e90c3e354c40085ff1c6a4b943f488031f8e3c743f686350ed219647d687f9068a1fec757871f22ce3ffc747874309de451c7b54f1d9e3a1fa49728d53249218243f78617100217fc7e388031c6a06cc7d88659218a18d47e087f9068a1fec39387f71d324afc65a90930d520f6c21c87f5230a3cac1618d7d1f9e055488380df1bbd3f063f78ca119463f0421c8f50a57f1fbc0d98cb522ce0f6c95f8c9f230932d63f78f85213605546be91849f631fa49728d53249218742c58589100217fc7e388031c6a498485f8fad0ff20d143fd8eaf0e321c9c38f91670fee3ec488bc7e5222e200278ec7e91aa6162440085ff1f221fd43fd88011c6a1c9c81987e51e3a1fe2924c7e90c2e1faa6a9c7e90c3e200c6a984770ff136e61f481492339354e6a9808b1006090c71a92e50fd220043fc81070ff61c9c3fb8db9249232d46f587f50dee4a842f387ed1dce49440d9916707b648ac8a180ab0c3a47fa773c7e90c121fba950c80110061fec04581071bd61fd437b8345048618249508f790fde06cc88887ed041a3ffc75752498ff61c7c38c8107100217f437c86090fde49243f68e650b1215da924c801011649448b392491cc536e630b87e89b2b2d8c8708e9d1b2932d631a8cb49abf35746af8f20a347382c7e491a31b7132d63f6808b048618b47cc87ef1b8248ac1ed8439196942b637c90ac9aa71fa430b87eaa30b1fbc1198f811ada46548524cf9864643c2972c8050fd21fe4237861f1005498693092e508fa1fe2972c7fb0b364b9467c9185100218046a9901f245a1fac93082371b763b9c3528e2d020a1fe48e9847b1ff21fec37c8f4f0f823f3476885171f5e3ddc6804ee7a5ca46149168dbb0fd6498411b8cf91002180480f8ee70df21fea773c8011e763c9477352e58fd249849728d3c99f34984401847b0ff1354e930880508ea1fe2930d2610b361fea930d261203e46142fd8d530fda18d427c86589f071c846a481231e4a47c42bc86f30f2a1cbc7da8f832271354e8c285fb24c2354c91687eb203e3f1c6dd92e11c76220c401860d0fde0f4c1fc8cf91bbe1fec7408f7302563c943f286f3111247bc8e8919d09f21962740c8030c3e1fa2970c1b30fde18349704d539aa6166c3fd4d539aa61fea716c7eb22ce1e0c7928ee49aa736ec8c285fb24c2354c30687ef245a20047168df50fd2407c74086590c6a1fb47f087eb047e1be47928ee522ce3cec7a784fb0f8a489c7fc4d018fee1f9435d8d00a44f1c6c38a92269d0313e48c24e2d9aa620048c285fb245a1fac6dd8243088e3b943fd859b0df23c9430f87e89aa71fec8c2922d0fd6200c121880124c2407c2fd859b0df21fe41a28d530cb23b847cc87ed1c5a1f9444484ff10021fac6dd8e8121463ae48948d49210538b63fc88010df2166c8c2922d0fd6090c930901f0bf636ec71684fb0d521fd494b8ee522ce110c7a792c71e394a5e6a48127210938b69309185245a1fac7cc82431002407c2fd8dbb1d02428c8a28eb922521f146a48fe5237a3e447164d539006200480f87eb09ee3eb427a8e812146373475787ed1fca3ae46a94fe59c6a3f92930c80524c211cc3fc4d619826358422c91bea4c320148c292610fde4a5c4018df509fe3ba2897c753225d3ba640087fb1b761fa42cd86f9230a48b43f585fb1e4a08a47744df58c3e200a7b3c1231cb54a5e23787f8a4c32014930860d1005498623787f8a30b4614400926108fa1fe2930c51524c2041c3fc5261a4c24a5c30f87e91ece016403187e50ff61fdc6fa901f1b5e1fb431a85e30b3619648cf9049252e1c846dd9185100235bc3f591e520fa08a430f87e9243a47f41ff80b91d3e35143ca872f1eca46b433d87f91f6a44e274fce6523e615ec37d8e9f0fe947f640087eb1b7647f47729027206a47ec0968f1b1b1e1e5439790910fea35c480087f90636) (ReplayFast.packedGroup 6 0x1fac2cd8f2517da40448078c39185a402c7ab8ff32112439481b823f0cb243142e786330c62188c4e28e151e2628b45248a611dee443456290392076438c7298b6316ea381c7a985710116041c7b3803f18ca03146ef8d7f0fee06f48fa91bd1daa376c79c91071f9a3fb47ac8cc1226649048a84f539dd630646f587eb047e407c82284a1093e12ac3fb8b8f0fca3b0402c809900722e1c8828f5318c6035c6b08f45201a482c7f590c0a5c3200c3cb8f7e99cb33942cd87fa99cb33946f587eb047e4b847ee922a9e1b3c3438a920c9aa71bcc2aa856e9fbb33943f58deb0bf63f743fc88750ff64bc4239880525c211dc401860d1aa60f4c1fc902d047e407c9308d4902563c940e992af0fca1bcc8ce84a10c4619648f791e30fee1c848208d1f1aaa3ed68d68f091eca1e547da91389aa71fbc3f5823f190e354c8db927321361f946a4812d1e4a47e4848921b223e3e3467e83e91c9635c42149134a55f35240958f250fca1bcc25092ae9fbb37ac3f5812319ca08fc7ee87ef036648aa97ac7fb0df64bd27eec7eb25c218347ee88831005339667287fa9fb315747ec4f7f8d763f32672c8010bfe33944018deb0fd608fc37c859b1e4a18343f781b3245544e633d9138a4d33b447e64d078e423b52744c6a71d113396672880508de1fe2672c7eb011620042ff92f1205a37ac3f5823f203e498467287fb0df2166c7928ddf1f32341c32c92690fee3dfc79f91bd1b621f9439790491cc6150c88b4ce5a17e20042ff92f11bd61fac11f901f0ff61be42cd8f250cb23e646ef52f1a05a407c3fc847508fa201440087fb25e21fb42f387690df23d3a978c7eb25e2022c139901f0ff211ec40191d30ff611f44008475100a40b46f58ce50bfa166c7fc86f91bce1cbc74d80a1015602e47f68e730c4638ac79452f184e61fac80f87f908f6200c8e987fb08fa200423a8805205a17fc97887ed0c6a34949608ff70ed21ba437886a71ae639fc8a38fcd1a76452a978c2730fd6407c3fc847b23a611d4402847d205a37ac11f92f101321f9440085ff0ff6200c135901f0b363fe47ab86f909421cbc8e08d2523e615ec0a5860d24054bc640085ff0ff6200c3f5859b0df23c946ef81b325e1339665b88029c5747cc7154d3b9a763eca712ce25260140b68168ce50c46200a672cce5100211dc3fc502da05a166c3fd502d8ff61fac6f5808b22ce3394400823f190e1f9481691e5020e1fe2816d02d100648e43f58e3d0116459c6f58ce510023c446a4823f1c763d9c80f856f21221bec3fa8323223e22144028dc120664a443ca9218a05b339440084770ff148e68b387eb0bc61fb40458ce510021fe423b8e91100538f667288011c7a201423987f89c7b339440087f908e611dc43a88031c7a35243fd859b19ca459c6f587eb047e407c64392730fca3e6491c87af0f723f6c7f8911e9c7b37ac8b387eb047e321c71e8ce510021fe43fd859b0fca128481685230a3a455c23b88030bf618343f78deb203e21d48b387eb047e498497c87f7208241643f68f8301163c4282cd167208620043f590591f0a15bc2bc812d2122351c6aa925d223d4be671e8ce510021fe43fd859b205a42fc6f58477100618343f787eb01164be290dc80120b2486a816c5fb22ce37ac3f5823f203e370432c515799ca20043fc84770f72200a90dc3ed243615ba71ecce5100211f43fc52399aa248e2819d0bf020a1962672cce50ff237ac8b38d5298cb018c6324d538fd6354c92c4dc18fd63e646e04d079bd6407c8bf859d0b2e42a27b3c7eb047e3d9a672c7eb011617f48b38deb047e3b949088d49210a1fea8f3c20b0fdd3e8e87f8f991f4541e63fc8343058649d26a9c7eb047e04ac04c8ee49933318c64c52e59c4233ea73fc7970f2a39fa818c5e9206134962f6901f1a4a3d3a73fcfb3228e35ca818c4a1234d47e637c91f899ff39448614d6b9ad633fc818520f8156483a6f5c7e91bd6187c4014deb9bd611ec3fc51d7993a00fc8eb807d24cd488604690ec9bd71fa480f85971bd535fe08e81bb1bbd381e7038d7f24422e1a64ecc9b193a023473f4deb8fd237ac30f88029bd737ac23b87f89bd737ac3f4880125ca354c83c87fa9bd737ac04591e70fd2200430f880319ca17fc68386590ff20d1485f903325ca354c71e87fb0c121fbc30b861d1bd63f1c93b8db122ae3ed48168f9521fe34848b08d730de23ffa7cac8010ed23e547d18d1b09de35cc3788dcca05b20042ff86591f8e49840d9902d1bbe459c7ff812725821bc42808d231ae5479e6f5808b0fd2200430486170c3a1fbc81987ed1bd606cc67285ff1a0e196485f861f10061fe43fd8fc722c242848b383db2392479c3fa4d07a0661fec3f4861f1006182430b92e519ca37ac7e38d531f0218d47cc8f271a0e3f0406f8f2b087246527e0cf810fda3f043f788010bfe1fa48b08ddf22ce0f641ed8439024e47248c28f2b200e1f943fa8d7d01c23e2467b817b097a455a683d2e51bd63f1c7c087e90c2e40cc7cc86350c3e200c3048f271aa6187404587ed0fde458493b911107b20f6c21c8db11f1a401c8ab8d071af940ce3fd87e91002187430486170c3e200c9728ce50bfe37ac6a9908521721be481990bf0cb21f142839144a06720043f487fb20661f9404c85ff0df215dc76a8ddb1f22))) (q (ReplayFast.packedGroup 6 0x1fac0de8d171f393a9e94187f49f3b3e744024d1798f24b8468b87eea393376c7ce4de79bce200c3fd87d922ce1fe46f581070df218047a78f3b2392424c3fa92450fee166c707c8030ff61c843fc81070fd6022c6f591bd20f6376c8658e1b1f9a1fbc3e088050c3e383c3f481bd1e4a377a6f3c7f9020e1fac04588030ff61f648b38deb0df2166c2fe8f3b212602e46f387ed0c1a1fbc76b87f7248a0d0c75387f51c3e427276bce730ff6166c3fc8107100637ac3f58ed70e421fd483d80331f86432c88187e49d4f1fa473987f9020e1fac04587fb1bd649141a180630fea387c0798ea720e5379e3fc81070fd6022c3fd86f910061f648b385fd1e76424c05c8e731bce166c6f59011015602848398fed1bb6442a808c8030fd6022c65b4e2f9c5e407c8084c7d98fa3762927d24f0e4e1fda832c30520c9356e8448a611ab62b2485e90c925ca389c56290392076417c5b18b75170e326485d90cd1b7a45ac8b68fc91af237ec5f790d91c06437c92d8ac1170638945b890c321ae2d72675cceb226d48de8df92369c5318243f4502f9ef24442928ce4b216147de18591f7018948ee85687e49e1b48dc7fc4ea1a1221be48a74f61a41a3d82649c2491925440e8818fcca2f317a48bc524ba4961fba8bcd1791d423c327fac61f0fd21fac1148ff5025648ea979c24d04e9344e64387e4a5e3061c7a44deb8fd6407c6f592f10ff6344c97987ed0fee022c928859b0ff211dc2378801100a179c31a917e9af335e48174d5b9ab638a26d3cda71de93e1e6ad8ef49b4b36945235089a112291a708ce111f0d38167029252a1ab43549294d999b3233ea6cbcd971ca538a671491dc9deb3bd48ee4e279c4e443277bcef722194a2e238928a9c3b17f470e52c9a5921f9a73fce7f0fcd41ce83987fa9f3b3e743fc52e79f8e4b9a946d28d1005481e90387faa39f21748e74e919d221fea632cc650fcd3d967b288029f73188c7dc4e0f9c1e1fe2741c4cf1d054b7623892dca5ab4b544014ee1a03e3b82744c4d71d113f9680f8fe498f318344014efd9dfa1fb295bd2b70fdd32de30d8cb6a18b407c8624ea39d46200a882d1050fcd422e84588029d273a4c4004c7198e231e291ed23d0fcd49464018deb25e61fdc3f5808b047e1fe4083862318c94bce3fd859b25e533963118802a5e74bcc4008ce508ee1fe2672cd130fda178c67287eb25e6200492887fb01164bc4816901f10061c843fc847310ea4bd440280b90fea18d473990f10cb21f948248e9f1a8a3ed2979cd130fda339481687eb1bd6407c9798f6708023af43fc8fc308de1fd46c488049d7b4bcc67287eb203e200c3fc8fc31d7a1fd2979cd130fda179c3fd902d203e1be43fc92f308ee11bc83b52f38ff61be480f880325e61fec37c8d130fda179c92887eb19ca022c8168deb203e1a3c3fa900f0ed23d3c67c84010fca3c446a48ebaa01f1fe467287fb0d1e1fd418d8b6b1bb637ac80f92f11a261fb4401860d0fde31ec61c8bed0df23fcc51d925115a2264459187eb047e2ae48088805201e11cc775907924ea30b460c91bd171e0cdc6d0900b0c4629b44e28e15201a3bfc6c58d609c2b2be43f790e5206e38547898a2d1486297471193011582437c86c90e124a642245238d5b14c238a48ee8ac9217a43247108cfb1dee443456290392076438c7298b6316ea42ec8698dbd22d6468a928c1070ff13a46378871d20f5344e6898e9108ee1fe2748cd131d221fec2cd92f1205a407c40086f90bfa3d3c7bc8f570ba23e0445787eb1bd608fc3f781b324a23ccc6ea843907b6429a689ce910c46200a748c7fb0b361fac672808b205a37ac11f901f24c21fe40838c650fee3a4423b846f068a3d7c40088051e2e1f9437c85fd1d3636c46da9049237a02e478485431fa6344a748c7f91006339408387fb0fd6022c6f5823f0c1a32dc3f790671a9204ac3f28db521fa200443a880301163a441ea860d0fde188c6e491d8a0cf419c3f54ce5a05a33943f687fb1ea6200c83f8f531006201423787f89ea71fec67287ed205a3d4c960907f8bca407c3fc847720fe2002960c7fb0b3633943f68f530c6a1794978901f0cb21414960513b8fea2dac905913aa5831fec61c92f119ca1fb47a986350bca407c32c87f9205a4b042398c1920223de430687ef21ea30bc7008b2315f22b4455c861f14da37ac63d8da71dea477456490bd2192388467d89c521ca40dc70a8f131b4a42ec8698dbd17da148c28e90bf0fd608fc7f98a2d1492298477b910d158a40e481d90e31ca62d8c74e808b0a0613c48f187f7171e4bd47c187f516d63c446ef8b7507aa43fc0de8e07228e44fc2b085631d822e1c63190c119a638245c18b7116ba482c73fcfed24f1451e5f08dad06ce407287acce50fda3d4c3fd85e5205a407c3b486f90f254b0685f87ed0c6a1fec2f2880125821da484986a709de3d3c87a91470dd23c246b98e7f0e2a3d947908f3923593d4e4028f531bea18343f74f5388de1fe26b0cc1308b635826fac8051bea11cc3fc52a19582290c9504df599ca1fb43fd901f0bca40b440086f91e7614149788b2319ca2b4455c90bb0fda179480f87fb205a47243fa8deb10021be479d90930c1a2be48698dbd16d631ec6d38df514da3bd48ee8ac9217a43247108cfb22d620143fc88791e9e) (q (ReplayFast.packedGroup 6 0x1fe46f58fc3211a022c18f87f50fca02fc05c8fbd245239b401d802b24a2324476e8f8d1fda49e48b78e74a5871fac7dd8801079e18344014db38fd21fac7dd8801079e200c6d992c30c461fac7dd88011bd61fe41e983d50fd21fbc0d991ed1a0a1fd409183cf10061fec72392511e5a0c0497bd2f72149494681183a124a14b0e3f58fbb10020f3c3068802a0cf1fa43f690670ff647642fd92050fd63eec40083cf10060f541e98deb0c464b0c3f781b323da3ee404587eb07aa49e47528cb31e5e3c92961c7eb1f7620041e7860d100548163f58fbb10020f3c40183d507a61fec3fc8deb06861fdc30692f50fde1fd40d9831923da3cbc7969259073e3a9472580e52269419e7dd87eb10020f3c3f487ed0246200c30690670fdd47b63f783e907da392c8f652f78ff61bec97a907b0fee42c403192f69f731fe48d98f550fea0c0497a8fb90fed47663f58fbb10020f3c1ea87f91bd6022c18f91d9066e3d5467292049b671fac7dd8801079e200c3fc8deb066e183465b87ef010a073c82580e51c7e0fb489a8f2d02e605b49094e178ff21fac70b86351b653eee7dd86f90ff53eee7dd859b0ff53eee3fc81071f761fe4961909318b60d146f5910b1bb61fac3fd924f0fbe474a7ddc7eb01161fe496190931bd6316c1a28f551f7633347f085fd2216376c3f582430ff6493c3ef8e350f7a39ac8cc8ec31d8e35741ed8f4f1a6a41548cd8769100a106c3f78e290ff617f492687df22fe1fdc7d78e91247541566ab87ed23b23eb432c8f81115e41548c887c523193eee3fc92c32126316c1a28deb22161fac1218fba9fc31fe496190931bd6316c1a28f5522161fac1218fe10fd218743048f17222231843f78c6b217e106c1079025040a0834402916707b60f3c7e887d524ca471a85fc7f92586424c62d83451bd6442c3f582431f753f863fc92c3212637ac62d834522161fac12181231fc21fb42f390bf25ce376c3fc87fb0fbe405483d8f790cb21ef47d68eb51d8542fe3fc92c32126316c1a28deb22161fac1218fba9d6b0f6c9644fbb9bb61fec3ef901520f61ef47ad4fe18fd6048c3fc92c32126316c1a28deb2216376c7aa82431fc23b947dd8ddf0fde0f6c4028f990c161f5491e92c90fee225432c87fb20f63eb4742524f8ff61f7c76a52598ff21fac6a4812b24b215ba72dce3520f54b0e9618e5b0b2e17f43fc8c5b068a1fac1218deb0ff6493c3ef8ed51bb6187c30e86091d661fbc210841b100a3ad485f810d011619647cc81e09d6b1fe4885901d1d694b0e62d87eb190e1fea70bcf810c4e385a72dc7f9020e1fa462d87f9068a37ac3f582431cb64b0c76187fb0df2427c88587df0b364a6c18d87f4a58717f484087eb18b64b0c8514c878bfa1f7c37c90a2a13f4b0c6ed8e5b0ff2316c1a287eb048637ac84f8ec31c6a3b5284fcd090fd6316c2fe90a29cb71fa472d909f0ff2041c3ed87f918b60d146f5910b063617f462d87eb048637ac3fa86ff2146321c3f2923f01163b946a490fd0ff5427e3f48c5b0fd6048c2fe87db04861fec37c808b213d341e10591269cb71f6c3f487f918b60d143f582430c1a1fbc72d85fd1a12341c85187f520e61f9404c812b00b244a408387e901e64494104859d2536454a839cd070fea17f425390729cb71fac3f4812318b6090c3ed85fd1a12428c72d4fbb8ff20d143f582431f763bbc76c8ffc98b73f1c62d50f9a1f238ba683c2c31a0e1fda838d0712081341e6ed8d06a0e71f6c6ed8d090ff6166c8394d078fb6341c3fd516f8686018c0794e758fee1afc73a4c5b98b6187c4014c5b98b61fa464387e51ece1fac0458ee51a921fe408385fd0ff645bc9528eb698b7316c40187eb0ff6187c3f48d0d0ff249b4424810d217e1fec62d85ff10061f6c6f384050fd60f541e983fd1bd61fa4857859b1daa42e493d86591bb6446c6c88ddf0132037c7dd87e5100a36e48e04d918ff2043485f87eb24f619643f78f99037a36ca6dcc7ef1f0236e46c850af8ff2212408690bf0ff617fc3ed8deb0fd61c8485790b10e2a1c6c3fb859d030649ec31186590fde37f4725816d1b1a35cc8ac8f991b72377c9238f9ea2b31fec3fc88051f2e456488d90b31bb60b0c8e18e6aa4db1fec62d88030fd649b4686861f0fd134366a48123025634343f2526d8ff6316c6f3840507fa200c9368723257549b63fd86f90b36316c2ff88030fb6379c20287eb07aa459c3fc8deb1daa42e49368ddb21961fd48858c5f1c363f3492283370fde35943fb912f1bbe3a947ce81bd0fda1e4c7cb9074a25f1fec40187f90fd636ec04c8fbb20961f944028d87094244bc74492e123e63a5c78452bb8fd21fec37c859b0bfe1f6c3fc8deb0fd61c8495d87f7068641148858ddb20e5320630687eea5771fa42ff87db22ce1fe46f587eb0e4242bc85887f70356060c1a192450c464aec7aa87f51e2e444c35486f7039e3eec6408ccf18ce1e4c402904b0c1a1da47b887ee98b7200c6f384050fd60f543fc81070fd6022c05c8e730ff6316c6a4815d21f9316e3fc81070fd6022c05c87fb0df202fc62d87db1bd648a47368ddb18da427476a87e919231fe46f590b10e4242bc64881830fee0d0c15f8c7f01e5345e30687ef0c4608348884f9d8d4e3e7468b87ee9fcf200c7f38f7e9f3b18344014d179bd6) (ReplayFast.packedGroup 6 0x11dc0838345063e3d5494a92a90c32497c7a392c8a4d333d440187f9100211dc1a28245063e041c9468e7b1e4a33d440182450ff2200418f8cf5100611dc1a281071ece3c5428992c89e4b200467a8803068a3f1c4018fad2115383620f8e0ca0af150482b51ed8fde0fb47c691ec9cef20142d285a71e1239da706c7e91c1a3932961c3fd22f53e967278fa4a187200c23b83cb1d8537a66f490c29b871fe41618dc2a53b1a3c94e4e71a37a15dc83d87331a3a47326cfc7ed19264522962d2c52225416e2f88db120b63f8c3f28663094241c42bd529b8df64a6a67ac61b252948260319208a397061c0b450ef864643ba80bd29500b2405c8e54fe39fc61f928f6c7ef07d247b47258cf499ff3e34882d111103a441286ed0df21ba2b4c81e8ff319fd3c0694a80f3222201647805105a226441419b8d9e9e93186c94a5209845a4824046834b24ed48269048f8d00fa3d22958c7e9045a4ac2673d0911bb641ea671cd1d0af53eae7398faa991708b402680d301e533d642c915ca41f483c3f64ddd9a7a3c546ee4d3d866e035c88951d98bde153c2538fba9bd7404c3f7513b8df242627c7cf8f22754a567e387eb01164a52791c5fb1e454a563fc810725293eee37d9082a52b4a547dd87f91bd6476469e8803068a3b0c67a88011dca322c6718d71063e453c67390969a7b1fec8ec8fbb10021fe46f587eb1dca352469e859b1ce249fc9618f250c3e1fa269ed1d91dca1fac091861f0fd147668ec87ed0ff64a547dd88010ff237ac3f5916707a60f3c40187dd1a7a1fa4934859b0bc63d646a4811f02561f948f28f1b1aa647c492a87f51b1e391438a83191ae2432c8d6923310093d663fd87eb1f7620041e7929510061f746ef8f59216218348f352698fd63eec40083cf252a200c3fd87dd1a7a1fa40918ddf1eb242c4105860d0fdd3d664018f5922ce49a468b51d98ff61fac8ec8e3b03661fbc90886090fd148467728fbb10021fe46f592110b3639c493f9258a3b31fac7dd88010ff61fe46f583cf100634f43f491d9196e166c2fd831f19023cbc92c8ea50c1a1fba640c7eb1f7620041e788030fba459c94a8f591a7a1fa48ec8cb70bf6166c1ea87f91bd60fb464092590df61fd492287f70e42339463c8fcd0fde3b4480e8e7e99031fac7dd8801079e200c7528c80996f1fac7dd8801079e32dc4015295a52a419c3ee87fa9ce33eec40087f91bd61fac18f8e709ecf20043fc83011e5a32ec7aa52959f7620043f58803079e4a52833c7f9020e419c94a8f670c3e1fa2961cdeb0ff23eec400927f0fd60c7c961904f1ce24a4c3f24f67a0ce1fec7b392c31a2549fe37d927f1d414b0e7dd88010ff237ac3f5808b24de0c7c77291e5212239c46a492a89ecf419c7b352958ff237ac94a50678ff6166c3f58fbb10020f3c69e87f9020e1fa43f58fbb10020f3c40190672586422431187fb22f21fac7dd8801079e200c70b91d31f0e1fbc2f183d50ff237ac7d7901d1fb21f928bcc7eb1f7620041e783d50ff237ac045831f017e3d5463a8ce52221385e7c387ef0bc61fac7dd8801079e200c1ea87fb0ff237ac70b86231f5e40743f291791fb33f642508d53240a0c0418c92790fea073c0e98e4725ed48163fc910b1eaa376c7cb902fa35a201270bc7eb1f7620041ea87f91bd6022c18f80bf1eaa385c63a902e9f0f1fac7dd8801079e18344015089957229b49618a3b20ce3fcc8448f871592178c3f487eb1f7620041e7880322ce1fec3fc90bb1bd63b4419b8343240a1fdc311860d15a24bd44e287ef15f242f43fa8b6b21ca31ec86990c9063240dc53090c71ed23bdc5168ac5148640e452e903b22ee3664560916b21be43646cb8b6316ea381c76b8fbf1fda482c5ae8f351bf6435459190db0c9240f48618e511ad6022c8fb90ff1bbe46a47928d9b212248346f08f65100947de7dd88010ff21fac1e7880325ea1fd418c91670ff61c847e683d51bd647dc8488ff120f6383c6b28ddb203235dc73684f31aa64a3a8fbc8010632378479691f7100a397c0198f650fca41246bb4fbf8fde1fac7dd880107aa328404281bd019e3efc9788dde9e6b3eec40087f90fea0c643fd87eb079e200c1a187f70e4230e41ea8c2f17da37ac6d68fed227643e46f08f3523753b5e3f58fbb10020f3c40187f922ce18343f7862306861fdc19b85e307aa37ac827808b1dae424476e8f8d1fda3efc7a4818724514b0e7dd88010fd60f5496187ef0ff61fa47e18dcb079e200c311808b24f1372e3f581231f7620041e7880307a61fe46f58dcb0602376c7aa925119763cb27e1d0670ff61fa496187ef1f8617946d987eb02463eec40083cf10060f4c8b387f91bd63b4419b83430fee188c3908f73039e43fc0de908d1fda38fc89881a90c92408c928827520c23fd440292e91fce36c43f2901921e619847d94f738ff20cdc3f787eb02463eec40083cf10060f4c6f58f73010a03948258e3f226244d492892351c9542363f58fbb10020f3c40187f90ff60d0c3fb8721066e1fa47e185e51bd643fc0de8fed1c7e408c40286350cb24234898cfbb10021fe419b8e3f1fda37ac6ed913118be1fd465d8d04a11b1fec3f58fbb10020f3c40187e902460f4c6f5925125d213c480c50238ff2378479a90229f871fac0918fbb10020f3c40183d507a6)))) (q (q (ReplayFast.packedGroup 6 0x200c3fc8345020e2fb459186070c321fbc57c89c51ebe439463d8421083e1f948b58ec31d8a38c42018cdd1d363d3c55b8c2d1bc6442c3fd8af91b4e28ec3f790e5206e3da46d28a611dee2b2c85e90c925ca2b1481c903b20be2d8c5168a4314ba45dc56090df21b237ec5af8b771c26434c6de8e9d1bb642444028cf518764a542cd91d91fde43e47358b6b13221f0c887516b95a6369c51d90371ed236945308ef7159642f486492e51c26434c6de87ed244a041c67a8c3b10064a5423b8c2d0ff643e48ec8c5d1fde1fd45b58e731b6a264418d916b01722adc90b807d011a3c545628e111b5a482c81c8a4316c240ec52e8b7520be45dc7038b5d1f1d3a8e3f48f6719ea200c3fc8345020e3a8c68484431b7e1fea753c7f71a723c22684c7fb252a3f1c3fc81070fd233d440187ed1d4634247b391671c623a9c30c8f5f0fca153c30387ef0be60d1437c859b195e3d6c84592611e763d5c8a09013202e1fd401f917b23ae327405d80d71a7a429c89a8183239545ee25085050af619640a5917aa02f1fb4083908f202e15ec6ee814b01563bf2657c59b1ece1be494a854f0fda33d44018e3122ce4a0c40285f30ff20d1408384390842442c6ed8e6b195e1fd492291d725d61fdc250914119c64aca657c7f9020e33d4401834508723d548858c950b363d9c37c87ed252a38c48b38fc70be6423c2bd814b195e3d1c9168d191f5a45049618658995f1fb43f4803b02c6057465791270406082c0b590211da5342694a8cf510063a8c7188ab72176459c3f6922515a629b43f492831f8e3d9c3fc810717da2c8c61d8a3b1d4e342423b8439185a1fec87c86070fde2be48728c7b21a640dc6d38dbd159242f486492e50c3227147af8f690fca36948ec8fef18ba29845b589911ce63bdc8b580b9158a01f404690391b5a40ec82f8b6316ea382c51190a724bd34263fc8ea322ce3a9c3f49283100a3f1c94a8f670be633d44018345020e442c6ed8d090c323d7c3f2854f21321fd492287fb0fee166c7f7913b1ce2392405c5099a52a1fe408387e919ea200c30c8f5f0fca47643fd4ea7a1260c7c18d8ea69d471fb43f48fc71ece33d440192951d46426471a83b9076e3f947c486070fde186465c91b11da932e667a88030ff20d1408387f5007e39ec6ed910722a232e46ee8191031e05a27f2ccf510060eec3fb87fb1c6a4a0c4028fc7252a3d9c2f987f9068a041c73d86f90b3636fc6ed91b11fca181c93091070fea411c39787ef227615dc8a88f0f197218647af8ddd0fca36c469c86651aaa44b284ccea30fd24a0c4028fc71ece33d440187f9068a041c94a8ec31d5e49843fd86070c321fbc7af84212132319403e808d1e2a166c94a86070fd21fbc30c92610fda1fe40838cf510063d7c3f284210ff64a542f983450df2153c7b787f5007e475c83184a11bb60b0c2bd8ed51cd61fdc6ae871d20e13dbe3f69017211e3dbc2bd8205041a052c6be4c658c0e1fbc3f486191ebe1fec93b8c650fee166c3f28db10ff61be42a791bd1fa61cbc82d80b8a1331f943f48cf5100610843fd87ed252a1fe40838fef18ba476484c8e730fea01f40469266a133166c37c92950be6041c67a8803017239cc84c90850fea417480b820f25f93a8e3f48f670ff233d4401831b0fea3a8c71a91b11da93a8e3fc830306223f1c67a8803068a041c94a8eaf0c0e18643f78421232536fe73d859b25363adc6df5283a52a185c3fc810719ea200c1a2846f2506442c6ed8f671d4639ee71a8ed49d471fe467a92951d46181c3f752838fd233d440187f9068a11bc7e38f6721260c7c18d87f519ea200c94a92831d8a38d48d88ed4a53b4a743fd4f6799ea200c3fc8345020e200423b831f1eaa3d9c7e38e7b079a4b4440287d70ff539ee75987fb0fae201422e90969ecf4a547b386170fd13d9e3fc810719ea200c1a28801063e11dc8858ddb1ece424473d8e3520f6166c3fd4e7ba52a229c67a88030ff2200423b8107068a0c7c7aa82451cf64a54792908b251a3d9c30c86070fde464c65e90c30fda466c32c859b0ff5430e67a8803048a041c94a8477068a39ec861908b1d860fec30c8f5f0fca181c3f792d5212246bc2cd87faa35f1964649919b235e3bec7b18d149ecf4a5445387f91e4a3d9c67a88030ff60ee41228801063e11dc2cd865922c610f41e68dcf1e593d9e67a8803048a33d440187f9100211dc18f8107251a0d1473d92950c32181c3f78f6723253c9632987fb0c963c943fc810719ea200c1a28801063e11dc8858e352012193c6735009a52a402430b87e8a01333d440187f9100211dc8048e5f24de0f34792843d19c2041c1a2831f221638d47e38ddb252a373c303864f25a247b480a8fa7100a1cbc71b920c9b9f3e046e791ed24963902968d2950c0e1fbc30c87f9063e33d44018477068a041c9688da323273c548c9516390061fe4400847722c53c9632992951e4a185c3f44f258ff6192c32787f9020e200418f8cf5100611dc1a28f5522163c94122908b24d23d1c8488e7b1bb6339c7358d5d259205847064f4781763d1c05c4e0d90020e843fc8cf510060d14122908b21864a5430386171c1a1fba891ccf51006091494a816502be185c80b9122a5931fe418f810725924a542a791df0fca356404491a101714b2667a88030ff2) (q (ReplayFast.packedGroup 6 0x35346ae88051af64b4c6ef8fcf1d2946ae3fd86f90a8615548d58ddb221549de75887e924de1fbc94a86190a9e49dc3f24cf599ea200c13782710ff63df43fb91f11bb640f494a8eb10c321fa40318ca8a0bf1be472880b9200b424c8024e519ce6058c9545039849a3ada6f1cf491ecd37463ad8dd0a44b3d247b3527780b2022493b4f498ff211ec7a44ef7a2ce3bda75bd26f0fdd3df63478f7d1d6e1fe2767c323048a01640198089018a03cc7678c74a3e30d143fc50fba07a43ea945d28b1005329e65387f8a1f733d487d528b90aa4a2a653c46f194d354e6a991f09a531f146945105a20a1f9a979c21f25e542ae85587e69e173c2c4014e879d0e1faa82bd0570fd54b4e96988009a63498c6984dbd8bfa3bb2724ce4925293be677c8802a25744ac3f54e699cd21fe2917d22f0fdd456e8ad87eea56b4ad43f552fba2ce4bea96ed2dd10053c7e78f87f89c27179c77652638bfa3bb27becf7d24c54b967be92bc9e933d244014e1f863e387a916c4d32459433e1cf83a51c9548b691687e69def38c48a050ef811243ba6d2caf90fde31ec6d38ac9206e3da46d28a611dee2b1486790c925ca264470990cd1b7a1fb456992251bc640e490b903b1c22394482f90d91b263652950c8010ed24a9a708ce11254243727a0c181197148763f587ef1c9635c40dd921d2086457c6588f409bd320048a79043243d48563ef87fa99d31fac0d98ce8a4df182c303926e9c0b381490a503d99ea200c11e8f669df33d6c42d8ef8a54f20042f592a6a1a32ae47188ab69e0f18643f54f198fd6020478c512ba256216c6ef4ce9844e46a2776ceed0bde1faa917c22f245d3bb640090eb0ff1422e82188010fda06cc8458e3b025a025c8358d7121da3bb41f68ce91e0d3c7e78f8f66a2ef40dc7b48da514c23bdc5168a4314ba45dc563903921a22b44561903d244a37a2940ccf50c461f9a6c9c7ef15f231ec6c94ceb99d64a02694cd291aae463272ec80304563972785c3411e1548be91787ee9c73200c23b8f810c6a38e470c4d079a0e446295ad2b51dc938e619e8335100a3e5c71c8d6ca4ff49fc84150eba1d617bc94a87e708ee188c40150eba1d634e42f792950fce047c7db8cde9a733ac43f44cdf9ec243ac66f8d711a72178c3f64eb18c3a185c937d2950fcd337e66f85fd24dd43ae875880319ea188c3f3508b844e3e1265cccd120d543ae87585e30fd93ede311860b1e061fba875c5ef1ec24a5474387e70c161fba69ccf6107d217f47f44e8784563e127b0c3cf100633d431187e6a50711f40888274a0573e047cb88050c6a3e643168fcf20563caa74dc3cf100633d431187e69e07200c1db841f1e0541961cf9064a09b166c2f1904d1aa61f9474d87eb252a1f9c94187e91a92024477186231005354e6a985431ec13a6e2a085511ec14a0e29f854b1ec141362cd85e323e1456e795885322b53a367c086350c5a3a343f64dd7862a208418390ed1e2a030a7b1cf631bad3d9e7b3904d0fbe1fea826d2950c2e1fec82692831d363d9c3f48fc7252a3a1c30386190fde166c67a880307761fdc94a87f9020e3d7c3f28d391c6a201463490eb1e123fe2875c7f90fea0c6c67a8803076e0ee431a8769252a17cc6c185a521d63edc65c4e87a506201474d8f671f8e4a542f98cf510061fe41a28e8721163ac437c92d29d0f1fa494a86070fde18647e387f92506201474d8f671d0e4a5430387ef19ea200c31a8fa50e5e17cc3b4847721ee18640838f5f1e121f9421083451d461ccc84a85a5252a17cc2cd86f9234e40c46bb8e7324413a1e94a880519ea200c31a8fa50e661fe40838f5f0fca1cbc84a834508423a8c3b48e4f1d0e17cc7618ec51eaa38c4364835f2412464c3fb8d851a72469473b8e83228141363fd9283100a3a6c31a87e91f8e4a547b385f30ff2041c67a88030b361be49268f5f0c0e1f943f7904d23b2317468a87f51ce6157488883bb1d4e3212888c7f9063618d43b492950be633d44018345020e44447a7847721163d1c8d951118eb63ac47848fa49d47041c18883032325488605c922101753a6e74d8ea321221fa494188051f8e4a547b38cf5100605940af90a90fee444466d83b71cf61fec8d8859b0fea321430383a321d61fbc9588d8300b233cc78451119d463a6c0af81650fd23f1c67a88030ff20d1494a912722223d6c757926119ba448c30387f50fde0e8c726511182b23f1c67a88030ff20d140838cf510064a5430386190fde10841078203041644446be8f149d373a8c84887ed244a2b4c53687e9250620147e392951ece33d440187f9068a041c5f68b23187628ec74d8cdb07760edc73d87fb0fee2e3c6f18ddb23624af42cd8dbf237a1fd45b58c2d0c0e411c18d90f90fde2be487e910721ca31ec81b8619138a3d7c7b487e5145a45ac7f78db51486326c6518ccb13222adc52e8dad16fa356a74dca3b1d461fb49128a6d0fd24a0c7e392951ece17cc67a88030ff20d140838bed164630ec74d8f5b21163abc7589261185a38c466e87fb21f22adc30386190fde2be44e28f5f21ca31ec3f2854f22d647647f791411936327c65180d71a7a1fd45b58991202636b490490a5226a01340298b8f04ae09540b98fd71bc64bb274dcea321221fb49128ad314da1fa494188051f8e4a547b385f319ea) (ReplayFast.packedGroup 6 0xf9c6b684211d660cd43fc5283a50644f632b92811d621fa40d487fb227a09c4133826d0c9a16744018e590df243f42bb8d1d0a0e47e47c884f309fa1f943fa8f3b1ca243ec3f3926f0c321fbc3f591a919d24b747d188049ca31934133913d1d621fa43fd81a9100639642ce86f91a3a47e43f28f910fea09c4137826d1ca2061473d926f0ff2376c18d8f5f2216110419e8f8b1cda186472a87eaa5bb200c75887e90ff6099c137826d25ba06346534f3b8df2459c6438f3b0f261fac8a0926f1dbe0ff46f585c9245e3d8a68ec271227a3ac43f481a904de09b432687fb1cb21be472890fd1006099c68e92cd22ce417c7a790051962497c6388c6f251a43b46b687ed197a3d5421f9028a59b4b343f292a50fea44f475887e90ff606a472c90fd0df2200c138826f04da16743fc923f25be0c6c6ed90150fee497c8438e911d861c5c85692010fd94b3695287f51d621fa4137826d10061fe47af92cd0c321faa952c271227a3ac43f481a904da19343fd8e590df239442ce857710064a9463487e51d86446466387f90ff61be496f8f750fee1fb494e855d240d347689e8eb10fd206a4137864d0ff6396487e8d1d0fea330c3fd8f6d211e1fac30c87e69a3b3474138913d1d621fa40d4826f04da19343fd8e590df239442ce857721fa099c191925f017231bc6388c7d1d86446473e8415198e4a7c6b6855d197a39e47348ce7240e1fda638cc711cf534762ce8eb10fd206a4326913d0ff6396437c857721fa09c413791671ec2101482f87eb1b7618648a087e71a3a33d484790870fea481c92287f69cb330ec4018eb10fd206a451d87fb034a06b4536913d04e2099c137826d0c9a16744008c2f1cb226446618fbb0fea2dac8f4916721a23d841e683cb21761fac78387e7138a43bc3f28de51c9237ac9378649214a1fbc57c922f256e3c9c7398c7b21ca4a2c8098da7206e43e47978f2d250a3d8c5648f69073e433c68e8ff30b8e17242e590cd1ae23344803915f1f8a45dc4bc8ad1087a3d1c8c780c925fe038c911903b242e42f45f08e6f100e454c70890c90fee0af464690d9218e36641bb8dff1b2e45a45f58e049bcb20043f390ef0fca1fec6f280b923ca34c48528edd18ee35b48508eb6a3d31674136826f04e244f44008e5919861fec32691e91ca2453a7ddc8010c9a3eec8478e730fce3c1c8a74cc3863e1fe272cc8011d621fa40d487fb227a193472c83230fea12b47dd4e598b3a09bc138913d1d621fa40d4880110061fec3268e5919861f9c94a922d1bd63bdc8f490fb1e463c9c0c79164998720044018f0723d23c8c3f286190fd604ac0488ee29cb3200475887e903521fec89e82710c9a39643f38cc325523a84783cf611e0d330e72c87e704da3ac43f484a10fca18648d44e598b3a09bc138913d1d621fa40d4880110061fec94a8e59245a1fd466184a10fca3c9c76791b299874a544018eb10fd206a43fd913d04e2099c136864d255247bc3798ea11e5e3bdc72f926f0c9234743f78f27231e3d6c0c290069bd716ac6f54ed38c321faa852c64d0fd61fec9548ea11e5e0f3480986f323de42942ae855f1da649bc66150a58ff649bc72f83cb079a1fbc324918f200e42941f38e4aa31f393c8c74cc38fde02d466190ab087e4292809c0b9017636ec77b926f0c321fbc3f390130fde330c96d8ffaa29f20048a7909718fa38d46738e7898fb02e476191191cfa331c7fd4c738fde1fb40d9922f1b3d3d8e7b187ec9edb3db47dd4c719bb639e270ec88b1c39329e20d87df0b3a31a40c2818f1cf61fd46ed8ca718e208746398c7ca0d31fac3fd87df1a92459c8348d50a27b09bc9408803227a18643f39277068a1fe289eceb10fd206a43fd926f0fde4a0440186490cae3524138826704de09b4326859d0fd644f440090e71d9a0f3c78181b3037a06ec3f68e931de232b48ae8f3d25f644642108d6d223a42449719065243d3bc63f588031a92439c0dd83cf1d9a1fec7618ef12536358c3fa906520d53cf63f787eb10023c0c40183cf0ff61674656915d2232495c2108d6d223a424479e92e38fea4b8c18087f8a5c720041e787fb212e3db49718fdb209a357483d4f3da23a42444008f3d20ca37a28aec59d253606142208d630fea45748328f429d27200440192dd2536358c3fa83df1d2544f675887e9035206940d6926f0fde192432b928104e2099c137826d0b3a354489e91aa9aa31fec3f588031a92459c6a88e871dca3cdc3f68c731ff2357e3fd88051abe35ea89ec7fb0df21fac3f487ef10063524326913d200a10fc655844b1ec2428c1ec8f571c86201496987ed03663cac7998cc921d9390e3f587ef1c861fb40d98c8e9c873d3c3f587fb0fd21fbc96990291c8648dc6628c971cd646f497187f70fea4a8c9148d6d06ca488c403912102e2454a89ec7fb0fd6200c6a4864d1d0e3b9479b8c7321fe44f47fcd2dd18d239ec3fa8ddb194d44f63f687fb0df220149698769227a15ac8268d5f8e5e357c7fc51ab8ff63ac43f486f924de1fbc94088031a921f7c138826f04da193493b87e70c321fac8d58f851cba3b0c8f087ed100a39ec3fb92bd25a546ae13792770fce18643f587fb0df249bc3f792810c9235243ef827104ce09b4326859d200a3d848d587e50ff23d548858ddb202a39ac843928d1d7e))) (q (q (ReplayFast.packedGroup 6 0x49bc709843d0896110c71a8f6110021f7c71892950fce0f6c1ec9167044e498c2cd8c870df24054849911b22163d5c6b191bf1ef609a49264f5790021f7c9318f570b36335c64992a1100a37547864c938fda06cc6498cf118ea456a709c7fb2502200c87c8e31252a1f9c44b8f6110020f648b38e131d6249bc11391271c9a05cc785926321023b846cf4f0b9c26089c758912702e64a0440190f907b239343fd8e31252a1f9c44b926f1ec220043ef88031c624a543f383d922ce089c931859b1eae42046cf92a1100a106c78587f7237a48dc6eacf7b049a49326cfc8010fbe498c7ab859b0fda44ac0d98c931b3e37540a48e1d01221f9287cc7fb21f24a047588e13209a186444b87f91e064ab4400926f250e4ad404887e5012e36ec1138f850fda3cdc40183bb0fee410c40087f9203e498c2cd86f9202a32147bc811125e648fc4028d5f254241a46a79288a50f200c1dd87f7044e410c6b183b9203e498c6a481230256062487e87e50b361be473d9287022249347c08c730c6a466c70c836919d531ce93182270fda31cc0d983f5197238ea87cd28110063ac4709904d0c32225c3fc8f03255a0edc1dc8227208630b44008bed252a270c9318ab914da49bc61d846f08f643e45918eaf024634346b88a3b1936328c7648ee11b5a3692757d281209a186444b8803044e498c7c28ee10fd94ab6113904310021fe480f926310064ab443b8eaf083e10848da8d7188de201423d8d49024604b468690fd1ae2166c770924d218a1fb47cc8cf11f5602cc71d52ad844e410c40087f924c6200c95691191d86495c7cd8d070fee107c20d833d1a92048c096812b1a1a201487e8d710fca39cc2cd86f91a2a129c83587f519420bfc87f8fa90cb23e0431a906d19e13ea625387f51ce61fe40888fc71f52499c943872f0fda3a4473250ff900243fc0e48f99253202f2781d281209a186480f92631c263ac4401822708ee4ab478190430fee484c7618f9b067a41ac6838d49024604b4095927f1ae21f9483291709a0f341c79b506ba0d647aa909d281100611dc18f8d632426166c94d8ea10fea46f480a839f082a0f7c1f48cef100a1fb47ef91510e5e1f947398d52a03f200c113901f0ff23fb4402841b22321fec3ef88011fd20f7c8218d62a09b1f9c82686571ecd41363fd904d03661fb43f39295039a06f477692810b76384c7588803044e428440092251bc636f43fa8c690ca23d9a6dec8011b7a166c9508e7b2066472440250a18b3641340de8eed044e1f9c6de808b2502200c81990a11eba36f481992811d62384c94a90a90fea200c0e685b71eda4b9423c8f66a5cb06ec7098eb12502200c1138d072426358a854c803044e4a540e690a90fee36f4191859b20664b948ec8d071d42396a8ecc4791ecd413677692810fce4a542dc85bb0b6e089c6de808b1c26200c0f3812302561f9482687fb0b36476481987f5247a42843fb9049227620048f2832325ca410484191ef0dd63a8468f846d239a40ba89dd295024604ac3f291d90fea166c686913b1bae4882826c7fb0fda04ac3f281230fce36f404588030b3640cc91e87f7209241347b392a11bc64bcc402504da52a47643fa859b23ca0c8c972904d2106495438b8ea108da40ba776c7e70c923d9a709d13d1c263d9c3f34e138ff6384c9408eed24de186444b8cd919a2498c401859d22ce0f644008edb0fda06cc1138c93245e45247c48f571ba945263f6880307b2459c400859d0df23d5c6ea91491c3a46a43f2512b8fda06cc400912b1a92498c37c8f57192631ca709d28110063bb4400926f0c32225c66c8cd11db60f6c89e859d044e384c32c90071f0218d48cd87fb22fa06f47cb87f9100a3e04401822708de40ac8458ebea2fb45f48954f97888a44f42ce8e1310023b6c32c863523363e041ed9167037a3e5c81492a69f2f20147cb87f8a00f073c709880307b244f42ce82270cb23e0431a919b245e2014803915b1ae2061477c846f0ff13be64028ef919d63d0c1ad87f899a320044018cd1227a167493192150cb218d440287fb0df2466c1138ca5256a025c642911908de1fe2642c635100a466c7c08d63190a1fe41e38ee11b6e44da652c803031a446423787f899a3498c2ce82270fda06cc7c28e3b030204b404b9215192648bc6688ca51ae20fd4835508b99d6358a776ccd9112e186493792811dda422c3fc8f61227a167411390eb0cb23e0471c87ed03663e1471d920f1e81422e3ef87fa9ddb3d8440182271dda407c3fc8fed1fd220141ef841b1ac64462776ceed227a167440186591f02422c3fc8e399ec2089c71c81bd1f25422e7b082270fda06cc7c2922f030233448454cd98c32089c08f81bb19b220047b08f3699b33b6c0dd811f02da335c66c8cd5227a49bc7588619112e16749408803044e4a0c40292630cb23e0431a863b1d1a33443f691cf236e3a6c90e9167087a35f48a98ea91b0e1be43fd4d879b0e3e047a78d151a521f9402f91bd0fed4a0e113841b237e3dec12c8f791c261fb2912d2250116341c0f34fed8fae1fea771c23d020a3f1e89e8274a42749bc3f783b719ae484c9408fc702460f3c20a83e71dc61f9c04581e7037a1fe47b38fed250607fc7824ee3876e335c909812324de1fbc7e386191dc63c6404b926f0fde0f3c9408fc7082a) (ReplayFast.packedGroup 4 0x3df43fc8f1f251a0d149218f5b1eaa442c1028c9519763c546458f010fea3b4c6414d43a52a350c6a291df252a11e4771824923661fa43269039100a40fc11e8d410352360c3f687e91c6e414c72f92e91e620e840af8d631c9935066a28d410fda3d347798e36a367185c94a4ed39da611e48d987eb245a370c70f87e51dee151c76787e89c3f1fac916854f1def229477b4dc39b861fdc3fc83191c3e11e48d983cd22ce08f42cd8fc7207240fc3f5922d0fde09243f6905720921f9467f8cbb900a32ec1af8f2f2202473474287711c9e452a824d1670fd648b43f690571b861fdc3fc831923660f34402854f0942412477b8f091bd63e3465d90911e5e3cb497487d325561e4a848d09107564aa27c6c4a10a9e1fbc6e187f70ff20c648d98805245a3e3488991051b623f8c3308d81241a4aa41d592e90fae4532906d1131b622014848889f0dd6483497491cd2296393c6d58d69258a3ab26e1c7f90682370a70fc7f908fa04346ed8e1f23714aae40287850f02414c9558e66a1f34a04401822724de43e48b38e311ec20f641ed929510021f9c44b87fb0fbe384c6a4812303a604ac0e58d0d21fa1f9473992630b36321c37c8d152256424c7a785cf254202f49268805049a11c496b4e138ff243e43fd9281100638c494a87e7112e)) (q (ReplayFast.packedGroup 3 0x200c81e8fa110023d9c6a187fa9f433e847b387f9021a3d6c9408803236239ec71a8ddb24d61fd28d8ceb10fd138d671a91b1249d3d6e3fd92811eb6200c94a87ef0836201494088030ff23d9c086903f1f8d4a563fd92950bee3adc08287df0b3649ea75bd2811eb63d9c7e382071d6d40fe81f92951a8620042fb87d3047a4a0412487ed20a61da49508dd1231e3d2a6a1ceb70b36350c18f87f89a87350c23c810523661fa47719039100a3c7c71a83bb0fee3df488086f323593c7e8d984791dc64a0411e8f1f0fee0d3c7ad8203227a400a78fcd4308f204148d987e91dc609243f6864d049640e481f823d2502) (ReplayFast.packedGroup 1 0x75887e924de1fbc7b3861921f21faa7b3c7e71ece3d249408803207a0d143fc503da502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000002200002000000000000010000000000000100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000002200002000000000000010000000000000100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000002200002000000000000010000000000000100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 112, 169, 189, 193, 224] 0x100000002200002000000000000010000000000000100000002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
