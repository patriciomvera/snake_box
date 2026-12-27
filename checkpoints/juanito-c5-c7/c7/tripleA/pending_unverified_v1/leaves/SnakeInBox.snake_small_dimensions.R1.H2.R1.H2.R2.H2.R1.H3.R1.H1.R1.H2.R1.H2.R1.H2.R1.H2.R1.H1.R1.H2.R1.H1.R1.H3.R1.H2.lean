import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xcf597242)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x125e44274)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb65652c8)) (leaf 0x1a22844888f)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613266)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe1dbc24e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x1428d4)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1021f43c875)) (.fork (leaf 0x14e23c44887) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1025fd260)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd8daa352)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1306594b0)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x11e80c)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x118e2a26c)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xee5d5254)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x156ea6290)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 1 6 (by decide))⟩,(up h 72 [71, 80, 104] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 14 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 11 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 36 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xf21dc1c837)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x15587a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfc5f125c)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd45a1340)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13c8c8)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbbd70238)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x11361f26a)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe7dc838e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x14c69128a)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x119882)) (leaf 0x113189)) (.fork (.fork (leaf 0x105145) (leaf 0x108e0a412)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdd5b324a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13f8ce)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc8589310)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f63746c)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xf35df258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1656c3298)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 21 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 10 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 3 3 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 0 1 (by decide))⟩,(bitC h 3 1 3 (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 38 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x720dc14827)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12e8ac)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd259d244)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x128e4a492)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb8d6a2d2)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10fe18268)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xe55c3250)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x146685286)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1922a444885) (leaf 0x63e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x105603404)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0xdb5af24a)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13365f4bc)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc458123c)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11c63126e)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf0dda3b2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x15e6b5294)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 9 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 2 4 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 15 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(finish h)⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1021fc3c861) (leaf 0x15787e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xd65a5348)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12de54278)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11d88a)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x106151) (leaf 0x11562326a)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xeb5cf252)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14785e)) (leaf 0x70060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x11a804)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xd214424847) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xdfdb824c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13ae6e280)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xcbd90240)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x122e3e272)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf55e33c4)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x16c6d129c)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 28 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 36 [35, 40, 52] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 13 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 7 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1422741081d)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf8dea25a)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd0d9a244)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13b8c6)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb7567236)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10e615266)) (leaf 0x1111d9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe3dc024e)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x143856)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x19a31446885)) (.fork (leaf 0x1922a444887) (leaf 0x2b9))) (.fork (.fork (leaf 0xca15424845) (leaf 0x131832)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd9dac356)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13165b4b4)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc2d7e23c)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11a62d26e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xefdd8256)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x15aeae55a)) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 2 1 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 11 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(inc h 18 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x19231c24847)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12f82e)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd55a3344)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12ce52278)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbcd722e2)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xc214424811) (leaf 0x11462126a)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xe95cb252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1468dc)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xb1d5c2b6)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xce12423807) (leaf 0x109e0c416)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xde5b524c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13866927e)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x120e3a272)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf45e13c0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x168eca29a)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 13 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x15a2ac1682b)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xfb5ef25c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x123816)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x129e4c496)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x11c808)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x111e1c268)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe6dc6250)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14968b288)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1e23a4688c9)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xca15422805) (leaf 0x107607262)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1346614c0)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc6585308)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11de34466)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf1ddc3b6)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x161ebc296)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1021fc3085f)) (.fork (leaf 0x12a23444885) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x130830)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd7da834e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12f65727a)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbfd7823a)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x116e2626c)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x153ea053e)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb45612c0)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x10c611266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe0dba24c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13e6754e8)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xcd593242)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x124641274)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12d8aa)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x16fed829e)) (leaf 0x820e410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 11 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 36 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 1 2 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [12, 16, 28, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x820f41081d)) (.fork (leaf 0x1fa1f43685d) (leaf 0x151872))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf85e925a)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x122894)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x126e46274)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11b806)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x10314b) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe2dbe24e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14267d284)) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15226444887) (leaf 0x2b5))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1035ff260)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd95ab354)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0xc1d7c23c)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1378be)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12b826)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x101177) (leaf 0x157ea8290)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 5 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(inc h 47 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xfcdf225c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd4da2342)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c651278)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbc571238)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc214426811) (leaf 0x113e2026a)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1298a2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x10316d) (leaf 0x14d69328a)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0xb0d5a2b2)) (leaf 0x19623c4688b)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10960b414)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x12681c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13766727e)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x120890)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11fe3846e)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0xf3de03be)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14d86a)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 3 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 44 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [70, 71, 101] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(prev h 19 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xf21a41c829)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xfadee25c)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd2d9e244)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12964b494)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb9d6c2d6)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110e1a268)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe5dc4386)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1448d8)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023fc608bf)) (leaf 0x1922a448889)) (.fork (.fork (leaf 0xca13422805) (leaf 0x106605262)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0xdbdb024a)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x133e604be)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc4d82302)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11d633270)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xf15db3b4)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x14b866)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 9 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 2 6 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 15 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 68 [72, 84, 100] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(inc h 12 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(prev h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1021f43c861) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0xffdf825e)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd75a7248)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13d84a)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xbed7623a)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0x10c151) (leaf 0x1368bc)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x12a8a4)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x15369f28e)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xb3d60234)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xa212422809) (leaf 0x1338b6)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe05b924c)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13be70280)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x121892)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13a844)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf5de43c6)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14f86e)) (leaf 0x720dc0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 4 2 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 1 1 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x620b414825)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf95eb3d4)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd1d9c244)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x128649490)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb8569236)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1348b8)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x128820)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232454889)) (.fork (leaf 0x15226444885) (leaf 0x2bd))) (.fork (.fork (leaf 0xca12422805) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12589a)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e8cc)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc3d8023c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b62f26e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf05d93b0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x14a864)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 37 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 18 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a32c2684b)) (.fork (leaf 0x1021fc3e879) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfddf425e)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd5da4346)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12d653278)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xbdd742e6)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x114e2226a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xea5cd252)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x15069928c)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0xb2d5e2ba)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xce15c23807) (leaf 0x10a60d418)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdedb636a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1408d0)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xcad8e240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x121e3c272)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf4de23c2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x104a07) (leaf 0x14e86c)) (leaf 0x3a06c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 13 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x720dc1a833)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfbdf025c)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd3da0246)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12a64d498)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbad6e238)) (leaf 0x10f195)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1358ba)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe75c738c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14585a)) (leaf 0x54028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023fc788ef)) (leaf 0x3103204c09011221842008)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x108609264)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdcdb224a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xd219431845) (leaf 0x134e624c2)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc758730c)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11ee36270)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12c828)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14c868)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 10 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 3 1 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 12 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce38c33863)) (.fork (leaf 0x3105209411822042804) (leaf 0x158900))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1015fb260)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd85a9350)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x12fe584ae)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0xc0d7a2f2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x117e2826c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xed5d3254)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1546a1540)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb55632c4)) (leaf 0x1422444788d)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10ce12266)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x12781e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xce595242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf216424819) (leaf 0x124e42482)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf75e725a)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1706d95b0)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 23 2 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 11 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 17 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 46 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 1 4 (by decide))⟩,(up h 72 [71, 70, 80] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf7de83ce)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x122814)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x126645274)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb6d662ca)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x10d613424)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xe25bd24e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x105169) (leaf 0x141e7c284)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1021fc3e87b)) (.fork (leaf 0x15222443885) (leaf 0x2b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x102dfe260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd95ab248)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x130e5a27a)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11e88c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba15429845) (leaf 0x13783e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xeedd63aa)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1576a7290)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 1 7 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1021e420839)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xfc5f13e0)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd4da2246)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12be50278)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xbbd702de)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11361f43c)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x129822)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x10216d) (leaf 0x14ce9228a)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb0559232)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10960b264)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdd5b3364)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xda19431845) (leaf 0x136e6627e)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x120810)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11fe38270)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0xf3de0258)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x165ec4298)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 21 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 44 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 0 1 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15229c14827)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xfa5ed25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xd259d338)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12964b276)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb956b2d4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110619268)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe5dc4250)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x144858)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x2023c4608b1)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x105e04262)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xdb5af35c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x133e6027c)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc4581300)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x138840)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xf15db256)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x15eeb6294)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 2 5 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 12 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1021fc3c841) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10ca17) (leaf 0xff5f725e)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x124898)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12de544a6)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xbe57523a)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x109151) (leaf 0x115623444)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x12a824)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1478de)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x11a884)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xd214424845) (leaf 0x133836)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xdfdb836e)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13b66f280)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x121812)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12363f272)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf5de4258)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x16ced229c)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 35 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 4 1 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c628c31823)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x152874))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf8dea3d2)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd159b244)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x128649276)) (leaf 0x1e23b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb7d68236)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x10e615428)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe45c124e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1438d6)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x16a2944a885)) (.fork (leaf 0x15224444885) (leaf 0x2bb))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1318b2)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x12581a)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13e84c)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xc357f2fc)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11ae2e26e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x15b6af55c)) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xc216428849)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12f8ae)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd5da4246)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12ce524a2)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xbd5732e4)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x114621440)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe9dcc252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x14fe9828c)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xb255d2b8)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10a60d264)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdedb624c)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x140850)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12163b272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x102a03) (leaf 0x1696cb29a)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 45 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xfa1b41e82d)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xfb5ef3dc)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x123896)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a64d276)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11c888)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13583a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe75c7250)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x149e8c288)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1e23b4688cd)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x132834)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xdc5b1360)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x134e6227c)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xc6d8630a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11e635270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xf25dd3b8)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1626bd296)) (leaf 0x720a40c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(prev h 6 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [4, 12, 20, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ca38c32863)) (.fork (leaf 0x18a25444885) (leaf 0x158880))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1308b0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd85a9248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12fe5827a)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc057923a)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11762726c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xecdd23a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1546a128e)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb4d622c2)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10c611420)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13ee764ea)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcdd94242)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x124e42274)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf6de625a)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x1706d929e)) (leaf 0xc216410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 4 5 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 29 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 1 3 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc21741081d)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf85e93d0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd0599244)) (leaf 0x1121a1)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13b846)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11b886)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xda14426845) (leaf 0x10de14426)) (leaf 0x3b03e0700d91a83204c058))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xe35bf24e)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x142e7e284)) (leaf 0x1fe3bc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15229444885)) (.fork (leaf 0x19226444887) (leaf 0x2b7))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x103e00260)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd9dac248)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13165b27a)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xc257d23c)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x119e2c26e)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x12b8a6)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x106a0b) (leaf 0x157ea854e)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 9 2 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 26 6 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 5 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 47 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xfcdf23e2)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd55a3246)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12c6514a0)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xbc5712e0)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x113e2043e)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe8dca252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14685c)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xb155b2b4)) (leaf 0x1962ac4788b)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x109e0c264)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12689c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x137e6827e)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc958b240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x139842)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf45e1258)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14d8ea)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 3 4 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(prev h 0 3 (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 7 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x7a0ec1682b)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfadee3da)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd2d9e33a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x129e4c276)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xba56d2d8)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11161b268)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe65c5250)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x148e8a288)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1a2334648c5)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0xdbdb035e)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13466127c)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc5d84306)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11de34270)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf1ddc256)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x14b8e6)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 2 7 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(prev h 12 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 2 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1b634c2d853)) (.fork (leaf 0x1021e430841) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1005f925e)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd7da8248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13d8ca)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xbf57723a)) (leaf 0x13225444819)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11662526c)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xec5d1254)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x153ea028e)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb4561234)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0x1921a424845) (leaf 0x10be10266)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe05b9370)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13be704de)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xccd92242)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13a8c4)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12d82a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x14f8ee)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 17 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 1 2 (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x7a0d416825)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12e82c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd1d9c336)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x128e4a276)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb85692d0)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10f617268)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1288a0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x19226444885) (leaf 0x2bf))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdadae24a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13365f27c)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc3d802fe)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11be3026e)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc34839) (leaf 0x14a8e4)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 2 3 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 12 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc21742884d)) (.fork (leaf 0x1021fc3e861) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfe5f525e)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd65a5246)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12d6534a4)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11d80a)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x104151) (leaf 0x114e22442)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xeadce252)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x150e9a28c)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xb355f2bc)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0xd212423845) (leaf 0x10ae0e264)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdf5b724c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13a66d280)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcb58f240)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12263d272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf55e3258)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x14e8ec)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xf21d41c835)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfbdf03de)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd45a1246)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13c848)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xbb56f238)) (leaf 0x114195)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x112e1e26a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe7dc8250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1458da)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x119802)) (leaf 0x110189)) (.fork (.fork (leaf 0x102145) (leaf 0x108e0a264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdcdb2362)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13f84e)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc7d8830e)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f637270)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12c8a8)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14c8e8)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 3 2 (by decide))⟩,(bitC h 9 1 3 (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 0 0 (by decide))⟩,(bitC h 3 1 1 (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1d638c35863)) (.fork (leaf 0x12e23c44887) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x18210418821) (leaf 0x101dfc260)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd8daa248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13065927a)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc157b2f4)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11862926c)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xeddd4254)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1488e0)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb5d642c6)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10ce12422)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x12789e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x142854)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xced96242)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x125643274)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf75e73cc)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x150870)) (leaf 0xf21641c819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 1 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [12, 28, 44, 60] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x232446d88eb11f6242c481890501ce13343cd4de1929a252c4c7898d1182230c07484cf0f35377e6d38ddf1315369e4be8da712fd377e6ef8dd91bba25e44bd896512ce3784486892d18b225746f1c94b1006253262ccc59128537864b3896512061fcc4824ddd9bb237744894dd99bb2373c47e4dd99bb2317c4764dd99baa376446e4ddf9ba2377a6eacdd11baa232a6e8cdd11b4622da6e8cdd11bb6373445088a31132226c445887710e21f444394ddf9bbe37546ec8ddd1b9e317c4b18c59128625844a6894b1196237447688fd122624b4486890f1206241447d88eb11b6232446088c301d613543cd4c599bba37446d18dd51bb2317c6e78dd318b2375c48888a1125622dc4a288cb124e237448688ed11f937766ee8dcf11fd37766ee8c5f11dd37766ec8ddd11bd37666ea8dd9119d37566ea8da3117137566e88dd5114d37466ed8dd11119376e4428da1110d375e6eb89329bbf377c6e78c5f1bba37646d18dd5128e25244998dd31256316448888ff11de237c46788b9114a375e44c87dd1135316649989030fe224126e9c93312321fdc48d4ddf9bbe37646ee8dcf18be368c6e8892f1262246448d8dd31172233c46f88ef11fe2444489890311fa23b446e88cb116e316444688a10176226262cc88518b2221a6e9cdd51ba22294453889b111a342c4434ddf9bbe373c62f8ddd1bb2368c6ea8dd11b9a245448b890311fe23bc46f88cd119e230445c88a5114e2264447801b10e221da6eccda31bb222ea6d1c8af1b4622c26efcdcf1bbe24026e7c8f31b5a23d26efcc5f1bbe23c262fc8e31b4a23926efcddd1bbe23826eecddd1bb2234446988c1117622bc62f88b09bbf377c6ee88d49bbf377c6e788be9bbf377c6e988ac9bbf377c6eb88969bbf377c6ed88829bbf313c626886e9bbb373c6ec88bc9b9f374c6e788aa9ba7375c6e988949baf376c6eb88809bb73134625886c9bb3373c6ea88a89b9f374c6e788929ba7375c6e9887e9baf312c624886a9bab373c6e888909b9f374c6e7887c9ba7312462388689ba3373c6e6887a9b9f311c62288669b9b311462188649b9337246044dcb980e37263d98c049b7b36f45794dc79b7a2bc26e2cdbd15dd370e6de8aec9b8336f45754dbf95d236f63d48ae69b77002441f800a9b73002441e800a9b6f002441d800a9b6b001441b80069b67001441a80069b63001441980069b5f0024405800a9b5b00143f780069b5700043f580029b5300043f480029b4f00043f380029b4b00043f280029b4700043ef80029b4300043ec80029b3f1ed43d587c69b3b1ecc3d487c49b371eac3da87c29b331ea43d987c09b2f1bc40054d958dde002a6c9c6ed00153646375800a9b1f1ba40054d8d8dce002a6c5c6e500153626371800a9b0f1b840054d858dbe002a6c1c6cd00153606365800a9aff1b240054d7d8d8e002a6bdc6c5001535e6361800a9aef1b040054d758d7e002a6b9c6bd001535c635c800a9adf1adc0054d6d8d6a002a6b5c6b3001535a6358800a9acf002c35780089acb002c35680089ac7002c35580089ac3002c35480089abf002c35380089abb1a540034d5b8d26001a6acc691000d355e34780069aab1a340034d538d06001a6a8c681000d353e33f80069a9b19f40034d4b8cf2001a6a4c677000d351e33a80069a8b19cc0034d438ce2001a6a0c0070cde001269fc0070cda001269ec0070cd6001269dc0070cd2001269cc65b000534de32c80029a6b16240014d338b0e000a698c585000534be289800a9a5b14440054d2b8a1e002a694c50d0015349e285800a9a4b14240054d2389e6000a690c4f10005347e24480069a3b121c0034d1b890a001a68cc4810005345e23f80029a2b11f40014d1388ce000a688c4650005343e23180029a1b11040014d0b887e000a684c3930011341e1c880089a0b0e3c0044d03871a0022680c38b001133fe1c4800899fb0e1c0044cfb870a002267cc373001133de1b8800899eb0dbc0044cf386da0022678c36b001133be1b4800899db0d9c0044ceb86c60022674c3610011339e1af800899cb0d740044ce386b60022670c00906b2002a66fc00906ae002a66ec00906aa002a66dc00906a6002a66cc00906a2002a66bc30b00093356184800499a70c1c0024cd1860a0012667c30300093336180800499970bfc0024cc985ba0012663c2db0009331616c800499870b5c0024cc185aa001265fc2d3000932f6168800499770b3c0024cb98596001265bc2c9000932d6163800499670b140024cb185860012657c2c1000932b600282bf000d32ae00282bd000d32a600282bb000d329e00282b9000d329600282b7000d328e14e800099430a6c0004c9f8532000264ec2970001326e14a8000993306940004c978346000264ac1a10001324e09280089923048c0044c8f82420022646c11f0011322e08e8008991304040004c8781fe0002642c0fd0001320e04280049903020c0024c7f8102001263ec07f000931ee03e800498f301ec0024c7780f2001263ac077000931ce039800098e301c40004c6f800201bc0014c6d800201b40014c6b800201ac0014c69800201a40014c678002019c0014c65800201940014c63809e0002630c04d0001317e025800098bb01240004c5b808e000262cc02f0001315e016800098ab00ac0004c538052) (q (ReplayFast.packedGroup 6 0x3e4606880d51b313e3e3d185f10ba13e363d281f3190207da7c5c145027e36727c4c57f0af6364473c4f87881a1ee27c2c63f0c8e1efa7c1c22b0bee1e927c0c4f91e623dfe19087b09efb089c11887a71ef717fc3d14f7980c203ba7bbc7970e0a1dd27bac30d065a0d3a7b9c0dd1d9e36627b8c5f50c1d3d4e7a987490f453dbe3cd805901e13db637b8d9e9ed70a343d74f698e6e21643994f679bfa1e827b2c14f1b393d8e27c879b0f623d8602b832101dd3d7e04480991b313d767ae83e90f753d763aa875f0f720f943d24f5b8f721bcc3be4f5986961ec27abcf510f9e380a7aac2f90f613d4e1e087b69ea31e6463a8c7f003d3d3e07c879a996b32d46678c751b313d367928f151ccd3d263d8833118b23d247a5c6650f5d3d263d882a718b13d1e28e857a9e8b16742d18f4383ea1e9274ace950f7137d63cf812d1be93d062c885970b361e7c3ce812d03293cfe6f280591e7b3c2c3d74f3b8f3a04cc09a87991e7311342a94f37876a1eda79ac7af05463cce122828c9e6303bc3cd4f2f8126021c6cc4f2d8f761d4c2fa87930f1d3cae13d87ac9e531e6c275884f09d93c9e1ce840c9e4b1c6438a8d9e9e470ecc1da85b69d0b14dc7424f218f3e11e478fc7130af53c762c8860c9e3737bc04b85bc9e331e64238861908793c5e2088831081d3c5638e87171b3d3b9e3dc830f07b610bc7738f139036103a788c12f0a521e72787c227043e3b6c2ce87a49e1b12542db4f0b8f3e1c24784c5910af53a1e3d18e870ba13c1e24a85250b793c163dc819303221042781c7990fae3bfa780c4130f713bfe01087989d531a6c7544ef79dee2e3277acef517b13bf677b8b8e9df73bdc5c84ef99dea2f6a77bcb891b662e2a77acbd51b722f5a779ced91b3616842de4ea38ace3a8a778c32d061e0d2a777c2230f46088c10f82270f4a16742e74eb39d662e82776ceb317453bae7598ba49dd32ec419c8bb29dcf1ee4187842f07b6104a772cdb31b313b8e6db83649cff39fc27c80ca9dc3335c6cc4edf8bea184276ec6610e06165c3974edb8bd61e9276cc48d0932366a76bc6a10d3e1ee419487ae9dab36c41d882cc9da70eec7654ed184fe1eb2765cdb31d953b3e26280e10f493b363d384f90c193b2e19882de9d9310243dc4ec787ba1032762c5f10c213b0e17782e51b313b062fe86109d7f103c3dc4ebd88161ee275dc57f0f3d3ae63cf85690afd38263d287a30b56382275bc541029a1e8a75ac4f90c193ace5ce8db5173d3ac628b855a9d5f0edc756c7410f4134262cb86d10e5d39962b68e6499fb1e7c67e8d0903393aae1bf86dd0f393aa638987749d4f06ac2cc879c9d4b1e343dd4ea38ac2367a750c7a11d3f16742dd4e9d9bde12442478e9b81de3a6602b87989d2f16742dd4e95876210226acc7bb0f1235643c74e9399ee3672748c4710c993a3e01d84530f313a361a5882f18b13a2e68d8d9a9d13366c2d084a10b9d3a1e72e8e858a7e367a741c21d04563812740c4570aa539fe08c87b09cfb1ec41a28e7b86420c743cd84790f5d39e629785191b3d39de3be87b89ceb1e7c09c81949ce70f7c3af87ba9ce31e7c0ce8e6f82c605a46ce4e6d825e14c43cf4e6b8f4a1d6c26585ea9cd301843d74e6788521eea732c56f02ca367c731cdb91b39398617682e31b31397e21387ba9cbb1e8c29b859f0ba1396e1cf870d0f3d39663d3810b0c19395e08781111cab18343d34e538f4e043c3d84e5185021eb2727cc4118a1393661f8c509b5736ac5b44e4b9b562d9a724cdab16c9391e6d58b629be737cc51b4e459be628d2721cdf3146539066f98a309c7f37cc5174e3d9be628b26efcddf138537866f089ae9c7737844d64e399bc226aa71bcde1135138d66f089a69b4f369c4c44e339b4e261a718cda7130938be6d389829c5b369c4c04ddd9bba25da715cddd12e937666ec895a9c5337644ac4dd59baa2492713cdd5124537c66f889089c4b37c44834dcf9b9e23e2711cdcf11ed317e62f88e89c43317c4734dd19ba223626f5cdeb118d387e6f588c49b47368c45a4e1d9b4622ca6edcddb1115386e6ed88889b9b373443c4e199b9a21da70bcc4310c538563d586209c271ecc1e14e118f520a0a707c7a904b938363d4825a9c171ecc0e34e098f660712703c799003a1f2400f4e058c221e9a701c0270f3138063d283dd02c6070c0fb4dff8f4237f628e85b699770d1465d83489bf714e42a18d9e9bf31eb412282a304f537de3a987789beb069c0ca4dab96be36ac5b04df3945236a45154c59868e1ec26eecdd912be377462c4ded816202cc3d18d99095a36c46cd4dd99baa37646f64ddd9bb237744964dd59be237544854dd99baa37644874df1920624146f7c0950f36125c04d87989bdb24a449f89411ba6248a6eacdd51b9e23ea6eacdd518be23aa6eacdd11baa236a6e8cdeb1ba223226f5c8c1118637966f2879b08e611ec3cc805f0f3d379602d80630f3211dc3cf4ddf9bc2377c4d84de1934636bc4d24ddf9bbe37746ec899f131a37a46f08943125624b448c890d0172240a6f0cda71bbe37446ea8c5f1bb2373c4cf8de9134226246f3897512ba378446488db1bca23ac47d890e9bd3263c4c687fd1265379e4c7898d12ca20244b34de59ba2375462f8dcf131e26344ae895f1296253449f89291bc2) (ReplayFast.packedGroup 6 0x442632987aea20f195c3d751058c761eb2881cdb70d7544063bb87b8a1ff07343d04da59b4a01d287ec19d0f3d43ee0cd879ea1f3067c3cf50f7832a1e7a87ac5590f3943ce1eb87b6a1e30d3c3d850ef88221ee2876c5550f3943ae2ad879ca1d3154c3ce50e78aae1e72872c4e90f35438e272879a997732ec3d850e181e61e6a86fc5b70f41437607a879aa1b703dc3cd50d9868a1ec286bcdb1059943561a687b0a1a70a443d750d181e21e6a867c0250f31433600e8798a197369424150c98c721eb2863c6330f59431631b87aca18718c43d64d7f9b2235fa860c2a705461cbc36a87ac9ccb05b473250bf836e16ac3d14d359a6a1c6c3df50bd8c9a1eba739cf5d1ce61e9285dc6d90da6367a85cc0a5015e366285bcdb10cf5412e36d872e9aff35fc8254f538f3a3a142ac506fa0de3d4a85ac7a1091e37fa859c5670df6160a6edcddb113d40ae8158a3ca16340ac51f50afa0562902856ca8d152142ae5468a92a1532a3454750a7956a2ae2852cab51575428e55a8ab6a05340a456450a1a0522b2a84fd029158d409e8138b82a04b40945d55023a0462f42810d02117c1407e80f8be89fc33f846074ff39fe6305a757ceaf184942768158a42a13740ac5225099951a2a5284bca8d152d42565468a98a1272ad455e5091956a2afa847cab5158142368148acca11740a45675089a04e2e12843d027170d42168128baca10740945d75081a0462f4a83fd02117c541f680f8beaa0f740ac5235079a0522b4283bceaf184d37866f089c0a0eb3f8460850739fe630626efcddf13b53a06740879ca0e315ac2b18d9ea0df0efc3db4eb1807201147588798a0db0e9c1d48d9ca0d71e7c38387031cd20652784cf090f3d41a63cf8061073a0652833cf9103e941963cd831501aa03d2831c7050b221cba830c5250a3a1e643cf80571ce9417e2de87a0a0bb14943cc505b85f61ec282cc79d0aaa34942a9505783c61eda82ac2ab0546412439750538b2e154a7cdc79b1bca11d47cd504d8d364132828cd7f1b3d413e0cc879ea09b1c0c3bf504b9a56367a824c7030f5d411e3d88115068941163d085a1091616f2821c5250a3a14a43cc879f00ae065a820ce850ab540fe39e85b6a07b167c2de503b85561ce44288fa8a0731cbc36b8f24a06f1eec1ee87a49bfb37f43d050359a3e3b6a79ccf390f3940ce2ce85bca06331ec6cc502f897a130c6cd502d8a4e14547924e2b9bca11bc23c8f350f31377611286030f4538660f087b69b9b0d243d84de98f3a1e8475085590e7a3a126d3c799003a1f2c0114da38af61e7a729c7971ca537ae3cf85610b01379e06c8d989baf375c49d4ddf9bbe37866f08de71baa37c46e78c5f1ba237ac6d18ddb113e22646d3899b131a389c05f89189bcf379c6ec8da7133637a449d4de79b4e2674719899b1bce25c26ebcdd71ba6389c49e4dd79bae376c44f8da31bd6374462f8dcf1be2374c48f4ddb9bb6373470b886110be386443887cd10e5369e6d38ddd1c5225344a58e2b12ca200c4b3502ba0561e7c51d8593147140ae51c8ea7147540a681487a520561e9c5628221158540a681487bb158a1804561502b958a3e0c5615029958a3df4561502796fe36c45c050258f6240943cd8ba906462e9a812cba91dae2e9a811cbcd1b6e2f3a810cbdf1d562f7280fcbe51b762f9a757ceaf0f4a407c3dc8c231ce6308280fcc2118463abc80ec75d0f493abe6118f5d18413f8660587b71fc21ee47578c0c9fe7304c60a8ff31ea73d4c3dd4ff39fe61eda80dc32106463e8280cc4510a4a154a657c79b01e603bc3f68345069232ec6578cd51b31405e0a481430f79405657a861b15ed404e28e8552a023022404c8f92a01f136426d8f9ea01b1e8c6618cc1039d402e41083d6a013173c3d150078f4a13242d38edaa00b1e9c4108ec50f453fee7fd879ea00717043d150018a3a15ec2c5858f1fff09043d34ffd8f36379423a8f31011e1e627fdc58b1e8d3fe618c80991da93f963d285f11fc93fde6da8d9a9feb168c0de87a29fe7304c1df8c149fe314742de4fef899e13447cf4fed8b7a1e827f5cc33186d3fa606980d91cc13f9e0ff82110f4a159c3cf4fe58b3a3b6a7f1c11b09fa1e9a7f0cc0b1e6e30327efc7b90d363e827eecd911b163d2c399873910a21e740f287b69f1f16747c74fdb83ee1e927ecc1e10f4d3f5e0a0813d0f793f560ee87b69fa709a43de4e9b8b7216ec6f7884b1d353d2e1538f4a9fa31ccc42887389f9f0e6c6ce4fcd811a03d464081cc9f9710d47da4fc9938a15044e34fc78a7a1efa7cac79f1f2a06727e2ceab0e6d3f0e3e980f29f830c743dc4fbf8f5e194442b864e9f7b0c4418d8d989f7710f43cc4fb78f763d4c7db4e5184fa1f3c7284eab9d561eda7dccda31bd53e963cd80571f493ede3c787ba9f6b0bd41a24fb395ea187c57b4fb1960e2c24132826b0f793ebe7d5830f06323e4c6cc8fad85c231627d5c349068a0bac7c94fa99f521cca7d1cfa31f3d3ea61558f690f593e9e25084a51b353e9604e8f309d4f06b475387a69f471ebc42486569f431de43dc4f9f8ca21eba7cec78b0f753e6e798809d0f313dee06980f49f073e0c7bd4f998ef61ee27cbc7af051e1f5c1494f958f3e1f540cc4f93865a0cc46cc4f0d8a4a3c32778c42f1de13dfe0858f7f01e9))) (q (ReplayFast.packedGroup 6 0x3bdc6df509fa13e36fa855ca5f215542a652f90a89df33be4527502ba056293a775c9e313f942864f18a029c4326e44e54e3593722742716ce2d1c69428e8518e2121423bde77b8eed9dda3bac8128ef99df24086810901f20fd3a6e74d879aa03f407c71b8fe120f93dfe27c8f7e9fc3375c7f04f779eee1ee26edcddb1ba145766ed915c9bab376c6ea515f9bb6457a851cddb214538866ed8e20a143376c8504ef79bb63bda776cddb1dd93bae6ed8eeaa04b376c8124ef99bb63be2810cddb204141fe6ed907ea03f376c80f4e379bb638da83ecddb20f93f866ed8fe09f73376c7dc50759bb641d26ebcddb1bad45866ed91609c4f376c713517f8e4618928bec72308c145ee3a68688a2f31d8431151778ec215ca8bac761093945ce11982b4a2e30cec159516f878e0e0a8b6c3c704c145ae1f681c8a2d30fb4142516787da0e928b2c3eb0789458e1f580e49bb30fac05b4dd59baa37628afcdd512a945866ea91609c4f389c8af515d9c4e45727dccfb912a141d683a89509ba337444a851619f72255a8afd07512ad45766e889569baf37446eb5077a0ee30ba6e4cbfd1b91373e5fd8dc8a10342045f94e3d9c7a2fca843d0871b9d42c68588dcea03b421c5dd4e17a1622eea6d5cb491b5542be5a490ae9c3b2d1c8574e1f963a2cc262fcb1b1661423e58e8b329b7b36f45825029a0522c1284ad095211d423684a908c9dfb3bf48464e2394b229ba717ca5914e137ce5068df2a10b28348424ddf9bbe27d2719cddf13e538a67148e329bb337647174fb99f7224da6e8cdd1126d41d66e890749be330c461b4e1b90e6386a839c87320e5408e8118bf0a11342246f84dcfa1122ef2712d089176d409e8138bb49be3409c5dc4dd19ba2247a6eacdd11ba93ee66e88fb8a0ef307c83b4eaf983a3aba6e4cc031b91372e6008dcaa1032f1c8404e3d978a4202843cb77210d42c65ba90869b572d746d550af96b636aa725cb591c9542765ab8e4a9c932d54724509b96a63922723cb511c8d41ee5a78e46a147428c5864e219c422bf2851ce2115f136f65728dbca0532b8c6de4dc795c2371a6e0cadf1b8d371656e8dc49b872b6c6e150a1a14237026dfcad71b8138867108dbea143388456c508f9566423a846cab1211d42465579090a1172ab484850939556424a83ccaa92125429655390a4a14f2a948524ef79dee429a84fcaa1214d3886710909e9def388455150959516425277eca892129425e54390969df72a1484b509995064262759ca81213142ae53f90aaa15b29f48554eed9dda42b2854ca792159388671090a89ddb29ec710ce2114b93bae5308e219c422932812ce2114a137ce5128df2a10b289c6f94e4594463912841ca211c89390e50f8e429deb28747214e419436390271fca191c813be677c8e3ea057285471f4e219c4240aa77cca171c4338844fd502193fe388671089e0a0ff2794710ce211391407e4e68e219c4226da71bce21137538ee4cc8e3a9c73265c71c507da0fa38da71ac9931c6d38867108e34a0fb38844ca4e3392e638ca717c9711c6538c64b78e309fc33f847174e2d92d638ba710ce211c593f864b68e219c42253a6ebce2112a537566ea8dd69c4f389c6eb4e219c4224d283ac9391c43388448e4fb99c4224826edcddb1f71393661d8e4c9fe730f47264e1b90be386a839c8611c3537266e490729b97372c7f94dc99b9241d26e5cdcb1fc14206840907ca047408c80f5081a10241fa811d023204142068408ef8a047408c77a508197964202811cbc92045421e8439082a11342248425027a04e4092843d0871dd542268448eeca04f409c7595087a10e2e6a844d0891731409e8138b96a10f421c77d5089a1123bf2813d0271ded421e5be9086a1132dec844502796f2409a6dfcad51b7d423e8479078a12342448455093a1264232852d0a52141429e8539028a13f427c54f90a2a15329dc8544df39be641ea722ce452135390e721909c9c8339048574e3f9c7e42c2815d02b142638f271ac9911c6938b64b48e2c9ba337446f84e219c4238926e8cdd11b9d38867108e229ba3374462f4e219c42235c70f889d1c39386e70d8e1710e93d767ae901ca2b73cdc3dc4e4f9872393c61a8c331862393461e884518753a6e74d87a0a2b3075c3db5001a0021e7a779cef30f413ac60208eb0995f32bc3d84f638a023d8a7c0c5011f013dfe7bf879a9f133e243cf4fab9f561ec27fec4791ff93e6e23c8f9a9ff30bb47fc506b8e0a41aa79dc12b1e753cfe02b8f3e9ee33dc43d34f0d9e1a1e827bacf750f613f2e7e587b09e0f3c1c3d051579d8a1e9a74bce970f4145566f7849aa2a73aac1c0500ba0161eda8a8c6110f4d3c0e7818e029de33bc43d84ed385c63b4a8a7cda1006145360fc87a4a29707cc3d251499b5e049a8a3c1ef0f4945160e787a2a287108c3dd51418bde1e9289fc60f0f4d44f62c0879ea27715f43cf51398afe1e7a89bc6130f4d44d62f487a4a267065c3cf513184fa1eb2897c0230f3144b600f8798a257056c3ce51298b961e8a893c5ed0f4944962e987a2a24717443d151218b9a1e8a88fc5bb0f4144762dc87a0a237139c3cd51198eea1ee2709d06f1c25445e32a87aea22b193c3d74ded814e37b2889cdb30d09444631a87aca21f10943dd510d83e21e92885c42b0f75) (q (ReplayFast.packedGroup 6 0x3c8c76485970f3a18143048cc10e7e3eec40a8e0c9f771ec427c879b0642140417a87ad089e3eec7c090e119ae31d47304cc18f361e7c74e81dd21bd38367398fd520163a9482287a29d4b3d648798f7f20de1eec8068ea49c331ec43db84351cda13e43cd83210a0238643cf8e0d0f323f0c79f8cd71f0232bc83e8def1e960b8c7918f591d9233043cb87051cd1383670c879f0f621edc21a8e6d09f21e6c19085010922362479187af1d921e5c3828e0d227a368c6f28caf1e9643047ee90630e6635cc6cf81dd1aad38663d887b7086a39b427c879b0642140474e8f231d921e5c70c87991f863cfc7f48f63013e022c66b8caf0ee236647308f4b1eb23304734d0f31d561cba70cc7b109f21e6c19087b7086a39b42808e9d1e463b243cb8e0d1c321eb4734844f1f763e048708cd718ea3984899870520c63aac36a81dd1efe402c7f687bb0f46167c80b51338f6213e43cd83210f6e10d42808e6d1d3a3c8c76487971c1a38643d6844f1f76438466b8f8118ea398473491330f4a077486f8fed0ee2167439787a31d56402a70ccf230f6210d417a837d1c32402c70290370f4538363d8843509f21e6c19085010f3a336422687ad21d243ac17a8fcb05463aac36b8f7f20163d2c3d78fd78f761e8c3818537202d33663ce86db1d013f8637a8d9e9beb113c7ddcde500c2015c7dd4f1f88ea3c7a7ddcfbb0c321eba7f4c79b1d3a3e9486f4d8988ea3c2a806c6a52019355e6978feca09f2fdc38f8bf4a2671e7c87081ed22662034827518190b61cc262dcfcb0f5939b627c8e6d0f3614743cf85250f32023c7b14e6d8f6213e43cd83210a0239cc3ce8e6d18b61edc21a83af06f6460429685910f323f0c66b8d5719d636243d28fe90f761e546fa4d898f6210d419080d11b12398404f8ed49aaf335c1bd8ee31d9209643cb8d890f4a3fa43dd8df58bea07847024fe99fd21ec28c0cc5b0f3a1edc1bd83af0f6210d473684f90f360c84280879f07363b8c8c08fc300ae096466b8df51e8236246ab8fe10f4546063ce8e6d18b61edc8c087af06f60ebc3cf839b1dc633646db87990a363f5a8c0c7b109f21e6c1908435075e1e7c1cd8ec90f2e0dec771850120d2094403091810b36069c7c090e10f4a381463a8cd70bea34443dd4fd78f6213e43cd8321086a3b243cb85011fae1e9470691910f763c9479691590f4635543a28cfca3231ec421a84f90f360c842808e7323223fa67bf8fe91fca075c3d14f7f9eb2105c87951918f6210d427c879b064214048c88f7e9c1b1ec421a879b06420be486c4fd78f6213e43cd8321086a3b2438187970f3e140473983dd23021eec7928fd71c1a1eb465c81ed21fa166c7b44cb98f32187c3d8843509f21e6c19085011efe32e4707825f22ca0be47ac90f3201633047094e0d85ea3ea487986051f6d3f5e3d884350f360c8417c90d89b131ec40688f911cc246667ac8cc121e533f67ee8d9ea30f092486b50078f623d644158dcc997f19843d74cbb9f5243627e1c7b109f21e6c19085011f863dfa62dc79d0f6213e43cd83210a02031486e8f310f6e316c29687991ec637942c884f90f3614b43cc80590f5e1c2475d852f0a321ec427f850109ee32ec7a590170f760f743d28cbf1cf2401c0eb87a2a00f0f743d287b1086a335c27c879b0642140473990371fca16748038fe90996034c6888db11daa3e9c6cd824b0e961eb42ea86cf1afe1cd280bc7951e4a1cca65dc7091d761ec421a83211f96436465d87ad20b60bb43308f910f4a32fc2b28e790d9e1cd46be8d35088e431a62dc7b10f6e13e43cd83210a02031486e8f3118b61e74736879f1ec6018402a87990a3614d480b8f4b230e33f48cc8d8903ae1e8a6c4c7b11e960c8466b84351b121e7473990371fca3fa40698f59193e3f5c8958e0d1daa34446cc87bb06661e547928f9c9c1b1ebc3cc861f04ea3834156916d056146663cf843519ae39cc1ee81ed01a21eec87e8e610f2a3c941f8839f0e661ce43028eab1f6e43ca8c3c4f90f3601843d78501034e3a9c0c491871aae075c3d14d578f6210d41908e73206e3f947028fe901a61e543cb87bb1d2a355a8c3c7b1086a335c19083dd01a21eec3ca8f251c0a1ccc8c387031d2a366280bc4f90f361ec421a83210a020be486c4ee59dca366a6c4c7b1190e03346c44fd79fae405c6ce5197990231e48a24cbf8df6159c75d4cbd8ace367a6aac7a51ce640dc6aa500d8d46366a8c3d187206e17d43d187a51f163a0c0f5900d1eb232f465f9144a32b318400787bc9aaf1ec44218d56a3271e5c702518d966e191459a4e1d96322c5470e918ca3231ec40638093010e355e7c98f589abb1ebc2518fa70f7e35746ab865d1f3d463e0eb87a2a3031e6c0309069230244ca8c6cb2d16522d0c59f909d203b426c5b98b71203a38945e18e3c9cd31ec4734879aa06f17c42fe9036a31705746ce4e699e9619847348caea3133d2c7d482a31b1e44228c3c3d907c246163dd91838bea1e928c0c17703da43826e8c57921ed35562ce91269a8742f48848d431aaa366a895c79d102a44aa83ec08b013e36627f0c1d70f6d34463d88f931b1339847ac5117a22e362485e51078f5e1cd488390bd1a2234e423687be9e731e742958f389c6f2c8c59e507f96462ce2812cafb161536fe57d8b109def) (ReplayFast.packedGroup 6 0x36628fec51d23a547ee39e91d2a3d71a6c8f587aea3f32c244148b06a3ef2bd412b8af6a3eb20bc7ac51dd8f4247743ce51f38a2a3fb2767d15f129a252c2638ecea3e32534262894aa323429c5009191215947be5298a62a323464453151ed93f239944fb51eba3ce0a8c3d851e98f3a149482051e7a35a43628f2c9190162246a767c93322ba3b3c48c51e3966e20b459a4ecf926645748af891b12963b3c8e651e195ea187457b4e0b8f423fd47054df79bee1ee28efc3771b394106820879ca3bb3d4c7f6859f23b71b4436b8d9ea3b3271c6fd89c4a3af2c241338b06a3ab36cc7c850719bca46b483851d38f3a3d4c74291d1909a43aa8e7cdf70f7147362538deca3973c44291879ea0e3138c7984e639cc641c28e4cced1a0a36728e3cf31100603ea8e2cf4f0fc643728e1c79d21d643a436b8e84a38343ac42890e6a37f3c9439b51bd86260c946cc51bb8eb21d3c8b251b98a4e14546cf51b78f3a1bcc37e8d9f0a2a3d4a8bec45d22fa127a8dac0a71b3133f601f8cfca35719848d551b38f3a3a3c01c905d21d146c648c84a7123546be85690a6a34f131c8d351ad9dae1a743cd91ab8f620c7c3d74eb79bf636ec75b501d9b7e2cac5a2909d204a2c9c5a0901ca35314b43cc51a79ee612fc8d2cdb31b35468e67f90d2a34343d46bf913ca33f02cc6cc519d9ee63d0a8cdc6f90e1e367a6eecddd0f753fde2568ff71b3145b62a3916ca1ff0bcc87f516d8a8a367a7cecdcf1c272fdc8368bf4a2cb1eec10f87a49c1f023c82e90de9973131c25f8d9a99fb00d43de51598f3a43d442390ec9e5b1bcc37e8e84a32338fc52951339b9e41da7b1caf5048e2bda7f4c9f902d627da7ffc7f91ffd3a963d0859f0a2a447a822cd1f20893f1e29d8fc6a08b346c804503b8cba1efa753cea70f3d32be3cd8f9121b93a7674e8f39891e1e6a884c56f0ada367a788cf11026a1e8287fc24321ad394672887ac9dc31eec7be9142994b3df43dd4f0993f241c44fb4cc1847e39527dbcbf717ea0eb41d587bc9d33123c2488e990f35357644c8043113537d65248ff514953f3659b8b351c3219043df4fd597ee3c545fa4fc3938e051c4e24fd384c63f4a7b2cf4b0e5d3ade75b8f649faf052c3de4f338f5e01747994cbda27a37ac65e4f3b929a035c4a54e19966e192c59a4f339e661eba736ce6d0f421edc0ee8e190b2239b43d087b707661ec421a84f90f360c8427f850109ee39cc3ce8f3b1fae181c3ca87970f763b241ed83dd1cb61e947e18f311bca368c89c85231faa147c29085670abe15947e68df5217e1e6468887a31db601646d88e851aba44927e1c08d014234427ebc79d1cda1e843db83b30f6213e43cd83210a023f5c7e18fb7089a33043cc4fc39c32164473687a10f6e0ecc27c879b1faa147c3cc8fc3013a07ac6fa87a503b63c227ebc79d1c3239b43d087b707661ec427c879b064214042918fb7089a33043cc4e199cda1e843db879f03ba3cee28087b109f21e6c1908e6d0f423e943cc87b7076610d4739879d0b2e113479d8fcd1c323d2c7eb86070f2a1e5c3dd8ec907b60f74688839f073a39843d28ca501423b543d78f7f1dc243fc6fa861f1d56379485f87a3221243b48938f391b2e3a127ebc7b10a0213e43cd83210f6e10d473687a107663cec7e68e191e963e943cc879d089a165c7db85170a563f5c3dd8f25195e1eb436d8730995f1ec4657903b0f5e1c2c3818ec89faf1ec428084f90f360c843db84351cda1e841d98fcd1c323d2c3ce859707b634447308ca501423b547bf8ee11bea0a2475587a30f5e43b439791811b0a3a127dbc79d0b2e1ec421a8e7321d243ac75586d70db61eb417a900b21e63dfc3d187bb206e14dc7928fb69e7714043d884f90f360c8473687a11f4a1e643ce844d0b2e1edc1d98435026a3cec8758eab0dae1b6c8cc87ad1dc20bd47e58caf031a402c7bf8f4b0f5e3f5c7644df58f42207487f4fd58f42147c2918799013a43fa734cd291a4a448a8c0d1810e6d330627c879b1e7e02747c04caf8f621e6c03082a3195d31d674290ec9aaf3aac2a590f320de448a7e6c7a11f9a1e6a784d1570f4537466f28dd09dc339b43d087b109f21e6c19085011f02438404680a11dc138663d890d91b9a334c7304e6d8f6213e43cd83210a0239b470c83ef07e21edc72d8f091e96355c3cc8fc31e7e335c7c08c7520fa027c8cc8d111d561eec3ca872f102a3eee2cb879c9aaf1ec47848e191cb61edc1f883ef1cda13e43cd83210a0212446ab8de505161ebc7858fbb198239a430486051faa0df46fa87ac9fab39cc7bf90f320163f543dd8fb70f463fb486f90450b3e3a943a18f249aaf1ec470c8e5b0f6e0fc41f78e6d09f21e6c19085011ce63e048708c7519ae398466081dd1cd2182430288150f6239848cc900b1b321e8c6d890451d4939a640a8f7f20161eec3d181e10f2a383681b8e0499831ec427c879b064214043ce8597089a43a47558f7f20161eec3d18795206e3302784ce191cb61edc1f78e6d0f6213e43cd83210a0243646578de51e7e1e642488fbb1e1146663d882e3233133063db87b10f3a33643d682f51f9640ec7a5872f1d561b5c879900b1e4a41bc72e4e199cda13e43cd8e1919821e6479f8f4099831ec427c879b06421edc21a8e191cda14042c8879f1d3a)))) (q (q (ReplayFast.packedGroup 6 0x446439e90030f3a40ec3cc813702523f8c75583751b3a36ec82087a70b2e3d4c0ec87a2a083078c3db4fe38f5a1edc21882f50f721ebc34d87032232488480187a10e7a3e8480590f320de0eec1dc8d9d1b763f8c6a687a69fc71e8c3ce8e850f321eb47f187a109f213ec2cb91dd208200e46f785b109b238ec89084ad0956029c6cd845d1b6a356c22f8d99222a45e41258e14a00707943db503b8f5e11c440787a1092a488439e8f5d0e061edc218869b1e2240ec7558153200608440fe911b0f4a17947f650038f4e165c7f6915121ea0764801503b8f5e11c440787a1092a05f4788900b02a21e8c7f692230b461e940fe82070f4e446c27d84f50b2e45448ee85f9243e17046c9914721d63fbc260844320754a063d787b90d364a040fe87a50ea63ab2940c7b90f4e1e4c3db87a725021e8c2fe8e050b2e07943ce528183b21eda756c7b90e061e447d04d4d83c61eda943d28703c61eda943d2870f5d4a0e3d185f1250543168628d4d21853a1e74387a2a50f1e9c40787a1250e1a6c381879724fe1e7409687991d5a4a0410d82071f421e942f0913ea50f203c3d08f110f72086c10487a5250e1e740968799092a1e9c942913f10a644da943c7a70b2e44dc3db85f103b21e8a942cf290bb23fb293ac22924e93c663cc849508a23c62941c59d1aa549fe93f87a6a503125423884eea4ff165c72a4ead892a11c48715015a3ee40543d75221a4423ab293ec7a70be244fa7bec7bb1efa397a93dc7a70bfa44fa93cc79f00ba43ea85fca49217e292a745cd531d16449293bc7b90e261a5c88c51a98f4237bc04791a921bd49d61de8e66a4c349843cd5273963e47e48125271866a1ef2937d2410f623ef486a8dcd065a3982936c7a31f4e4482935d01b067a3d7472f50359eba406a75bc2551d6d44ee6f280572275347668e90349bcf034c6f352699c96421c5b89267a13639248f18b3a9f4b1e6c10b8fa4a4cb0aac8314d259a4a34ac89e52638f4617c47d391249bbf1ee434b8ddea4c3436c4008f30a48f1d6492350d58f62435441c90d8a4bf368c40c8582a01b0ccc8064dad9a5a367a806c32f201a36b46cc525d8f72466c6cf874f1ced3a463d786191d21496e39791aba356428a67bcc791b31354e8918d53224933e667c8cf71ccd496676787b0a4af25344a591f11ee61e9292acbc120462fe2929c7991c36005c839522d9232029c48d4e399c7248b2928ca9d0bce2a6a925c9f90ad227da843cb73210e3894925524fa49e2c2291fd24d0f623d8c761923ea49b49343d84f0398f63c0a927c627160d4936186832d1b993d8e3d88d991d860c5c86c51f7a3ee3d8c3cc524b978638f28b6c9c722da2712923c7a1248e367a6faca49149637d42d487a4a49315a40ba87a4a48f39e42d2911ea48b14ec29e8f851d0947568ea8d9a9a671e8c2ce91249a6334c4699913c997f0e7465f52438a82452291bd2371e9d49063d882e3247f0cc462c523da20215d4893523b9f26316291cc31f1e6148de18d8f90a46b1eec919c5fd0f4548c63d28d058be217d43d183bd0f753f3e1cb8fce992332446824f4b9e961ec2917c1e303ca077c3d3879d1ff61e8271dc2f70072032a7bdcf7b0f3537ce3dc83d9072a3c02851c66721b13c4e3dc8f131e0140763dc85f1206e1e941048ebea4331ec41968f589d9f3d2c86c51e1a3c23b3a8e5d1cb2432407270ed1cb24323872844d219211135766ae91e121453bb66ae91e11dd940868f08d5d2041407e6ae91e1203d38ce7198df2a10b38cc8424ddba3c2376a8aed1e122b93ee68f08fb8a0eb478483a4dd7a3c2375a713d1e11c4d38d66ae8e349bab375471d515fa3c2457a858d2192161421e90c9086a103472c8404e219aba388271ed1cb1c79408e8e590229c2f486470b4e25a4323892813d219204d3bde8f08d5d1ded3be68f08d5d1df148b66ae89bca45735744df4de19bc22762824c31f20924892914d11f0bc644f2913cc8f219d489619183212231488e3d0859d1e0d48861db87b69d1f3a3c021879ca43f3df43dd85fd0bea1e8c74187a4a37f1c148df520b8f5a1864905521d9d1e00dc876521b891e4472863cf350f5a1ebc36d9111218e095c7a58f6aa1cf439c3dc4e2980b20c9c7984e938c8618f43df4d059a0a3a4a6f1c24f0c361eb28c5c1612315318e59b86491669381e8968e0718c61ef283fd1e320fd3ce610782151e721e826efc75b1f4142fe0dc90bf0f4938ce6f08e3313be27746ef89c51026271a6ead1e11baa259c4b28de31c51478e5a591e3169948665c9905b1729472e5f78e5b17d937866f08d5d9aba1e648e5879d136a04c44d94d5d9aba1e7c4da85331365472e4d991cb136935764d98f111369478644d91e10f5a35743ce845b1131478644d80451131377e4eb8dde9c53457c7144f639ec647843d6521785ea483a873c3b31d9141ae3ce906b1e5a3c4487351ed9fd247b43d2521595ea093c57b5067a0ce1e928b0cc7d1b31389e7138dd322c1484e22c844d0f32484612290cc9bf737ec87a4e5b9cb61c1c3dc520f8f620a8c18f90d8a41b2534264894a9bbb3df46ee520b88a2430a7bcc3271ef148263d381e30f6d481e237852d1b45477e1bd91dea3a31e748e890f4a40b35fc87a520382e2452a743c59d1d0d480625d894aa3fb47f43ce51ff8146) (q (ReplayFast.packedGroup 6 0x3aa43dc5087a5ce2c6458a8b2f168642746d590871c3a2dc495992dea0a7414c3ce4f6d8e023db298ecb2524d34b9c934531b9d3e1e827d9cf4b1dae4362784cfe91e121e7a915cdd5262237d480a92e713a627ac5028ef514aa299c759915d1c6238e44e789e7140238fc5298a63215a424c6e28b010f4a2a7479d90a71bb6370c7168aff1c422c547758b2920562d148548dab213e36fc5929269968249a2719c7a501a23d0a8fbcfad1f7a3eaa7d6c3311f59349e39b8d271e4942166f0908523ee1e94719924b142147de6f090851c663fa45074de19baa37844e991f70f4648ac7e189dca3ef37546f089d3245642fe7e489de9beb37d485f87a0a02b40543d691f71f661eba842ca092109401e3d8842f1f26401a98cc7810f754c5615192b11ec94c5e08787a70f3e4c5c1ce93150f714c5e08787a7063e3b1c98ac7970b2e395a763c7b9085e3b1a989c29f054a1ef293cc79f1e2249e402e88171ce937566ea9311931e4a244c652158f42147474b51efa5ce1e846fa8a5b1402390c52a8a671d6641e46e28b011c3a2bfc6e190a71dd642b472091ee9f673ecc90a8798a61f476c7a9530d9d0a35fc6c5cd8b0e693d863cd808f1ec14c2e3d0848f21bd4c2619080faa2771ee437c9306a5f712443cc8e9925f644ea983c7b90eb23e8281ec7a10a2a40f278cc7990a4a3c62982c7a50b3a40bc76d5303842a043c1908e9ca603386c00c9072a5ff0844087831f1d394bf626587a4a5f715843cf52ed89221e64249848f091637bc02b8e9d25da3d3a97cc0d11f22398497bc3bb21e54bd65078fe9140147e658c8b2d165e2c7c8fc8b12a5e7299c75952559c4a409c5e19254a5e303547c98d9925df0eec72f506ba0d61e72772c0d31dc941ae796906b1d4e43b2756cddd06423ab43dd8f0f043e4bb60698e6b234a3ef2975cbff226545963ad875122c93a063ce86db0b1a147474050638f2e418a974c6610e061cba89cc39721dd349e6d18d2722714b9e5b68f4b16d54b963d38d05226d4b8e87a8d2d1fd94a3e69791da9ed711c4949879ea347468c7b54f119e224a3c3cf4d87a232361c7cc51dfa3be0ebc77152e18cc2428c3d7831d0f614b7e587909b16562cfa6fdcdfb0f39456e76b8f4b21a93dc63d387931ee14886910915aa3231e9454d924b23214b7673983dd1db5449e6c88d8d224d4b6e3d291a722194b6681b9136a5971ec417292caa5af31e47a152d58f4a17c42ce8fe525a736548a0512d9c061f3c89652d1a512045472a52cf9cb61c0c7c352cd9dae1a6c7c34cf799aa330c67b4cc1a5123a9c66052cb8f6210bc1988f5898b73d2c3308c5aa593041c72c521f84723a9c90f8e04994b08e47538e55226e215465252c7a51208ec89b52c5a51208ec89f52c388621eea960c2ef21ad4afe3d88dcd21b20bbc7c951058f721c1473b51ad8f7637c48279132997f396c65f4f23a1be3c8c91087b89daf3b5c8d6879aa19343244269104a56b379495a52bd8f3e11e478552bb8be21e8a95cd0371fb54ade75381a71ca94ad676b80ed21c54ace59091f9163d4ac636d87aca55f1cbc6b98732a55b077c3db52aba5561ee2954d2a90f714aae1ce92a9863a3b22909c79d21d2336490952a78b221e7a952cf911b321e9406987530bea3b6a951c79d1d563b743d652a183b61e9a94fd06f22414a763d38e052036487c2f885fd1eba4a743dd83bb06623df294ec7a50636406c7c88f5d1e8535667928d58a537187c3cc52999b2e3efa8c2c3db07c64612753c5931d4d4a5e7a987a2a52b137c7985213a4261eb265fccbf0e5d4a4e1ce87ae9b9300dc74790e8a4d70d0c9355023a04637226f0cde113e148ae6f089ee9bab375491552919232246c8f291cd0f454a3e2998799027614c43d051ada35a0cac3dc528982161e6c27e81170f4d4a1694287b0997b32f43cf5199a3321eda704d0330f4149d693a87baa35302448d44e299c521e6a90dd21b0f4146ce02091b2a40f481c3cf4f7984363de27b2ce5b1ec936266c4879e9e3f3c7c3cf51c5a38a1e6a705ce0b1c1137467888dd0a51b3fd47ed5285861e3e1c6698f58a073217481c4f378cca1cd28e0d1c10f39410639a885d0e5d3f8637f8fe0a50f1c0c88c5281a502203c3d084991e22437c39f87b904123fb43d2859d0f4607643db5281901e3c449408d3f1a823bcc3d181d90f6d4a063d8928104121e9440787a11e224a1c3ce812d0f3212547f6859d0f4607543ce5003961218a45835273964a2c9c9398b20a50f4a0410487a504261e9c94387bb0bea40ee3d385970f2a4542943d2872502084c3d384f509f608243d2880f0f423c443d7842f2076400c82087a30b3a17c47f6911f09b6133426c8f371fca45046ca92850b2e4a3437f9288a51b1e8c7438f53251741bc75590f2a5131ebc36b8d6d21ea42f488a865d1a263f1a942c2f90f6d45e60ec87b6a08307643db4fe38bea3df2801c151207708243d2880f0f423c443ce812d0f3212547f6859d03aa1e8a940d2810f721ebc3db903b1e22203c3d0879d0f721a6c38186610db6400c7d091191fc6165c39d81d91b1a47ec3d14fe383c61e9a801c797200540ee3d7869b025a1e643818e918cc23a42940c7b90f6e4a043cb900383c61e9a940c7b90f5e1eb494087bb0f6e1c0c17a869b250e203c3d08f111f42) (ReplayFast.packedGroup 6 0x1c0c6ee810f091e124c2458def1bbe366c7458fa71b661edc7778d83260e3cc474e8de51e8e07843ce53078f4a1ee42478def1dae0c6c82493070b661cf46cf92fb1a563d3c6f39140a58b1ee438187b11e16043c2488799091e37bc3c892c50f4a1d4c6fb87b7203639dc8388f311d3a16cc7a38f3f1fb14b1678587b10f721c0c08792e5091e37bc10e87b7258a3cc474e8de51e8e07843ce52c58f461e446ee84930916412480d85b122ca33ee6cd8fa719f53c2e3d892e50f4e3e0c7858321258a214c25a9136a58b1e9c7c192c51c0a3a749534f0ba5ca1e9c7c187b109221e642478493091637bc3dc8797258a44fc70284af0b221e7c02b8e9d1e9e3c2c82481e90b621cf49768e6b0f6e32dc6cd4f0b8f3e3a9c2cb90f9025a1e727a3cf470f3d33ee3a39008a5cb1edc3d892e519f63c2c6f28e990f3e1c2480087b925b21e747a3c58d1e8d4b660f081d70f4e1e8c736885325b1405680a91ee9beb37d48c85273a02a49ca988d3111c714b9e80a92e7239535766fa9311202a3572776cdf526223bb2810d3112041407e988901e9c5b4c447164dbda02a36f2812d015204942c697390b09b7f40546df4e17a5ce385a77bcdf526223bda814d01520513be69888df51df140ae6fa902aa10b42146fa8e229c5f37d48428e2e9d7737d452952f9a02a2bfa8d2d2e716dd37866f08a089bab37544ea4fd79bc2282a64ccdf514a939e66fa8a569ef740545805203a02a2c0a78ed2e716e149ee9738b729dcb37544e950018f2e394c3d38437200207843ce4f0b8f6237bc2478f0b0642042479851358cc21b6c39a4e65a4420ecc88f4cd78f4a335c73983b11cca44d42658ee49e1733ec3dc879703c61e9a67dc7b125ca33ec6f28e990f3e1c2472b8f0b086a49ec73687a703c240043ce527ba5ca33ec74c87b11e1649ec0f187a6a4f73a643cf927b1e393c2e3cf87091bca1ee47ae8e770b66368c785858d1fb33f643ce4cfb8f62123c6f78cfb0642042479851ad97fe46b272bc10f0f4e164472b4cfb8f624b942478def19f63b5c0848f30a00b2ca4587931d968a4c72868d22107664852732c7b924420ecc1f8911f0a4e1ee47649043075e399276ac2f11da94bde17392f699f71ee47ae87031f41459e8b382aea5fb253479d92fc9c2b0ee41ba90f2a2ff093c8bf8e1499d30ebc1bc824d073604dc771525d8dea1bfc39587291ea54b963db92e503c61e9a8eac7b91bee1d448ea87a49eaf1e6463f8f569dab092c76a52e58f6e12443cc848f1bde4b9492e87950f2e214c3d887bb0f720c8493d92cf1f0e3afc67483b10796399c72f8cfb06623e4c8688de51d323cfc802879f1e2214bc2d6879d2406075c94484af0c0e1e8c6578f7b2012449496a8d831cf143463dd8e5f066e3e4c7338ca306423e0479890d1021a4bc406787a5226e17c43d1919719f232647eb8d9ca4bb4b942488799091e37bc92e87b106424b3c93d91a525f2379474c8f3f1ff61e7c3ce859103ae381472c8ebb0f4617c483287a4a5f31eec1908f8125f2434475f83b107964bc472f87a51f2633dc93e8c81228a49fc3d188110f3949ee19084910f32123c6f7810f26060784798879f0f3a147479f51a5a5ca49743d88321259e12443cc91a51d323cfc93d879f0a5e146494485911e4a316c39951a5a4ba37bc7c0927aa4bb4b9424784931bde1ee438187b124ba043c0f081d30f3a1e8c80291a51e623d3c76b9049063616c439e92f10f4a377c98392639d0a498a802cde51d323fea92ec48b09261ec43dc870325ca12443cc848f1bde49748028de51d323cfc7fd879f0a5e16b42d9879d24ee1644882922503ae366c7028e591d7643743d18d950bba39e43d2874b25e249b41768d791afe3b3c39d50058f721c0c24584930f62497497284910f32123c6f792f9251212bc7988f4f1dae412418d92210b6616c439e92f10f4a377c9838d9b1b663ef406990050b2232dc3cf50059902401494e926b0f46465c87981d71d5637ea65bc7a51d4e1644302859722821e740eb812d0f46402487c874b22114be63dd87991caa49fc75385911e821e743cf81d7025a20543d190f924fa1e940af92f91e624344086810325e20bb465b90d719d639bc1dc90f2996f0f2c65b8e671cbe328c70352f9900e4124188831b1e9e488497c525da4f64a248d28de51d323fec3cf879d0b22075c9198e04a34b123c249848b1bde3cc47a7901b20920c4418d85b123494b9697287970f6210d43dc52e5a5ca10d43d852e5904612443cc849309161ee438187b108621eec93d9289096612bc9728de51d323cfc3cf852f0a3216cc93b8591220a49746cd8d271aee3812972c48f1bde4b94798527ba4fe49ec8c7879ca5cb1ee4381848f0926122c6f78ed71f4244642d887b10862201c188831b0f7646947a74d738e6635cc39752039ff61e743cf8ebb0f7644dc90187a525ca3ae475185f11cce397c6dc87a319f63e4c6ce8f8b002a06fc8a452038bbe4bc48a592031a02398a677cced19de399a832c7bb0f620c8486e906501a24bc4730926f07623b547ee8415049639e47b286cf0f594bc63dd80d125e146963a891a5254935de6bb8d750f06444a91bd2371e6135ce6b98f88a027404c3ce4ce99d7e33a47c34c8b991632347ed5203a4061e927b7c3271edd383670687a69d53))) (q (ReplayFast.packedGroup 6 0x47c46ed509ba1363c72800ce2d1c41473e8e8879d0a7e07643d14f0b8f6e37bc2478f0b0f5e12443cc8059239e400491c87b0a003473c11a9000a39f473c80087a71f0612d489f51cf8f4e214c8008f83096a44da8ead09f26054bfe7db8dcea51b4a343d25239821e48e2961d2c30f61394e3ac8f5aa003400478587af1ca61e7c97f87b09ca7400424887991e161ebc02c848f1bde394c19382151e62043c3d84e998f3a43a48758d2d23b54bbe3dd83dd25dd394e8008e53086e1ec2729d001020e1ee43828e531d32400424887991e161ebc02c848f0926122c6f791d50f3a3a0428e858d0f5a473c9308f310f4a08341089215227a37ac39e8fe7261d473e3cc82450f3a163428e87b90e0a016476b83251f4244648e792210e7a1eec65e91c51cae46f47c88c7f0f4a433c89d803d2385395e6d983bb05ce366c87987571d563d4a65ec7b90e0a446439e879d0b1a14740ff82110f4a32f489d86d11ea547560f09000a39f473c7d087a523aa07fc7a74e538f723c2c3d78e530f62395c74092170f59395e0f090009d3340040e987a2a003400478587af1d321e9c248879900b2123c6f78e570f3e086c7bc8f8120d21e743d8879f04361e9c2cb9137230617c43dd93170f4941a63cf839d04360c9c3d390691d4e4adc89b8797206e3af272bc7b120023a6424887991e161ebc3d3848f1bde164472b820b0f4a17c425a91369caf1e9c2c88059064e395c21a8e291ede3e0465b9137206e17c475f8d4f0f49400680087b09d7b3af44208f86a00337bc248848f1e163a648008ea70f5e0c9c3cc8059260e1eec8c18f791cae1e7a983d3071bde12442458493091e3c2c74c906120023a9c21a87af064e1e9c3cc80591eea1e7c10d839d1ef23dbc79a8e590f5a1e5c66c8f5725563e1c2d68cd69eeb1e8c7ba9060a60f37bc248848f1e163a648308157200141863d181d70f39460e3d392891aa23962800c7a30f5e0c9c3d3879900b240048c1859720c21e7c72b8f750f7541863d7832700b2086c1ce90611e6a4c1a7bac7a70b2e10d43d783270f320164740851d0f5a3cd417a824505463b541cc8395073a483c7ba90f125120cc489b92c51d560dd487492131b3a00f491352c59cb6402c0e8922107f60fc49629070a307075c3d14e578f4e16443ca8e571c0a49848c150698f3e086c0969068a0031e8c0eb879c9dbf3b7c3d34e998f621ee474c9001096a3dc28cbc9f902ca27da800cf0b0f5e0c7c3d387b91bde12442478e990f2e1e6402c87bb2002165c93f8e051cb212cc2588d050be2436c3d191971e960a8c98a87ad218e1b6c398872f1afa1bf46c28d9f1dde41628cbc7a308620c7c3cc805921b249bc17a91970f5a075c36d8cd921da3c442938eb71ea140063d387b91d321e5c25a879d24fa075c3d14edf8f263b7a74cc7b10f4a12443cc8f0b0f5e01646f7848f063e04249304cb78f2e395a838c7a520e2419a70dceeb1b8640ac97c90a9162a427c70d52a7a25a1eb2838c1bb1b31344e68991149c9f30b47274df7962a4b9a97dcdc325f22c546b851119d7638fc7208a0f1fd23baa7abc32104163b1a6b5cd991f260b848784e1b965e35c2839c79920e6386c00880130f7935c66df8b2b24e64a865a292a0a6034c043cc52a19b5649a26a8c855226d353e1d892f0a5fb4bf46cd51bb9cca3c02735d07b2349360e8048d831a653c3e83c8fd99b8a3dea884c9f9221227da777c1d70f6d45960f287b6a4e30cdc938531da57644da976cdc325d94b9e9738dbf25662cac98e52479c7e3aea91ecdc51b863dec9764ead9bb638b2880cdc325f148a69149100a5db4be48434ddda14238fc75d8a63215a424c6e28f7b210e4be46e18f39a14e429454d90a91fd23a76775902aa25b44b43cc4cfb8f461d4467d4f0b9e163a7479c820b0f4e1e943db8ddd25da17c40eb87a2a5db3a747858f390f4e086c3cf8591096a44da6eecf0b1d3a3ce43d3820b04361e943cf87090b2212dc6f452c5a27a175c88f4de98f3e1e74809851d0dae1b4465e4e9d8f6e3a740f08f0b1d3a08443cf81ff0f4a08343dc87030f3a14742c6913d1bd63f9c8ed8de90f46074c3db4e9d8f721e9c3cb8e9d096a395274ece9d0f4a12d43db87b90f4e1e5c93e85970f3a075c3d152e58bb6447a74ecf0b040e1ee43d387970f3e164425a8e54a60736fc5959273167e499c59d8f1d20f638948d28bc3204e2f048114ddf9d0a1572811cbff20453c2e78587b11bbe4c0c3cf87091bde123c08783211e6237947a3879d03c21eda6efcf0b0f62043c2478def0f721c0c3db8ddf1e623a746f28f4703c21e726efcddf1e164b9496287bb043e1e9411187a30b3a1ee46ee87b10926122c76b92ed0f3e3ab42da85b30a5e48f492391651b363e9c3a58eee9d5b4b943d88f0b0f724b143dd8ddf25da1edc3cb87031d5a37947a38fd89d5b4b943d88f0b0f724b143dd8ddf1dae1edc10f87a504461e8c2ce810f091e124c2458def1e9e3ab43b181db1d2d4bb63db8797043e1e9411187a30b3a377408784910f32123c249848b1bde015c9768f4f1e1e450473587632376366c7458fa71b6634ac7778fbd1a9e360c6a88c7f1b3e4a8478885271ae235ac7ab8e030f3a010c88852a1a542447a983ccd90f59377e78592e5258a1eec10f87a504461e8c2ce87b10f72) (q (ReplayFast.packedGroup 6 0x17ec983927f1a32401456981df14b629cc0658f3b183624cc86e852522b22c8487485370b82447c7f692210e7a10e421d908107764bdc6618fc51e2a3b82840cc990e7a45643ce8fc913ba1edc17e90ff241e42043d74f3ba086372a983c7b71b960bf43cb8c99208607943ce8597260e37bc048808f01261e642928fed1e461cbc755905721e6402c70287a31f0634142fe85a30f4a1eec97b92b7a56e3cba983c79f0f6e372c82181e50f3a165c4ee82fd183624cc3cb8eaf1d561b6c36b8b211ef2488487990572016077c569927f1c0a1e8c5398a5b1a0a17f47e487bb1fd64bdc87f91e90f3200e498387b109ba137c6fc903d217a3e7c8ed824f1b1e3ea479553078f32015c3d28f311e9e3e4418d87b0a1ff1e7c3d28fe924421edc17e8a111dae1dcc8f58caf21fe4c1c61487b1177e32f45ff89670f5e2d2c12490771dd23cec79a51e98f3a165c3cb91e9241e3e8c6c78732a3d31e7464c85251d56402c3d186d70b2e47a48ee920f20a13de60f2879d0b2e326417e87971ef21e6402b81df21da476c8c48ed723d63cc28c4c77f1b1a1cca7bcc1e50f3a165c64c82fd0f2e14940ec87a303be078c8768f0d21be447c70291db0b82470421c843b1ef23b5c3d8918921b13de688c8f7920a13abe3db904303ca1e742cb87970e5d410e3db82fd0e06483c3d74dcb8f6e32643d68dcb011e1e640f290dd8f3a149422890c49b971eb43cb87b70f3e372c3ce86db0b2e43740ec81e30ffe1e8c80287a524b641ae3ce86db1932396c38186f30dfa3cb483591b70f5e474c8ac8e8f1b723c448218799219a095473750dd8f5a1b6c03080570f5e43743cc4dcb83ca1eda7f1cd051fc548ae7fa87a49ef736343994dc589ba3a6a6e0c59d22394be676b84012231370e66b87baa0f71e4483d51df8f263b02862d0c50f39350e18f87af0f2e1c0c80d50c58db6414a78fcf1f0f31482e3d687af0c32114490590c51a854376330920a99331edc0ef87a09cf349bc3dd504ba0961eb2901d2f11e853fce26b8de6a58738f43d651679d76459c7184d6b9ad61ec26eecd9b1bb941fe6e78e4da0ee3faa76fcedf0f7546b68d68e4c9fd73fac7264df19be23932724ce371c9238945e1907f204533fe7098cff2586373a831cf4b20c5393672691831fe53c765028fd6a107273c6ea4e4580661ef28d2c6fb0e223a128cfc919123648b48cf5273998633247be4cf39cbe33cc887507f978241fc8134dbf9b7e49ca71ed06d1ed131d663a879ca5ef4bdc3db4c75a3b631d2723c827221941fe735907f1c8d4206922911499fb33f40655211a4221e62858d0b12101385e70b8e3c9c8f391c8d24fd79fae39126f0cde1210549ee7eb90829bab37544f64e359baa27aa772cee513d538b67168e349c97392c93d4e499c923c726e3cdc7240539167228e78a107420c73c4e439c86326277acef51931379e3cd8de721b9353e4288d4ea3ef47dc3d84cdd99ba477a942d2850f71401680287a69f5b3eb43d84e159c2a1eda791cf230f413aee72d83a09c7f4a2428153119d4e06ba718cf4b05593e1e7c3879a9d7b3af43dc50c9a1921eb27bccf790f353cee54e87a51e76457c7189311139e279c5008e3f1d76298c85690a71b864be477289eb1fae28147228e7914d63bec8458dc124063bd464c8a671d6641e46e28f7b16322cb48428efd2052387c91552878f721a6c94350058be238128ebc7ad1642475c802525594c6279c92a4f578db64ba2806cbb1201a2eca8fccb2d23f22c82720ce411d7546d68da82e91ead499e9338dcb1d5d484e6ca8e849edf3dbc6e7509da13a49ea6cdcdc12405386e8568e1aa3c7370c6e08dc525f2480c7bd8b15161e2c5c5978b2925432c949504dab9a4a367a83acf4b1e554bf67ae9066a41b252c90692fc9ba740047754fb99f72374c83a50afa15e36ac8f18b42a36346c46cd92c5923212b448d4ec19d821e9a92aca01248d41ee7928f68a4cf36fc9398b2b16822cec933907b1e3a469492a52619bca3b5c271926099af3b043d34f578166032a915d22b210e46349484f359b9e3dd67098daf1fa9377670f8ddc9c371e9454d9109214e386a834d069214d3dbe6319086a2771edc411913a9c4337848418e7914d6421477d909520523b948af8e312622273c4f68a051dea32645338eb320f237147bd8b19211e279c5008e3f1d76298c85690a71b864be458a9087165e35c484f90a920563bac7108e2d1bb6246448d84a909563f32987cddb261d44ee3d3913b1ede460c7ba87a30bfa165c7024f7583b21eda830c7a70b163812983d0d7195d3e1e86e87e121b5353e36b91db1d0a3ac2828c439087642f268fcd1b1a3e44826efc4511bbd3f9e7168fe69b0b32dc3d150ed9d4a14543d1911f196e34b475852118072484282cc72f0e6241648768d850dfa414265bc7f501953dbe3dd87b708621ec2714cea30b054ade1f39066a62f38c498852c3966a421a756cead1c41460e3db91830f721e4496151838f6e10d43d85069a15a3e06500924714c5485e2fe87ba9fef246448d80b31fed45868b09066a2771edc0f2879ca37b1e9c2fe913e9fef246448d91b1245a3fda72bc58b226d4c3e716930ea38b057c0fd4cbd8f620c4490c5299a532160a78fc79f0b163c7a74ece9d213d4c3e84f8fe79c423a7674e90a8a473) (ReplayFast.packedGroup 6 0x4bdc8378d430f761d447444d358f6232643cb85910e0a488469a8d8922ca1e7428e8e050e7a396465591ab0f5a48d475592651f8a436493793191a8546ae64c879d0a3a16448d590c521ba1b6c74787990e76076404787a3019647f42fe8cc919861c5c7704e599b12164464c87971c0a395469a8e590f4a4884687870524b61eb490787af03ca1e747de8f3f0f3211d42c18d191d324a5c6f785b11a56470487a8eb103b210ec75580cb0f4643cc2fe916120de1eec85e9121197a1a5c8e64f3f9e7e3d3a7ded20f0f5e1c1423c84dd1d32160a92dc59122ca1e7436d925a9b13164464c87971c0a34d472c87a52442343c75a87b11b121eb47de851d0a5a1e743cc837d00ae48d47a7cf4f246d3ef669a8c991b121eb490787af0f6216443cb8eb51e164ab47028e590f4a1cf49108d0f0e0a3fb47de8e990b06379423a87991e9e473c65592351d56499497191bf1cf148d680592f724693d3e18880d521c13ef664c87a51fea483c3d787b11f060df40eb90f30f4617f43dd8cbd077648dc3cc847524be453494680d11f7a3dfa6c4cc9922ca3a0291bc057246d473e79f9237a0fa48da69ac2f90f61396664c8e590a3a07943ce4e5983c6396290bd00b21e61e8c20b921699771ec46ca8d91203632ea74cc79d19324ab468c8fed1a5e476c74c90f49cb316443d287971cb239547028d35239d4a5e3ce873d03b2476c94b51cf9f06164464c87051b46137c6f2913d0e7a343c3cb87b11a32473c3d6920f0f5e36247fe87990636023c0ec8f4f0f4617f49788d42a39f45948e891cf1b5534d617c87b09e773d746a14d0f9a1e1eda972d2e51c09343e3ff8d0e9f1f3e3c3d150619af64482687c7b7227607943ce87971a1e084410390610f4a17c40ec87a29a1f343c64c81e50f3a147479d87050b221e5c89e8d351bd237ac2b38e8f23b6498474b91a91b09498664c879d0a3a3a6487a4d35993207943ce851d0b221c146d18d0f1e761e5c3d2820503fe082c69a91a924c2446269acc990f3a1474382913d0e7a34d475590f51afe1cda69acc990e7e1cf4910879d0a3a1c146d1927f1a2a137c3d2913d21e6402c83787a31a6a372c6f785b124c23e846ca91c31d0a10e47478d1f22424554685917c9b9732643ce851d0e0a34648ee4d358f3a32648fd86db2356364439d4d0f993207943ce851d1e761c143cb8f0b1d021eb468782170422081c7918fed20c21e9468285db0f6243cc80d8eab24ca4362687c1e519323c2c3ce851d0e0a16443cb913d1a1e1e946f5856723b643d474c90df0b7e08342eb90609d331cf46bf87369a1f32640f2879d0a3a16443828da3227a343c7858f3b0f2e08140ff8dfd1e463fb493f873d1a5e13dc27f8d1923ba3a646cf87a3088a402c69a8fc49a331ec46ca8fdd203643626c4c52d1b113a5e74b820d20093cee2c88797100a3962744ce890f454bc67ae92f0a1ff1ec43db82f90f5a46ac835879721fe1e742cb84570db6416287fc1e50f6d41ae3cb8c990f6e41ac3ce859721fe3aac79d8def0122023c68c87989e773264835879d0b2e3cec87f8eab23661edc1bc83751b96416c3cb879f20863abc65b8f4b03c61e8c80291df1c0a1e943dd8f830f62436473791f72036415e7ae8f8ca1ff41ac3ce85971932372c82d87970f6e43fc6f78091011e024c3cc8525260e3fb4805905721e61e8c80291df1c0a168c3d287bb1f064ada87fd06b0f3a165c79d8dcb20b61e5c3db879f208607643d190ff1e9618b48408799007239440658cc70f6243640f18fbd203640147028c7d1eba3e0c71950818c5a416c64c879d0b2e07643d187970a4a4204910873f22c2415c874915903be49fc702844b0bf617043438f0722f6141c71f5081a1021e7287fd06b0f3a1e7c3db8dcb20b63cec64c8597208607643d18fc914e6277460d89330f2e3abc7bc862f0dae488439f8b2120ae43cc0ef8ad324fe40148ef8a5b0f763fac1dd90ff23d21e6401c80cb2262137c9078687217a45fc34551318f321e7c02b8f311e9e31e47de87b0a0d707943db4f3b9b96416c64c87b70f5a46ac79d808f0f32079486e53078a4a3c8a95bc3bb256d3cee3d687b71e761b6c0f2879c9e771eb43cb8f3b0b2e1cbc2cb87970f6e1e7c983906b03b21e8a835c7030f5e018483587a503c6401279dc7b703ca1e72983c1e50f6d372e3cb8c990f6e372c17e93071e963cec6f78091011e024c3cc81e50f3a43742cb85251fda3c8c68c90571d5607640618e05226243cc3d18f830be217f466285a30f4a4adc3dd4d198f3a14947f6915903b21e8c2e081e31c093cee79d93071e961edc6e582fd0f2e1e7c68c81d90f46458491092f921b1458675581e50f3a165c7a582fd0f2e415c8798e05200a335c7c187a50f764bdc3d88cbd24de316486a831b01a2105c19a8337229645840af816719f942062cb879721021eec0f18ec0a1033d2c3cb90809a331edc6e581e50f3a165c64c8f3b260e3d2c17e87970f3e46cc65b80cb03be078c3d1927f1c0a401466b8f830f4a1eec68c879900ae3cd4910873d1f463f141e7905109ba40f43d890d5206a3d32828cf4b1e9e03449374fa39e9643cc97b8cbd24de3164654841722c13cd67a5879721031ec482490d49a331e5c64c87b71b960bf40f2879d0b2e46cc0f18cb70f46335c7f587bb1c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x10d486c91570f3a165c7a58fd1242e0fc47b286db0f5a1b5c7368fb50f7232640e592210f62042419082f9086a43647a58fd10b2e38147078f8321da0f2c7a652178f721ec43db843521b23d2c7ac8ebf201643cc90b8f7f20de1eec72e90389cdb1ec40848fb50f720c8421a879d19323c2c27c8e6d1ec23afc3cc81cb260d455e7da87b90436082c3cf87a50b22455a83ec7b10f6e0be47da87b9086a0c84084907d23323a548738ebd1d924a149108ff30f2a1eea7f9cfb50f7239cc3d88321021232641ee92cb0f4a3cbc0ec87a31b823fcc7f25199a0fa46647da87b90416086c10c86070c121edc3ca87bb03ca3ed43dc87b10642042496582f9086a32f47978eab0f4a1e7c64c879d2026147474784b91a2e43d465b83d30f463c042ce920d19aa14fc29b8e7325ba137468e8d4b1eda34849178e3f9c7e10e4282917522a9466683e91990f2a1eea687cfb50f72086c3cf8c9920b21474805920f0f4546667da87b904161e9410d879f04321ec43db82f9086a0c8408481d90f4648349108f7f1e0141f683e879f0f623ed43dc83210f6e46643d2820b1d7a07643d185911c19466683e879f0b22455e3db9157233141f67da87b90f621edc190821b1d7a41f42cb81e50f3941f67da87b90f6e076470687a2a33307643d15303a31a4c0a728ccf51ca1335695690329e6348840e590dea4c71eb417582a304863caa8d7d02b220229948d74d519aa239526a1d221039637027d2c16721f13a6e0e5911c9d5b3ab47754fcb8f620a8c7e54df7a20237da824ca01200227a282cd22103963d9a835cf83043e44da907cfb50f72326410c820b20661e9265fc6db197d3b7e7df8edf2229383e64c8def0122383a76fc24f0f593d6e0ec87a29fcf0f746aa4dd3a15a42ac53a902b1f92374a906d21503ca1e72962d15f22ba4b149064dc79bc229ac77d908b1c6a281477a8a671d6641e46e390851dfa36f47ec8b19211e38b44f38a01248e298c85690a722022c548438b2f1ae2318c84f916d1fcd47ce2d291f29ef71bcc7bd8f5aa1c3167c28d8feca27704a409b8d9ca59316bc2e090f4a5c714549714fb58f6204243db87b105f23ed43d892c90f3e1e5c89d87030f5e0c7c87081e50f3a165c8028edf0422483c86c906b0f5a3d2c82c50e183b21e8a89dd13b0b2e07943ce513b9f6a1ec4964879f0f2e326476f913b0f3a438482481d90f4640142f8859d0422185483584f91e163a6c2df8fa520b9438689d879d0f623ed476f92c90f3e1e5c64c92210e7a1cfc0ec87a3200a17c42ce82110c2a4ab483584f91e163fb4292879900ae43846a187590eb6498a870d0d91eb2438479890ff19aa466483e50ff9d563d2c397513b8f2e3ed40eb87a303c2401276fc43708623b7a7dac7b102121ec47da82f90f6d3ed6964879f0f4a081c7da913b21fd41663ce86db08ae41627dacfb50e061ebc89d920e9f6b1ec408487b70f620be4964879f0f4a081c7da90ff25921e7c6878c9922ca1e742cb87a5040e3ed43db87b10f2e34d47558fc506ea0de4397902d1cde3d2c76787bb24de350c83d90569a6b1ec43d28d352442326439e8d0f1f6a45943ce8f3b25921e7c29287990b2e081c83585af0e7e1e5c91a90f31cd21eec65e92371a9a3b3279dcc990a2a165c3db879720163aac7e2872f205a3c547678f3b24e939a63d1906f0f621e5c2fe8e69201212847d38cfb1ab2406c7ac4fb58f6e1ec43cb8431086e1eec7da879d0b2e335c0ec87a29f6b07943db4d0fa55a1e5c687879d0b2e3ed47c182371c093ed6687879d0b2e32647da8f0b1a6a1cf474187a323ba3fb42cf8e5919b21eb43d887b705f21e947fa92c90f3e081c79292591a860c6c7ae874f2405496664c8d350f6e1cf491092c90f3e1e94103879724b2405c39787bb1d563dfc70a92f71fb6419c8c38e6e9e4b03147da4e839a1e3ed464c879d0b2e33643d687b11a6a1edc17c8e590f4a3c2c7f68ff50e7a4884964879f040e1e5c8058e831d563f14971872f1e4a3d2c76787bb1f5a4bf272cc7b11a1e1e742cb87970f6e10dc21887bb19ae39626acd06f083a17f46ac52358f6e1ec417a9221246a3a22687c1e50f6d3ed63db92c90f3e1e9410387b120d610c421b87bb1f6a1e742cb91df03b21e8a7dac1e50f6d34d669a87b699133d6486c8c9f19121ef283dcf83043e381280bc7b1202e41ec7a58fb50f5934d669a8c990f621e5c82492c90f3e1e94103810903ca1e742cb8d0f0a4a1e6402b808f1e62078c75a4d0f993234d478581df21bd34d6964879f0f4a081c3d88797021241ac21884370f7607943ce85971d8207643d152c98f6e1e5c2c892c90f6210dc21887bb19ae07643d14e5983b21e8a97ecd4306364bf2964c5910f2e4b2464c81e50f3a147472c8d351a1e1c142c887970f62412474091a91ef232dc0f181df0f4639547028f67223e3a9426e85c11e6243d46f291db1976160a7bccd35193239640f28e8123521e5c3d8904921b23d2c3ce851d1a1e1c142c88e8f202643143d6920f00723de478f87ae9d0332643cb87b1209243643ce851d1a1e1c142c88f0b1d02437c2df87ad241e49947d487af1f36160c6c8928e9cb30be43d84d8998f63bfa69ac1e31a6a16443cb915703b21e8a69ac5910f2e4b240f18d349d1336cc3d88c990e7e488480590f32332) (q (ReplayFast.packedGroup 6 0x3662670c79d0b1a14747a95293a526105275dc1e30f6d37d60f187b69e17123c78552c180ae01743cd92870f5d48061ba83791cdd374e72d870324f21eba985c7a12616437c785cf0b0f354126759909914ea298c7e49049248d495671692551ba54c0e3d78b4b260538de54e87a51fd237845358efb2116366c7728a051dea48e49238a691d6641e47ec91f914c642b48539101162a41fc5a28b0f164a2d047258e2f211a40a458c908f25421ebc5a5909b1c4a2f0c8118bc1204e39ac59d8e371f9a409474e90011bb648044a64fad9f5a36627d2c79f00a23e928a3d1470f4d3b6e20a83b91f9d4b4e9698eda9caf1ec40828e56a6371e8498d92c11b814b5e63e92d6a57339cc1ee90371fca133489b5129a2423e3c89485a31f064ae28a6c1c122994b1684f8ef723e22a72707ce0f12994a663d786fb2531483e73983dd1fca1e942668cd4a583133496a91b89eb3334c6668f589ed711bc7b54ce39f9227748eb4cb9929a32e44a550dba542373a94ac2530132433291cd15d262e273c4f38a0121423fa480092390f493e0683c9093153642b47f48f80a5432c5c5878b2d254148f6772915d262e273c4f38a071fae29ac77d8e4314ce3acc8488d9b248e298c85690931f8648f286bc09921ad43ee40b90faa0ff2cac59492b3161d46b65ff91ad1eea1e1c83f4f47a5123d62797c05d1e814036774900d0f754aa618e92a9104a3c0265ec39d0b221e7a91dc479217944ce7ea91329b9b4a2408a91369d5b457c98b8e35140a3bd44e789e71402491c5348eb3213229cc532902b23ca3ab2878d0f10ff6373274ec7a5153a3fa474e52fba13e429497d4ec38f623b0c91d4f338f5e0a8c7994f27863a3c9a799c7af063a3cca984c4350f5a0bd46748d9d261f1e5470a87baa3af457498b8e35140a3bd45338eb320f23f644e789e71402491c53190ad214e440458a8de114d63bec8458d9b210a42348148b19211e47e485791d71ae2495c9874c998f7210d47c185fd1be64072707d1a7129537ce18c830f0f763e4c9778d98a28f165c8a34fc19f8237ca687d2891f953f0e8538f39153a48e480050c18dfa43028a6c0152291391e723914ca33b46743d2504b9f66412a958cf4b05464ac439851d9822604143de516da2da47643d18fc30f394c763d8928905f2479a865c59508aa198c23690ca9f6b1ee47da879b0f2e4a1a72bc3371eb1371615190630db61eb28fccb1923f13eee9278fb10f5947d68fa87b0a28f1e5c72a503f8f42149c81f523f8f3a14542938c74a3eb0be47c9843123ea48fa7a1cf43102e451a748ce910f5d41f683e87a69bbb40a46ee523383b248cc0f28fbb1c09455e17c87b6a0fb3ed43dc87b106421edc21a907d22ae371472b83d30f6e1ee475f879510a61eec1ee87a503b24c7272bc7b71f6a1ee410d879f0b22082c3d2907d226e17c40ec87a29b8b371472b915720fa3ed43dc87b10f6e10d4084832105f23d64687922107620fc470781e50f39383e3db8e0f10a632640ec87a29933396c0848fb50f7232646a891370f763e0c2f88f930f4a3e3406893091bca06047fd4d0f8f621edc17c90ff0f2a1eea6e2ce5722ae41f47da87b90f621edc1908ebd0f6e3ed43dc81d90f4640dc42991369caf3ed43dc820b0f4a086c3cf907d0f6e07643d191650be2395c3ce5157a2ae1edc0f2879ca2af49fc83ec7b102123ed43dc83210f6e0be421a90d91e96306c5698c2b193241f472d91570c1237146878eab0e6a21743dd8feb259632f483b8f2f1e8e4a547fd81e50f394a566f292949e8f1edc7a381e50f393d1e7da87b90f620c8408492cb0f6e0be421a8cbd1e5e396c64c8f471bca137c86d896703ca32643cf851d1f6a1ee41058a9b0432296c8428a0f0f4a492c6f08a6b211a40a41fd87b10642042496582f9086a32f47978f59066e3ba486c8bff19c63aac64f8bbf13ba404c74784b9019632dc4998cf70f4629cc6d892c1241e3f2477d92c504e60a1c772908b262e2c7c5a58a051b36273c77a8e1f13ce299c6fa8eb3220241e47ec8ebb19c233fa75dcc790f4a3aec8b383a318ce31946ec9163016a038c68d84cb1bd9343e83e91571b8a343c90687950f7548363cf87b10f6e0be47da87b9086a0c840848c99259632f40ec90ff1e5e1e8c91081cb076248343d28caf09ba41640f2879c9a1f41f48ab8dc50f3e181c3048e5b0f621edc17c8fb50f7210d464c821904160fec3d29165201643cc3ce922f0f4641bc6878d1509be48342ce90091e1641146a58d231c7e37a26e2ce5b1f6a1ee43d887b7086a042419082f921b20e743ca87bb259632f47978dc507a63aac7da87b904363d2c3db84350642042464c8ebf1ce60f743d2881503b21e743d18fe5238e134c6f280571f0e379c3cc84c9258209cc9054dc59f6a1ee43d8832102124b2c3db82f9086a32f4797821b193207643d190ff2442072c1f883b11b8a1e947c88caf261213740c0911d0b4644326e2cc991f6a1ee40e5922104360c84084859d1b8a350a87fc7b90f621edc21a8f7f1d7d455e83e87b102123ed43dc83210f6e0be421a90d91cb6455c87f859703ca1e728abc7b703ca3ed43dc87b10f6e10d417c81090642436483e8e5b22ae32643ce8597262a1ebc90b879f1ffa3d1a90bc7b71f6a1ee464c87b102120c8417c907d1cb6) (ReplayFast.packedGroup 6 0x1e74953841507620f2c7c98e671bd24b5c64b81671c8a032a953cea7197e05e43d68f8d1da94bbe3dd843506624bba917ccab0f49417e3d2823d1d4e17c480d9136995708f475387971d8a07643d14c83a56a1ec411e8ea70f2e40e490f8cc12466320c3d28ec503b21e8a641cea71caa37cc6418ec503b21e8a641c31d0f5e0c6420383f71dae3a9c3d092fb25ae320c3cc8d1d20f632ac88d4c83811238ec0f287ad1eae1e72655ccab0e063a9c3d08d17233a48ac6418c7720be3c440f2922f0f3a05dc7ab8f07254d3a0e915919c9f4f3e9c3d8501b8f421e947f290e71b81356696b8df299f707643d14fa79d86404493880a30066032a93ac23d1d4e487c76292fa9f331d6c7cc51f5a3ea1eea7aecdf3082947d694491f49ce739cc7ae87b8a58b1e9c2c88e549e1f44f42c192ab246a1eba6b9cd731e1d385e70b92c51e1d3c367868f0e9d9b3b34787501f9c2e407a671cf0f1c2e338a776ce171dd9495670b92549ed73dac78752b9a5723c3a707ce0f1e1d483e9078f0ea6374c6c78750499c2e412271bce171c6e3c3a632ce1718c9459e7878e1722cd432e8658f0e9d233a44787523d9e1e385c91e519da33a3c3a7e1cf0f1c2e3f0a756ce171d5948e67878e172471475e7878e1723ad32e665c8f0e9b8f385c6e35287a50e3c3a800ce17200138b670b8e2ca62f385c98b4e219c2e3882754cea91e1d3c6678c8f0ea60b4c1478752dba5b63c3a940d2811e1d4af695e8f0ea4af495c7875223a4463c3a90dd21b1e1d47868f08f0ea3e347c478751a7a34e3c3a903d2071e1d47ae8f58f0ea20f441c7874d5d9c2e3572810ce1720413bde70b8ef69df3385c77c50b5a16a3c3a7efcfdf1e1d41368268f0e9c5738ac787500fa01e3c3a817d02f1e1d3fbe7f78f0e9ee73dcc7874f299e1a3c3a783cf071e1d41f683e8f289e433c847874ef39de63c3a76cced91e1d39fe73f8f0ea46f11ac7874e6988d23c3a88dd07d223548d623c8f0e9e771a6478750578d363c3a83dc4711e1d49be2378f0ea05b13847874fc589323c3a69ac4d91e1d455626d8f0ea2eb13ec7874d2189ea3c3a7b6c4f91e1d347624a8f0e9a2f133c7874ff389a23c3a873c4cd1e1d3a562618f0ea1cb41f487250e3a0fa438a8cccd15249d3d867878de508f243e291dcf0f0f5e1c2491d52b583be1eda7c3c3f31f0d43ee6f28f1121f6374281cd0390f6d43de78790f7256a105281cd03903ca1e7281ccf0f09f2078c93f50ed9b323d7c05380caa59b4b347874e6d8f4a0ebc1dc83dd1cde3e54946851d1cc93d960f187b69eab3d543db4ffd9e4e1eba8caced71cb6101488c4c7f85f21eda6d2c053055236928a4c7a5045e08b41ee87b1221a452463f919505423eba71ec7b907ba10bc8774cb38f4a1ee410487bb07ba10bc7638e67196638f40b18de8a5f71e943dd83dd25f537a66f487ba9dbf1e543cb87bb0f720f741048f269a83185c37f91029a7f3c3c69f8d411de54c4e3d8816702be4c4c93890f09c2f41f44b24f0fa0fa1e6a717d27b1c5e29ac77d8efd211640a46cd8ef51c3e299c7598f0f1c2d406680c879c9f7f3efc76f52738bfa49ca645c7a519be322c73852179d1e36b283ec7b703c641f26b9c79f18b611e46b94f91802a433a7e5c7b1063a3f2a83ac1691f293b7e7cf8edf20e9482e58492a09bd337a472f4ff19fe21e827ddc7af073a3cca784cf0b0b3a447270bd1f9215e1ebc5a5918d210e2d0c880909d214e385c8568bc314c63894923909b14022cfc4fc89f71e122ca40b781731f762c4a97acef525ea390a6f3cf5d07ba3e8286dce6510963a6a766cecd0f4d492e77a8e431422492c500524f97fe35949278fd521b5493687d90f69f570a8c7d5831724993e1e1a08e5ea38f1ee41ee842d21dd338e671879c9ddb279c4f489df1f92400285bc743216d4bee7c68df2a03f37848af93171bb638b46ea8a051dea29b480f89e91402491c53490972116366c717908d20523bac8158a65213241e47ec8b19211e47e492a92fb203e3bac81590a91dda3f2453a4e498f623ba45df8e48a58b375c8008eeb205642a49624de99f1a3e4a74dd2211d3538fe3ce845720253c8e40f8f22a45716a49154d239b2a3e826d6d0e921d635e46d64f3d863a39ec79e4fad8f423c2c86f5231a5ae366278bcf170f713b863dd910f1dc20f74918524da49a3eb28f3c6f30e5e1cdc7a58d8d23cd411617c87b0a3cf479c7d04dd9a55a3fb2893c7a30f4a16748938dd89a2b2c5483f505da0ba1e727d7cfaf0f6148ce3ca92329b8337043d04ecd8b223b32729ce530f7140ce81987a0995f1e9c2f89150a41b3a3c22e523da47248f28e1c1e50f39369e1868da69be710d46f94faf885e3eba91fd23f238548ce0f19232a60f207c9834dd38e0a374a793cf270f714a5694a8798a5534aa43dc530fa3064c3a8f9d1f30f41346e0ec87b6a3bf477c3d350e1a1c21e828b1c1e50f6d337666d8cdc99ff33fc3dc50cb89f6432a963cf83258d3a3674687b09e873d0c3d24e479c8e1e92878d0f10f6135466a887a69d3f3a7c3d04ec59d8a1e9a6ecc527237235ec74350bf9c6a42fc8414c65a2ba4c5c4e789e7140242844fb900103ce252c6ed4d29a1be34a488e51678f5e2d2c8c6923c9dab3b548034cff8de61d5c7d04da78f32091402e83171b4e))) (q (ReplayFast.packedGroup 6 0x33b47284ffd83ca1e7293acec51c1a1e941048ebc9ae707643d14f5b9eb607643d14f5b9eb607943ce4f5b9eb61e941048e5b0f6210d47b28f61256a35cc7538e0d19ae3af48778f2724ea48841d787af1d4a39bc6dc8fe09ae73d8472d87b1086a3d6c3d282091eca35cc87785971c193e5605990ec9ae73d6c3d282091ae6396c3d884351eca3d8495a9221075e3ca475287991f2a39bc6dc85971fc238347fe4f5b83ca3d940ec87a3195e165c3ce4d739cb635cc38487ae9ae716443d88f651ec20c746b987a504123af47068f5a9ae73d942c88ec503b21e8a7b0cf610e0a3d843b687710eca35cc7b292b5193e082480d81d90f45406e3d2901b24f9327e7b08771256a327c3cc8f2903ca1e7264fcc9f03ca1e7264fcc9f1ec2396c6b98f331cea017438187ae9e671ec47b08e5b0eda3d9421a8f3325621ebc65e831d082a38340ec87a2a5631c0c7b04f339ae63d8479987ad256244fa799ce5b0e063cca958cf610eda3d94944927ea27f3d843b682f90ee24ad40f2840107ea10d488f8f6521b244fc3d78cbd218238148e892b107963e0c6968f4ca27f1c0c7b0cf61227e100442092b50f4243ec910930b0f620be47a38f3103ca1e748aa92891a3a1e64732922b1bde0ec41fe83f508060ebc8e18d731eca327c3cb85970efe38149728f8319163d0c67b9233079638ec3dd92c31ccd3d867b291471ec144fe7b2913f228e07943ce513fa27e1dac3d882f9086a4ad43d08d7321ee1e9410490fb1eca35647f692330f7607641ee87a31db607943ce85971c0a3e0c96485c11c023aac87590f31d1e0ee473f8fcf25ae3d7276dd2b5227e1dac3d8923303b21e8c87b90fb1ae635647f681e50f4a1eec1ee92b50f4248ac17c843504123d943ce85971c0a3e0c96492ef1c023d0c7558cb51db643ca6acd233256a1e847b281e50f3a165c7028f831a3a1e646f790390f620be421a92890f4a08243dd83dd1daa1eb436d8cbf1b9210546ac8e7e9dab1e943dd83dd0f6238ec96b8df31da944fe87d8f65256a1e8488f90df1a3a1e6489f92891a6a07948aa87b10f3a0be40ec87a30b3e1e5c2cb877f1c0a17048e890f521d61eb475591db1d1e3f2c6c98fbea27f1e5c7b2913f0f7646f40ec87a2a27f35cc7b290f70f2e44fc3d28209085a0f7489587850efe3b5c82b9292a2574ad43d090fb223e48ac6b98f6521ee437c68e87990f2e44fc7c187a507ba3d0c104928d1c0210b472a8c9f22563d0479787ae9e833d9472a8f410f6144ae0bf8fcf19f2451c89587db0f393d0682b92b50f4234743cc8fc51ae6082420a8319234e43946f28f40997b35cc65e8f2ea1ef43ec95a90f71d3e07643d150f7a1ee07643d150f78ed63d9476281e50b2e1e7287dd0fb0f2e3d9487b859722a143de87b85f103b21e8a87dc1e50f3943de8e18c9f256a1e843d290f707fa43ec93c87990a4a07943ce50fb993e470c6b987a521ee0ff487d84010f5e415c6c78f60a1ef1e9487b8dd1249a1ec26e8cd7304121e5c78891c31eca327c95a87a11bca374487c8405073a0e6c73787af1b7243f48a3859723724a246c68c5b0e6543f60f2879ca49b1e9487b87671ae64934202839d1b1e07943ce4d8f8f5e1e5c7b292b50f42451c9448c5b1b1e3e7a926c4350f2e40e482290f70ece39cc6b982091e22470c7b28c9f256a1e8492690fd082a31740af830f06324a8c7b091470a4a4a243cc8c5900a63e9c91987ba9ec307943ce52a3863a1e5c95a87a11e963e7c6c781e50f3941360f2879ca1ef43dc91987baa1ef35cc10487971e22327c95a87a1085a43dc202839d07361ebc822904d20ae16cc9518e6f1ec2438c88d87b125123b3c7f78d8f22ca1e726c7cd091fa2363c8dc52a3a08a4a8a87bc3dd085a35cc10487971e22470c64f92b50f4243ec20a8ed70efe16cc87b92890f620be418e87af19ba39c4951c3b91c2a079495190f299bb0be46b992b50f4233743d6916319d2417266ec7af0f2e3c4497090bd0c363374771879d1d563b728e1d1c3256a1e8428e81e50f39470e2c891c30f5a1e5c6e287af1eae07943ce4dc58f2e3d942c88e550f620be421a9289063a43646e281e50f39470e3cb8591256a1e846b98f651caa4a247e587af246a497c2c18e051f06470c39e8ea2a3871e8488f904d0bae39cc3d2820925193a8e2c892b51ae63d9472a92891f961ebc91a85831d46447c8e1904d1a5e07946ca91db24093a8e2c88f651caa4a247e587af246a497c2c187b1086a38147c182fd2442458c3ce92051d561b4480592331d461e8c3dd87a51c1a38541048f8d25f64afc20a8fdd1f9e36bc8ed5205a40a1cda6b9c79f0b221e5c6b98f210f5e320c3d687b125a23f2a641d2b50f4235cc641873d0f3e1644382913d0f2e3da46bf81e523a135ce95a87a10f3e14740f2879c99074ad43cf85910f2e1c1486f8da31a6a078c9624c9f993e1e7c64192b50f421ec421a879719820be486c8ea70e0a35cc3d78dc503ca1e7264fcc9f24661eea64fcc9f0f321e5c655922f0412320c3d883dd256a1e8411e8ea71caa10d417c8f47243e4a9c7c983b1082a05e494691651e0e1e72953d2b50f4234747c68179082a0794983879c993f1e5c90f8cab245e082464187b1086a330481c82f921b231cc11e8ea71caa3d1c64f92330f760f7472b901103ca) (q (ReplayFast.packedGroup 6 0x39ec8d08e2b21a643c482390d921ae0e64668928925a2354498787bb1b3a35ac8088f90a27b1e7c6b0851d0b22468c89e92170e7a1e5c9024e3f8f3e16446b0851d234644f490b8e3f0f721cf43cb92049c7f1edc0f192b514b6283c4ee879f1ac214748d087b7242e488493987950f7607643d18fc91dca49ec535908514e63bec84a859123461eb471f91e1262e273c4f38a071dea299c75990911b7a306c6928c2b1fd641dc77482f91ff639ec4998b1f21d243d46868d31240e1e646e492350f5e37945df8ad31b36387c8fd8fc11d7e48dc6e691371cfa486496582871ebe433c7fc90311cfd48de5ff92b514b6283c772927b14d63bec8488d9b0f3e48d45a692371cd216442e485fb0be2246c3df87a5153a319432f9079248e1cd47ec8a630e4234e48568bf5166e429c9768dce9f8340dc9079136a3f74aa478087a525723822692cf610f6d468e3cf8d611ff648d43d78591240e1e6475586db217536ee3cf8d611ff648d43d7851d0b22481c3cc8dbb23463aac69290bb8f5a091401c82a305ee3caa692d1d11a4a42ea8d1cdbb0f3e35847fd92350f5e485c9108591240e1e648d191fb0f7239ec1ca91a11f823c043dd8d071f2e3d2c82051a1886a1eda8fdc5910a3a47ec3db81d90f45468e3cf8d611ff648d43d78de50a3a485c2c892070f321eb412282a3234639ec3dc873d23421e5c39b5217a56a1e7c2c88d61240e1e6490b879d216a3fec28e8dff1bca39a491b9235227a447c6f787af1a5e40b43d68245242200e48678c8f0f620a8c17b8df91da23aac6738cf121ea43a46ce8d311a1a36ec92491a3241a39ec22f8da322ee15c2816cd61242e1e747fd92b50f3e37fc69a851d223e1e7428e859123a21edc0f191370b8207643d14da39b46437c8169228a42f07943db4d61a56a1e826b2d2db22353ffe7ff87a6a2af40e47538cc10f62455c3db8d679ace35946b092b50f4234a475291b91bde07943d1911f242e32da79dc7b91e763e6288ac79524e5344e6b68d131a6f3f1c7428d6d217a34dc88a4fada4e6214c95a8a5b0f3a1e847d6851d1422149c1d7879f23da3784535851524423ca460d83f307fe0f2c1d883f913ba078c569927323063d8461590850f622efc942831d0f5e2d2c8508e9b1bde3c2c7e281d9126640343d18a73233e45747e48efb262e3b9491c9095139e2814923902913ce3bd45318a67213242b48488f811f86366c7ec91011632345484787951fd641dc7ea910b0f5a2c7c91c924714c642b47e1910117fe493c6e78d9f18c648f2885d2b50f421e7429385151faa2d2c3d78bbf0f621e648c180391c7646d48858bff1b9d442e52d879d0f42147450885270f3e47b46f08a6b14e63bec4ee87a31f923b945028ef514ce467c4999239248e298c84c90911b36421484a902922ba4c5c4e789e71f023f6458c908f1a0648f454e8c630be2360c8dc50a19ec249cc8c19285256a1e743d083af1836488479483cb076216b485087952215422659d8e6b21122f0c8588dcf20ee37c47278ee924cd442e95a87a116961ebc5df87b10f3a149c28a8f6118563fac88590771faa2ffc6e74fef8f5e1e647f78d17248a42f490e8de31b12032a850d2b50f42350c0ec87a2a2174ad43d085ad2456078c569927323062a748858f6d03b2340a885c7a50f7641f483592ef2339340e52d879d0f42147450885270f3e47b46f08a6b14e63bec8458d9b210a423481489dd0f463f247728a051dea299c75990791fb22c6484787bb1dd224cc8f0919f262e48f46e38b3518c6376c6eb91b924ae4c046dc83311b3a340c8854fad8f3a4ad43d092211e521e6460d83f307fe0f4c1e583b107f20ebc4ee81e315a649cc8c18f611856296c8428fad1e6239944998def1f8a48ac0ec87a314e647842ce8fc91d4a3fdc98b87a5153a3b944e78e0f1dfa279c6ed9029140e4bd48008fd714da299c8508efb1d664444845907914c6366c7ec90ad1632429c84791010f622efc942900d063a2ffc3d78b4b0b2e4af43ca925d1fd641dc6a08fd51ede36b26a0c7bb0f620c743d787a50f3a1b5c87a8dc91a82440c2a087ad1bc649d4795833f05523cdc885906d02c604a48a44dad8f4616743d2879d1b5a3a146cf8f5323a63a3c6dc8d750f5a032c73791b5225149ce6b9879f0b2249cc0f19150a4e749cc6b99231257a1ebc3cf87b11e7a343c3d682f9086a4a2486c85911ec207640f287a30f3a474481b93150b8246ea918cd730f3e4ad43d0851d03ca1e72939cd730f3e078c96250b99f0642e43d1903724e648c26b9cf651ae649fc0f2879c9ae73d9481c8f61256a1e8494487b1086a35cc7fe8e511036165c65f8e051d8a383466b87ad1f061e9493a87991a3a3dac78393071e8a407464c8ed701ba446a93ac7b105f21eec77887a525de3d7c76a4e519ffa35cc7b28f611ca2165c93a4e519ae63ff47b28e510b2e32ba728c7b11ffa35cc21a8f651ec21e941048e5121de165c7064e519ffa35cc7b28e510f7617f481d4e519ffa35cc7b2859719ae3ff495a87a124423ca43cc83af0f4a082472887b1061e3d6c9448f6520723d847028f831cda4bbc6598f5f1daa1eb2728cffd1ae63d6c3d882f9086a3d947b092b51d4e487c7628e0d19ae1e943dd8df3041238f47c69221075e39bc79483b919e61e646598e67067e) (ReplayFast.packedGroup 6 0x296c8f09317217e1e947f48f1d14d63bec8458d9b12663f2465a89dd2472273c4f38a071c86299c6378c6b18da319c3d090dd20e6375c800911114c6426483c8fd923f242b485391011a2a2d1458a8b1f210a3bf48148e1f24661eec93f87b11dd22efc3cc803322a21b6c6f38feb183641dc1dd83d11dae32c492b8ef92152427c6b88dbf1682392c72490251aba2c1c5088c571eee147473f92c91e3532c63cc80331ac232c404c8c529f7320843d192330f760ee41e581e31ac21e5c42987b11f7244dc7c185f125ed3ee63cb92330f760f2c6b087b11dce1ee41dd83cf07a20f3495a87a11f621eb494481e521ba1e640198f5f1cfe47fc18c8f7f9efe3c4a713ca5b210a2a7477e90290f4a3fa47728f1d14d63bec8458d9b1c3e389c98b89cf13ce28143dc92ef04121eec77487a125ee0ec41d792571cde3ee497d928d20024b3c7329015226a149c8d652f78f721e9410487bb25ee3c0264cc5f10f4a1ee46b08f930762326281fcdef1ac235cc3dc92b50f4240fc36d8597208a3b748f387af23ea3d7c3cc85251bbd3ec63db8fb124661eea7d8c7b71f624c3c8c184331caa165c826530f8f6e4c3c7b092731ac23d947d88d0f24021ebc6358c6918ce31b44298795226e1ec47c191c91bde3c2c68e8799006a076467487a3206e17c43d282091daa030470a83b107963df47338de91f2639bc648800d1fa6453a70ac7a504121edc17a8e151e2639bc97d51c98f6e49cc3d882f51ac23d9442991371f061e547b0907d23921e9410483dd25de3a0c70a8f1325ef38f497d81631f9d3a0e1d88e831d354c3e7d887b70f724c3c8a381e50f394c3e0f187b69f631edc3d884311f621ee498783d31e314c3e94487b705fa3ec43dc8ef10f6210c40f2803520f61e6498783b11f5a47fc7a390111cfd4c3e7d887b90f6e1ec4218907b0f324a2417e8ef124e607643d1803524024c3c97b92811ebe3bfc73f4fb18f6e379c60d92331fd641dc0f2879d0b2e07643d18fc90f623ba421889dd03c62b4c5398f6d12662efc65a803505fa45d495a8a5b1a1e48043d78c6918ce31ac6368fb11ac236847b087971f6a1c0c92e92211ff640148a885f91eae2c8471b8a110a3a48d42c192051b2a3aac8ed8e8523ba43cc2cf8def20de44840568e7e98a739fc62990ce9dff314c77f91ff815647fa77fc24b1dfd379e6158f61185131de3d88ee90f7532d648c80ad12353e9e7b087b6a48304543d84d0fa56a1e828e4c79723921ee2900d2011ac2460c3d88edf0f4a1e5c3dc8f6510a61edc18e8d0f226e17c40ec87a2a4031edc90081e50f3948063d88597256a1e846b08d730f7240e417e803518d2319c63682a325a248040f1914722a23e0c0ec87a30be217f43d287bb21aa10c49208ed7062e3a347b181e51f4e028c3cc8e7f1e5234742928cb518ee3fec8ee8f430de6379a900c1e303ca07643ce87a323eb32b46538d611ae61ee42cb91471d8247d292ec7b90e063f7a87fcd210be644da8e4cd611eca1edc6b98853226e17c40ec87a29927324c8e4500b94ea171c539507b8f6e4ad43d08d1d20f64c1c0f2879ca0f74a243db8fcb0f5e41ec95a87a11a3a35846b987b1086a0bdc8b2900b0f3a1e8c7839223245643fc3ca87baa1ff35843d282090f6e3d843d8843505ee4a2470a92f721fe471c76b83190736446c7378f731c8d3c663db92891f961ebc8b1879d05f24ad43d08f611ac235cc3ca87bb03b21e8c78c92230a4a3c1c68e907b1e521e9492e920f245608249008f011c8e3b5c18c911b25b63dcc6a48f4921793c663db8d611ae61e543dd81d90f463d847738609256a1e8475591b306ea4a247e582f91eda1e6478c92811c7602640448f5f1d860eec13880bd1d9538ee3cc8e3b219a44b41398c7b1f5d4a0695a87a11ec2358478892812276483c89c4f198f3235847b28ad30f6e4ad452d8f6d1ae61e543dd81d90f46478498b91630f3a3f2484189dd139e279c5038fd714d642145398efb212a40a43d092890c120be47e587af1e322c8460d8f6118563fac83b8ee91dce2ffc75591b306f22d2c4998bbf0c0e45d46908de50faa0144029918b054209cc1388ff91b122c1c8cf90071b32317c76b8db307763b2c05e91b5015602a43de8fb71b52373c8c6923d142214749078f04a31b1e8c3dd879d0f4246347e68ed90a7a446c8928d3321ea49443d283dd1a0536263cc80891b1238ea8c5c79900a601443ea8ee917fe0dd41bc8933177e0be486c8c5924823ebc18c9011066e3e9c92b922d24a638ec636918b2472408463d8fb713ee390c7208eff1b9e3be45338a6304de42ac8548eb3160e424c852909118be478a78cceab23661e7478c827904ee406462c8faf202238ec63d90cf9dfe1f548674d4b9ac21edc95a87a11a9640cc9108d451a923d8494491650f3a16748f982f91ae6182468b8d47216e17c43d681d91aae3f9486190c90a92448c6c08d9f222e0e7418e92a91e26449c6c58d549fcb0be49704f0187ba10bc78950899b7e42226b0c7b703ca346c3d18d610f3e1c143dc87010dee4ad493987a10e523382764c7b91d923c0473988251fc935866b087b09ff71cf43db92730f7135866b0879d03ca1eda6b0d1650f3e35847fd92350f5e379428e92172442164490387991b76468c6e48e3f048a0a8c17b913d0f72)))) (q (q (ReplayFast.packedGroup 6 0x422c6cd8a05139e17e439e8bff0f623ba472a917512662efc4ee89e714024bd45338eb320f23f647e88f4b1e924ba475586db1d9a1c9c85d87ad14222fdc3d78b4b0072373c7108f2b0496495a974c7991ebe421477e90291632423c5ff8bbf23ce3d4c670923f1e2214548dc8a111d1e3f5492380cb1b9e298c85690a72202345478187af25d246045908d7d24153c0e3cc8f5f1e063d8a7e8c7990f62412c3d187a10e7a1cfc91090391ac23f4437987031e5a48fc3d78e8f1d1a017419890bb25921cc48db8f531af63c44890929521d942ee75586db21753f463d187a11f423f44684872f1b1a3aac36d91db247e3a148dc90f32176167c81e8e8f1a7e41bc89092f3201e356c6f6504b8ede47ac82551578f4e40e495a8cc11d4e39546668f590f623d846678d611e52455c94387990f5e4b04746833103ca40440ec87a31b0e4c748aa8fb32182437c7bd8c751e223a3c8184d87a50e1ebc3cc91191b0e1bf479691db1ea6487478890318196380c94a9030999b07943ce4f5985f21ec2667c7b1199e0be43db4ccf999e1e9c7ac8ccd0f721e5c6604ccf8f6233343dc87a71d4e333c19687bb0f26335c3d181d90f6d333e3d88ccf05f21eda667cccd0f721e9c3cb87a7199a330474687af250e1e9c95a87a119823a343d78c5918e63d2c7538e551e8e333c90f8e0522ca1e7466687b9195a358439e87b71fc63d0c6b987a30bfa443c64b93110e0606c47e8916b1e2a36bc7054d7383b21eda666c7a71ac233346b987b6999b1e9c3ca87b11d4e1e9c6668cad194e1eec7c98cd3194a44dc8878cf3192e35843d8830f1f4e3c4c6568ca71f2632c48788ca11eaa48643db91d91fc60ebc3d282091cde037c8a54cd38f6232b465387bb1f260c3c7a382f90f6d33363d38ccd19a6461489b8f551e8d3b363db87a7258a1ec494485911d9a3ee475592b524e60be43d087b90a3a49bc88f8f071fda488439f87991bde079469a915521d6474474790bb196e4bcc3d787a30e263f7c7608fbf0f76356c2188ef321e612b494f526fa4de1e9c95a87a10a3a49cc3dc87b10b223ee475581e503b247443d190bb0f5e48d482b8ea91ad216c4691526f8f4e4ad43d0851d24e61ee496287b105f24a242c88fb90f323c349378d1d1ad207940ec91d10f461eb476087bb086247ac691c7b90e0a477469185829f733ee43d181d90f6d3ee695a8fb90f723ec43d387971f6235e47dc87b90a6e466c2a6854b1c0a39542e08fed223e34d48aa8d690b06484c7d04fb183c61eda7dcc6d70f6e3ee46b081e30f4d3ee63db8fb9085a15342a5854f0aa23ec43d392b51ec235cc3d081d90f4614ec29e8e851f824314394872d0f621eb473d8f1324423c8c73290d11e1a17043d28799226e3b7c7dd8d2122ea3e148074e7b9dae39ec18e8d971f3d3ec60f187b69f733ee43db81e30f761edc3d387951ae53ee63db8d6103c61e9a6cbcd970b054bce6f78f0b01954b8e971879c9c87457498b89cf2472279c5038f811c864bca79dd2b50f4235846b98dc11e763b62658c7b719623ee47d887ad03c62b4c91987bb256a1e846f38b1f1ac236846378c6b18ce31b40ec81e50f4629cc3ce89dd21ba49fc8a385971f921e6483991830f721ec45df9137183600cc81b8f830bf217c42fd8f7d1cce1e9464c8edf001a028c3d78b4b21963f347138cf919ea453a658cfb924661eec95a87a11f621eb46b092890ffe07943d890dd08621e640198cb11cfe404474687af2146181c7be8d731ce64972851d28924661eec3d884310ffe4ad43d08fb10f5a079486e8799006632c473f90111d1a2d2c62c879d03b21e8c6f7903d21463b5c58f81e315a6296c7e489dd1dca32d47b6893322ba4c5c4e789e7140e3f5c535908514e63bec84a90291ac248e47218a671d6642446cd8e1f0db6165c7748bbf1f723fac6f38c6f18d2319c7028c1b0f2e41dc3dc8ef11f5a3d7c8798ed304da31549408bff1c620abc158916922de454c6db8cdb19ca3f54708912f1b9e2cd46f2923d1422147494c8ce099631ffc95a87a11f621eb40f290dd214632c43ce859724661eec3d8843125123ee40f180a323fe3e4c7788f590f723df48c950a3a56a1e847d887ad03ca43743cc803318de31ac6368c6720e61e7436d859724661eec3d8843103b21e8c3ff8cb52512078c7f58b1f1ac23d1c8519219202239fc62b80a3015a47fc5838dd71c0a1e5c3dc83b11e263c049078fe70f4a149c9868d329baf078c56981d914e64ad452d87a303ca1e747e489dd1dca3db4499915d262e273c4f38a071fae29ac77d8d612472390c5338eb32122366c58b8b2d0f6210c43ff928921aa3d1c84290952052387c6eb90010db63ba45df8de70be232643d28a9d222241e45318fd9215a2c4c8538b2922022d149508b0f164a2d047259063204a392460d9076a0c735843ce8fc91eda24cc6eb900113ba3a748318a109f733ec43d681e315a648cc7f587bb256a1e8452d8de7163e35846d083cd07960f444108c1b0f4629cc83b8fb9207235cc49987b9196a07943ce89dd21ba49fc2cb8fc9200a1e64944917522a200cc3d88bbf0bf23ba477c8f47214648648088e7f18ae47fc58390d704a61ebc71b90571bc648ec5084ef99f621eb40f18ad31f7220843d1903903ca1e742cb8d611ae6401454e8a73256a) (q (ReplayFast.packedGroup 6 0x38640c38cc1031631cc87787b9256a1e8475391c703b21e8c7e085771aa931ce63981d90f4531ce9108cc10f721e9c95a8c730f763af473983dd20bd3af63d38e1919821ee46b0818703163af40f292b50f4248846b0817b030e3a9c3ce851d242a399494692c70f620be47d64c738f4e33043dc879524e538663d38cc10f7249cc70c87950f7538665088e1918e60ef43d183b9077641bc3d38cc10f7249cc95a87a1199e358475383d1079632949448d2122ea3db430387b103ca1e7472e8f170b3a3e3c9118ff3201214fc2a087991ebe45347bf8319063a366487687af25023a3c01c87ad247e4b8436d8fe11abe3fbc969514d8f72333c3d38d6104120f7478090ef063205e40c28fcf229a366278bcad3077a29cc3d38d61256a296c66083b9079632940f289dd0f463db48f093170f3a3f244e789e71c6a281c77a8a671d663e047ec927b14d63bec8488d9b23f2421484a90291632423c85787b11dd224cc5df8c1b07761ee46f38ccf0f4a08247f483dd1e0243bc78b8a0117fe0c640bc8b4b248e48cc92b919f25f6298c7f58ddb083642b483b900117ea3f0c6e78e9d1bed32963d38d611d4e32946a891371a0a4bdc3d84c739d4e1e9c6398d51226e329481b81d90f4540de3d38cc10f72358481b8e5f1cce328c64b8f4521e6407419e87b09e8b1e9c6b08cc10f7217c43d28209206e4ad43d08ccf19623a9c91083b11e8a436c74d8e6524361e646f78f1103ca42e43ce8ea50a4e3d346388c8501921ef40b38051229631847014f4d83ca1e741ea87b91ac2032c7d680391d7a1eb472d839d0f5e3d3489a4f4587aa35843dc87a504124ad43d08cb11e8a4a34643817902ce3af43de81a918e23eb2639ccc10f721e9c95a87a1199e32c46b08ea725121ec417c81e503b21e8c60d90f307623eb486c8d1118e63b94915859d0f4a08241ee8ec702f23e348868c9501b63222772cad314e61e9c6b092b514b627743ce87a31f923db48f09317139e279c7728a071dea299c7598f811fb224cc3dc83b1233e48e49238a63215a3f0c8808b150f42488479492891a22494c3d882f91ace0ebc93d8a6b1df642446cd9085212a40a458c908f23f23ba45df92731bce399429391ed1c2e35c43d387a10f3a149c3ca8feb17fe44ca70cc7b11c3205543ce4e1987a61e9c66087b924e61e545088e1919821ee43d38d611f8e1e9497b83dd19dd3f1e66787a71d4e33040ac8bbf1c323f1c7708331256a1e843dc92731e321eb486e87991ebe07647b689330c0e3fac6f38c1b20ee49c417c8eab1ac22b4c8f892dd04123c0476f8df31c7a1ebc5a5922d030a06241cd8ddb1bba3dd47098527002a333296ed1f114e6296c4ee87a31f923b9493d8a6b1df63db48f09317139e279c5038ef514ce3acc8488d9b1ac23e047ec8b19163e421484a90291c3e1eb44998bff1dd21ee43d092dd21ce3a549718dc11c124a446a58d6f1bb648e48178fd52002491c9418dcf14c614fc70d52dd8f461e842ce8ff321ba1e643dc92e11eda34846b092d325ba48fc7898e8f08920c7418c90ed0f5e44946c185370a763a1498d8fe11ada441a7f9c7b91ac23b5c7f992dd1e253f1e3d391371f8e07643d14fc78f72358481b85f119de4bda70ccbbf1dc20cc40ac87a719821ee46678d611d4e329420c8421083e3db47898feb17ea24cc18e83190f5e2d2c8cf92571bb6377656987a7256a296c4ee8f6d1266457498b8e3524f629ac8428e2d13ce281c77a8a67212e425481491751a423ba43d08de71ac22ffc60d81d91e3241dc3d18a730f5a2c7c6e78fc91c863acc91c90011fb242449238ddd1b36298c59b8b3518c6386470f90ad0c823f1c7e191d12202149c8cc91b89dc349c40ac89dd0f4e4ad417c8ee919821ee49398a5b210a379c6678d6115a61e547f58ee1194a32547b68f47177e31647468933063231cc5a5919f26222ffc8ae81b5262e45cc60d81d91e3238d471890770f4629cc58f8ca124f6326c64e8fc917ea29ac59a8b071b9e3bec91e90952052317a770d27105f23b846398c589dc349c40ac87a705f233043dc8ea71dc244dc62c8e8d1e3232841e791429943325c65093111c6245c40d94ee18f7235847708ced25ee17c467d527199821ee43d38d611d4e4a249638d51226e49c47708ced07a64bdc0ec92baa4e349c475387a7251235449638cc10f7235841a090f10f4a082478083dd02ce0ec41e48de8a1e31e9c7539289226e17c40ec87a2a4e33a9c3d392891aa244dc9638cc10f7235849388c971dc20d0487887a50be207643d150f18f723c041ee83c91ccd49c63d38cc118e23a9c96392891aa244dc08287a70f7232c49388ee119da35843de8ca121e23e1c97b81d925753e1e1e48f8699831e9c3cb8cc0999b37247014cc19d4e33043dd8cd703b21e8a660c7a7256a1e843d88ee9207224cc7538e05198233347ac8bbf1ec2296c8428de7199e35845698bff22ae1cf40ec8c1b0f4629cc2fe91e10be23f247f593170f4a2a7483b90831fd23bf478e902914d63bec8458d9b209645944ee92f51a3a3c1c29290dd21c24b242e085c323ba2c847ea8eab1d9a470448d86f31c3e373c5088e8f23ae3e849318d9316962cdc91e52f58f322b4c3d387a11c0a1e8c2f88a9d14e6296c7e4903923c24c5c8418d610f4a3fa478e8a6b1df6) (ReplayFast.packedGroup 6 0x43543cb87951eaa1edc5ff8c1b18563fac83b87b90f763bc41ee8d6123063b7c5a587af0c162b4c7b689331fd22a745df8c77256a296c3d08f31260e0ec41d78527233e3dd40ec81e522ba373c3d18a7313ba340c98b8dc70776495c6ed506ba1aa1e5c75d87a521aa35443dd906b256a1e848c18d610f72407c1ee8f270f5e41f43db92ef1d063afc69492f706324bec1cd8cf30772467419e90f31926399a6a8cebb1eca35427b3d0d51f4e35843d28f01063234a472d83dd2306407c95587af1d764ad43d08f670a3a3fc491a925f247635246b24f119ac21e947d387b7256a3c4409b812d02523fb4984818f1a5244543dd530993ba35843d290d51f4e1edc8c1901f25562d2c3d78c1b1856182c5698f6d126645d46908fe9153a31dc75d92b514b642146608a1120ea37849848a6b23a20764846900b0f4640a477d8fc90b8a14ec29e908b12363f346cd908f247a1e543dd92eb1fd531de86a879518ed3aee42990d4a0d31e9454e8fe920d143563db81e521aa1e742cb8ebb1c0943563db87b121aa49cc3dc927f0c0a3d5c3d781e520713d5e7ab91650f3943563db927321aa1ee293fcebb0f6e49fc0f2879ca07340e493987b9208a31fc95a87a11ff61e742cb92bf25a207649198ebb0f461eec6e18caf23ea3a343d2833121aa437436d903f23ce1e643ce923f1ea633847478f1124f2032c98a8f02a1ab1ec486a9289022a451c8b1879ca1ab2ffc86a8d6903b21eda6b4cc7f1ad23aac3d890390f5a0bdc91087a31bea165c3db8d4d256a49cc72a8e050f42335c69091750bf21cfc6e187bb23d643cc83792ad1b6a33fc8ed8d4f1d0a167c81e91211e0e37bc97984ab014e46d43cc8fab04961ebc79587031d263d2c80752ada0723aac3d88c7f244235345698d610f46478498b8fc9139e1eb43db8597256a1e846e1916313ba279c9568a731d9a284449990bf195e1e947f48a051dea299c88c8f811fb22a74500924714c642b485391011a2a2c5493d8a6b1df6422c6cd91f905ee43cc8378c1b1bce335c7f590770f7638142fc8e5522ea34846b491b11dfa373c5fb8bf51faa1c5c2cf85150a6e40f46a791211de612b49794efda10a2a7477e9029211e27743d28fe90f623ba459087ad177e338c6b892a119523a747d590010f5e2d2c6ed923d1972400c7e650d5a1aa165c6fad1630f39435686a81d90f6d43563d190d51bea32ba86ac7b70f4640e48f09317217e35843d28fe9140a2a7453990d50f621eb482a82f716422ffc5df92bf18fe4ab495a8de724e6306c3d08ffb2366370c62c916323ce48cc75d8ccb0f3a27746708f5322da46e474287bb1fd62b4c5088f110b5e145429289cf1dd20cc419b90771faa1e644f38da71b9e3d7c6d28dd31c5e032c39b91cd20c1370e21b84311b8543563d887ad05ee415486a87bb24661eda95fccc10f621edc21892330f7531fe63f92730f6d4b8680f92891de21ec42178cb11ac23d2c7a492e1257e31647af87ad1b320cdc19a8e7f1b4a31e463e87bd045a4712735cb151a2a2d1484e8ee91b7e2cec735907f1682426c8138bc117fe38948448bc3209e42c48118e4ca35f38d493d8a6b1df6425c53a8a671f923bd44e791aea0573d945694cc1847a330280fc201041235843d3524f8f5a2c7c92751e5a3ca3fdc3d15197a32e4c0480f52eb9c264baa83ac79f072e41d292ac79d13ba4952875c79d0a3a16448754eeb9dd63bd45338eb321223e046cd8fd923f22d0c84e92551e7240ac88090a9162a47527ffcfff03c61eda7ffcfff0f4e16447c1921522a13ffe7ff8e19242b1edc95a87a10b2207643ff81e303ca1e8c87f879d0be2167490a851d0f6244dc6ec922122ea455469a8f8f0a7e42cc3b4873d1c5142ce91085911ac24aac8594f8f9f1e4a2c87a50b38f5e42cc91091a51e1e159469b4e198b221edc0ec81e31c3134f669e8d3b0f423b6488e52ada55a296a875d0eb1f72404a8d7c9e7140d421e6b18c632212421c77591ae9d4b0be43db4d65a45616c46b24d298f72082471e4c7f98fe1e8c694879d1bea1e9c3db92b51d4a1ec48ef87bb0862330478687991c3e0be473b8dfd0f4a4b143cf87b9250e4b048a385970f5e4a2493c8e8d23ea437c808833122aa361a8efcdf50f6e34a43ce87b923be07643d151df8f4e165c8ef4c7f83b21eda694c1e50f6d4466759909914e6298c8f29239248d39de6fa8e771cb644648aa927f0f3a07943db4e77a58a1e7c6fe87a51cee07f43d387b71a52165c0f2879c9a5337f43d292c50f3e39dc10181fd1a52396c63f87b92232415c3d791950f624b4490487a319ae1eec86a915b21823dec9578d9ea41307643db4e77a58a1e7c3dc8e5b2232415c3d78e771ce646546fe87b1241231fc95a911d0f6e4ad43d081e303ca07643ce87a30b2e4b4465887a519ae38143dd8f8321aa10c494682a51cae4c4a70fd0391bea1e9a63fcc7f0f61423e8478e1f25662c5a6fed2b51bfa1e9c0f187b69bfb37f47bb87a10f6e1e8c750859d0be23cec2938d531ca63a126fec1d90f6d3dde3db81e50f394b166fa87a70f6e4ad49628f7722aa37f40f2879ca36346c48f287a2a2cf459c6e793031c26465c9808ef69bc7378c94d4cc199821eda70cccaf0f454afe3d88ca906324afa660c7a719821ee49398e190f2a1eea70cc7a71ac2))) (q (ReplayFast.packedGroup 6 0x4c5c71a8a072496299c75990791fb249ec5369085235e42548458dbd1b36423c3ca8feb1856306c83b8c771ac2358c8438c6322123baa747d2b50f423a3c2a480cb1f2a34ca87fd0d5256a1e847528d610f2e3b9c75d87b91eca43fc3db91831bde3c2c68e879903b21e8c2f8859d257244dc7f98f1322ea439c69a831d06324b548a087af247e3a3c0658f951a66360c29b8e8526363f846894e3da56a1e8471e879d13ba34a47e291f29a53358486a87970f7234a41cd8f010632460c76f901f1fd23b9c7b2902b0f6e41ac8f8915f262e3aec95a8a5b210a33040ec919f0f4629cc7e485f1217e273c89b8f1d140a3db45358933223e3bec6ed89dd212a3bb48009239222240a49258a6314ce426485690912126366c7ec908f23f247cc8578fff142142be85787a31f9243543cb8f651d7641ac2f891371eda24cc6b0923923e2376c8009175256a488c3d0859d14e62ffc5a587af21fe40ac3ca8feb1856306c83b8bbf18ee296c79c91011a2a2c545a2909d22ce3b647458db30a7a14ec6cc8fcd24a63bdc73551f3a1aa1e5c3dc902b23061edc8358d611dbe1ebc78081d914e64ad452d8fe923e2457c98b87a3217e3c745358efb140a3f244e783191dce467c7b28ebb0be244dc7b689331bb63bb49258a67247240048888a63213242446cd90ad21263f648fc9085212a40a484792230f4216745ff8b4b1a521e547f58c2b183641dc5df8c7723e63fc466a8a110a4e3ce47ea91011b9e2c5491e8d7118c63bdc8dc93011b723f3a88fc1e50f6d41ae5df8c771d76435495a8a5b210a1e848c18d610f4a2a747f4906b1e163f1468e89330f32447c8758a111bc229ac8468fa71c5a1e5c3ca8edf0f6e306c0ec87b9185634a47738feb169641dc3d18a7320563c045ff839b1f92478477d902906324c5c8458e0f23ca273c85f8d9b1bb628148478eed20023bd4500906914ce440475990791fb247e468a8b15215e2d1484e81e513ba3a748b392e71db2373c6d98bf71eea384c6cc87250a4e058c09481c1002a490c87a4e2da1aa1e543dd4fa7a1aa3e9c3ca87ba9f4f3e9c86a92b514b6421454e8d610f4a3fa4835911f21d628446f08a6b211a1e847528d1d1e1624cc7e28def177e31dc75d91830f2e1e5476f87b718361ee46158feb0f5e2d2c0f283b120ee40ac80f8ef113ba383c8f281d92052457c6ed87a314e64c5c71692551f923bb485f8efb214e40045038e432116440474e8fd91b3636fc8fc8d15162a423c5a090af168a49a47258eeb2606318c76c923f1b663a3c6cc80cb1f5a31e463d8c7d1d8e391c0bf81811c053e9e835911f21d6435495a87a11a3a3c2c4998fc5177e3e9c3cb87b89f4f43548c187a5203e35847d392891aa21eec1ee8f27169630ac95a8a5b210a2a747f48a111bc229ac846924115a640a47f58113020a31dc3db8c1b07620ebc83b8e0f23ca457c6ed93171c5a37545028ef514ce425c824908b20f2366c7ec908f23f242bc91589dd24aa429c8808b151a361e8c5398fc920023a749738bff20ea337c7ce5075a1aa460c660901f0f3241d45088c77256a296c6588d61227636747d2919725fd48ae0f287b6a23f1e740f287b6a1d743543d291831ac23b7c86a87950f5e41ac86a92b50f423f1428e90eb2442447c91592fb1f06455494487a5203e3a9468e91831ac21eec778925f1c8e3d0c1fc818f03263b3c3db923b0762378c7a88d109e871eec95a87a120d63f1428e90eb2442447c91592fb1f064a243d2901f1f4e3a9476387b703ca3eb292fd2fb20d64ad43d08fc50a3a43ac910911f24563e0c69a8ebb0e12497a7c1c7a5203e43547d38f651d76460c6b08d51226e1eec7c183dd1e4e3d0c7ed87af030648d476392cd21ca0c648d352fba1aa1e5c3dc50eba1aa43ac3cb87b8a1d71e9475d8d611eca3e9c80f87b721d6354489b87bb1f0634a4780818325f543ae86a8ea521d61e543dd50eba0d637bc86a92b50f423c2c9448d610f4a3e9c3db81e521d63a3c65b87a31cfe455480f918325561ebc7b28d1d1d764ae47788d291e023c140c783191c06433463d8de31b323d2491d506b8f4a3aec86a92b50f42460c6b0906b25121e5c3ca8edf1eaa1ee43dd87af203e0f747988709246a396c28e90591fda497c75f922b1dae0c64723911b1ece3d247b94e5b8f6e07943ce4f318f6e3cc40f2879c9c7b07943db4f3194221e9486a87970f721e543dd83dd203e35848c18edf20d62efc6608f311d7e38f476b8e5b1d221e6481e8f111f493a4686a87970f72460c74887ad1e3241ea81ed0d5256a460c83587b70f2a1eec0ec87a3207a35843cb87b90f4a407c71e839b072e0f7475f831925123d545ff8c1b18563fac83b8ef11dbe2d2c3d7860b15a63db454e8bbf1a0634841dc925725ee373c20d8bf49a4343548c1906b0f6e1e543dd81d90f463f243cb87b925123d5477887a507ba407c75f8319233e29cc71e8e5b1dae306c6158feb20ee358476f860b15a63db449991751a422efc63b8ebb256a296c66090f31d563c640f290531b9243d43d68b1f13ba1124970853b1c6e441c3158b089a0743548c187b70f2a1eec0ec8c1b0f2e30ac7f590771eaa4ad43d085271faa373c92b90f3102a340a92bd19f126631dc95a8a5b1ac20ee41dd8d9d24ae465c0f289dc9e6328443d2906b2512) (q (ReplayFast.packedGroup 4 0x38f43ca87ba9c7b1edc71e81e50f3938f686a87b70f2e1ee471e83af076248847b2902b20d647c48af93171d764ad452d90850f42460c6b08ea51e1a1e6487f8fc90be216746a190bf21a23c2474f91371a7a37bc50889330a4e4a240f290e71fee49ec6ed91ed1de207644ee8a6b24aa3ab474791af212a4244849923f2052366c7ec92d5211e47e476f90aea1ff1edc0ec87a29c7b3d943db906b1d7638f494491370be207643d14e3d8f6e38f40f2879c9c7b1edc0f287b71c7a07643d14e3da0d638f487f90d5256a1e847528d610f2e1ee47b287b71d76460c2f892231b8240cc89b87991ade45e4773839d063a3f2c85d8ec91e2643646a5902f1fce3d2c9864ee7a1aa460c6b087970f723aec83585f1256a1e8475291791c7a43fc8198dc11ade3b9c6d883191e263b3c7bf8e731fce3aac982930da61a4a0a773d0d50f2e1ee48158e3d1536460c6b08ee71eca3aec83585f1226e3db495a87a11d4a45e45398a5b23e2457c98b89dd1c6a3f244e789e7140e492c5338eb320f23f6487f859d1fe2284493d8a6d210a46bc84a908b1b7a366c8478933206637046b787951fd630ac60d9077177e31dc8cf92391bb6491c8008a63215a429c8808d151ac646e4743906f21e63c649274d6396961ebc86a879720564ad452d91f122be) (ReplayFast.packedGroup 0 0x86a81e30f6d43563d387b121aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x102000100000000110000000000000000010000000000000200000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x102000100000000110000000000000000010000000000000200000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x102000100000000110000000000000000010000000000000200000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 57, 112, 184, 188, 224, 241, 248] 0x102000100000000110000000000000000010000000000000200000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
