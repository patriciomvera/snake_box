import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18e23c44887) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xc216410819)) (.fork (leaf 0x1422744681d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf7de83ce)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13225c49817) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12789e)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11b806)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x10be10266)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd8daa352)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23244c889)) (.fork (leaf 0x1101a1) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x1025fd260)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf3)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xeddd4254)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11e88c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x11662526c)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 2 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 11 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x15a23445885) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1021c430851)) (.fork (leaf 0x1be27c4b88f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xfc5f125c)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x2023e478881)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbbd702de)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x11161b268)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13225442815) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xdd5b324a)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb0d5a2b2)) (.fork (leaf 0x16a29451885) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10760740c)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb21240c809)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xf35df258)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x120810)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x12621441803) (leaf 0x11de34270)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19224444885) (leaf 0x125e44274))) (.fork (.fork (leaf 0x107145) (leaf 0xd259d338)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12e8ac)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1288a0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb9d6c2d6)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x10de14426)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdb5af24a)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1a2334648c5)) (.fork (leaf 0x1c629c51883) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105603404)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf0dda256)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc4581300)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x1021c430841) (leaf 0x119e2c26e)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 2 6 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 26 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 64 [56, 48, 32] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x19e23c4380f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124818)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1021fc3886f)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xfedf625e)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5b036)) (.fork (leaf 0x1b226444819) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeadce252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe57523a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x113e2043e)) (leaf 0x1131e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xdf5b736c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb3d60234)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x109e0c264)) (leaf 0x1c237450861)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf55e33c4)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0x121812)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x11fe38270)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 4 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 1 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 19 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 31 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3185309611021c41006) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd159b244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf8dea3d2)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2644b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf24e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb8569236)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x104177) (leaf 0x10ce12422)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a2644a893) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd9dac356)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1822e450899)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x131832)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762744d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12b8a6)) (leaf 0x3a03c0700d119c33048050))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xc357f2fc)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1021f438861) (leaf 0x11862926c)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 26 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 11 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f23d474879)) (.fork (leaf 0x15a2344280d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1021fc3085f)) (.fork (leaf 0x1c23045089f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12f82e)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a819) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe8dca252)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x112e1e26a)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x13a25442815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde5b524c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ca2b452885) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x108e0a264)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xf45e13c0)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x11ee36270)) (leaf 0x1fe3bc6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 16 2 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 19 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13623c45883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xce12423807) (leaf 0x123896)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef25c)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x13225c4a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xe65c5250)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbad6e238)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10f617268)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x106605408)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x11221404805)) (.fork (leaf 0x17626c4981b) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf1ddc3b6)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8630a)) (leaf 0x3643c85d0b61682cc51032)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x11be3026e)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 15 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 24 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 18 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 4 (by decide))⟩,(low h 89 [90, 91, 93, 81, 121, 25] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 30 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1a625449883) (leaf 0x12b64f278))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd7da834e)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x13a25446885)) (.fork (leaf 0x1c230450899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x130830)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xec5d1254)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc057923a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1fe2043f86f) (leaf 0x114e22442)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x114195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe05b9370)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb55632c4)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x10ae0e264)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf6de625a)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xcdd94242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x12163b272)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 11 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 63 [64, 55, 127] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 1 4 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 20 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 32 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3d45a875)) (.fork (leaf 0x18e23c43883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xd0599244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf85e93d0)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ae2644b887) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe25bd24e)) (leaf 0x1b2344648c7))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xb7567236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x10c611420)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd95ab354)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1722d44c895)) (.fork (leaf 0x1c629c528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1035ff260)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7f07e)) (.fork (leaf 0x13e2744d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeedd63aa)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc257d23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x11762726c)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 9 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 11 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 29 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x19a27446885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xd55a3246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1822844f89d) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21c434829) (leaf 0xfcdf225c)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x42004)) (.fork (leaf 0x1b22844c895) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x129822)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x104a07) (leaf 0x13583a)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2744a885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xe218428849) (leaf 0x12681c)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1328b4)) (leaf 0x1fe37c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd212414809)) (.fork (leaf 0x11419b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf3de03be)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc958b240)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11e635270)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 19 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13222442809) (leaf 0x126645488))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xd2d9e33a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xfa1d41e835)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfadee25c)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x115197) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe5dc4250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11c808)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x10e615428)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a2644a885) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdbdb024a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1c62ac51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x105e04406)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x5209404805)) (.fork (leaf 0x1b62744d81b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf15db256)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xc5d84306)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x11ae2e26e)) (leaf 0x1fa3b46686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 26 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 6 2 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a625c4a893) (leaf 0x13c848))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd75a7248)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e821) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xffdf825e)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x60040)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12a824)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x114621440)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x10f195) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdfdb836e)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb45612c0)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x420740c815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12d82a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xccd92242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x139842)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(prev h 28 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fe3e47b877)) (.fork (leaf 0x19222443885) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd1d9c336)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xe21a418829)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf95eb3d4)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16e25c49817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe45c124e)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb8d6a2d2)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x10c177) (leaf 0x10d613424)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12589a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x104e02262)) (leaf 0x1151dd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf05d9256)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc3d802fe)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x13783e)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 2 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 26 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 24 2 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1f23645c879)) (.fork (leaf 0x15a2744680d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd65a5246)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ce38c33863)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfddf425e)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x5602c)) (.fork (leaf 0x14226444819) (leaf 0x146685286))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe9dcc252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x11361f43c)) (leaf 0x3d03c0748e61c832054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xdedb636a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11a804)) (.fork (leaf 0x1ca2d452885) (leaf 0x2bf))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b264)) (leaf 0x1c237c6e861)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xf4de23c2)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xcb58f240)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18a29444885) (leaf 0x11f637270)) (leaf 0x3dc3c0778ea1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(prev h 28 3 (by decide))⟩,(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 13 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 4 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 66 [68, 82, 98] (by decide)),(inc h 31 6 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15626c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xc216428849)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xfbdf025c)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1b22844c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe75c7250)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbb56f2dc)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x110619268)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2644a885) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdcdb224a)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x119882)) (.fork (leaf 0x15a29451885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x106e0640a)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x9a11406805)) (.fork (leaf 0x17626c4581b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12c828)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xc7d8830e)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x11621441803) (leaf 0x138840)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 3 2 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1a626c4b893) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd85a9350)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19a31446885)) (.fork (leaf 0x1c230450891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1015fb260)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x6604c)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xecdd23a2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x115623444)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x13225c49887) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe0dba372)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xb65652c8)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x133836)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13225c0c817)) (.fork (leaf 0x1422744a81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf75e73cc)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x12263d272)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 11 4 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 20 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 32 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e23c43883) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15426845) (leaf 0x122894)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x14226410819)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf85e925a)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2644b887) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe1dbc24e)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x11b886)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x10c611266)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1a626c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd95ab248)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1422744c895)) (.fork (leaf 0x1121a1) (leaf 0x15587a))) (.fork (.fork (leaf 0x10616d) (leaf 0x102dfe260)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x7c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d5254)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc1d7c23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc38861) (leaf 0x116e2626c)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 14 2 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23dc7a879)) (.fork (leaf 0x15a27446885) (leaf 0x128649490))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xfc5f13e0)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x2023e4708c1)) (.fork (leaf 0x1722844c895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xe7dc838e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc571238)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x111e1c268)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdd5b3364)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2b452885) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x132834)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1322240c809)) (.fork (leaf 0x10d19b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf3de0258)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120890)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x14621441803) (leaf 0x11de34466)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 21 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 3 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(prev h 31 3 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x19226444885) (leaf 0x126645274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd2d9e244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfa5ed25c)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe55c3250)) (leaf 0x1d232462849))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba56d2d8)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x10e615266)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x16a25449885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdb5af35c)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x105e04262)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10a20c02803)) (.fork (leaf 0x1762744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf0dda3b2)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc4d82302)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x11a62d26e)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 2 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 18 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 5 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422444788d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x124898)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe3bc3f86f)) (.fork (leaf 0x1c23045089d) (leaf 0x153876))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xff5f725e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x5d03a)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeb5cf252)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbed7623a)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x11462126a)) (leaf 0x1161e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3ec778df)) (.fork (leaf 0x10e195) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xdfdb824c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb4561234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x109e0c416)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a624c29813)) (.fork (leaf 0x1ba2744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf5de4258)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x121892)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x11fe3846e)) (leaf 0x1e23bc68871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 4 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 28 5 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 31 7 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13222443885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd1d9c244)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c628c31823)) (.fork (leaf 0x1ba2744681d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf95eb25a)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ae2644b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe3dc024e)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xb85692d0)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x106a0b) (leaf 0x10d613266)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13225449885) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12581a)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23645c899)) (.fork (leaf 0x1c629451883) (leaf 0x15687c))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1318b2)) (leaf 0x1141dd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13a26c4981b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xefdd8256)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc3d8023c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x118e2a26c)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 2 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 18 2 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12964b494))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4346)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca38c32863)) (.fork (leaf 0x1822844e899) (leaf 0x152874))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12f8ae)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x54028)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x11361f26a)) (leaf 0x1f23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdedb624c)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb355f2bc)) (.fork (leaf 0x15a29442825) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e220438831) (leaf 0x108e0a412)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12223c0880f)) (.fork (leaf 0x1422744d88d) (leaf 0x14a864))) (.fork (.fork (leaf 0x10218428821) (leaf 0xf4de2258)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x11ee3646a)) (leaf 0x1fe3bc5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(prev h 25 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(prev h 31 5 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xd3da0246)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x19231c24847)) (.fork (leaf 0x1be2844f88f) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xd219424829) (leaf 0xfb5ef3dc)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1422644b889) (leaf 0x142854))) (.fork (.fork (leaf 0xc216424819) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbb56f238)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10fe18268)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x13a2644a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x119802)) (.fork (leaf 0x16a2b4528a3) (leaf 0x158900))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106e06262)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a05406805)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf25dd3b8)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xc758730c)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x11c63126e)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 10 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 18 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 30 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd85a9248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x15a29446885)) (.fork (leaf 0x1822844c821) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x1308b0)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x64048)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xecdd2254)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc0d7a2f2)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x11562326a)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x117195) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb5d642c6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x108175) (leaf 0x10ae0e41a)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf75e725a)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x121e3c272)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 25 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 32 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x14e25c47887) (leaf 0x124641274))) (.fork (.fork (leaf 0xca13422805) (leaf 0xd0d9a244)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf8dea25a)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x140850))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe2dbe24e)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb7d68236)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10ce12266)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a62cc49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd9dac248)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1722dc4c897)) (.fork (leaf 0x1c62ac528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260)) (leaf 0x3b83806e8da1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13a26c4988b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12b826)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1021f43c871) (leaf 0x117e2826c)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 26 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1f23d4748b9)) (.fork (leaf 0x19a2b446885) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xd55a3344)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b634c2d853)) (.fork (leaf 0x1822844f899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xfcdf23e2)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x4c018)) (.fork (leaf 0x1422644a819) (leaf 0x1438d6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1298a2)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x1358ba)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1aa2744a885) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x12689c)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2b452825) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e220438869) (leaf 0x108609264)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11e22c0780b)) (.fork (leaf 0x11519b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x18a23442883) (leaf 0x11e635468)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 66 [65, 70, 98] (by decide)),(prev h 31 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623c4688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x123816)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xfe1dc1f837)) (.fork (leaf 0x14227c4d88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xfadee3da)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1422644b895) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xb215424819) (leaf 0xe5dc4386)) (leaf 0x1b232444849))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11c888)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x134838)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdbdb035e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1c62cc51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x106605262)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x9211404805)) (.fork (leaf 0x17627c4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xf15db3b4)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc6585308)) (leaf 0x3643c85d0b61682cc49032)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x11b62f26e)) (leaf 0x1fa3b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 15 3 (by decide))⟩,(up h 100 [108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 18 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 6 3 (by decide))⟩,(low h 89 [90, 91, 93, 73, 121, 25] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a626c4a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x19231444885)) (.fork (leaf 0x1822844c891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1005f925e)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x43)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xbfd7823a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x114e2226a)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x111195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe05b924c)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4d622c2)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x10a60d418)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1322540c815)) (.fork (leaf 0x1ba2744d88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12d8aa)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x120e3a272)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 4 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 1 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 32 2 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19226444887) (leaf 0x125643484))) (.fork (.fork (leaf 0x105145) (leaf 0xd259d244)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1021c420831)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12e82c)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128820)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb956b2d4)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x10de14266)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x110a1f)) (.fork (leaf 0x13a25449885) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xdadae24a)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e4608b9)) (.fork (leaf 0x1c62cc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105603262)) (leaf 0x1181dd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1b62744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf05d93b0)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc458123c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x1378be)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 9 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 2 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 26 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 12 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 18 3 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 5 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15e23c4380f) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xd65a5348)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d638c35863)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xfe5f525e)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x5a034)) (.fork (leaf 0x1b22844c819) (leaf 0x144858))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x113e2026a)) (leaf 0x10e1e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdf5b724c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11a884)) (.fork (leaf 0x16e2bc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x10960b414)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15e23c1780f)) (.fork (leaf 0x1422744d81d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf55e3258)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xcbd90240)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x11f63746c)) (leaf 0x1131ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 51 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(prev h 31 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x19626c4788b) (leaf 0x127e48276))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd45a1340)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x19a32c2684b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xfbdf03de)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023f4788c1)) (.fork (leaf 0x1422644b819) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xe75c738c)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbbd70238)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268)) (leaf 0x1f23c4748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1aa2644a885) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb2362)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb0559232)) (.fork (leaf 0x15a29451825) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x107607262)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11e21c07807)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12c8a8)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc8589310)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x11d633270)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 3 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 31 2 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1a625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd8daa248)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x16a2944a885)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x101dfc260)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x73)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xed5d3254)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x1368bc)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12781e)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb6d662ca)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1338b6)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf7de825a)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xcf597242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x122e3e272)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 32 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c7479089c89e3b3c7478f89b49e3b3c747938f19133e26844ca8997130e25cc4b688d912dd3cae7958f211e4a3ca478d8d7d14c635d45218a61149a292c4e489db13d627ec5088a2b141628345008a0313f227a44ec89c7137e270406784f1115135d67948f1d1e3e3c847928d7d1e3638546ba8f23141e267c51489b5148a272451289db141627ac4fd4f299e523c6c4fe4f299e5235f44f64f299e4a3ca44ee4f259e423c944e64f219e423c7c4db4f219e3a3c844d24f1d9e4e3c744c44f2793023bb44c14f2394663c8c5184f2b9e563c6c6be8f291e4a3c7c7908a47149228c45198e15145235d450789fd13da27744e689b713463c8e4ca88e3132d35d65198a31140223dc5014e15946628c450b88fd14313cae7958f251e523c6c6be8f1f1e3a28b45178a17143238544db89cd13ba27b44fe8a0f1422280450189fb13d6276c4e489b51aea26244cf8995132e024424c88a69aeb26046ba89829c2b3c8478e89a3134a265c4c48e1513053cae7958f1b1afa3ca47928f1f1e423c7478c8a13142a28044fe89ed13ba272c4e689bf136e268c4d28995131600444b689729e4b3c7c79289b89e3f26b477789ae9e573c6c79589fe9e3727c477c89f29e5735f479589ee9afb278477889e29e573ca479589de9e533ca479289cf13a226fc4dc89ad1afa26ba795cf2b1e52274a795cf2b1e3626f2795cf2b1e3e26aa795cf2b1e46264a795cf2b1e4e25fa795cd6d1ad625aa794cf1b1e4a26ea78dcf1f1e3626a278fcf231e3e2642791cf271e4625f2793cd6b1ad225a2792cf1b1e42269a78dcf1f1e36263a78fcf231e3e25ea791cd691ace259a790cf1b1e3a263278dcf1f1e3625e278fcd671aca259278ecf1b1e3225da78dcd651ac6258a78ccd631ac2258278acf151a513c5e6938f15917e3492784cf0918013c4e7848bfe9e233c245fe4f0f9e122fea786cf0917f13c2e5fb8f09916e2fd2783c009125e002a782c009125a002a781c0091256002a780c005124e001a77fc005124a001a77ec0051246001a77dc0091216002a77cc00511e6001a77bc00111e2000a77ac00111de000a779c00111da000a778c00111d6000a777c00111ce000a776c00111be000a775c8c111722342774c8bf116e233a773c8b911822332772c8b7117e232a771c7c300153b863e0800a9dbf1efc0054edd8f7a002a76dc7bb00153b663dc800a9daf1edc0054ed58f6a002a769c79b00153b463cc800a9d9f1e5c0054ecd8f2a002a765c79300153b263c8800a9d8f1e3c0054ec58f1a002a761c78900153b063c3800a9d7f1e140054ebd8f06002a75dc78100153ae63bf800a9d6f002c3be80089d6b002c3bd80089d67002c3bc80089d63002c3bb80089d5f002c3ba80089d5b1cbc0034eab8e5a001a754c72b000d3a9e39480069d4b1c9c0034ea38e4a001a750c723000d3a7e39080069d3b1c7c0034e9b8df6001a74cc6f9000d3a5e37b80069d2b1bd40034e938de6001a748c6f1000d3a3e37780069d1b1bb40034e8b8dd6001a744c6e9000d3a1e37280069d0b1b8c0034e838dc2001a740c6df000d39fe36e80069cfb1b6c0034e7b8db2001a73cc0070dae001273bc0070daa001273ac0070da60012739c6bb000539c635c80029cdf1adc0014e6d8d6a000a735c6b3000539a62d980029ccf16c40014e658b5e000a731c557001539862aa800a9cbf154c0054e5d8aa2002a72dc54f001539662a6800a9caf152c0054e558a92002a729c547001539462a2800a9c9f148c0014e4d8a42000a725c51f0005392628e80029c8f146c0014e458a32000a721c5170005390622380069c7f11140034e3d8886001a71dc441000d38e621f80069c6f10f40034e358876001a719c439000d38c621b80069c5f10d40034e2d8866000a715c00308620002714c003085e0002713c41f0005389620e80029c47106c0014e218832000a70fc4170005387620380029c3710140014e198806000a70bc401000538561ff80029c270ff40014e11866a0022707c3330011383619880089c170cbc0044e09865a0022703c32b0011381619480089c070c9c0044e01862200226ffc30f001137f618680089bf70c2c0044df9861200226fbc307001137d618180089be70c040044df185fe00226f7c2fd001137b617d80089bd7002417c800a9bd3002417b800a9bcf002417a800a9bcb0024179800a9bc70024178800a9bc30abc0024ddf855a00126eec2ab0009376e15480049bb30a9c0024dd7854a00126eac28b0009374e14480049ba30a1c0024dcf850a00126e6c2830009372e14080049b9309fc0024dc784fa00126e2c2790009370e13b80049b8309d40024dbf800a09cc0034dbd800a09c40034dbb800a09bc0034db9800a09b40034db7800a09ac0034db5800a09a40034db384ae00026d8c255000136be12980009b5b09440004dab849e00026d4c24d0001369e0ae80009b4b056c0004da382b200026d0c10f0011367e08680089b3b042c0044d9b821200226ccc1070011365e07880009b2b03bc0004d9381da00026c8c0eb0001363e07480009b1b01740024d8b80b600126c4c0590009361e02b80049b0b01540024d83800201440014d81807e00026bfc03d000135f601d80009af700e40004d79806e00026bbc035000135d601080009ae7007c0004d71803a) (ReplayFast.packedGroup 6 0x35ec12550b7825204b446350b58c561942859c8b1212606ac0418129118d42c645480dd11ea037a857c8a507f624dc1f9509da13a206445850ad9152011c06e50ab916205ec0d550a9848a22f2853c5151151429642183a11189428e41e87c510cd428612388bca13f20dc461509d9fa60dfc461509b81ca22a284cc4bb114d425e46187192105425641788c2a12706a445850918c5e18ac45888b302f606a26c3c8b11b0e36140d4508f838622ca846c8bd040a0912845c8c5112e202c3178884a11322f412e908783f20912842c8a90a2624e4288508391861ea4417508181b622a283fc1cd1152108c456507d8ac2170c2f74eaf9d6a3abc1aa9071118941ee05288a6a0f32314420862b1122221283bc223117541d63ed87d91dd541ce0d388b0a0e31f843f38eeaa0df130426688c8a0db22b4215906b8fa61692834c5b50b6e2322833c8a5084a19541f850618b7641844555065828e22aa831c8ad0f9e16e42d25061864a051a6f6c8ab028e37b418a8ee8a0bf1c6482ec2a31175416e0d288b09ea3230c44a8f50a0b3229446e80191149415e3fd90558e824012825d04b195141268248cf6a0a7412c6555051a09632b2827d04919f141362688510a097329477f8ca6a09333cc7828cf4a08f411c4554ffb8b0a3fea823cf5d121a0522808d011197941168088cbea08740446605041999a0b6c667503f9a260d5468a503d8ff61ff481dc18f115d40e6454850d0a223a1c7188ee6a06f3c0c1825035869a0d1477450338c56194a818c621116540be228846b1dcd40b60d688b0a05722b42d285ad1db23fea814c1491155409e26980c91165409645a852b0c99408e2dd8f5ca04322d429988a30c99407e11388baa03b0a5c1488ee4a03718a43295019852a0a3c7725017916a225c80ac62f0ca53d56461889d1ea9404e39887371dcd404665c8f011975403e1b8900d900a22ba805c16b1165402641a88c2a00f1ce4802c7d310c1400e455811302463d72800c8af0ff618342f44fff8ff21cf43734e69918a22144418e691ce623227fec88311893fee2be8eea9ff320cc4ab882e9fef22a4009801501b53fd644a871310693a9e462887f1d4e22126ccc8ab028a051c6cc8ff39bf63ba27f8c4250d553fbe38487011dcd3fb601482229fd71f5419f88bc9fd303fc29788a89fcf3a547f2ce2f1dcd3f8e74a8ee69fc31d447734fdf80ce22a27eec48d0bf53f6e3a8883f11053f660ec81e51ec93f5e2bf85891dd53f561fc88a49fa7204c40688b1070623127e8c067031d3f3e2b2855b1dd53f363fd88669f97229c013806b01493f26462883d1122221476a88669f8f22cc42384df0c413f1638a87130e1e02947e1c03111753f067828ee89f7f06544574fbd88ba179a7b3c8b51ece19327ddc64d11693ee611488ba9f6f357c6b74fb59aba35ba7a0cf4119093ece7a08c829f633d046404faf9e8231fa79fcf3f166d3eb679f8b349f573cfc5994fa99e7e2cc27d3cf3f165d3e9679f8b2c9e573cac5624f2d9e5a2ac27d1cf2d155d3e867968aac9f3f3cb45554f9d9e5a2aa2779cef315153e6e7798a889f333bcc5434f979de62a127cacef315053ca67948a789f273ca453b4f259e4a296a7c8cf2514b13c867908a229f1f3c845104f3d9e7a281a7c6cf3d14093c6e78d89f69f173c6c4fa4d7d9afa279a7c4cd7d13c93c7678e89d69e6f3cdc4e24f879e6e270a78fcf1f13653e1678f89b09e4f3c9c4c34f839e4e261278ccf1912e93e0678c89729eff35844af4f7d91721a927bdc8b90cc93de646085d89eef23042eb4f75918217527b9c8c10ba53dc645f83869edf22dc1064f6d916e082a7b5c8b700193da60cc88ae9ecf14ec07d88a69ecb194c45a4f63803622927b0c1ab11613d7e461860b0ff620da7aec14d11553d6e45f88c30ffa0de27accf3b00e612cc7abc41311493d563fd882e9ea7230c3048f51901620c27a7c8bd056608c41254f4d917607e412e82229e971cec4304f498ff61ff40ca4f479082218a7a2c34b06a63ba27a1c8af00ce06527a0cc7b1dee31f279fcb291dea2caa6bacb4902ee2d2a794cf2514be3ca46ba4f39810e02244588ee509223bf47734f259e423c9479c4f299e4a3ca45154f219e7a3c845044f259e423c945064f3d9402280c79dcf3b1152116c23488a700de229279dc07700d2229423088a69e73289c51f8a411c2a2882790cf211e3627e2790cf211afa27a2790cf1d1e42276278ecf371e3a271a79bc9bf13823cc679888a9085a22b2798c049114a10a44564f2b9e5a3cac5594f2d954a3bec5534f2b9e563ca47928aa1151e2a4479a8f2d148628a45158a171432282c5008a03011e125c4534f2d9de63cac78e8f211afa3c9478d8aa11e6a2a8c5458f3314ee297479689c713b23cc44f489f914193cd65488a8f1462240c5194f3395222a3c532890914cd3cc678e8f211afa3c6c5488a8f14ba297c5258a4d147e289c79689c713b227a44fc8a091402280c06584e911513cb65268a4b15222a3c4df89c1019a13ac4544f2b9de63cac5464ef394fe3bcc5404f2b9e563c947948a7b14fa29945338f2d141628ac6ba8a5d1e5f292c4838a4c9aeb35d45214f2d94ce299450088fb14053ca67928f2914213c967928f1b13f53c967928d7d13d53c967908f2513b53cae78e8f2a9e43)) (q (ReplayFast.packedGroup 6 0x12cc453522d8bce22ba915c0e1115148a607188a8a44f092445e52259dfa09ea911c24b1179488625c88a6a43f005c452521d8d3e22ea90dc69b1175486634c88baa3133b7c8c4521782e2173c45852159166396472d8622a4273cc421185a31152218403382c7210148460198415114d483e35588bca41b226c3fd8860a41722f4123824504c63ca2904c07d010a3b92903cefd0dcd42763f587e91191462676891889fa73f4c84e52058a1a429c73d8ea32321480e455831d02894806782831507020c4a77acef502bd47fe798842704893c9e793899ca3fb3c9c4cd5177a2ee2cf28fdd177167d47e68bb8b40a3ef2e5c5cd51f5972e2e728f9cb97173147c65df8bc2a3df2efc5e251ed977e2f028bad17517a547ae8ba8bd4a3d345d45e85173a2e6327a8b8d171198d45be8b78ceea2db45b467f516ba2d6341a8a2d1451a5d44ee89d8d36a01f403c6a351e7a2ee2d0a8f2d1771689478e5cb8b9ea3c32e5c5d051df972e2e8a8eecbbf178d476e5df8bc8a3b32efc5e551d7a2ea2f5a8ead17517b1474e8b98ca0a3a345cc65151cfa2e233228e6d1711995472e8b78cf0a39345b468051c7a2d634228e2d177168d470e8ba8bdaa383403c6a44f2d9e5a2b0a8dfd1451a6146f689d8d389e573cac56d51bb8b16160477551b98fa222b28dbc8af2336179c2368ee6a36b044408b8ee89fa70df47e988c2a367196c3e4878aa3630f6c1ea88c8a35722ac04a91aaa35f436c0e151ad9156229c05691ab833a05328d4c8a71e76119483d91a7804e22928d2c8af00f23efa746c8c51d123a3444151a38ada158477551a180ca41ea8cfc71b0542229a8cec80b213d466e45785eb1c6a179a8ccc8ad1f0216a47299186a1db22a4798842721d9465e08a88a4a32b3b44775519380e23b928c8ce3f1dcd463e4558145022e36628c6ce3f214d462e6e58ee4a313396477551879dbe3baa8c2c8c5073622ca8c1ce352061460671b8e3b206145fe7988f80a2fb018c772517b89921344773517987ea22927c9c8bd056e4394794c22b0466231a7c0c5a511593c66456857d0b553cd625990cb1de7116487e4f1f92420bba79bc8a921d20384799c0c11dc93c8e7918a3a9e573cac796cf2d1e663c8479e8f1b1afa3c7479b8f1f1e4e266c4cb88ab1de6229401589949de73ccc7908f3d1e3635f478e8f371e3e3c9c4cd89971de6229c20a89949de73ccc7908f3d1e3635f478e8f371e3e3c9c4cd89951de62a745478f8f012a285a799cf331e4a3bcc54e8f3514753cce7798a9f1f362a747998a729e473c8c70a8f8f14793c8e7918f2713363c7c79b8f1d1afa3c6c79e8e1514393c9e7938f191efe25744ad8f8112da234c4b74ef39de63ca47c88a4d14963e4c532890714cd45de4558b3902ce2cea8bad175116645dc45a8bcf03b62f328bad175118a2f3c31c8bcca2ef2f3c8678bcca2eb2f3c8668bcca2e7326c77e8c9ca2e345c44548cc50582330a8b8ccc50e8a330a8b7cceb1e0633b28b6ccfd224633ea8b5cd031e0e3412807cd431a8a403c8b4c8491165403e6a290a51a85451669591451186403c69651459a561ff4696513b9a6634d489d909da13a231289dd13b228a230a8b3c16b0329459677290e1059e43da8b1c2bf0582218a74bc8311d2e1a728b0c18f115d457e2258ee6a2bb0f0c80b88c4a2b737747725159822a22aa8abc1330256231a8aacc030cae30128a9cc1b183a19ec33888c8a2a30c6486a514f804e05126dcc0810106231a89ec1cd227936f64548dbf1b7a36e40e69100a29b4354832514b8bf622c28a4cf011dcd451e2e0817b11614516699837d1a69450e45480df01c6073479d85ed115d45066a98d56a27f19d43369068a27b22cc2c288aca27734cc7e98d34a27314ac45351378e82218a89ac1c5116544ce25b88a6a237229c033911aa26322c44578f3b092e06442fd85cf02ee22ca897c1250242231a896c219118d44ae86a814aa253049c09a8ee8a24f22c440f849d0bf5445688a88c4a24b285c2448a18a2470c7c19188c30f5622ea890c8bd0d5e2544356511f856a0aec772511d8536446e018907aa2330fc445251179e76019c03988a7114a120c20584b6a22b202c8865113918a42748865111844a235c7dc510f9e3e3cda886c88511893ffe32f8ffea217300c3318c04a213306c60e8215043a231a883c6551149441616b828d05dd440e0b58f68a20322a486d8ee500c6038287fc8a92102037c03c90daa1fb11fc2438ee6a1f7202c44450f9808e01cc84050f7910e231287ac17302220642879c809201143c635788bca1df220446250eda10201cc45250eb89b23b9a874c8a900c602d407050cb896a229a867d0cf2195439e29588a8a1cb22f412488dd0495438e315862f116605ac45850e185960b4c77250df916217f44a385f4a1bb065c45750db816602f477250d991861c4c7e98834a1af1b0c3d087f4a1ab04bc0918ee8a1a705ac0bd85eca1a322bc0b58196a19f079431688b2a19b07740f388b5219718c445850c9918a18542c28611110a201c77550c7914e01f402f80aca18b21044458fcca187230c449880910714306336867520dd42fe381870b1dcd42f644f87cd10c142ee06190271dc93dbe45d88a50cba37147b78f5b04220d6c1bd50b98c6a18bc458812302f240b26bdc8bd048a) (ReplayFast.packedGroup 6 0x45b28e4d1fd239145ae8fe916a9f3f47f47cf51c7a3fa471a8dfd1fd237d443e8fe910ea27747f489d4f23a3fa3c8a962d1fd25893e3e8fe8f8ea5df18ec3a752ed8ed21d32975c7690cd54ba63b484e6a5cf1da436852e58ed21252971c7f10fdd4b863f887b0a5bf1fc436752dd8fe219a296dc7f10b254b6640d8476a5af213c35352d5909e1772969c84f08e94b460f4838ca59f0d6c00752cd8716083a965c3a500994b2642685daa58f21342bc4f25909a138a790cf211e494b0e7908a54a58b3c849624f8f9f1e4b0a960cf8f2581443e8878a50a27744ec5284f1d9e3a2942962d10f14ad4b0e89d8a56a5833c7452b4f239e3a3c8a8e0d1c11a9d3e1e7c38d4e9e2b346478a4d7d9a3635f2953cd191af9472e8e58d109f173e2c68851d1a3a24a9a78dcf1b254d4afe8e88cd6a57b3c6c66b4f4198ca3d0295dcc631e813e366328f8ca573318c7c652b79866312a95acc3118954ace6198c4c9e133c2460c51d99e12305a8e2d1c5182d477e8ef91d8a3af477c8eb5053a0a6475a958cb6116f14abe5af8b78a55b2d845bd514596be2dea79fcb0b1e7d3e6e5868f3ea39f2c348e74f2b9e562bca7c8cf911f353c967929144a5573e448a2510fa21e28da78ecf1d146d44ee78e913aa55335446ab4f8392da3e0a8dec96d23793e164b791bca2df45bc68751d3a3a63e12953d1d319b13dfe8e98cd2a2e745cc6684f85a2e6335278ecf1d14393c8678e8f20a21f3c7488751c19a8247027c3cd3f2381403e69e900e9e2b348c78a4d7d9a423c5278bcd1f1e2d472e67291ca9f17338c8e551d19926474278dcc9123a13d0663c8f409f1b31dc7a04fb398ea3eca79ecc731f653ec66388fb09f4b31bc7d84faf98da3eba8fdcc6b1f5d47e68fc8c54a3cf479c61e51f9a3ce30e28f2d1e51845479e8f28c1e9f133e2460551e59f12301a784cbf31e1147165f88f089e272fbc78951ed97da3c4a788cbeb1e2145d65f48f109e1f2f9c7874f0d97ca3c3a8f5d1eb1e193c2e5f08f0c9f133e2478551eb9f122f8a8eccbbd23b1475e5dd91d8a3b72ee48ed51d5976e476a8eecbb523b9470e5d991dca3df2ec48f751f1975e47ba825d04b23e147a65d591f09f133e248f4504b9f122eb28efcb9523bd414e5c991dea3c32e448f05051971e47828f1cb8d23c540465c591e2a3eb2e248fa51f7970e47d2822d04523ed47ce5c191f69f133e248f95045970a3e267c48b66a0872dac7c4cf89169945c67c48b509e7f2c9479f51cf964e3cfa7d6cb231f5947365908fac9f572c7c7d55049963a3eaa7d4cb1b1f513e9e58c8fa8a09f413c7d35177962a3e9a7c4cf8922ed413e58b8f899f122be28b6cafd1f133e2457051c995ca3e267c48acaa2d72b3c7c4cf8915713e7e7c48abc9f472a6c7d14fa195323e828e3d1c71f3d3e7654a8f9e9f133e247ce51c79f122a5a7cdca751f3545165398f9a9f3329c47cc4f9794de3e628dfd1bf1f2d3e565358f969f133e247ca51bf94da3e267c48a4e9e473e245294f219e423c8a7c7cf8f1e453e267c48a34a27728e47c4cf891435443e7c48a1e9e4f3c9c88751fda3fa443a7dacd5b1f693e0e4ad8f82a37b25747c14f159e2a46f278bcf1722753c5678a91be9e2f3c5c8a251cba396471a8b7d16f22d5472e8e591c8a2df45bc8b651cba396413a8b7d16f2091472e67491caa2df339c8b751d1a3a247328e9d1d3239d45ce8b99170a3a3474482151d3a3a641128b9d173202147468e88cb6a3a7474c65a5173a2e632ca8e8d1d120a1474e8e99052a2e745cc82551d1993247428e9cc9723a545ce64a91729e172f7c78551d9a3b2470a8edd1db23a947768ee91d6a3df47bc8f551f1a3e245d28f4d1e9175247b28f9cb8123e53cfe79f91c49f5b3eb48f24fab9f56479a7d4cfa923f13e9e7d391faa2ef45dc5898fa49f3b2a4c7ce4f9594d23e5278ecf1d1e793e267c48f8c9e3b3c7478d4f899f123e2a78ecf1d1af93e267c489d51f0e26647c24f839f063dfc4b85169a14a45a2952c29d233e22ea7dbcd591f6e35546a98d511f6a24d46ad5131894644c2864c57d219146ce2b491b2a24f252c8934ded9bda3d727acc0671eb143b621590eca353115c8d45167a2ce22ba87ad0f5115d4a8e85a88b49fff3bf47ff5091a19e424280dd01b11693fd67fa88c2a5433cec237529f9e7611c294ecf3100954a6e89187aca53306544574f6f9be63dba94bc6531169416682c8f62a52b3c0415852939e0e0cda948c1c711654a3e0df88b2a51b068c458528b8c4a22ca944c65111694a1e2d588aca50b169c45652838b5222b2940c64f116949fe30e88b2a4fb187c459527b844a22ea93cc87f118949de28988a8a4eb052c4555273828a22aa938c5f7116149be41888c2a4db20e4461526b8c4622ca934c5f51161499e2ff88b0a4cb17f445852638bf222c2930c5eb115d497e2f488aea4bb143c454525b8d5a22f292ccefb0ab13ce603f8f38a4af3c143ce52559dfe1bf2929c69d11753bb67768408a4a307044594f719fa63dc2927c6b11179493635088baa4973c0c3c5524987e62292923c0ab114d49160c988aea48706444574ef19de2014a7fccff9118549062d688aca47f1444454523d8a1a22a291dc3fb114948e61fb88a4a46f037c4545235814e229a919c0a9114d48c605688a6a45f))) (q (q (ReplayFast.packedGroup 6 0x3f048dd509ba13623a49155405856e0b0c7725195a42a4652a01cc510472313aa00d209248d4ffe50b848d14314fde5b693f6a7df13549f753fd908221929fdcb5716e14ea645e86c127514fe63a2874311520af445e4fdd9fba22c29fbd1f723e23c32984cf0f188a318479e92f51882317498453f5a69a3e029f9c56311494e7e12e939ea7e322cc0bf928524a2055c9f591baa7df42ec26593ed9dfe3b9a9f5cf0523694f5608c811527aa3e029f4c40d119146ce78191b2a6e30c849b8514f822a453a9f3c659240d4f964538031203a41ea778c263005a3bc29f1c043008a231a9f0c8bd04b6419c1b68347069e46d49a18df320754f7e4208866a7bb33343ac8ccea7b70f4445a53d9a37622cc0b59134a7af22a479d806b247a4f5621188a4a7a73fec2e5926aa7a345ec93e53cf9fc23ff29e6d1bb24814f2e85d908ea79307dc85453c78f8e1f4477553c5900e49b29e1c8b31012201c8098ffb09b249f29e0c49122923b929d5c57527554efe463931504b20bba833c8bd04b60db46d692229caf229432a8e5720cd4ef66288235189d4eee7e99092a773113c2338ee6a76f0f7c85753b59b9a424a9d9c83d1dd54ec65649129158d4ebe6158c4318c23cf464792bf1f16337c7bf8c8d1f4a316c62e8c51189e30fc11a8c251dca307410f8c1a9fc73aa47f153ad999a333c16782d71dc94aae01892ab24e54eae2b88eeaa23b447445353a98caa483a9d3c741117936a6453829b2235428685090a91b0236a446353a5908221929d1c17102d640c2794c08301023ca49044e8d918a230c4048e8d20114e864548ee722f6113c8534fdd8ba23f729cfc29b220a0bbc1678ee4a73b0d3c1a38ee8a737229c92388e124614e6662d91e31886470c614917518214e5e8bd88b31dce05ac265908ea72b05ac7a4539389aa132c77353919f4e2d4a9c7d2711c7649929c6d2a71f0d4e2e45988af02ee3dd29c4cc0303f630129c3cee71c5f38d471753859bc2489a717ce2f22954e0e45888111d2a49c29c0c8c5116222cc4208ffd1fc217348c0914aa6ff16ec456537d83ca42aa9bdc8a921b648aa9bcc62b21c622cc0f28f60a06b40d47a2908aa6ef07dc81b53758b1e16347754ec19d8242529b9c1f52449444688888baa6e3097c1b6536f9152108c22a923ca6db22ec211842b114a22f47a6c0291e994dae57b91bb15e9454645d825f20ed453646a811b2299408e2dd902322a249ca6eac8af11620e7c0b590d11ed20dcc1ba90d5205a3d846c28dd51dc94da69089064a6cf4844088811721aa37b29b2c1f31f754d8e454917b214d4d864ca9211132d4d7e5a4914716954d7668a8f451a254d6e5648131158d44b68968df91de944b6109912c9fc31d4c7f05359811a022c77253579df641c29aacdf71dd14c7e9438f19263d4d4e52680bf14954d4660e821b183537fe8498dff2059421e84388bca69f3954729926aa69b15742b490749ca3395472892649caf395c7ea4fe39c6e3f8a9a5d0d520e54d2681b90d4a68f22948bc893d2475462e177927b1bb6462a9a2c80b22954d0e7b492751b3e3fca9a0ce3922654cfe32a9336a67b48ac0dc9298a6731e8c99c533b82da3da299cc7a71dd5363645788a900c648ac6c69298a66f3cec0399118a66b44040b591a4a667402440588b0a2bf117c8af5321a642230a998cf4521dd4cbe4558d9911aa49d2996cccd2636333a995cd1520e2344a835c42720d54ca677585c30afa49aa763d0951d8e4022980d30124753c7677590751e394c9e39987d310d14c96461871721054c2e79d807324593c76403910ca2e307ec924531b8ec64c6a958cdd520594aae18d83171dd1455e924866322ad46fe68a87dd1a253c9e8b58f271f2e3e8455f91bf1f3a2b9c7cf8fa725563e8c5608ad515da3cb47958ad915de3e6c58391cd256245c4581904916ba2d6478e8b7516e22db48eb91e123c647d48e291d5238647c495a91ed22ea3c346098c11181a30b46148c25188e310c61f8f8d18c231749855157a15e48ec9089076a25f44bc8ab8ee8a64740cc4595321900e1e8c937531f8b0a3baa98ec1fd1dc94c6e3ae8ee6a633376c772531788fa3b9a98ac2d905ba231a989cc510d46313a986cc2f18564ae49865311900e427a987c80710754c366238c4318be316c985cf3d26133e946478c8d257e3dfc66f8f8a9d033a0477351858c5218bc8c25307918a4c1631588b2a42300ac90888a4a607390477353019c3244ca97fc8ab00624bf619092729c3722ec206921d1c3645e297dce091b314be661d8c58a5ef30ec62952f5981230827c4cf89184d3c3e6048c26a097412c78751e9a3d23c3a785d04b1e1547ce8f48f0aa3eb2da48fa5043a08647ca979cb6923e5413e8278b4ea2ef45dc5a74f1da09e2d528e4d1c915f54b0e5718afaa38f47245804f9f95c62c028f3cabb15993e7655d8ad29f2b3e547ce51f9a3f2479c8f2d1e51f133e248f5d1eb2097412c822d0452087410c8b8d171209f413c8b6d16d239347248b5d16b1f3e46fe8df91c6a3671e948d951bf9e4646fa793cf27258547f68fe8f1ca58347f49604f21a3fa3c82978d1fd258547e68fe91f8a3cf47f48f351e5a3fa47927c4d1fd1f1147ae8fe91eaa09747f48255045a3fa4112821d1fd208545c68fe9170a09f47f4827516da3fa) (ReplayFast.packedGroup 6 0x407491a4fc59f8a1c4c453519d91862104459816b1162181c8ce550391224f7aa80cf31008e3e042b488a4a9ff020c042807d010222f4a028f93008e4234904548d8e7622a2807c73b247953ee97892c129f651e27dbcd1d1afa3e1c7db92a91a9a40fc8078d171e2d47468e8948ca9fb2934525942b217622ca7e0d36b29963f02a34d1f123de2e9c97994e728d153ee5269027149553e657a936b299636747e054f799ba53d68b78d16a9e7285c03f8a18a9e33e84a5753d3a7a622caa77d209212553b65d381b3174953ae10488a4a9d32e9c30c8ba4a9cf2bdc2c38af4a7f747548ed8ba7202250b49fd54d7991e47447bf94d6a9c3538460e54e5915214b49b754e388b23b9a9e9d3d31dd5538633c8c1aa9bf371c8494e6d8d0e3b24736929b0d964b9c3d954dd8dfe1c1c773544f9f9e466a7f9c111022e382c7f9944e9ef722ec45e81fb1ef5519e457811528cd536e9089272a7133d8409d9244a86350c49c488a4a9b347448e994d799be3e2aa6acac927562b1a9e7c8c510824f3aa69c5670ac653468d39272a343009c8d054cf9e76497aa63c8af298e3baaa66c8ab2422104c8cb9202a78b1e8c9e2535f96922d2c9af85c71165532e57b8af52993161c0ab88b2a98f3f3c2e19260a98b439491392231e62446432e88a4a987197499b4e4f9c96393c9d151879d9a461c87754c1914e432c4a19132a97f011c91454bd9a3a40fc95354bb9dce52e660e86771835399e74e87631dcd39967328e67250d52de0dd922aa96b12048a454b3907e43f28a4c48b22924d62a58d23d2952429a80fd27b0482407a7d1cd9d1fe53cfe891839521293c9e18e88aaa6c32314404876328f721047fe548b8f9a226483a87f727bd5236a46948b28f54c26a45948d26114c36a45948d26194afea46948b257d4ebea46948b275d5226a44948d26c2522c79351d3a91a474a8fcd361291247e28f2d48926c247928f5d48926c247aa822d48926c241128b6d361291245b28b5d48926c245aa795cf2b1e7d3e6e7958f9aa39f3cac8e751fda6c247f2960d3612581443e9b0910ea2774d8489d4f23a6c23c8a7c7d3611f1d471e9b09489238d3e76a448f9c9e433c847d152f1a6c24bc278dd48d1e35412ea44936120953e26a4493611f114746a4691d0a397522c8e551e7a912479a7c5d48b1f1545bea45916ea57b523495e4f7fa91a3dfa8b9d48d22e547269b094892391410ea44936120853c2e9b094891e15413e9b09489209d52bea448abea95b52245604f2d9e5a2b62a33d467115d52ae16082bf10c152a671b94a79d463b9aa52c1151155528e307921702d6438c458880b21fa452aa50c7fd06e2230aa4fcfd3072249baa4ec8ab022a4bfaa4dc56b023a2292a4cd2111155433686688c50c5e18ac4588fd911654d567039354a5fb22ac01492fca92f160c2bd88c8a8933cc4213944921014ff63fd93fca92b231440592789fe7382c7f9527f916649f44a6927ea927009c4535491a75222926d8d1fb1f5e4bdea1392f69ae735cc6d888c6a91f1cd47c8c84710c53cbe0e490d0a42f05dc90b88b29e573cb456f8f2a9e434d847908a6714ca3cbc7c8542798ce509c634548d995e4a94658548b9a1a3fac6854f2d9e5a5226a4488a511562adc08e8ab4a91322b455b856b15694d869b088aa9f234bc47c85389a712507445d54878abe156c7b454859d423b9aa41c8091dcd52067418e7f2231502679894089ebb49d44728f5ca8ff202493750a1810602049048dc5214151f632c9118a8f7474c8e58cdf19c2336c9ee9172a8f3285c9ac8a18a10f421c45e54779806080460251afa35e22ca9ecc8ad20564f649205087808e421aa3ad0811aee48aaa39c151116551c68de83dd1f0551be08b937786364ddaa36d23b223238e47428fe0a8d707ec88c5469a58645daa33c07320754b1645e8ee5280a08c49134f8f9f1e38549624e33a47238cc88c4f1d9e3a2312a32c7db2219518e52684d9149551867fd945fa4fa38fc935545d8b3648ea9a3ce3d1c8240c27ffc8a522be3ffc9a383df1dcd516e45994599ff649aaa2bd05f20f5515684f89532011514e08b9356a677044499d54518fa240ac2ae93c6a89f46d4a26cdf71ec1512e0b885e51f7d512616288bc9d833ae4760544782da4912864c8c5116649f48188ffb0fce4322a22c4230ac63e02a21ce3d1fa9510691e8e31247d50fe4548423210a48f475493b8a87b1984925543ba2f640c2a1cd2a7286f34549ab8d12a57f30bc6238c5f1e7a3e3464792bf261a3e2c6068cdf1e1a3dfc8f88c8d23ee3e945b68c5b16a6310c7d38c2915fe307460d867926d550d66448267190d4d5e9ab8f44a867307448d8c1aa863300c1048c04a85f4bcc8f9542d9692485c5a5542b949a134c5255391a3e22bfc8fb939116d950a650b80871431509e628891f189d50968578e612509508e79892849e6f4dec45988af25323cdc90b9030a84346f41f08f82a83f22bc08a903aa75322f421393a8a83b300c32e8c04a837196c9254f6d917a22943318f6ca8333144627823b045e231a766cecd21dd4ca699488b29d9b3b347fe5417983a085c60d5415a80a436c91b54139e624fe4a045411984a30fa79cc48d1e71503e1b79372a81b46f41f18f82a817436c84d54098a1642026cdc8b31ed249446cd8157280f)) (q (ReplayFast.packedGroup 6 0x373c6e682d105aa3ee493d951303f61054012802f00623cc42cb842122f2450c7208e631dce20fc8778ecd1ffa3bac40f87df226638648345143918a449c8a18d979166210493551439152450c05b8d97118d449e3fc88c51162449c405913329663ff2a42c9492a2e22ac29c88bb06423d3445295250a7614ac45483cd0c8216d49bf82bd04ba0bbc49488c5113a521473381cd27fa218443395031d4220f480f8f31246e43fc6c980b71b96373c6e682d124f6009401788c71b2e22c44059009093a452a6cbd0b703be05ac0d7501f8a5622a40e6853911760c847a6853b079a0af412e82ef125223144a495131b5e372c87f901f250a446491d94811c4607ec3548e610e8e528c8a8874b004a4b7496d8f7b0b223c0c75e8157029e054484f93e31dd23f4c4058d971b2a38049465513914a544c45d53fd9292545c4558539117616e41908f4d114a549429588a90a760af412e82ef1252231432094851cce07349fe937f0fae1f4c2d1836d268643fc8548dcb1d614d0e29c852b11520af429d8dbd039a22ac45d83211e9a0f3412e82ef125223144a4889d203e44640fd8fb92446372c6fc8dd91c123b948da807926e60ddc9a1501f91520734255901f2665399e45995031082166493554859292545c455853911760c847a688a52a4a14ec29588a9079a190415e825d05de24a44629485039a22cc73385a32a0552164a49517115614e445d83211e9a2294a92921727fa14ec29588a9079a0af412e82ef12522314293889d290a3cc42d19213210248dc43088672a06018c03c8ddd1d423b9477f8dcb1b9e3ee493d81fb082a45e47208e631dce3dd473d85e1226640249728e191016124aa42c9492a2e22ac29c88bb06423d3445295250a7614ac45483cd0c824dfc15e825d05de24a444e8e67290a43fc6e595139f723ac693d81fb082a4462733c8c5113a22cca81884126c21664432927d28be3a8c7738e7f1cf6492476393239cc64f1aa42c8bb06423d344529525118a22a415e94852012427c25587050e1a4c8ca07548591760c847a688a52a4a2024403880b1162407c91d940f1c82398c84a93c70e1a2184a428866a03f22ec1908f4d114a22a415e841526d2407c8a88129025a36bc6e581f527c60b3488053fd9292545c4558539117616e41908f4d114a549429d852b11520f34320937f057a09741778929118a22742f793fd1cce3ac4a898809101622c4a8a8f312592105480f927322a2372c0c681f526f54b262f7923b281e39047319095278e1c347e68f73907e3b9aa8ac8ab1152420491b90ff031a364c05b82d124ea49cc01790b6aa2714e429588a9057a14ec45d825d05de24a4a8b86410b720f3445583211e9a252445295250bde4ff49bf8e671d6236f4462889d1ebe402425587050e1a503c79885a321023f3403c883f2606544aa07d11924763af483ece632a393ac646289490a7614ac44e88071d8e3d7c25587050e1a4c8e76292791d4e0b5c77390ff1c823cc491d4e67918a22cca8188410b861f443eb87c726520db4403907120f14ff6452937f118a22740c381cd24e622cc20a950310824ff42e287d10f8e168c99494811cce3b32a92c8af0ff63ef62b18fbcaa2f14ec29588a90a7222ec15e825d05de24a44628949113a545ca9288af0ff648b479d845d114a011c840922903e224149915525aa4a22aa87cd0f91151549644e89490a5622a429d853911760af412e82ef12522314a9195172a42549422e87fb0bde485c758907d0b7a397c45988b11fb24ed487f8f3124813ac6a9289492a2e1fec29588a91176548422e85ef242e14ec29c82bd04ba0bbc49488c5113a548c75890cd0c8a18bc315951f276a22cc77e8079281e43fca8a8f31008e12ac7c0923b223241ac3e88e411ef63dcc9648666aa4b14ac45488bb2a4214ec29c82bd04ba0bbc49488c5113a2524a9195172a4a3ac486686450c5e18ac871951f11664ed403c940f03ea43fc7b48f4920d63cc4a8c8f8122464f1c3e687d720ee3c149118141236a38241b64eb187a23d92a92d5251d6a3ac429588a91176548429d8539057a09741778929118a22744a495232a2e41aca9390cd0c8a18bc31590e32a3e22c49da88b300f207d487f947521363cc40228d931f0249049ec83211fd616048a88fb92446050409c8e0d225a46d2a93c89d07a23d92a92c5390a7614ac45488bb113a252415e825d05de24a4462952500f20f44a8fc8a92a463d9480b90cd0c56438ca8f88b2aa4b227445495231ed2438c1e88f64aa47074c0e69322aa43229408a8047005207e4039921eaa2f14e429d852b115222ec15e825d05de24a4462951712920f44457889d1eca405c866862b21c622ac45788a911660734a4d8f6900f2547e9da910121b6376c84753b59b9e4ed2a8ed3c71dd620f4433551b915e0734455949b21a1546684f880710de4f1c43355179176158c45588a506423d32a8ac7fb1d8e40249e3886f1f99544e45288bb1e6224ec91b91791bba07ec7728dcb1f715446871862f0c5622c445990d5229207948164f4d9e9a22eaa87c8a90a564dba7f8c8bd0caa3fc2a86cd891dc93b4e7678ed32219542e5738ae915ba4d6c8f35509915a534c9425507a4ca3a6c9334e17a432385c92655058e76218a78ec8c511263c72807c8a90a66403a80ec8a72412) (ReplayFast.packedGroup 6 0x299c45489491a960bbc9fc916329563d1c8b4883d107e52843fc87f70ff622cc5d38b6526a60734a5192eb114a109c45592991e76019c03180d11462447c8478eff282e07bc7738bdd21d616e43208d1d15be0c841e693b31a764cac7c392a7224a4344a8d93f0a24b2294213910b190e22c489290fd29aa4d1472091bd22ae165457b8b0f29114bae29588a9116607340398f48a6e72314a8b88bd0fa622ec29588a90a7622749b994ab2a0622cc0e68dbd1156099419092eb114a01cc0149111245641dc6e58ddd26394bae45d852b0a76545c45e937311560c8413288a90fa62314a8188b3039a2274a5592eb1fee3fb2975c89d2a2e22f43e988bb26e6219c4308ea11292231429588a9295614ec9758265079a376c8af873d1dce22ac190864126fe540c45981cd21da36f4a51883d22d2149c75f922b27663774998951d100e3b1c9c594b309561d9496e923b0ac615aca2c53318ad219848ab91191c8210542f7927b20ee4a646e58dc51dc93afe45d88ab0642099445981cd118a3cec03c93fd27164ecc77586611d7e15a440591191162105493d92731b964d9c86d928502ae494275fd09f201212ac75f9118a76715741ef91569bb720243829008a717231440392791d8a427a975c89d0fa622a4a5588c52a0622cc0e690ed10ce2184750873d29464bac03c889d07a2547a975c8a9113a52ac9758f81271622aa99ac89d219a0f447b2538b91762274a4d8563114a4bf401482650642243c83b81fd2a3d4bae4549503116607344558f6902323e029b9c8c50fa614ac45489490a762274a5087fb26e6548c97590cd0c8a18bc31590e3116222cca8d938b22c643b47c0538b8a5622a444e89492a4614ec8b4908f113a22a4a9187fb29423d248d280d12a3d4bae44e88a9118a548c3fc87d325d620fc42088b329463d2487580731c47109c4525105a1fa49c2875c7fb29423d2486e8073114a15ac7c052eb913a22a446295230ff61fdc3fc94a10fa6458c43190ed0e664bac8778ecd23314bae454931b27fa01e49158fbf242e528c81884d911654dce3fd87f70ff2528446287d30a5622a44a4853b0a4e227432093731162202c97588631ffa422c399931b27fa43f49c78079268a462490b945f039a4a62975c8c51162202c3fd87f70ff2528444e883d107e210487e88b3268a49c40e694a31cb64a6477580791da24baa9b9c8ab0b720c84132937f0ff61fdc3fc94a1118a1f4c454889d1ef64dcca5288a5084e4a14875910522ae388c730938b039a459c8d293fd230e45a441e883f10823bac9f8880721b649e477f87e3266a3b9a9c5c8c5116621047fd934726363b32875c8c50fa622a490b817f02d605f4459884126c23d1c8b190310e6643ac915537391560c843fd87f9294223143e9927325fa521490888a502d6109c459884126c23d1c399915f1dce490e9a3923a9ef71654a4d9485242e05ac6cb5485a1ba23e49225517917614e429588a9129214ec44e82bd04ba0bbc49488c52a2e190445583cd06423d344529525290a16542d0949b0ac615a42ae8f7b242e490ca2c88b32a0621049b08f470ff2450a921c8c5057a22c440594b329421fe492181cd11f222cc9b9884127fa3ff2a59d51d2012427c765849d24e1490e46288b1101652843fc924300f24ff493c8ffd107a20fc77590fd1da249c27bdc8c51b2e516445893451016127c24e8497093611fc80487f92636449aa2cc1cd118a05ac8688f69294201e4a8e88071d8e427c3868ec525d749e49fec2d727f952164a49517115614e445d85b906423d3445295250a7614ac45483cd0c824dfc15e825d05de24a4462889d290a112c25284a1092e117c98d92eb268a399c3fb910502d622cc4208ecd28b1399e455952508ba3cec2dc937f118a22748048e67101207340b5915f26763da441f811710ce43bc7a287d706d94bae46288a508be549445d88ab0642485c88290951d8e4024404915f107e4c9c43387d10b464f1c94d8e630f6648e49758f7aa20b231422f844b2636117479d94a10fee3d2492281cd022e22cc420936121de3b348af93571ff60db493e87d71d463d1aa42c9492a2e22ac29c88bb0b720c847a688a52a4a14ec29588a9079a19049bf82bd04ba0bbc49488c5113a5214a5087f90fee1fec88294b32a2636bc9c5915103ee07d40fd9119249212ac24d93fd1bb622c49a2880b292a3d4c7318ffd1d8a4eca6edc8ab118a49cc9b4811126ce04b419c8ddb06da21049985345a68a22c29fec2cf26363be4772538b9b5e1fec3fb87f912922294a9294a1117622ac2dc864126fe231429d85270a56227420a80250062446491d938b27fa1d9498d92dd87b24cd61e99068a7fb1fec3fb87f92a4a528446288a9057a449c6ed884126c24ff41ef857d1dce49ac78081cd2669376e45482bd116607340b590ff22ce469406791011bb60b3484792511b464f8a9c5c8bb005e0c84462825d11520af490b8e411cc64c6c9fe88b32716073487f85df2532010c96e8079019e3dec121910106da376c84782cd1b4e35ca9fec8c510823b349e38ffb250952ce4628f310b46165c87f88b310824d847a39143a4fa3ee6a2f94a6a1ff22a40e690fea20b1fdc3fc8949115614e445d83211e9a2294a9286410a7614ac45482bd04ba0bbc49488c50a4e227477f91051b96)))) (q (q (q (ReplayFast.packedGroup 6 0x3cec89994a71166436c87f8f31250a4fc491d93011fae45a471c94831cd1529e45488411ff64a1479890ff246e030493e5521915e05ac0bf88b310823cda8bfc8a90ff61ff415e88c5113a45fc1e88f64a2ff22bc454862b0c5e22cc45890ff2a3645fa843c52b11520af46ef83c3118a22ec9b98293051a247414c871d129214ec44e90872732533c3fe87fb115e5484a918d8d1dca529c8719384a94f0f447b25385915e22a4a42856b20d63e047989385246d533e44e88672012540c8b4886f1016533c4585399a6fe16e49b854cf915222cc86d8f651fb2072c847937b02f605aca6750c990ce21ac8044da5aa3622c2843c35f210d48564379008a10f22ec190852b11520af46ef83c3118a4dcc149828d05321c744a4853b210e485416f8da50ffa1fdc3fd935728de22ba90ac8bb26e60f0c6ef908711760c8429588a9057a377c1e188c526e60a4c14682990e3a252429d889d05be0f446d287fd0ff622bc90a95231eca433431590e31166436c94890171fe6521290ac52b11520af46ef83c311764dcc149828d05361c744a4853b0c8248526d2c89d10c2219c80495031bb645a4750883d101622c46d28fb9915e3f3c916919b08c63b9a6d2c8a91166436c6de81cd21fe05ac7729251211e3a1494a8da503c2463c1159341804a4f8a90ac8c5115222743fe87f90fee1fec4579521242a202440588b11ef64d0445988411e8e3fec7dc90c8a68322bc45490db039a43fc880937b21a243e47988f011d0a3cec7739367268248ea90ac8c51152227483c910d1d4e22cc8b4883d2946436c0e690ff24a23bac79891bb0aba4a12843c52b11520af44628293051a0a6438e89490a7622747828ec7100e3abc3fe87f90ff649bc83c88af1d9622cc86d81cd21fe440416f8f311e023a14a5191b521d643443209105a20a22c26efc3c3118a22ec9b98293051a247414c871d0a5622a44a4853b113a1f343eb87d3117a0af46ef937f0c8222ac9b890871d8e201c75788512219421e29c937311761f343eb87d3117a14ac29d89490e3a0a6448e828d05260f0c46288a9057a377c16f8ccd151e3c84a568f2d15be2bbc2cc8af7160e2c3c8e68f9b26fe22ac9b883210c962f742d185a10b6a421c4529525286231a468e87c70fa2352c69d889d1f6a4aa47c3829b1462321c61b8cdb14ce149c29b8eeb281a3e3c7cb8fa1295e2b5c5758b0320922d74956921511662e9c9a990db039a44049bd8d75221e4ef47428f3b16ae3e545bb8f9d23ae2b9c8e28aff1f4e2d4c5b991e123aa47b460992b72572463c1109211183648ec61691b11cba311c3f48ac918be34548f38f3d254e4b0ca6b9177191a2dbc9cc8fa4a5c3522495352158f8e1f4477587cd0fae22ec295853b12924dcc38e8299123a0a3414983c3118a22a43e988bd057a377c9bf88ab26e20c8416f85a30b42166432085b5210e2294a92829b0a4e14dc44e8841242a436c0e6910126f63c049709211231e3a167038e0925294b8679d88a5118a22a491d9133266e398c8d883df07b6189c3f484e121de13947f192e11d0a4a6c84a52158a762a3c79094ad1e5a14ac4a488bb26e61c7429c8299123a0a3414983c3118a22a43e988bd057a377c56f8aef0b322bdc5838b0f239a299c3eb9087114a1f1c3e88eeb281a3e3c7cb8fa1295e2b5c5758b0320922d74a92942d16ae2ddc4208f9b255a3bec3e682df199a4dfc45593710c962f742d185a10c8250c46348d1d1a9634ec44e8fb525523e1c14d8a31190e30dc66d8ba51b2e432490a93d328be4ca48eb8e63159222c45bf8b65238a4bac568905116e2286457391d520223c8c57f91ed23863e547d38c1322ea479c5a992b718224b0c5b68c2f22ee47dc62392f323e23e348f991e9181e30ac7878c43187e318462e8f3d1f4a3234a6b92a71a2a4d741a5811728de408ca5092111bb62194a4094a69bbf1f4c3eb88a9210e2294a9288ab113a22a4a9187d3117a1f5c3e883d11eca405c866862b21c622c445990db21fe4404948908f1e620e8c6ef922303ee43547b08fd320121ff43fd94852a3646d49208f0523754ece08a92fd02ce4a1a966cfb329ae32347b6cfa51f62509c62b4ec9a956447c3fe87fb115e018c0e68ec8a6e70f0c9b94df19be20d047b692cd068541ae08a811920d6229298ec16f2489372e08a88aa9d9305d494c53358e663e42975c497093648ea862d229120a42029c5c845298d545e49482eea6e722ac9b9889d0a72545c45e87d30a5622a445787fb295623147e6883d107e218439e938b1176252486288b30a76549445292eb03963d9443a8265190e405c458935b1a2a21dc667886f266a2f74587890500524d4c5d3916916c63ed49548c67186e2a3c66d8a671a960c841e690771a76376c84f9009040207fc7c38ee7095e12742528c05233628c450c90010aca3f3c8a38e4115be1e7c764928f1f0a347460e92a729122bdc888c1511f814e2e45d89492a4a229401488af0ff6231429c853b113a190478f826506420f3483b8ddb03fa3b9c9fe919b27163f3a975c89d0ff622a4a5592eb245602f405988bb005209941778321222241dc6e5931ca5d722a4a5588bb00ea236c91b90db1e3e09941908dcb22214dce45d826526e6333444e8fb525522314a8b88bd0fa6319c61b88bb0a762a3c29c8cdb0a56) (ReplayFast.packedGroup 6 0x45648b19195299a52dc03988a5082622a444e884122c652dc79d8f470c561c5c8998e1f285a3fec1e69320a85b22ac45788b11152073444e884122c618aca5f924f1e6243fc91b808d036a4ed48498dc71e3d387e420880b21fa3a741e18ffca49f22bc7bd9284a97f18ac90b94a31d46189aa5bc8af11520734a5b9298a99b1fec45788a9039a019ca5b8f48a32b2274454884122c63d1c2dc85b5115e18ac38b91951d3a5334773931b10123a543af8e911e3e0b9c1e6932124de3fec6cb927d242e52fc92788a51c3e52142b592849c3f3b9c77f88a91c3e109c3a3874b0e924b7c79286c909c202d406090191dca44cc14983ef2439493e457862b1b2e485c45488ab022a5212a5fc8a908261a542078691114a23240398e1f1c4e1374a5f924ea99b22ac9bf862b28be46049a385950b2e3fec9908f27299a460c899914f215d460e7189182a32b22744208f470c560f0c8a150879d9e486a8a1cecd1ffa3fec40491429d93448c793926ea2b3456429c853b129214ac4548ddf0e2e1ff43fc87f70ff614dc29394cf26fe16e445587d70f8e1f4c45e88af1d92073442085990c56517c93e8d97242e421c9968ba511f20af4a188b0f18d2168c2d0943515be34743258bdd0b6a2d94a738a8f19b6299c44e8fb51a960f0c1e692a91d9a43bc9b08d3b1f0e4f1c8ca8ee71df6398c56484df09b6292c9149153290a011ca1651598a7214ec4a4852b1152377c38b87fd0ff21fdc3fd85370a4e533c9bf85b911561f5c3e387d3117a22bc76481cd10821664315945f24fa365c90b9087265a2e9415e9431161e31a42d185a1286a2b7c68e864b17ba16d45b294e7151e336c533889d1f6a352c78f83c3072e4aa476690ef1ffa34ec7c393c7232a202477d8e6315923b9c26f84db290a292c8a99159285b045c452940d215e4bac9ae9357094e28649539399146230d4a44508784c20af4457889d26363aa478f83c31dce0e5c404926f20f2448c1b68353069646d4a424ec991521f4c45e82bd0b321fec45787fd0c561c5c44e90f9114a104c1e183cd26424f1c764909b210e4a62764c8a50fa622f42d185a10b321f5c45585b50ff622bc3fc862b1082227479d806722664c048578e6323620f6c3138fe321de3ff484e8e711cde20749cc921aa99f227431583d11ec9421e0dd92171b2d4dce7fd9189100e41e26efc8ab1bbe352c45d853926e60a6469d889d1f6a0f0c9548f87118a0a6c518891d190e0a4c146871d186e14ec5478f21295a3cb466d852b14ce22a44a49087117a319ca6787fd0ff21fdc3fd88af16ca3b240e981cd2a462f744598ba5161e4dfc2dc864129ce50b44209335289e3cac68e8adf1ff64abc1908aef1b2e517c93e8b071dce47349b0880916b6333483c8ffd16ea3f8c74891d7143230749608f971f4252bc56b8aeb160641245ab8b7123c247548f68f09256a4ecc4588b7d27a6172c8088f070fc23b7499591c306da31449539175257230546168c4718be3cf4a6b8c8d1f4a316c6218c291822300c60282011be14ece45788a91ef64a149d98e229d9314ac29d89490a724dcc38e88bb05320a3414983c3118a377c84388bd299e1fec45787f70ff21ff414d891d1152149c29b889d1d9222cc420862b266a458c79b90ed1b1a3cec0398ee5114a513c7fd8d9728be49f490b8ee701823af440485b924de41e47fe929b1ce63f8c3d9913325ce4ba436384e11c4e493c1f69284a89f231444e880724de3b1483c4ec98ff622bc3fc87fd117a231429588a9129214ec44e90db1d92440478094a31d7a1904a278f05100e49bc7658ec520f2443493c916927fa494494a8e11236a4344882544f918a22f43fe87fb115e1fe429d852b113a22a476491011e02528c75e90ed1176513ca534ebd915e41ac86e54a7918a1fec457853b0a5622744548ec922023c044a485270a6e4dfc3208321294e22c44058ebca94f22a43fd88af26f6440486d87f70ffa23148688117294e54841d193f09d7b1fdc3fc88c5116243f49a292711cb63bac41e911523124a12a27c8c5115e528ca4d9484a99f22a444e94ab10c2219c7639009212a540c6ed94cf0e661cf48b4883d101622cc9bf8ee71162436ca2790ff02d60734798925126f6236c4528ebd0ad21574a8e4ebda2464a148dd81571e063af486a93691c65468e4528f3b1bb6468c0c694db2591513ea2788aea10f377c1e188c511764dcc149828d05321c7429588a9129214ec44e82bd210e45fc43088671d8e402484a95031bb6533c8b48ea1107a3f4c405912311664dfc4588339067a43546d181cd1f71368e45488b321b622c415e937b246e236c11f88a52a4a05ac880925120e63d8494a90651b4636541649340a2ff421c29c852b11520af46ef83c3118a22ec9b98293051a0a6c14c871d129214ec2938537113a1ff43fc87f70ff622bc8bf937f0b6a16e4320832106720cf4a9088b11ea6202c9768d8d1dca3c0487e934524e2485c76591291cb64a6494d91170f5e4b1c2bb52ed91520af446281cd11f222cc4208f4720f23ff47628e9d25363fec3d9927d25da1d1c1219124aa431fec45787f70ffa23144548f7b21aa3d749b491b51e0a54840e688f9116621047fd928524fa3cc4892d229270b02d479955218ff622bc08a87f70ff21ff446288a91b1a3b9478095211e92)) (q (ReplayFast.packedGroup 6 0x4e62987c7fb115e22a43fe929900f21fe444e930f07a24334317951f11623c7c8a494dea83b377c4a488ab299e22cc29588a923461fec45781cd1aea2d943fb87f90ffa14ec5478f21295a3cb4533935325e23e5c7d094af15ae2bc45d387170a72336c44e8d4b29464a6479d806700f201cc0318a31275a2294a0e8413226643f44588b7f26b643445688b0f022e04445768f9b1f822c249578b03239a414c8248b5b16ae2dd45b89051202247548e191d91e26304c99f88bd18d20af499b865d282a4bac71c8ee722923bfc74c8a17220230748fe93bd185a3e54959950b23ce4ae457f8fa716a62db48fb91f11e2230446148c492a4a50d41308fb721d64c3c3eb8f4f2a213ede62f8f3d191e3ed43258bdd15be3c349618c0d22ee30949798c4523e6316c97a93091f4a31046468c571efe47ec66f8c8b22e633748b78fb7079a34ea987c3d11ec954963fd88af0b721f3487554158ff622bc45487fd039a1fe4a51929900e6229432e941d1e76019c38b8413226643f45bf8b651aea22c45878a8f1e4252b47968a6726a64bc47cb8fa1295e2b5c578935b15a22bb458491cd16b62dd482891d50fee434408881171f822c0c8248b5716e240448e18f1318263e6c957905323b2018c03c93ad146222747da8d4b1e620f9ca0a91bd1b76023488794791f2a4724a85917715fe4bcc7d38b5316da47dc8f88f1123d230446068c2f18564acc6248f8d29564d2a99bc8a900c601cc03c8f3b039a4cdc8bc8f311c724fb4a0a533f80e62294213933ea69722a421388bd057a22c413091ff293e0ce49a554ab951e336c53387a910521a343418adf1a3a34ec6448c1d23d64d7498492a707863e1c95451a3a99e2e9c4598ddf0e2e14e429588a9129214ec2938537113a468c43394ab10c23a8441e95250c9616d42dc8bdd11564c3ca4392371162202c1e69008a46f22a4a558867107a4ce491b81cd1aea2a3c79094ad1e5a299c9a992f11f2e3e84a578ad715e22b7c5758b090f461e9c9b58b031f5a473ca1a88ab1a3a2184750871719b63ed46a5935b15a22b9c57f8fab16ba4ab45ab8b7723ae4c2c452940d283a104c8e29359079a3ffc8af8d3b2012432463494c3101621c44368d1521fe42045bf92a9199e36d46dd806720a23e1ca3c8a3123aa4a9c8e4904f23da3ea46098b5327762dcc5b78c2d202247dc95991c323e245d47868c11181a30a46248f8d261247cc5879042a77730748a9868308424cda9acc3cd1bb54c2e0b588ab11520734a55930b298e04541e69413117a3da46ed92850e7a397c773844d0bdd48de4549261245a397c79d90c51e624a12a61cf312849521e38b889d079a4252987c71711522274987949b114a521c41d880710163f3c45888af02d607340398f68a90f22a43d193391f9e22bc0e6807321f222f439e94a3290d54968d18ddf129222744338717113a549443783cd201154961e88f64a61f15742b4930f2a39468ea6788b31bbe1c5c29588a9129214ec44e87c70fa652dc45e8eb5057a468ca928fcf0aba22bc45281cd21f154963e988bd04c222a415e889d0e2e52dc3eb87d11166531c45284132a4a07341e88f65202e433487188b129863cc484092371e76019c03c80bd079a44cc80493592775530e45888b3117a531c452952521c6227486688ab115207342098eb50e2e530c92093d92376398494890af2472033c22e865d267a3da491181171c1a43549bc8fd3071e40228d1c5390f9a1f4c45e82610a5622a415e889d1292377c38b94b70fae533c4599353174e14ec5478cdb14ce149c29b937f0c9616d432085a10b462f7458783cd201242546ed8fd31016448c45883c3298e229420995251b7a07340b594c3234648ac0588d710cba48e488c8e632362457c3ad8e669ae322f40228043115622c41b6922320ce382485b918f1ec241cc6b88da727c5468e45587170f9a1f5c3e988bd079a402440588b1114a549420994b7281a352c69d8fb504c2425489183c325523e1c9ad836d15be1f4475a936b286250d46348d1d0f8e3cec0338079266e468c8578a31260244cc9d686590d261a0c5b283df07b642748a48c35183a345450b92e0a98722a484094c32151531e454930b008e4312a67cddf0e2e14ac45489490a762274420862b299e219c43287d10f9a1f5c3e387d327f222f413094b71d6a531c2be8f3f269e4f4c6cb945f24fa22ac4588e631d460f447b2937f0b460f3484a8ddb22463b9c1b68e7f1d06492408a90e5008e49d470490a9040e435279fc89d0c563cfc1e88f649e7f2274420886527f2219c3e887c70e2e52dc75a94c70fa622f445481cd21f22294209862b0b3216842d18f3f290252fa79fc8a90b8617bc3138f3b017e48aaa5bc7c7278e4c3e99c930ea97f227442088670b324dfc3e687d3117a21949fc87d70c561c5c45488af039a52fc87c88a5082652dc79f83c3079a3a349909009212a3f4c40593e11e76019ca0753e1915622bc45888a9039a22f4840947524564f8402281b5016242dc7b0540f9082219c2d185a10b322194a079132a96f2274420886527f222bc43387d3117a22a40e690f9114a104c2d185a10b3218ac38b94b71e76019c1e183cd22663a349909095281f52a4a078626a99f21046ef85390a5622a44a4853b0a4e14dc44e87fd0ff21fdc3fd88af299e) (ReplayFast.packedGroup 6 0x2114a2d53999166231483c8d970fce3feaa05c8a921fe501416180632815385e45d8e17249a19bca4b524f89da3d1a7f4c8912a4540c6420862b206144e603c80712271512ea258fe9114d441e0189107117539be46288b1268a202c7f18ffca13b229c893807100c2482480c9234a60f0e641cf9306a24f229c83d923100fa4062883d499004e441c88c5139a27222a2a24c42328914d2e7fd9284a957202493c54ada4623724a864d7d804e22aa95fd155257d35c66b890a8a287450c459516fa2de35f2796cf2d15dd3c8679094ac9c5315ac452811f0ace22baa25c0fb115214d408288b49fd314ec7f488b49d2f1c0474b519d92b24672a28d451115937561ce8dd4a893512445453798c5e4de28a6d14d11554aae95588aa9c37386c452531fa63e22b2902d20511513e867d088a8a26316e489853f380ce4fca7e8cfd1115d376e6ed88c2a63b4c7445754a1a942512a99dd33b115d3bc60b28ef0a7af019c9eb5445a88a22b29bec5f126f948061a69200a90b52144574f5d9eba22aa797cf2f115d426e84d88a8a81b503445253098f96218287ccc3f188243e461b530f8ff6230a7fcc29f254a3fe2a85c6c31fe13bbe77788c8a8f31f2c4468862a95f109491e5155a862455445e4fa18a56115c91e5057913a415a9bdd37b1151547e79d8067201d4dfe9bf816911694036a50900ca22f22d43149288a29345cc670551182ca36e2a0ad0731fa649b299bd16910c94cfe29c922ea60322d430291338c5e4a229d4c8bd0e724ea28a7d14f11553d5e9bf81631f75499e5a49217169540de08b8377040640daa05c8a9039a502a6e4d07b1b9248c2a77c8b102d653ba7f2d07b246237046e4950caa0f541c7f29266a2634dfc87ec93106d944567e68ea110c14fce4578f3b00ca4fcc9164ddf9bbe0f0c46250c5a18a22a286fcfd3072640227a9cddf078623126d2d1231e4e4252728c7fd0ff65212a8dc8b3212a49bc408880f0ff21fdc7fd8eeb2a363b9a87ccc3528664bd2a1acc5d1f663db4a1a551b908a517a9bdc1cd26f5507692989512435468e19c833d236a3ba40b69484a99f0c6481b549b915e526ca425435a97a50d464694d69bbf377c29588a9129214eca6788b323461ff43fc87f70ff65074a8d90f9107e39443178da49ca322ac45781cd0e2e2274a4d90d11162202c72893391dd63d4ca42921721be3b441e09114a1f322a43fd88af039a1ff444e87c7107a458c43187331d3a22f487c88a50ad64344458862f10160f0c7fe551b8a5622a445781cd0e2e2524a51951b115622c4a4d92990c5e202c87e91311fa201cc7ab9132a83b533c459852b1152468c3fd88af039a1fe43fe8ba71bbe1c5c4a4853b0a722274455941d1e0e1f1c41e88632602528c94c8f3b00ce01e403988a508264cfc89988bd18d243f499b88b1282a43448578117236a4a1471c951121aa3b7c8a490730702444a980c89d0a5622a441e87c722c63c1c45587fb0ff21ff498091170c823e0288bce9d113a20f43e387f71d6e4a141e19186a60314ac29d88af1152073439988bd21f222942098e790e2e25242938f310842504c87f8f3b00ce01e48999301222e22c40b590d12292045c8da90d5070a41ca980c8af0a5622a48719511022e5212a0ec89d283a20fc98088bd1aeb1f4c975c73310c54c06a0e883f1cf2377c4a494cf116614ac45491a30ff622bc0e687f70ff22e9c38b85390a76149c29b889d057a43e4452841326023cc4210908121fe3cec033807922664bac6ba86450c8218bc86688b12a3e45248498dc71e3d35d644e88a90e2e1ff43fb87fb115620fc15e88af039a43e445284211e6242049758f3b0826019c8998a3100f2109c63494310ff239e49968f011aea2d945478f21295a3cb4533935325e23e5c7d094af15ae2bc466d8fb51a96445c4588b7f26b643448a4947915a22c3c08b811123fa2bb47cd8fc11f2a2c249578b032a164734829904915fe2d6c5ab8fa716ea2dc45a9905120222db48ea91c323ee476478991f118263c446088c2f25664c3c7e98823100e41cc8498d3b1dd643547ec81e3281a2b7ca0185b50b724aa48f5904b2572454c68e8f87181a30a4a1a935d254e3124984530fa86222a43fd88af057a43e445284211e62420488b8b7f16ca22c45878a8f1e4252b47968a6725e23e5c7d094af15ae2bc49ad8ad115da2c248e68b5b16ea41448ea87f71f822c0c8248b5716e240448e18f1318263e6c957905323b2019c5188f0100f251e48fe8f952a162bfc7d38b5316da47dc8f88f11182230bc9598f3b2266109c63487f91cf24cb444e8fb51a964c3c7148e1922a646f48bc8c292392197462491771f1a4bcc8f48c0d29564d2a987c83f261d445e41f889d1016445c987c3c307a23ff47b2875b20d14bae45790e3242e05ac458880b222e437c9758eeb0ade23243ad83c31ff94bae2b98ed111921d6c87d53018ff622bc295853b11520af46de81cd21f21fdc38b8949113a4c04871921702d64d1445892eb1016437c72e93391dd63d4c76883c11d4d4c06295853b0a7222a415e87fb115e43e44528413107e3c0473c894911561fdc3fe87170a4e14dc44e92991e76019c03c90af260244cc772930f0b6a19041e183cd26423bac7308e6323620f6c3ad8ffd21de449c40e909d1ce239bc927921b0fae))) (q (q (ReplayFast.packedGroup 6 0x4b1e50b848b14314bb68f893419e1a368a957c14f118d42fe0149211117642fc86554d7879a0f0c46188c5113a1fec7b9cddb1ee64b82a78d2c322ed43e646183cf11695196462945b102a51929c8d123117600a4939535fa6be4e428aad15521f13cde79b94f0a32b4654a6b5469a6be51a2986d19526194afe9af9195257d4ebe8ca93aea9133cdc8aa9195291147e68aa935f1e6e47e28f2d35f1e6e45548f251eba6be3cdc8f55045a6be3cdc822516d9e6e45b28b5cf3722d5471e79b91c69f2b3cdc7ca51d9a2aa476297ad15525e93c6e8ca8f1aa0974d7c79b904a9f134d7c79b8f889e1f455478752bda32a4af28e4cf372391410e79b935f20853c2e9af8f371e1547168aa91c4a09f3cdc9af904ea2ef4d7c8bb4f9b9f364d7c9575145a6be3e6c8a24fb9a6be2d4a6d1d155181945fe8ca8c8a9e5b3cb45834f219e422b5a964cf2d1611536e9af8b56a6d34d7c5ad53f1a2aa3042a90d1551825529e8ca8c8ca20b46546474e659e422b52a18cc43184a3184a185411a9725042784ca4d26a63c228c9c061232539be45886071cdd4e0e2b4855d1dd5399e8ca8c2f1856312462f8f3d1e82535c9868c8d21d6399a726ce4d0fee1fe473988b10c0e3a7442d93831cca462494392851c3a16dc21088c8a5d3096c13190b6a5cf4354958529b915e019c7b44f4382d63d0a958d2b11ec13af650b88ff143151c67cd8f211e5a455479b935f160e47345ad8b7525e23e5ca788ad715d62c0c8248b5716e247848ea91ed18262b445738aff1f4e2d4c5b691e3238645d46089433255e475c8ec92b7114a47f47ca91e7258645dc8fa91f11e1a30346158c4318c23d049668c3f184a3c3c8a991f328e24112885cc25286330fc966d195259936c697c8db0a4cf4dac4564f339e423cdc9af9155232a2b545758b0320922d5c5b8901125823e5ca788ad115ce2bfc7d38b5316da47dc8ee9175182222cc5d3935323e247f47868f95181a479c61592c3188645dc63092f31e8247cc7878c3f259b3174966540b9e62109ca0588bc9e7f3cfc4564d8b9e4647f47c18a4d149653f46c58f3311513e6e7968b0f1f353cb67908adf1e594d7e9af9267115d45568aa88bb2862442c45e4d8d8aca1ffc91650b5a16a22d2876d21124e53c867908f379522512c5475477a5823e5c7cc8a6526a647f2885d10b28ee22926f8cdf1115d50d66218c2518c230fc7a094349c47404c4324df188ae48b2a5ed4bd1f0d4ece3e3884510c53b767708edd22193c2626f88b29e572c3c8245433985e311c6248c35286630a2a7bcf7f22e6337ca7b54eb8cba53aaa27c73f1dcd45f645988af290a07348be91a521b646d41d1908ea66b108c2b48f80a6b322a43a09358a85b37ac6f292a91f0e4d749534e1f9f02394c94154cd8e7e200443051959912099c643515982ae44d2a07c67324ad4f8630593daa97f4fbc947538f8d0e4952a3dc8c50c6e51ea9c1d383271e3b9a73fc8c30c0e494a79fcf3f12764c7a79fd2831f023b0c7fd4e299c5222b276bc8611dae2192970c86512aa219a6d4c8a701f236a26d3c8ad26fe167c2ca85a12a113f7e79884231fbe4202733cc251f4a311462d52a3916a2244951505da33e417299ed3f90a1648a28d0d1a1114d4e464598ba529ce4e42934d269114d54364598ffb2a1a516a8c6d18d0bdd515ea2584ab114e5264a2b53bb91664fbc92854c3916240b448b90729db33e0476c9240a64f20fc9935491a896040c7dd5455a8aa230aa86cead2515373e6ee8dcf2a194d96a25937f26c93d7645590d51eb9417e45392472126417c86f52539186202c44b90089f7b3ef44575269804e41ea999d3f9057a0afc80288bcaa03011c4528f3128a254047fd9282a39f473c89450cd83d64dfc8668f64a927119422b94931149467688d88baa2c3512c0f69288a89b3e8ca26533f914e1c4c99f5305a60a4a029b9c3c111893ffe303881124dd406e303901aa05340a4906c19d246137be456833d117a0cec6f78319022e3c0c7f5836506c60f341e183d11186231444e920d1ffe4fe43a088a926e6229c6ef860f26024a2445890e30c5639444598867039a07948b4886f0336423c804807901964a9486d93b505dd4dce3a088a911862274462806726e6377c307928921c618ac0cd81cd11654dce3a088a900ce03e4461889d118a36a445d937310ce540c45981cd22c2066c8ce816b12a64cca9b9c8bb0e8222a4033873d113a23144298e51207a485c87181cd1b2e40c4459945b22864dcc76987a3100e3f8c934914f24e649d44529499033a1954929905f248d3ffe44e88ad10c2218c7a387f90ff620fc41e88b31ffe229ca48903d219324449225491915a3cec0358067114a22a4213925d114a4bfc93988bb2932195472b8fd51dd64ce471e8ee71fde19cc9294fff8ff61fe46ef8ffea41b0f34461889d0786231445e8739200e3a649068f470ff222cca4888a70a723ffea518e511ffd524645e873929213ffe92288a91e764d66215923ca9234bfc8a79491117545863059160a617229c0189232a55b1f34433517d915e05ac8b391a522f937366e69318a39f3c1c9d55063915a10ac8315237a96a424aa43cfeb250943ae61b943318693ede8b48862a06340c445955258ff60f344615101a1aa40b274cc731107e218aa6fc8b31d66) (ReplayFast.packedGroup 6 0x182c7b290cd0ff6535c4538f3b202e4b9445888b3223a22eca2a8fd3100e20244378fcd10ca4b843e38e8329fe3f3c4528dad08a6417c7b08ee700fa04f4780901920f546e67669450a9a33d141b6512da9ae229c07c912c9d3f3a7c628549382a23ba282dd05b122641caa44cb0f257d54ce4558023025a4192896cd1d29ae28cc4538adf11563cec896942926b654cc66d83d1223a0f241e683c3124222d45ee90ad117630d46a588c31a7623143058fb50ff65224954945516fe3e1c403880929265344891835d1ff23d5468992691cfa4a9c45284531fde4cb488a883f10ca4b8474f8ea318d231445268e6515d64b249608a671f2e3cdc5688ae7160a3eb49b491fd1f2a479c7cf8fab29b62ddc8a2905123be47148dc88ad161e499ca8e8fa7258650347dc917720862dcc5b7901123ee476c8ee91ef23da45d4786952127e2368c95b930ca9a322aca6b88c3118a22d43058f3b223a22ec85687fb28aa2024a4988071fa634ec6a58fb525523e1c45394d1225e4cbc7f5836d1dc63fe47aa907b248e3fbc016808500fa020441f911f10ca3c7c7518db3271622cc818952711594e2e462883f25c222f44328e9d25464e2c86281cd0086508c93090b726fa43ba771d4d7115623144049493100e22d430590ad17ba3b8c45992e50c5654ac456532f8ff644544308e83265d524e79d94929dc72b7c455935b1cca2bac96494d71e76447445d87a7118a201c9338b031f5a4da44539429146651dc79b8ad115ce3caca6d8b77228a2dfc82891df238a2bfc9a991fd29a220247e987fb0c1630d466d8a671f2a479c9618fa91f722dcc80891db23da548495b8ee327164cbc2368e83115a22948029333298e22f29c5c8c52546229c780883f224e2194970802d27f23a7445e90c5245651d405880b3284640648778f1f219e36b46d990b29dc722ac9ad94d71466229ca14935323fa299c7ca91e71e76447445d87a70ff653448978c3515be07344568b0f1dc62d8c9309333271645dc7318e5f16da43145d392f323ea3cc48e191ef2a1245d478687d327e2368c45e8c69286630aca638f8d18862294630846d236e4cb478094b3224e3074a4c8683247154ce1e488ab1e7654cca969123063a230c7e287fb212a182c9ed5533a15a226c1e788c2aa5b54b4a99860b27b554ce1e688c2aa633e9c7dc9528aa5b54b41e188c4aa5f4dc419e833921a954b64558f3b079a230c7e287fb2012535c45394d1225e20249e0846d114a0ba48d0552b91662104a938d9728b6166440193deaa532db4a59512d916222aca44d4d71e760f4488e83cd078622d485688bb1186231430187fb1f0b202ca2a4df98d121a0491c4e31918a43bc93c883f102e3b9aa86d50d1c61453645580272299541e45892652a0e203ca8654ff914e009ca7f9230a547229c0118083246136269cd8d8927c94cbe4048ee729a244ba9c5c7fb24c2170c9c5512f88a6466c8a788a49b5b438c8a39260a1634f8c46380b72161366645588bb1b1e00c40fb8d98a8470d5c1ac93e2a9a322ac714893f29a14e2e3fd87a30f4e4e2c9e38fcc9dc722b43d19339278e3b5c43393f91dc6508c8624d8f917600c48a853c1a026546477354f3942e28649ff94f3278153c67ca94f0a98705bca6154b7a96e22aa856c8b5113a224446183bf11894d968bb92f2a96f435482354f1a3e6479ca7892f2a5173e5c7cc8a67285647f2718cee71ff638c49455493a92640bc78091269d833e94a5350899f2a479aa6bc3d129ae3cec22e844d08c6115c4a283cd0786231446188b5112e3ed495483c9118622d444b932d1a76229445e804718d2352c3fd8f871bb63b9c41f911510ca3fac9fc87311d46336c84488bb186a4c9438b93211a3a42549298ec111562b7c13091231162423485490e526b654541039437254e52dc9b29081215a0db46c780fd1b0238246d6912f265d52de52688b5112e1fec43293f9115a1c5c7f587fb116a225c5ee8a671bbe3fb4a5b936b25463d5c2d08efb11662e9c1b68b0f039a43147048b6324c203e47748e63146237e47c28c1b2911422645e8047057a4222a93c5e30b864f1c9ef5365916a4d9415e9080aa3320fc4325515942e52d450c52e5916a22448194f75840e487a80fd2c31e1a45dc6d192f3185647cc80f514d9156400c8118ded02764532909cec924e54fde9fb8da29d6347dc9765343918a223c9e754d78792535a6c9cf0d22ea47cc6c9528d9b463c348f891f716da3ee45878fa6a90743bc93c884b2905364e9f88da3185e30ac959901f98924c4e7878c4522aa4fb663093eca86b2b9c7cb8f3715a140fe45d94331a3a40fc9538c2b1cce50d498953ed9e824b32784ca4b270a3c249f65313a6263b9a993cddb264d51668fd917ea64f4c9c7734d75907e35d2a59cd1d23ee47c47868da3184a30fc62e8f6d259a3ecca5392a7220a3dfc68a8d1319be3abc8b7936b19ba4b0c8b9917722fe4bcc6d891f325e952f6a5e9140a57f470c95f9331a2ea4fc29bacaf726ea2bd2885c8bb186a454c8854ebf8e221b043b95435917630d4a5c9434a17f009c85f5385949a4e14525510b9886442a7f6c8b5113a377c7dd52af82aa4aba7fbcfa71f71455e8fe8f94a24b224442092e0a9af0f44a6b4f739186222c7b954d7928a118c22694d71169444657b911115e9)) (q (ReplayFast.packedGroup 6 0x16e468e937f118622747da8d4b1a7603e41e189212666378446292a9244635ec0228f87254e3e14a0882e920f6491c0a1808106da444c6b84f859186181c7c2541199b63cec45380f925464d6c7328aeb259247349b48b7516064124a6d8b7123c22e9c8ea91ed2a4228cca1488b328ee3cdc5688ae715fe3e9c7dc8b6d23c6470c8ba93f128663e6c8ef91c5256e05ac08a88a516fe47dc8f88f0d1b4630ac6218c612822299c84d8dbd1e6602f40589019199a333c84e93bf05b2050c0ef90b306da444e6fb8e0923695046284844f08ce2194996883f259a50449dc5067822e46d486a83811ec143a6455912d115e406c08a83c91e76508c87491671ede05ac08b88ad0fa622f47f590810b724dfc453933b1186227407c83c312424ccc4628de11af618ac420804510ca142484d80bd016206d484e814306da419c7a29035222642ca874d12d115e22b41e487d3117a1f448408599114e230c44e8f3b01f20f0c99988c50c5621048c1927d10ca13d48748e832286426c98d876d01823e9680c8f1ea037420445685992846229c89688af253605ac9d583c31189420689688af11563cec45688c3210240f483588bd201a507c452901b114e38a47c080f9114e0af47ef501b95be22aca11935b1e7644b4840900d22ce22cc5d28b651f36399457592c9115e2c3c8e6936916ea475c456933b11861fdc81e81171f822c0c82494db16e247848ea91d91e923a1c44e87cd07a221445ee901b23da2dfca909011238645d49f88c2f256636a47d2528ba5824a2a7d2d12d115e22ac8358c69117a22cc45d8c3528663e947fd93ab078623127d2cf8d1a3a22cc455912d0792230c44e8fb51a9634ec4578f0529c246d461494031886317c62d8f3d1f4a529c1e188c5285a18ac4039183279e4cb466d9194a10322b445388ab225a0f24a1188af210222f483587d325360f0c0b588c52a0622ca77ac1611de94f667149241116605ac89a93d902ae4faa6f0c8a7244e039c8548de11ede081401394aca10322b44538f3b115644b41e49423115e230c44e8da901f20f0c1e88921266622ec95190811166459c0b58f691c5204544528f6f1fbe49047c088af1e7622cc0b58f69022e229c07c92a31fd61f343e887d32152488c0228d9b213602f4058909d028605041b690671c1242c41a891b49b373cec28480d510ca45a46cd5081918a230c44e933301f23cec315884126e64a044329081213651d43b880452a021e8c4038ecd24da41e474e905d1fde3abc1779183262a06f40da816102523bd29d5d21721c6365aa11d4231162230c1e4889d07860f4446293011bbe22b28aed0e31189508e46188b10c0e508c1e8915ca847230c4588607113a44b445788ab28460f0c6d488c51f0a22eaa11c8c307922274a1188b103e244b445781cd1166445c27e8607114e18a49f088ad0b6e3a1c9d5880b1c5e4a7c96c85431ea214fc1e18e4728f53d4645881cd116618a44618607101638bc42087f71d0e13f444e88a727c222b44558f3b0a523f147f08f512a0e222471481151d8a22947fd93d324fe3b549d9928527f21dbc79892291f2203046c453ab87862312a83c8c30fee3a1c45888b30c524dfc303889d1ca2485ca6f9507275649d48918ec91ffe203ca864f91917622c40e688b30c5222b44618607113a3e4490e9285227a15f4a8d521d91763a1c458860707de10841f5921d243244fc40e9386a847229c46188b10c0e227489688af1156508c405862f27c238c4929945520ba4672718c8c31162181c44e94230c5e202c717912d115e3cec7438f49115a485c2db914b1c62229c9f083d1251213f4722853f253e4b4c2a04e31918622c43039423101618bc89688af1e7622ac4538f49242e4994806941f114a40f471488ad0fee3a1c44e93e11c5e3f147f08f511d964cbc1e18e311ffa4624428883f250a3b9c2838eff2815508e1e188c4aa37230c99c951aa75322f43e993a8aa4f313c7334dc7914e22ac190803120514d969b29312a563229c867862b235e4ac46dd8085027253bc6e39232a7174ce4936511f91762e947328aeb259222cca738b031f5a4da45ba905123aa47b4a9092c11f2e3cdc5688ae715fe3eaca6d8b712022470c8ba93f128663e6c82991c5186a4adc9af8f0d1b4630ac9898c4323e631849798f4122ee4b0c8f38f9523fa293452584dd09ae442a771c8b30f461e9c420945aa65f22cc42087f728b54e6e45388ab064200c49cd819d20c9535e31788c30c0e4a648068e7f27c23f129b9c4fd2501505645392472462417409c9414a22f181c88b512da25a4dcca6b5157a2ae479a9b9c8a1118622349b9512f916a182c7dd5365a6ca47ca986d2cd28223b9a841c8b50c163d92a79ca1714320224a7953e1a89603dc94454d78792535c45380f927c136b645d921b1b5a493284bd2c11f2e3cdc5688ae715fe3e7c57b91e70c363e5452691fc9f231cc47c853e1879a230c9f0912d212e1f344565097879a230c3fd912d11564454a6b8f3b212e447445d509791861feca6b909721063fbc22991a1114936b649b94eb243d53fea3892a6a19b4a9c856cc35117628cc4538adf115650a49ad9470a25b535c45380f9079244b29f2c8a7273601f49f2512da25a243c45588ad215a0da40b2816106ca0f3486683c31189433645a937f1186) (ReplayFast.packedGroup 6 0x397c9e350ff9e62140487f4e4f918622d445388af0ff6182c455922d25c63f3c4528e4f1d8d483645588a700ce04540139047241a4a6aa98cb0f115a3e7ca985307916607448678ee5260e46ba6bec8a700ca011c6be80e720f602cc05e9018a70b22b4941893b250d4c5e2429316a6e74904738ce61215d4b8e45785630ff648b296cc3c31189393e82e91a0a8ff230c382947ea03f22cc5d2937523e2407a792c83d10c553c68fe94f0a54334749534f3fa2d20ea4433529fa0e20db2a93c85107863ff2879d2a7281a4caaa6ec8c31dce537487953659f2a3c348f38da3258630ac9b25239a36248e287cc891111643e26ebcc671bae549a7a1c1cd1e85536679e8fb3284e316a6d8d10523ca3e246208c5d1eda36c4a53917f29b1460e3fb934a9e13518c784512da25a0f4445a5423917a31a4a0c8e669d072b248e78ac6a25b0f3489650e990822e9a896c3c9225a22bc87488ad039a22cc74194229d0f3e5c79b4e839186183c44e81f11ea642d41e188c4a84744b445790e903e222ac1e49423118622747da8d4b1a762b7c1e192a91f0e36a479d88af039a22b47418e871166231431588412306229ca14935b113a4a7c4108f3f1ffa22949508115004e11cc07c8e51224e3c949d193ab1c9e3c0406084f51c4a138294fcf3b115e07344568e830fee3a1c45988c50c5621048c188a7113a3fa485a93e10b6e13f494f847925b24b8c2a18e711e8e450c7f08e470a7d39c62dc85b70b6a22ec46288b30c56210444e87c70b3249f49d58e431ca214fc0888117279e1c3c7f0881d100e20248778ee71e8a3c043f691270d7e39c4a4c921a9e7f2f745d28b65161e399457588ad1166539c581904929b62dc4519928b1e6e2b445738aff1f4e3ee45b691e3238645d49f892c9239a4da45ba91e123aa47b4a9088bb286630d4462862b1082460c7418e87265a1fdc7cd91d7238a30bc95988a7113a181c4108b7f279e41e47fe935f19b64c6c78680f91b4630ac6218c611e823cfc9b98f4722c6142474e8f1f14ce3b9c147829529724e148ab9528a6e7347461a8bdd174a2d945878e6515d622b445994e716064124a6d8b7114664a2c79b8ad115ce2bfc7d38fb916da478c8e1917527e24d7c7868da31856310c45380f90c5621048c18e872636336c99687f7113a22bc3e988bd057a3c7c1478295270a47f49b985b50b6e166493e93ab09ea39445338117223e50e29b9cbdd16ca3e6c7328aeb25922c3c8e6936916ea475c8e288ad29ce2c0c82494db16e247848ea91ed2a42478c8e1917527e230bc95988bb286631847a088a701f2336c61a93732502299c94f8e471f2a4b648f38543296614fca708e2d28a13cfe45685b90f9a1f6c79f4e83916623143158841230622749ef912510ca1f449fc8e830a12450c74e929f1fc211ec9778746a1031f1c42893d2a6770dac1b3914ea49b493449b921aa83f4ef4733532591560c8499250e99e7644b41e49423115e230c44e90e90c1e507c4568f530786231499d8f4921c60f44944533b918a230c4578f530c1e22ac79d933b113a376c84088b302d63da408a8117114a112c22f915f264e20fc45e92ad10ce219412e8feb07a23a747ab832106da4c049448f45219e43dc7f98fd3226a3b4e9bc8e0721a942061e890b49d3f3fac3e9937111794c96a979064a83f230c874860f284644b445788ab1e764cec1e48adf26b6399457592c9113a3ed46a58d3b16ca3e6c45d8c350e2e22b4a0f88b3174e4d4c8b3816b25e240347b48b0f212a3b1c9928115022e47343d3936b1a3a22949ae936916061154225845f16ea412453391d729b63e5c5b88f3723c22b448ea8ae723b22bfc7d38fb916da478c8e18f132a424adc1e188c52552376c7c2932d264e3e1c9e08ee716fe0f4463492a719b620fc5ee92bf1d3e2192a0fc8c321d20f244568f530c1e22741e188c507a242d2874c8ab225a22bc6d4912d115e22aca118f3b21d24034a0f88a522ce22cc4618f490fee528474388ad210216dc2dc889d11760f0c46288410c5640c49d5918328b63b3476984f51c4a4a7c3d188071fc23aa47258e6908f23fbc715840d25be2484a0e86c9243543a689688af115636a4874541b8f4e506a750c8ab06c237bc19c912aa1d330d445d912d16ca2b7c455942326b6399457592c9114e50a451992c111860f2444e8f3b21d221842848a671f2e3cdc5688ae7160a3eb49b48b7510ce3a8474193f9115a42042dc8d1d115e4cec7da8d4b1a763e6c07c83c307a2504c91588c525522f74a81883d1f0a3e1c4598ba716fe4d4c0b58f2b017a475c82893fb23fa3da458794db213a47148f68f951c52045408b8b71293254848f39285114a4d7480892b71f3e4a9c8e18fa722ea3ee49f88b6d286647dc8f88f0d1b4630ac6218c611e824e2c32a865b07d231a47e091bd1e7a3e248f29105187e36c462e8f6d22fe529c8e8538b918638cc91c8fef1dce3984404938aa1d344b445788ab1b5222b41e483d117ba44b45b28adf1156508c9ad8e6515d64b248408b0f239a4da45ba8f9b0b322bdc581904929b62dc48f091df238a30d48748ba723aa47b4a9092b70fa631a445d8a33114e50a445994771e6e2b445738aff1f4e3ee45b691e3238645d49f894331f1a22bc80d81151e76459c7b7816b2676045c9ae88bd1fd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b248e6936916ea41440e68ba523aa47b4a9088ad1166539c581904929b62dc480891c322ea4fc46178a33114e50a49458f3715a22b9c9af8f0d1b4630ac6248f9b23be471495980671fa23d1c2818a670fee1fe44208d4b1f6a4a1c7c08f19263e16142bd85871e6238b4995922919b60f0c88e92a91e3a30d47c38d1d18864a9c63094d9223e3d04a31cccd265a0b7ca319347234246f46d852298a064fe4453806724523c143fb87f9201a07344598841116222ac39c876f0ed622f4444914323461f6c4998ecf07760edc1da921b1ca2424c7b09389236a020409b929306da3604974521b915605f46e3921b242236b27e8c8ad07620eb4a338fd1114a38a4a248f80aa4722d4453912f00ce230c6be92d92a463d9c7b283c921c63d24433886f2012515482e88bb223622aa897c8c3114e4b6445a88ad225a22bc80a912f2106182c6c688b12896433c31588b325c61fec72788ab114a497c91693f31d6e3acc78380272342431c8a38e291b92547482e90df260e0ebc1d68f551ec2370489193489afb0f346be88b5115a230c30783c91fd935f61e68d7c9de301147785015916a180c80a4d7d9afa03e44534d7d918622b43e988bd0fa21f1c45a88a71fd64b648968e4f00ce35f47f48607115622c495183c9279e483445293d91e8605ac806929b1c52248415e911d1bc23f7c45d8f6f008a010c92090af24463984a8e93391e0a50548da80811c12055c11693e3216e077c77a53d9a25a22b496c87c71c9e230c45a8fe91afa181c45893cf241a22947f587d10fa60f249ec92811a962f745b28b0f15be22ac9ad8e6515d64b248e6936916ea3e6c5bf905123be4714453942900ce34ec63488bd14663ed44598ba51082539c94591d516063cdc8f6904915a25484a6d8ae716e24d7c8088f0d2386368c8ba93f1185e30ac9598c491f1a3f1c66d82bd078644747ef92a9117630d4a288f8718863b34630901325363d247148865278a42bc74e93471fdd3f1e4598841114a229c03388c3115a1f4c45e87d10a7a14cc7e2852921363f1c7a4886527f250243b593c328a22224762926c9f8f22cc42088a700ce230c3e8921727564e8ca2d8fc70b36167406084d9100e4f9445d93c5215e1fe47738fe10ce6222492a87e31c32525a9e7c8ad0fa622f415e8bdd1afa2d9458788c3116a3fa456f8607116222ac9ad8e6515d64b248e6936916ea3e6c5bf905123be471489688ad25b21f1c72781cd174a47548f695211166539c581904929b62dc480891c322ea4fc461792b30fa631a451988a728524a2c79b8ad115ce4d7c7868da3185631247c688411fd61f441e493d92502352c0338d3b117a3ed49e78cdb12420f0c88e92a9117630d47c38c4318c2404c958900d030a21942819231114a3dbc8ff94511d9a4f1474e94571fde517c9a3945ca46322ac95188a7004e48c47c99046a5630f246a58d3b1f6a4aa47c38bdd1afa2d9458788c3116a3fa456f8607116222ac9ad8e6515d64b248e6936916ea3e6c5bf905123be47145d291d523da548445688b329ce2c0c82494db16e240448e1917527e230bc9598a33114e50a49458f3715a22b9c9af8f0d1b464b644208feb0fa21f4c3e6912d0f8e393c9ec806718d23474a4d9245022e04549589437114a4a9c75288651fca514476693c51d3a3fba7f2c8a51166210446187d3117a3fac798859d267a47fc935927d09be0304a758fe51fde52649e2932322f13a966178c2b1892310c6308f8d0ff220849968ffd259a399c61f8c51184a3a94a5d5013914e019c88e8c3511761f341e188b3108234743e8912d242e4eac0b793a328b6166c2ce857d29c23b349958c251d524a9c61f92cd199a4eb416f87631dfa46847739347215d4f3e6be88c3116a3fa430388b1115644b445692d90f8e393c0e688b3114e21047f587d10fa60f249ec928100ce4a8c2998fc5279e404c80688650e6e1dac8a183bb076e36a47b09093117604a47c988a51ede482ca2893c5a78a230a905c081117a3cc499e8ef1241642827c9c081025222f40238ef1245242847c980b925d1404e46188a7225a1f1c7278067116a22ac7e292810a66073445988410c0e22c43e988bd0f9a1f447f5949b248a4ac480b88650e6e1dac809914310120eec1db8da924da4e247b0909311764ce43d18137010215f4a8090fd24fa48a405d92e8a02f1fe44109526a56304544598841225a517c9a3859d215e36a445d55279fc2549a9e7c8b5115a4b647f587d10fa644b43e38e4f1afa3fa4461860707924f64453806711563f1445881cd1166210490b817d2756371ca2d859b0b3a22ec40387a324da1fe46e190af268e0f0c9e74dc391560ba47e553d9916222ac45380671186433c31590e3116607347a1920d25363d249ec93f91b8621948b492b0a7b338a445288b3039a229c03388ad225a3f7c92093d91242447445d8f6f215e488c7308e0d27d74faca8e4fe99afa229c89688ad25b21f1c727806711861f4c45e88b51fd23d947dd92e5202e433c87188b311624a6c7148f4920be021403e940521fe49044558115223a22eca2a90af100e39849e34d7d914e44b445692d90f8e393c03388c30fa622f445a912f0ff6182c8418fe925ca405c86790e3116622c482f808500fa501487f88ab223a35f445d88a528aa158c40385ef2482) (ReplayFast.packedGroup 6 0x368c8f691752a424fc495b94331856310c6308f411ca24a2441090791ffa392c90b94a1290a044408b81151e8a4d7495392c506da3fac7a38e9d1c264c36996930ca58b22d445690f92a4616e468e83cd1a760f246a58fb507864aa47c388ab0222045c9ae92a71afa22cc42088a728524d6c6d4806701f224845198adf0b6e16d45ee8b0f062a0d840a191b520f642746e4829505be36fc666911f14ce036496287d3226d392e45a88ad21f2548c1e48d7d1166210431588bb1a960f3469d88a701f20f0c45585b70b6a3ed48968d972062165c2cc85831c96405c8858ccd265a0b7c9a391a1215d39465ee8b651f362dfc45388af11623d0c5d29053238a30d458788ad116a43e4a918adf11564d6c7328aeb259247349b48b7520a247548f69521256e22ec45994e716064124a6d8b712022470c8ba93f1286628cca14928b1e6e2b44573935f1e1a368c6158c4318c23d046be862b1ef6210403385b91a3a16dc2da912d28ae485ca428111022e04549ae92a71ca2165c2c1857d230e42bc7238e41265a442a728cb0f115a49f4a2f84ef265a3942a2bc6471166210431588c3115643e4896945b1b2e40c476693210b2e3aa48cf94571fde468492155279afa22d487c95270c5e48049448607079a230a833c33906d9480690083cd1185480690088ad116a43e4a918d7d2a4e512c32390672892229c4578067115614cc317900d26fe44b440587f90fee3f14764914f114a43ec9c081cd20764a647148117242e4d1493291cf20ca00c445d93a9213602f474c8397248e3f6c79c4e99914e22b487c93211cba3a6479c82e9248d39762d193c71cba42ba87dd067115e22b445a90f92a464dfc45386472a4e35f4405944b1156019c7e28ec9229e229429494490fee1fe4900862f201a44b41dd83b9077e49bc87d9217290a3efc71481cd116621042e68fe111123b1484093d31ff63a647a391830fbe49f4773876f1e62108499e9069018236242478e1b11761a0c92a50fb8c8e512c45688ab115e019c7e2880b24de4dfc764914f114a1fdc29985290c5e40342dc90fb268a49940e68e1d1d96535c81d8e29022e473c8328023005a00c445d93a9213602dc05881b71dea231c77b825b20d243f47eb8421290d480645688b521f2548c6be95272896191c8339449114e48041e688c2a40335f480688af1e8622cc4208067116a43e4a9188ab0c8e512c317937f10161fe43fb8fc51d92453c45292012686422c2e6945f2302462430052018fee1fe46be880b1166210445a862f115a43e4a9188ab201a22bc7bd86470a520efc93790fb242e17cc2e694851fc2044408b88891d8a42049e98e9923063c1c3ef8ee708423ba486a906924aa19fc90050fb916621049978d971d8a166487d876b1e8d512645388af00ce22ac317900d26fe43e489683c7077a075c46194d728ce40ec4058fc5242e2294714811724de3b24a248ebb27364d1493291cf20ca5264018923b28da22ec72e94951ffa3b6c99c539b915e229c03392171e864e6c77188baa0cf1fec1e688c2aa4f549c1e688c2a02f4aa47c388ad0b7234749bf942d254e4534a12932aaa4f549c45688b521f2548c45588b1114e40346be901720ce1fec7a188b30c564a24410926b1b5222ea935c8a7201a22c47a188b300ce43e49358e691e8d384e720945f0b2e42ba734c8a7201a3d0c45988410fee1fe431590f907861db48a1526ba01a22ac87c912d077a075ca33903b294238a442a88a5116618ac2db926b1ffa165c2c187570eaa42bc73492dd1c2651f47f05067a02e22ac8338da91175419e453900d202e22c4a928f43116622d445690f92a4622ac033944b1f8a191c32095271afa0f247a387f90fee3dec42087390ed622f48a183bb076e0efc990932f1ff6460c90b927d1e624cf4a4290671ec2424c9c48d9101760ce49749130a02f1fec4575527aa4e0f344615527915a43e4a9185a30b32168445388b5115622c48068d7d225a1fec42888af1e86019c45993ab0c565214935945f022a549c80b93e0aa4f1fe445890f92a4e201c40493c71dce398c78090af27ca22ea6bec3c311894ede9db88a49ca3299c88f5435a86a4afa897c1cd22054ffe9ff912f1dcd537e3fb8e8329aa045ca6f92171ca144be50b8491143153dea4e88a4a3f722ac0189324a1f30f1487c88c4aa470f34a9188c2a5cf22c489a91af1c0a4b9aa91c8b52a46183c45683c91fd93db67879155188a317462b8f6d23f6529c8bf94f6aa470f3445380f9116a230ca918607116222ac30588a7225e019c6be92d91fa24a1c9ca94131f0238a481e929b27be402a9cacf4710c24e5445952879afa229c8978067115a22d4a9188c30c1622ac7e88d4b17ba2d945878adf0c0e22c49ad8e6515d64b248e6936916ea3e6c5bf905123be4714a148d3b14664b647da81cd11662e94420950329ce3d1c315928b23aa40343fc87f7105620844138b0325023cdc8f690490a062b44a9094db14ce2b9c5b8935f20223c348e18da322ea4fc46178c2b256631249438e2929364d3c90b93ab27464cac99794df1c86371c45d8c3529c2310c6128c6129b230fc7a08dc319b60f0c9548f1d1f0e347495394632599370e0e688b30c56210429e876f0ed6370c70b8889114a0fb4843528796fe2d945878adf116222ac9ad8e6515d6)) (q (ReplayFast.packedGroup 6 0x3fac3e98f5d279222f271dc8ab0b7222ec190937f24ea04a4939802f21da4bf487c88c30c1e376c2f78e3b1ee63b9c45e91151d4254bc2d191192a2607ec6bd8d729b6743e499988b3039a22c478f93b51b6601e40319319235d36ce09481cd21f2376c896912f0bde38ec7b98ee7117a20fca9788651b661cd484d90c501624f8a74fc3211166073487188b1219e43e489681171fe63a7c1b688671e7e4b9c41f91351dfa3b9c7029367236a42642408dfe9fe7045c08890e31162433c7f9913526aa3b4a86ccddb11861c4c86c8ff52442424c43784811c454fce45688b521f2548c45585b9225a549c98888c31afa0f246ef93010c1e4a2486788b11f7a438c9c888bb064242d445981cd26fe4fcc8a792ff00622294714811720ca4354945900712420a6c99980f905de49ec0578fdf1b2a36bc0d090b31de222f497087d322d245649425007915622ec19088b1200e436445e9093067202640429370a72322c445588c30c1e4dfc38b94551b4a3f4c8499391245e43b42099196a723453c04388a5082612f27dec8c311564dfc4578fbd245a229471485a11f9a21bca2a9391213d4c46a938d7d115a43e4a919311079a22d4458862f114e22ac87c912d118639fc7c286071016417445d93e1213e446c457922d24be36342d0855b0b7e0f2443091152a3a39ec7658ee71d1e49c2988c3cd114e4c4403388ad116a43e4a9188ab2a4e35f42dc937f225a230c1e4892101f236a499988bb1f0a4eac0e6816b1eaa3d0c897920d1bea3dbc71488a51fbe372488388bd1bee3fac19c941b284a4faa6fbc36d1bee38249115107839a229c07c806721f244b482a9107245602f484e4df786da38a445591b521aa463c6fb9073220e02046b84dc992420f2487c831506c2050c8da909d1b9236dc7a7905526f53d5646188a7115a22ac3059455100e3d548cf8fcb20f62294a4c85631fbe446491d85ef0cb641f27aac8c30c16515440388ad11564dfc7aa8da50f4e369c8a7951d0bde22947318fdf215d4eae46188a700ce43e489688b30c56540c89288411fd616842cc87c70fa221949d5927d28be3a8c27c8fef278a516c99494a524625212a2dc8b30c56540c42085a30fa24f1ca2d8e63215d3e367c68f41284e317aa0fc8bd18d2507a988c8a7115a22d487c95232a4e35f489683c9079a22bc45588c30c1648b46c6855b1b4e54748919310aa4f35f445a88ad21f2549c7a99301116222d4a9390db0c1e0f3446151e790a63ff286dc3cd17ba43e445695231afa549c45a85b921b63d4c85a8ba723ce2d945878adf11564d6c7328aeb259247349b48b7526022dfc82891d523da548480688b3039a459c031928921c65214088811726ba3e6c82991c51e8628c48d290cf1a3a4dfc7da88c31a761fe43fb95151f8251dc5818f3720922b44a6d8ae716e22bfc8088fa723863ee48ba8b6d27e247dc61791f125663c346d18c2b18923d6445d8c37188631847a083c907864eb46a592a91f0e4a9c99f8cdb259a30fc6129351282e45f299fc921116607348b38f5911760c848d28f43290a44b4389933f05d248849089367296a49ec6f490931ba245f27acc7171eb13d4e1e683c91ea6230a8f3c7fb079a230a7cbcb0f115a2b7c7328aeb259247349b492f11f2e3cdc5688ae7160a4124a6d8b7720a247548f6952115fe3e9c7dc8b732022470c8ba93f1185e311c452914520a6471495b91fd1f2a479c961917716de47dc8f88f0d1b4630ac9898c4323e631848218f41259a50348de8f83187e3bac1eb83dd184a41a460e867d18354a2e45980b702a64a4286dc8af0ff60f344615371917622cc45593711b1e36640fa8e071c16436c9475527a01a35f445688b521f2548c56f88ab0b7234745ee8b0f1f6a44b44538a332a4e336c1e683c9078603e44618d3b1a964aa43fc87f70ff63e1c4578b6500ce36a47cd88bb186a4a2c317860710164a24a6f81cd1e8643d4a33903b25322df47148117242e4d747418fc124ca452c9538e651e5a2bac8e68b0326d241245ba94db20a22dc48ef93fb202247148f69521256e39bc5d391c322ea4fc4a19908b107e4ffca3b8f3715a22b9c57f8fa71f722db48fb91f11e1a368c6158c4318c23d049868fdd1c72491c857828f05c643fa845c8a5115a422c7fe8ed11c9a39744314e6f908241e473791890c4d537e87c88b5115a548c6be928b0c5e16e4a9383cd1186181c944880b11560f243fd88af1b5230d445d88a700ce2d9469d8d4b1f6a0f0c9548f870fee1fe407c892119b628cc8068adf1a3a16dc2da937f17ba2c3c4598ba529be41e4a3d8e471b2e485c2e685cb290a4cb498d932b20e204549538ebd16fa515c1b68feb1e8e140c74e8a6727fe447aa2bc8ab02863b248cf907a9d7b210445694e7114e03e466d8a3315be16e42db85b526fe2c3c75e945706da3fac7a391630a063c7c53382951e1251c2a2bc8ab02863b248cf907a9b2f365c2ca9456a51722b445a90f92a4622aca9385b9079a230c1e487fb115e36a461a88bb16ca3e6c45380671a76352c7da83c325523e1c3fb87f901f2248466d8a33201a35f456f8d1d26fe2f74587912d11622dfc9ad94291e8639944598ba515d6539c31588412516414c9648b031ef63cdc8e291cd20922b449b494db15ce2dd45b8935f20a2404478691d52386) (ReplayFast.packedGroup 6 0x47548f68f9b23ae471461792b31f723e34a0b931329fa53c2a47d48f10ce3a0443150c9a19240ea73dc1cf1a9548be9f78a4aa13313cc84c922f1cf63a3ca5453dd9d824be47c5945919b6474c9ee91489fe718ac7f94dd78b721f349ea4fbfa60a4a048718fbea60b073c0ea9304a66b4cd4456524fa076491490b891121c640c4459924f250152be4548741295d455e9788e871f3a368c5ba8b0320922dc48f091d523da2b445738aff1fee2db48f191c32662399c9a091f123ee47d45bf8b7d22ee1814a1492c31466455a6dfcdb71b7e4eb41598dd6a7eb073c868507f915a41fc9fa54798e8251e289ac8a90e7e116491e504d91521cd48264f35914e14ac3028f34a2b73ab491f53cba79622ca870d0cf21c2231431790e30c564ed48ad908e9c2322f419c8e1121c9510e45288a927723b9ca21925ca88b2f747fb8b7325ce470c9988c2f2566507c9a091f123ee2db4a228b64a5cf40448f18b7f16da40545b253e38cb21c242339206a18b4eec92e509ba3265002924c8bb249248ec0fd949920ed46be08080f5118d394e98c8e5320d95356a6a88b126b622aaa03c89d1fda524492354c9a992501aa26ce0b289a3ba298cc8ad0fa610ac9414d73916645ec773884724f9544e15990e4a6134c44454889f26113dce9ab90f6a8e7161ca394fb9985e3ee29e4c8a50aba5092a85d50b11794fc680693f09c1f024484952919d123a5491050b9a17222ca8d3d37f0c16158c8d388a51f0a51544588807229a3c1c7e74e3ba93212b483d5367a6ce408a6d9cf8b281a4792a8ac8bb052609740fa9076a86350c49895483918a4c6ca414f75914a046c7ba5203879a230aa69d4d3115542ce04090b2a8674bc47438f9d15a22b9c58292c920922ddc82891fd21123e7c7fb8b732022476c8e18f13266250cc62f8f3d1856310c62d8ec11efe337c8a291df23b24adc95c8b6d1a3a4a9ca59916f2656538466e940d26d645cc8f5945922aa315a8a8c8bb005207e48a8512ba25622aa8d3c8ab1c52158c8d39202a25f22f463493bd1ed945768ae92889e7f050c83d50d9a1b2229a999d49921394c0e86781ef1ec9520691d948126053ede1d48fb69d3f22f49de8c691fee2dcc80891db23da4adc5b691f7238651a499893412866507c6158c5f1e2a3cf4a17d177285d4366910894121313cde2998772a49b493445d54db8b9217ba9b4c8a7006241ea9f8d3f907662182882cdd929893c3e9788e8715a22b9c8e38ff716da45b48bb91f523e24d0497991f322aa3e74582904916e240448e1933118563c3c6228c5d25922dd482891d523da3e6c82991c5185e4acc6238f8d22224412a53c8c520820e6c98994a6aa43227c95654a79a9652f27c2c8971f095006a0088a6a20b50dc8f28f8b254d50f62b4943c9bbf22d444e8ddf0c1e42d28e6c8c5113a1fe441093fd1f59518645994b929c251847734fb58ff21cf480254c3914e22bc45894c3213a04e498e54bda97a3ed2a16d42d1f6945068a08fb4a5534aa47da4fad908218ac7fe517f917a1d047f854a3907e2104a51542fa85e3db2a51d4a311653fb645a860f1fd93e268f28f89188231747c54fb5a1f23ed28e5cb0325913c865688f209f174be47c5549395ee2bd4a659492a22f445c45852bda1da48ba6f6d0d51bd940a62b4941aa35b46b44869028a98722c403e94c2a2ab3c3c8aa5447915e0444a2354bda97a23129d7cc2f185631246218c6126ba3e3497b92a7275e3be498652f7a6ba3ba46be92a6a7632bfc7cf94cb276242226dcc22d046e36e290ad2151ec93e2e7d88f8b19be474ca2c92f71f5d44b69ce88c706a244b28a4d14925793c6e78d91caa57b4af48e54f8b9e363e2a7d7cfaf22fd4b269648fac9e5b3cb48e64da3a5924732790cf2115d93e767908aea9ccb39945754f959f2a3e72825d04b1b4547a68f48da29f673ecc8824fb19f62529a789cf132a413c4678893f09f5b3eb49b451cda39a4da27d5cfab29b5412682494da9f333e6479b539591164e528a1d14311893a861b28ea09fe718bc7f94e979d2e230a736c2671cd9375648c8dd49ebb379c7ae5117a22e22d2881d103115d36366c688aea89b378ca2653f384ce1b1a7dec2670d91416e82d88b0a1db4dfc8765161a19e4582a4fd0f9293d4c263a09308a86350847855417917630dca0b9430a6a733349fe8ccea25b0d247744fb9988e50cc61b4fa99f523ee2a91cd4b1f0d4bae41f92ea9e7b3cf488251eda3da54829f6cc3f27d94c0645a8ddf26015086a1088a49afb500c733513b900e547270ac35d231d4b1e50b8a19258e12047734f5d915637ac7ae510fa21e385489d4f5d82223d72a93c22d046e42da988c3d12621447e56f88ab1466229c58788ad11622dfca14935b223d4c461e693112a4e35f445688b521f2548c45585b91a3a4dfc5ee8fb5225a230c69d860f1bb60f246a58ddf216a4c0494488b3174e22c45bf90cf0c664d4c9ad8fbd21c607349c888bb186e0c849f98a3121b2336c49083c325523e1c74f92fd21da22949179099254a1c3499985950b42158c2ae856915ee219c79f912f265620f443b908f00f24a9c66780d32a2a299c7cb5333915644b487c88c31bbe4e4445d85b9064222c49bf9273004a49d49998921116607343078db301e638ec89780cb01ae423c9488f3f1c1e))) (q (q (ReplayFast.packedGroup 6 0x455484e8d1518ba009c6d992a6a2df4d6c7328a33114e50a49608e8715a22b9c58292c916ea41448fe90891f3e3eac5b8901123b647b49618fa916da47dc8ee93311f7247c49a08c2b21d6318479e8f9b23be471495b917725e647cc989915518ba3b047bf8cdf22de33748b9945918ae4be49de91e5213a009ca0652eba6aa4c44454894f20aa22b295cc8ad26aa183c45382950ff24104147829b186a22ec48083cd1a764ae497583c311894bae9aa860b262222a43a0894f0fa6218c8b4860f0c0e22c480691ad114a108c3fb8d4b07a22f745b28adf11564d6c7328a651466229ca1492c11d0e2b445738b0525922dd47cd8b7f20a2477c8e294fd23fa42247cf8fab16e240448ed91ed256e336c45792eb1e8e20f44598ba702d6470c58793311fee3ee45b68f8d23ee51a49a08c2b21d6318483192451e764f5c9e486471dd63e04a7090d729663e1c1e192a8a1af4d3486b506387a22f749aa860716fe182c5b28adf115622c49ad8e65262229943078a33114e50a49608e8715a22b9c58292c916ea414445494fd23fa42247cf8fab16e240448ed91ed174e470c9988fb911662c3c7fb8b6d23ee51a49a08c2b21d631847cd91df238a4adc7c688af02d61f4c3a084230fee38a408b906b20c64a14323947320724214a5c90bb29664a3c7c381e325514ae69aa860f114e0a543fc90411a9622ac30388b126b64c445328a33285222a414794fd23fa422414d8c351176336c1e68d3b117a31a413092b9013e0f0c4628ee5201a4d5430588ab0c0e22c4a2387f907a22f745b28adf26b639949888a650c1e28cc453942925823a1c5688ae7160a4b245ba8f9b16fe41448ef91c51f3e3eac5b8901123b647b495b88a9115e4aa47c39399248a045c5878ff716da47dc8ee946926624d049d78dd71a393b969aa860f114e025c04f87f71042403414782951202182c98888a90c0e22c445588af129e3c0439a883f1dca530c431816f263a3fac3e681170282050c09c836d205a4d5c8678ea6a5734d5430788a7053622ec45e8c690c164c4445486071162240480691ad114a108c14a87f920821fdc41388211a9630d41e88bdd16ca2b7c455935b1cca2994519942925823a1c5688ae7160a4b245ba8f9b16fe41448ef91c5051e53f48fe90891f3e3eac5b8901123b647b495b92a519b622bc1e68d3b213a3c049de83c3118a4aa47c392b91dce4ee4a10916d1f522db48fb91dd266250cca739079209e4bcc8f793411cce3854a45932b25413856452855d276d50ce5b2935b262229949608e8715a22b9c8fe90891f3e3ea45b691f7117a4ef46348e65160a4b245ba8f9b20a2477c8e28fab16e240448ed91ed256e2e9c8f88b0f26824afc74f91bf28654ae69aa860f114e22f41e192a91f0e231461a83d117ba182c5b28adf1156181c458935b1cca4c445328a3328524b047438ad115ce2c149648b751f362dfc82891df238a3e7c7d58b712022476c8f692b718d24ef495c88a9235a229421188bb19b622bca5c8c2d188e317c70a8ba723862c3c9988ff718522db462194b30b721f348df93d51f023a7c823934d258604c4a0792669c2b30d41e88bdd26aa181c5bf860b16ca2b7c45588b126b639949888a650c1e28cc453942925823a1c5688ae7160a4b245ba90511f3e3eac5b8901123b647b445d94b9185a311c62f8f3d25523e1c4628f9b23be471495b92b919b622bc4a794e71f5a41e49618e911f5249345b687f323ee34748ee93311852310c62d8ec11efe337c78d92a7285a344c1af8e14a73323149aa87f90fee20841e88bdd0c162d9456f88ab0c0e22c49ad8e65262229943078a33114e50a49608e8715a22b9c58292c916ea3e6c5bf905123be47147cf8fab16e240448ed91ed256e22a4457894f242e438c0b588b3174a4e64818932f1082539c8bd91c31a265384a3292c3266230a468e8fa918864a9c5b68eb127d946b645388ab115e01ac0138115235a49129aac3cd1185452645380f5010248d2a54cdb72082507a747c20500da487a9f4c41127d14fb66168c25188e4fb29eec8b103c202048164f899cca4b047438ad115ce2c149648b7520a22bfc7d58b712022476c8f68ff716da47dc8ee93311f7230ac8758c611e7a3e6c8ef91c5256e3e34a108f8914963c2c8f2915518ba4f7281dc1df03c25062740c8bb186a4c32a64c8bb03ea363a875cc45188643ac61250f39b164222966cf6d1e294d4e0188c34a08341049a988c49b2747c46c950b98c5642e2a98cb0f25823a1c7908da316ea41448ea91ed15a22b9c582904916e240448e193311f7230ac6218c611f36414c8e292b71f1a34746129531187e422496690f31e455306048902ca6cb1cd4773548da62252329afc8b32856539c9af4df1915e18346f8535f974a4bc47438f9d23962c0c8248b7715a22b9c57f8ff716e647848ea91ed228a475c8e28b6d23c6470c9988c2f25663ee44588b7f28524d7c8fe9364a66f40341d593369f134b047438f9d160641245b8901123864cc45688ae715fe3fdc5b691f723e24d046158c431e5a2dd482891d523da3e6c82991c5185e4acc7dc8f8d2842132c5268f88a9c71124a715317a62e5302a39d473299153c69a99417a5823a1c7ce8b0320922dc480891c326622b445738aff1fee2db48fb91f1268230ac7968b7520a2) (ReplayFast.packedGroup 6 0x201c7e987f7201a4c44454889d2a1e229ca269523089e227480687fb0fee3f4c403880b26fe22cc988950f114e51344548423247a512c3258bdd1e1e0f246a5544d915622c445793c71dd63c1c41e8863039e4fd48b38117022237b486a809120b53c3e4058b7f0ff62d943fb880726d64c4453287f91152202494692f11d0e2b7c7ce91cb16ea414458188b111564d6c5688ae715fe3eac5b8901123b62e9c8e18f13201a2c3c7fb8b6d23ee47c47888fb9114e50a451991fd21124b0c8bb92f323d230ac8758c6123e6455462e8fb3115e208c2dc91ad0846403c66d8f9b23be476461792b31f1a34749bf8d3b0aba548ca0683df276e479491d88bb186e484419092ff1f1641941e18117285a4352a91cefb10162dfc3fd8b650fee201c9b5931114ca1fe44548809251a4bc47438adf1f3a472c5ba9051160622c4455935b15a22b9c57f8fab16e240448ed8ba723863c4c7cd91df23b240344598b0f1fee2db48fb91f11e2230bc9598fb91f1a22bc0b585b926fe208c69d88211fa6108c44e932d1dce3c0439a883f2a1e229c519942923fa4224961917725e647a461590eb18c2548c79d8f49248a073c0e48115022e352c6ba886317ba503445e8c691fd63cf4787928904c2433ca26938906d93c3e45888a7285228cc45588b3161e2e9c9ad8adf0b7234745bf8b6514ca22a4a25853327ca336c1e18c3525523c3c7c35523914e4c4445487351e022c3c56f88ab0b7216d42db8b7f11622d94457900d201e497491e8cdb0986133ca25864b235a42745ee8031117630d49e4915329660f0c42e95232551513645888a90846543c45790cf21c618ac9bc944d1bf63ba4703928f2726421492e944b1e764ee445592451e02537609c909c9e6f231445781171e8a4c44454937f06ba453c452923d08ce510444b8fe105da0ba41e683c9248e3f1488e907b1e6e22ec09c86c129ba1fdc736933b206a43dc87788b11fa64de2736c8c5112e202493c863d0c5e49bc4588e6d010e4952a6ec8c51fc2225ca8c94dd278218f4a555309915e4f5c08a90c8a187182c9aa533ba0723ab484254cba99622b29a5d34b115935f645e8c691af945b64538a33285245b2946ca4d2726292aa66c7f90e7e2182903c7f90e7e21929f3c70927cd545e9aa860f0c1622bc9ef88ab1f96229498888a9114e181c45884c909a2426ca8b82b3280242748c980311dfe22ec8bd8fef0cb21fe4903509ba7be4d5430593111152183c4538607116222bc4a788c5274a1fe48e6917b05de3bfc159909aa7bf0f2495c543d8fa61fdc3d3943ca3674f2477552eba48a24547b452b9a5720f0c46252b987a22f749aa860716fe253c3058b6515be183c453931111520f3469d8cdb115622c49ad8a65146650a4147829529fa47f484492c11d0e2b445738f9f1cca2c147d58b7120224b245ba905123b647b414d8c351f36477c8e292b725724bac95288bb0f4e49b440491b31a3a22b4a8c8d4b20aa1f449ef8867299a2e9c43588711dce470c68a92a91df24cc47c39019254e4a34a5451b3a5724bac9aa860b115e183c453829b117622b48d9933b11494bae97583c311894bae95c92eb26aa183c453829b11761ea495283cd19b64c44454894f21860f0ca8c93090e7e46fc7735309a17a22b2a8cc7352a3146fe9aa860f114e0a548208d4b0c160f3469d92a91f0e0a6c45d894f254a4f148df930918d222f461a83d117ba2d9456f88ab0c0e22c49ad8e6526222994519942925823a1c5688ae7160a4b245ba8f9b16fe41448ef91c511520a3ca7e91fd21123e7c7d58b712022476c8f692b71df240649de926725863ea45b691f723ba4cc47dc8c5f1e7a44944208ba723e24d0461594a91e2a3db48f992f3161e45da892d355129e4ab445652eba572352c9aa860f114e0a6c61a83d117ba182c5b28adf1156181c458935b1cca4c445328a3328524b047438ad115ce2c149648b751f362dfc82891df238a22a4147829529fa47f48448f9f1f562dc480891db23da4adc45d8901254a336c45783cd1a76253c68e83c3118a4aa49e28f8725d622cc5d293a5224a2104315937523861cfc39a88bd18d24b0c99890411f522db48fb901f254e4cac587916ea03f2e948f89341185643ac617901f27da518458852eba6aa182c98888a9118a352c45783cd1a764aa47c392eb0e8222f4130860f114e0a5439f904118d21cd49fc83d117ba181c5bf8b6515be22ac458935b1cca2994519942925823a1c5688ae7160a0a3ca7e91fd21123e7c7d58b7120220a6c45d894f254a4f1493392c31f522db48fb91dd266230d49648b751f3641448ef91c523b647b495b8901115a2c3ca8e946922de3bec9a08ba7275e21043158ffb1bca045c6f78de320464a0427f84ed205639543134de3915e045c6f188b102d64c440168027013e025c88190c9036237cc8498d7b21523dc494e92cb07114bae9aa860f114e0a6c61a83d117ba182c5b28adf1156181c458935b1cca4c445328a3328524b047438ad115ce2c149648b751f362dfc82891df238a22a4147829529fa47f48448f9f1f562dc480891db23da4adc45d894f254a22bc1e693c524ce4b0c7d48b6d23ee47749988fb91f1a24044328ed7274a3bac5d391f1268230ac8758c6125d622f46348f3d161e45dc8b792f3199a333c8f982cf10e6)) (q (ReplayFast.packedGroup 6 0x5472814d31111524dfc457914f114a108c1e6920327ea231432386490c82512c1e4892124f64fe43a087350e7e0bbc45e92dd22fe214c42b9029236545fe4628e8d1fb23ff296ed31111522294211852527ea2314a25931b059e1d9416b93fd23264b749128e3b29d63f52746c8a508462314a2a8e8d10ce201c77394259c2a4f1a8d9c83d10a6215ca2a8807236549ee45488a50846149446286470c9216d492e927b10c62184a669425107a1fdc97c88bd22fe448438086bd1c4e4c849f48e571dd549ee45288c50c8e192432085b50b6e16e49bf8feb0b421f441b690af1c7a3ebc93d883f10a2515440493e71dcd49ee46288651fb244327d7d0710fd246c2a12c8a508462314323864910c62184a66883d107e1fdc9a2870126424e0ca128eeaa7eb22ac45d832127ea229414d8f4d117a3ebc1e688c29f5f4c4445488ab06424dfc8a788af0792415a9fad3f50a664c4445453f5a6fe22ac45d80310b720c849fa90651f5e045c46286490c82512c988829b04ca22a493d852b08460f241e68e0120f648d446191b51e7605fc0c1807100c2374c8c98e0306da0d2c7d18e07277622f415982ef273e3774877884124a14eee4548fb50e821f4c92e8f472775380e4548feb1c06381419c94cd117a44dc3a0884121894fd6901864727e93ebe45d937f25fd4fd6457931125c6119445453458a66098427684e909d6192c9888a6517ba14ac51988a719b6191c32486410a4a22ac9bf928d22f63b9c4598ba71c6e38f42638e3f268a22ec14d8321249238a497f5345a84222942da85b726fe385485791531c52158c2d085690b2a2c3c57b92ff186a480c56f92f11d0e3e748878f9515ce2c149648a1922d63e7c7d58b7716ca2dc48f091d523da3fdc5b691e323864cc47dc8c29258645dc8fa91f1268243ac6308c25187e31747d9914523ae471495a8f8d118a4cac95488ab0b7234749a2935b208a47cc97a8f8b254e4fd44038fd91dd620f443453f5879a22bc69d94551f0e40349fa8d4aa5f3229445e86550fa6496c9078e271d5639ac9f49442a3f320fc75483c31ff947969ad8e6528524b047438ad115ce2c1496491fd21123e7c7d58b7716e247848ea91ed161e3fdc5b691e323864cc47dc91f728d24d0461590eb18c222942118d1d284238f42638e15215e454c9958595184a54c457b8c3f23ca47e462e92f91f5e3ecc7d8917323a6338466e94f51e2e47041e192a89e5f1fec457900d21923cec79793111152227403588a70a5640949bf92fd11761c5c76492bc9fb31fec45787f90fee403498888a9113a3f4c40f8809100e202c41088b127a205ac7ec944d1156229408a92451e5e3cec035807b114e14ac9449221219e48da7ecc80b11621fec45787f70ff2202440393d102d64c4453288a9251a4bc47438b7f26d6208c69d88211fa62d947cd900d113a3f64455935b1e422b4458791cb160641245ba8b7120a240448ef91db23b2372c9228f2f27ea361c5ee8fbb1eca4b948108fed1a9647b489c886f10f221f45d38cdb114e28cc9d694ef1a2a4aa48e1942900d647f47808f87266242247738c2f1f722ba4a1092b315fe47247fb917716da47d497991f123e647a4615915521d64c4c6308c5d254e3c547d98d1d28f244ba6e5c80b11623f4c3fd88af0fee1fe4404880727a205ac44e88211fb23d84455812f262222a47148dcb27aa04e48da88a510b60f4421191672a1e497491e92e524824e4ca2591bb251e0e8c84e53d1a62222a4459862b1ff621049e85167a89a202c410880710123f4c98888a908463cec22a93b91e02459c81588aaa2cf1fec4578807201a49148649217265f438c997502b91621fec45787f7201a2274714902b116605ac7ec91671ec2072409c8fbb2896449aa26c80b11621fec457880710123f4c98888a908461fe43fb900d115651343158ffb108245ec9d1862724fa383c79d845527723d249228f01209a06c4a2594dd2155383e458900d11564c44454917b08464d8c92e852b10b6229c9a58e29270649148688f070362383c811544d8ff62d943fb880726d64c4453287f91152202494692f11d0e2b7c7ce91cb16ea3e6c4058b7f20a2477c58188b111564d6c5688ae715fe3eac5b8901123b647642dc8d1d26fe22bc4118d3b1042207c211900d113a22cc5d3816b23862c3c7898ff716da47dc8f88f11185e3ee4959944d10be523439a87411a96336c9dc8ee71e1e4cac7758f0726ce229c5199429229a50848f5904b1856508c1e192a91f0e4a9c98994a9199a333c82093330ece1d9403892dd248a38a491d536791564dfc454852b296212f490893669e1f513498888a90e8222f413087f910121cd477393b911564dfc3fd88af1042207c211855d07be3c3c29594b1097a488420988bb06420a6ca4e92489e1f202498888a9289a1cd49dc948d19b6217c6a5874110162dfc3fd8b650fee201c9b58a650ff24a349788e8715be3e748e58b7520a22c0c45888ab26b62b445738aff1f562dc480891db174e470c7898f9b23be47644598b0f1fee2db48fb91f11e2230bc95988af02d616e468e88231a76208444e88a7146650a48fe9089258645dc97991e928463c3c1e88bdca84722c47e9944b0206040407a916125123d8443d887910fa04a40968ccf1a2a4aa4a11938ca89b22cc9bf87fb1016) (ReplayFast.packedGroup 6 0x22ac98888a908ae22bc9bf8455114a045497e88bb0e2e183c7648da51fb20f0c4624fa1917a4c444548741262222a445e842b114e40a4455937f2a1e3e8491f88a5115e045497e88bb20de3aac3e99120a0df22f498888a9115640a4837842b247e229c7d088af2a1e229408a83cd118648f422c944129c63a4c87c83c9117a4c4445388a908563e84814923d1e7622ac457950f114a045485f8ccf15be29945188459258e4b047438f9d0b724dfc97e88bb29c652e491f83cd11863afc66d87171a7630d45b28f9b2882319c2da85b71a9640143e9900d0fee44dc87890c929463b844598ba5118a4504a6a94e72856430484b8f8723962c0c8fe8fab16ea42245b891d7258647845878fa922ee47545b691f523b2478c8ee91f1256a3c4c788903f23d24bcc5bf8ef31022495285fc8af248a4bac80690049d274dfc45292fd11761c5c307902911563f8c74990bf24e643e47644ebf914e22ac98888a908563e84457950f114a04549bf92fd11761c5c3079029247a116491f944111463afc7f18ea929c642fc7499212a0df4c4445488bd114e40a483788af08ae4d62837c3cd11860f24453860f262222a42159029115616d42db937f20ae22749ac87d30e8244d482a8f3b08aa112489b923f201a2294756811525fa3b9c86488bb0e0a22cc35e906f081e4c5a814d029114e4c448735029878640a29fac46525c53a5e45d8e97288540a68148533262222a2814c8c50c8e40a489193f51c763fe29fac6490c8e23149fa92032052448c793926f1d8622c4a1488ab26b62dfc8d388af276e165457b8b0f0b4238a42dc8321186a0c643259311115214ac519852514ca336c9548bdd0c82512c56f8d1d0b6a16dc7e588a50ad21574a1b83c91a76352ca668f87254e51c4806913b28a949be404870124dd51c67968b6516ea41447328b0320922dc480891db23da4b047438ad115ce2bfc7fb8b6d23ee47749988fb9228a477c8e292b7115e4a34a1d91fd00e24224820946928e24d045d38c2b262621047859421291d3b0e45591a7115e2d949db859515ee2c3c2d08e290b7240a41908c351e4e34ec18c91232406192c98888a90a5628cc2928a6519b64fd495488c517ba191c324864128962b7c68e85b50b6e3e14405900d1d8649bca1b8e3b1d061c243808fcb251a0f246a5943b1f0e01c49a292a7208253cc45e947121d244da8d3d3b724064fd446286490ff6469a9dbd02922464c4445488c50c8e512c45593b7115e4c3c7fc91a924594c3e9db88af20523c9c98753b7a0523c9c8919203262222a429593f5118a191c3248641289622ac9db900d2a4a506c71d943d1fb21fe49378701268a3cfca1dd0c9248a22cc90b884128754d16a2586410c8e4c4445488ab0a563f2c452842320523c9c90193f5118a192479d934524ba4fe48d98f1f25ba3ff29a2d3f5240640a479391230c8e19249378701262222a4462864123f24d12a1ec8ab262222a4295944b276e38ec7e590291e4e480c29293f50c9216d4a1e88bd262222a4455944b1f96229421188c50e121c041e48d750e824ee497c925c9c77231481492030c8e19249528fd91d91506e9db87f724054ede45590292246480c98888a90a564fd4462864728963fe47e588a5276e1f44a0d53b791564c44454852b2896231481491230c8e3fe47e5920327ea19247939455100e202484a83c9114a108ca8c951d1fde4ee49db5029a0524fd414f8e3b115e4dfc8a79311240639641e492649cb34c4445493f5240640a414f92a526fe38ec457914f1cb250f645288bd0caa108c32388c50c924c8429286410b6a16dc3a087d3287a3f64890920f24de3b7435e86952471396698888a926fe38ec457914f114a108c9fa8647118a1924814829f254a4c8414d92030a4a299466d86410b6a16dc1e4826124ca40347ec87f70ff2396493d84ed0e6a46cc42d917f221a39cc9f490af23623bac76f9284a7d322bc9bf8e290b2a49cc93e809f2191499645288a9118a191c32494552a3249949f44e3ba0520a7c901931111524fd446286470c924dfc1e487fb28aa469ca8c8809205e38ea917d22f149940a681483cd24064c4445493f5118a191c324944b11564dfc3fd91a7235238ee9f4914f245940a61e69203262222a42958a6519b64fd446286470c92512c455937f115e453c45290291e76113c27d911d1c760f247f882611cb24034a2a951924cb20249dc4e599a764aa46a58f8709d2293446288a508ce113c99684fb1e7622bc32386490c8222ac2dc937f1cb23fac2cc87d106da499473a9519107e35cc7ec910d28a64322932c44f1e7622bc46293b91fde20248048851221a49f41a58353236a432272cc8a508462d94457852b0a4a192c5ee86470c92190445585b91a3a16d42db8f4710c621844598ba7107a20fc7ec87f721923fbc714811702224c84587928526ba44447758e5f1cb24a9c85692649fe322942118525118a191c32486410b6a16dc45e865520aa35d4a1e87d31fb23fbc7f891211dba4c8435e92399dd64e0c91c5029a6fe22bc8a783cd24064c449fa9029201a4fa646286490c8e51544038809115219049f48e570e6a1cfc1e48e8c9caf0f2443253e9915222942118525118a19242da883f1c4e49749f3934525f1389e452883d270620fc21188590e7e215c773941b1c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc8d754f7a8d64d544168d3b1a964aa47c3882b21864c44454894f118a5464a7b8cdb222a31a456f88ab0c0e22c49ad8a65129628cc74d942925823a1c5688ae716ca2dfc1e88bdd205216e468e937f114a3d7438087091fde456c9d0928d2842385477d8ba722da471c71485950ad23ea497f8b0f15ee4cac5b68c35254e47dc9768f889ebb231488a88bd28d6430c9888a6511523a6c9aa8607116250a4455935b129628cc5b288af16fe0f445ee88250c7a253c8148adf0b7234749bf88bb00620c8497f8f5d23f6545408b935d1bda2c3c7a292a7299649e483c8e89174e50fc39f94f0a9ef51ac8619311115e4d544a7882b1d3640a49bf870f0dfe403c45d915b29ed4456a35931111524d544a7882b07924152a35d46b079a230aa35d46b115e445445e93110792415c4545115a22a51ac45788ab06423a6c82e937f29a64c4445490f9115e0f241e188c527ea1fec452919b2a323fbc8a8546b8b7222ac88a83211d3600c4a358a3320522b7c9bf949d25fe4194587811702220f344618d3b21f24c4453283c9078609941e88d4b118a4aa45ee9289216a18bc8718f87219e2e9c4588b7f26b650a46f6953302524b04a658e8715a22b9c57f8ff7207222f419c952f273a382c97d8e071fe64a3c0c1911d05ca46bc6bb9226a0732294454842314ca40a456f85b920aa415c6ba8fb526b21d043fb8b652072113c5b686ff0e023a2c99691f719b630dc60e91f1268254c288ac8bb222a1c3c9015115879222ec4558e9b222a22bc9018701262222a46dc8f3b28d64174814889d079a39f4806905528aa22f48ad88a5004e49a408a8103208e416494483c3118a54647c2886f100e3fbc4588867278e0f9471a81310b42166492c515b91524ee4211873522b539f645d8db91e7644541e68d3b0b7222ac74d88af240622746a58e7d262222a4380928d14ca2d9466d946b20ba40a468e85b50b6e4dfc8d588a52772108c39a904d07860f4491f943f11662e9c46292a917ba4a242618ccf219254647c3862f022e1fdc4589437161e444486651ab915e22ac0139269022a48cc08190c9248a22cc8d59116a22b480c6dc88bb0e020f248149311113a1fec454902f222a1cd42d1915ba2b621926dcc8bb2052480c3808db9115e4c44916859f240a1fec92f522d915e1fec9164db9a62222ec6dc859515ee2c3c79691450b42167c71483cd1a76480c384870119b630d4a358a3320522b7c45585b91a3a16d42db88a914ca52c491e90a7240a4d8c9468a1927f23a8c4598ba725e247f47f78e871f2a131c25f8f9d15ce454c5818aff20923fdc5bb8b7323ae47848ea91d9256a4e4c45293c92842158c2b4916b16ca4b0c5b6917723c647d48e191f11e263c447dc8c291f1a310c630889d22c2433c3218bdd2682309461f8c5d1f6644a49ad904523e64bd47c594a7265618bc95394bd039e37549cb54bd9a963e1c1e192a8a94f336ca5394bd1cf64e5a894c8b10c5e0f0c462516187a24a229c9d2031d3622ac0139047113a3a6ca3588ab20ba3f2c081937f229e0c6418a88a92726480c8149161251244a49ac88bd04c20ce470890e4a25322cc74d88ab26fe453477491291162367c6ce9263251e207c852918510cd384645e82610786384470688c521c64a3a6dcd20328d63a6c82e902911564dfc98888a91df6009c8a78fcb00d6045491983150632040c08090471b723cc42158423243e22f46d0820504c23ba419c83c3118a225c944862f116204a49048f292a2536e69889029247a4d649fc8e9b1156009c08a904728d641747e5810102064dfc8a7806b2466480c81488bd04c2227494483c306c22314872862f116245340948db89df722944548423215e48f48538e3d1d463fbaa35d46b11761c5c901546b9d3612a4258905d079a230c38b826511563a6c018832120ee40a49bf92ff1c524c449ac88a9117a4db48a8946aa5d7183c9aa4e9b92423a6a95fcba7257d3a6e74d83cd11853a6e74d92eb07923bec87c88a70c1e4c4481488ab26fe0f0c1e883cd118a4a2498088b1024636340888f5d24ea4de445d91230e2e527a6c6c8a9115e363480087fb1be254746ed859f240a3b1a975d0f91d36229c3079311115240a497588af0792457480087fb07860f346f888c50b3e54646ed9191214d4bae1e48e9b25d622ac87c88a70c1e4c44454902926fe0f341e183d1118a4a2485a9301219e22cc458915d1f42108c452811525fa22ec9c88fd91e5d3e8646283cd11563a6c453860f1f424c4445490290b724dfc91e90a70e6a42649088e371dce4a44a3f88091bb6448c830885324e604bc87b8117236a3d148334e37915638f471b922121b24a9445d832124e641dc7a68e2922e1457645494cd0b4644d2975d2eb07862312975d029114e183c87c90e307a24a2274dc8a70c1e4c44454902911563cec22b8455115e229408a8e9b25d643e41e583bd22b9368682c8da1208d3a6e1e18e9b114e183c45593111152115c457937f08aa229408a92fd11761c5c814906f24e64844865889d08b23cec4628e751fce3cd47d688b1079a22cc79790089ceb22744578e752a320f3480687f7264243249e84e9b914e183c45593111152115c457937f08aa229408a92fd11761c5c814906f24e64844865889d1d36538c1e188c51fb25462837c89d114e) (ReplayFast.packedGroup 6 0x22949d693f90e7e1cd445e8c691dce3bfc8c994fd277a4bc47438ad115ce2c149648b7520a247548f690911466362c8448f9f1f562dc480891c326623ee46178c5f25664aec79e93f725fe3a8445d8c35297230a46218c5b1d823dfc66f8f1b285a4a9c8118d151a26526404d809f1d5e1f8478f938322094fde7cd9053238a30bc959811702224d7458792a71fee4fdca0f5091878623141e688c307923a6c81483d12622534c45793d70e7e248489988b11df21cd4773880927f20184038911526fe4bac050809d0146024c9448ec91e3e42449398dcd030643828c7cadf1cca2c14587904916e240448e1933125922dd482891d523da3bfc038806b1b16463c8448f9ea31f3e6c82991c5185e4acc77f9193117a4aa47c388c51a3a2c3c7fb8b6d23ee47c49a0941f285a4a9c689835d231e027c6cc52178b720f445ee83cd07924c441e188c529a62d947cd9029118644cc5bf927729d2414c8e2892111623be4457921715be22ac9ad8e651d3650a469d8d4b25523e1c5328cdb1a3a4dfc89a94e3201a1fdc7ec87f9248a511c08b94a526ba3f0458788a5254e3cb45818b75209241445b891d5202247b48e19331185e4acc72f8feb10b61f4ca8788bd18d228cc960935f1d0e2b445738aff1fee2db48fb91f1268235f497b8e671bda435418a8c51189e00b401193dd06da08ec8964e5f961e22ac45792171d3622c49228117288e3f04a528e2929d22d944629115205216d42db937f250a389472f861328e63de445985df25b61644783883d1dbe46d46f68863226e443487b949900624fe427988bd219e18f43198fe3097a446445d8dff215a53ac04b9225245d538e81483d126220f0c46283c9079a230c89988b129a622bc4908ef9226a2f745b28f9b16fe49dca749053238a2b7c455935b1cca3a6ca148d3b1a964aa47c38a6519b644549bf90552a3222f463494e3299a219c7738b0f107a3bfc4048da3201249b45ba92eb2572448c8288a33229e475496091ed1d0e2b445738b0520922dc48088fc31f3e2bfc8448af71b16397c99c94c8a26b3334667932d05be0b841678efd226a5002a71c59915ee16e41e487d11fd60f0c462951920aa49dca748921079a0f449889029118644cc45894d31df22d9445788ab1d3650a49ad8b7f14ca2f7488a937f29c638d4a27923ca9c716e41e88bdd20520f3446183c3118a44cc5bf83c92622534c5b28adf115622c49ad8e65161e368c5ba90510b322bdc581904916e240448ed91ed1f36477c8e287d11fd6415463488bd2a3249dc4908ef9115e3a6ca148a651a9634ec66d91151a3a4dfc27993a5174e470c9988c2f256638d49dc8ee729c6229477e8a33293a4534a7d88bb186a500ca1a942c9c6b2b7c7328b0f1b462dd48288b0320922dc480891db23da3e6c8ef91c523864cc461792b3117a34ec6a592a91f0e230c4628cdb1a3a2024804926d25d64ae48918a3306da4b047438ad115ce2bfc7fb8b6d23ee47c49a08d991afa50b26ccd14f15be22ac8c78d99006252e461a9530a4ef16e449083cd07920f44988902911860f0c46291331162534c77c8b651f3622bc56f88ab26b6399474d942916fe34ec6a592a91f0e29945ee8cdb222a34742da85b726fe29349788e8715a22b9c58292c916ea41448ef91c524ee3cec71a923f27f21d0439f8735117a31a49968ee710124934a99914f114a115451991fd21123e7c7d58b712022476c8f68d93201249b431e92b91f923f0c7f58eb910ae0db48868ffd1ce60d2c838835906ae1d8c74a8e910ec2463c72d8e631e3e52647768eef235d3f0e5b288af11563a6ca14935b15be16e468e937f2a062c3c5d38ff723862db499891f7185e47c495993411f864bfc45d8c3529721e9ca984fc3915638a408b8111250a4bdc72f8de926723f0c6f64d93915e485c5b288b126b62dfc80687f710b64914a238e29022e3f049ae8b0f250a4b0c953935f1fee45dc30b8b6d23ea4bcc5d391dd1b2549362dc83c3118a0f3446183c907a24c4481488ab226622c4a6989211df249dc71a923f0e7e1cd47738809265a1d0479d88af242e2d9469d8d4b25523e1c5328bdd19b6445468e85b50b6e448c190835d23563b24793926d1a2622949758e910ebe403442d92a7249a3ef492286cd1c52447c96a92850c2e3dda71acf3b115e230c74d937f0846168c2828e3f914a21848a78fd9235549de45788c31d3640a49bf90a724ee108c39f8735114a3b9c035914f101246aa77cc8af242e22ac74d902926fe3be471f8e351c8249dc9ac90a727f222f47988423114a009c035914f022a45348018f75248a3d8c1b090471d1e3d6c913812d06f608dc9678f6aa9a73a6c81488c3222a4dfc86187fb25123694804951910de534c40492071f9a40bc77385a3231946ae89191151d3640a49bf8ec924da181c975900d116246ac48091ac9e4f44548918f271d9249b431e91e6a267181c8994e27914a108c39f8e271dce50944335115a22a22f4a3590c3262222a445793550c0e22c44a5894f10563a6c82e88ab26fe0f24a7b8f310846168c4528861004e01ac7e5914f022a4fe4823923305d604041b08e8f21ca04a479454f7a6fe3a6ca3593550c0e22c486188af222a22f41e4894b20ba22ac1e1892129ee009c7e5914f022a453482382e506c204b409490e5045a)) (q (ReplayFast.packedGroup 6 0x3ba458191cb1d0e2dd4568905115ce477c57f91c51f562dc480891db23da4adca5c928d221e50ec844814325862c3c83d8fa922ee0b845b691f5199a4774a34933126823ee461594311f5d52e645585b906320c541e883cd07920f0c46294d31d3640a44619133116224846d29115224649b480694471dd23c1c68e8d3b1a964aa47c3835d1a264a9c3fb8ec90c7a0c8445d88a528524d6c5bf8a6517ba16d42db8e77297244d479191bd1f0650341eb83dd1dd64c4c3398f2724f2495491f87e31c9223227e4c5b912420f241e89311078623141e688c311563a6c81491331162534c93b8f31229a36944528b65115e336c2db937f1f9240343fb87f9288e4cbc45d803105364bfc83290771c52045c86a8fc11e0e492489a8d751dce3bfca1694af0e821f4c3318455247e3d1c9ca8fb7250a4c2c9b49149116624447129473033e04048fd928f24b6483c0638e6b216e4fcc11e86cd25ae3df2a16cc3707a22f7456f88ab079a230c1e188c5226622c49ad8e6511762c3c6d18b751f362dfc82891df238a2c0c8248b712022476c8f692b70792352c69d8d1d25fe045c018906521aa50b414d8a65117a31a4992951528063d147d18e0729fa41e44598ba702d647ec8ab84552512429c86794be9aeb22ac2dc83d1079a0f241e188c529a622bc74d937f2052230c89988b111764bfc08b829b1aea413439a88bd1166543c8fd5249a88249249d34fafa26a3b9c6ba8d7ca65f22ac2dc83d1079a0f241e188c529a640a4461913311624034a2387f90fee24847988da5114a22bc2da85b726fe4cbc7d78e791dce413439a883f116650fc43190c921ee3fac08b94d09cf322944578e79089e4e8485788b31c5243227d7cfaf27723b9c71e90a69f5f231439a883f247e50fc43190f709863fac7d7836ca21f4a3445291fd221e28cca10936526dd4cbe45585b907a20f341e483c3118a534c74d9029118644cc458900d288e1fdc4908f311b4a2294a14935b16fe34ec6a592a91f0e29945ee91151a3a16d42db8e77297244d49978eb50ce64c84995863d254e3c8c8de8f8307ae0f7498992791ffa49543f188531192392491f53138ec21d7c4644f23a5d628cc8068b65115e3a6c9bf8f2321124bcc97f9245186a4e62979cadf1cca4b047438ad115ce2c149648b7520a23c8c8448f9f1f562dc480891db23da3e6c8ef91c5185a4acc45581171f822c3c9618ff722ee2db48fa92f323ba51a499893411f7230a498991f31e1650ac5d3532fa97222ac74d900d288e1fdc4528b651f3622bc56f935b1cca50a453288c5222a40a42dc8d1d0b6a16dc9bf936b1606472c5ba905123be47149978e29022e4d7458792a720922dc480891db23da30b49a58ba723864cc46148f8f25663ee47438ad115ce2bfc7fb8b6d23ee47c49a090eb26264fb48f98c3525e600c48bb8ded25863c1c6be90891dd652bca06845514663c8a7c7c8a5118a4bc47c792c1149a292c8de8f83281a28cc71084c507ae3bac9758455082612f4464883d0fbe3a5487b534ba0f24d2c7a28feb06d94cbe80688af248a43249974fc98b7224841e483d126220f0c46283cd118622ac74d9029226622c4a6992771e6245346d288a516ca22bca14935b16fe29945ee91150b6a16dc9bf9055201249b445e863d25723f2498692ff1d4249d445d836d02624f143d3933927064dac9249135273a38d45d38ffb1f5a41e492c87611f5d4e76a8c939d11494c362dc83cd222a24841e483d126220f0c46288c311563a6c81491331162534c93b8f31229a369480492eb14664ae482a88bd2a3222945b288af26b634ec6a592a91f0e29945ee8cdb15be34749bf8e29022e04449ae8b0f254e492489a935f23f64f14986939da2b6389c91e51fb915622eca64803123f64c2c9b49065229237b49ce920905ca0b8408090b7018a3a12986d37f0b723a6c66d83d117ba0f0c462931114ca40a41e688c3226622c45bf83c929a62d9493b8f31229a4154a8c9115124222ac6d2900925d628cc71488af022e04445878d1d1a76352c9548f8726ba4a9c45e92b9249244d49868adf26b64d7c31e8fc924da50a43d39339222239849428feb06da38d47a29079174d4c3656f88ab26b63994a1492c11d0e2b445738b0525922dd4828904916e240448ed91ed1f36477c8e288a5237a3c8c84493b11fee2db48fb91dd28d24cc49a08fb9185e30ac87592b318c23e346be8ded293200c491d88bb186a119c9865249914a113c8538e3d215e49226d2c8a51d3640a4455937f1fb2202440390552a32456c45e90a7247a1cfc7138ee7117638f4190829b25fe38a4924514d87a20f341e4931107862314a6988af11563a6c81488c3226622c4490911526fe009c8a78115229a411c1b091ab1fb241546d288bd25d64ae483d914905ca0404a9390e49e6322bc4558e9b11864dfc798842b0846168c2cf8597117a2294a668027229e04548238f63224646ac90f81311fb2202440382092a32492c773951d07ca496293bc3d1079a0f2498883c3118a534c4578e9b11864dfc93b94e9242e108c2d184f71c7d53a62dc83d117ba0f341e4931107862314a698b651f3640a4461913316fe49dca749053238a24844588ef9115e2b7c455935b1cca3a6ca148d3b1a964aa47c38a6519b634749bf8f3b00d601c403093d726b2) (ReplayFast.packedGroup 6 0x2b9c58292c916ea41448ea91ed1f36414c8e288b3161e41245b8901123864cc461792b31f724aa46a58d3b1f0e433c63488bd19b622a46e29041245e47f484493b11fee2db48fb91f1268230ac8758c611e7a37a46f594cb280635f49aed35d258650bc78a4de991624354a5b902d006202549048f6f05de37649114dc5918a22bc87192450c5622cc86788b1117a4c446da8dc51af6488c8548de921aa52dc9bc93dd205a00b40118095253a0bbc0278dab25a2231c7b88161062a44aa6f4c8b1262237a41169233005a4a7402792d11ee242cc8495233a08e41ec094812d235d49a649088bd115e009c08a806b24d2411c91992451d420404094812d21ca3ca41bb908d296e010411691aea0b3248445e88af114a009c08a806b24d2411c9199059248a3a840808129025a35fa9ebd355146622bc1e188c521f23a6c9eb8fe119b60f4449091331f764a0445893df0c56438c4599305114a009c08a930924d2411c91990bf02020b94094812d117a41647508d7fa1ca35fc79491af06ee08b4a5b5305a1f24d541e88adf226622c49ad931114ca50a49608e8715a22b9c1e188c51d364a0445793d725524c146a583cd1a763e1c5bf8bdd11522d942119441226a48f408a8ed8a47b4c444548423247a119ca2090850786231431588b3115e4f5c8718b0f174e4aa49828d4b1a763e1c867935516ca43e474d9245217e403499b88bd217a21944308ed72a32456c7508d1d10ea1f4468a92a71b460c646f990371b1e4fbc380928f278a4e0c9e64da395be4d6c7328da316ea41448ea91ed160a41245b8901123864cc47dc8f9b20a6471461792b31f1a444457f8ff716da47dc8f89341185643ac6be8c61296e00c47404ed98c562e9c56f935b1cca2c3c6d18b7520a247548f68f9b20a647149608e8715a22b9c582904916e240448e19331185e4acc4598e9b1c524f54835811702223b643e687d1117a31a49ae8d1d22224a9c57f8ff716da47dc8f893411afa4bdc86a8f0526f23bac6fe940d18364bca982d311115222bc1e188c521f23a6c98283cb25023efc867862b21c60dd41d388b31ed2423c08a88a50846421491e846727dd3f861e888af27ae4d541e188c51fc2403c45282e905da3f2a7f0c8af21f23a6c1d68fbea01f0f0c46293111152108c807846728823f8445793d721f23a6c1e88921079a0ba417691331f764a047e2911d248e41ec458862b0ee622ec04388b30d8a3dcc432886f271d3dce98888a9115e231480688210fee43249ea8117028605047f588511ee60db274dd0f911563a6ca6988af240649dc88a902926fe0f0c1e682e905da2314a4693d7293a453c7e5912323564bac7ec9094a93b3a6c81494d3115e49dc1e4948d27ae0f0c46282ed05d20f34490949d26b222c498888a91156480c88a88a50846539480794411b4a41ec92384671fc2021c3b98fad11664e3c80690c902864ea29c7d26d271e456a9d4c8ab115e231498888a9114a108c807846720525234a208fe11f5a22cc74d93d7222a1dcca7293a90b7216dc9bf9447219238a479b836d1fd60ce47a59505250a46d43fb933b107a3c1492a8eeb1cc237e2a4ed4d3262222a44558e9b115e49dc9bf88bb00620c8414d949d26da2294176948d2a3e539483d5359a40640a4899c3d1078644cc46254d387a20f0c1e683c9118a4c44a6988a8a4ef49dc98888a8a4ef336c88a8e9b205222ac2dc8d1d26fe0f441e18921079a0f245ee9311118a4aa44618d3b1a9629948998f8711622dfc9ad942929a622bc5b292771e7601ac038806127ae4d6445293ad27f21cfc45e8423214e36948878e771dfe464ca7e902725e24bfc87688bb186a448c18c835d1d923c9c9368d1325d64ae43b0931b201a1fdc9538a331e3e362c04d9089208e52dc9cc94f91e0e08c486e8f9729da4a52978cbdd15be22ac9ad8e6525e23a1c5688ae7160a4b245ba8f9b20a2477c8e2919300e201aca14811702224d7458792a720922dc480891db23da37b47fb8b6d23ee47749988c2f27ee4acc5d3941f1bbe4d0451990f328d137b656f88ab26b64bc47438ad115ce50a457f93b1299647f46f680a1146543b681485b9079a230c1e883c3118a44cc458937f1d3622ac56f935b262229941e494d3115e49dc0388cdb12422f746a58d3b25523e1c5bf806b114a108c6d2910f1dfe53f49788e8715a22b9c8c98e771e764d6445e93d70e7e4fe403093ad16ca50a497f927321da3a8445d809b013e028478f8a33263637647d694c5174e15a48c7510f9e7640a44578e9b00d6229421190a727ae1cd439f806100e24eb49ac8b6515be22ac9ad8e65285229942dc8d1d0b6a16dc9bf928d221e4d8c77392f11f323e548448ba71c7a12fc5738f9f160a3eac9648b7716e2414480891d5238647b499891e520324bfc93990ed117630d40508fd524763854519865b0b2a4cac5878af729fd406671493f7203249228f2c4bf16ca230c88a8e9b15be22ac2dc85b50b6e448c1908ec924da22ec61a92eb0fee28cc8f25277a4ee16e41e883cd07924c441e188c529a62d947cd88af15be22ac81488c3226622c49ad8e651d3650a45bf8d3b1a964aa47c38a6517ba248466d91151a3a3cc48a68da51f92448c18a831906420d74764926d186a344c31e92eb257240343fb87f9254e28cca238fc12582))) (q (q (ReplayFast.packedGroup 6 0x4d54030807127ae512c80e8dbb262222a4299892105360c8483b9149246a30dc9ad8a65146650a431588b3245e47f4844806b114a108c9d68f3b16fe438c86792a90792352c1e68d3b1f0e0f445ee920319b643e474d925d27de49143fb8fd92212218c7f587cd0fa622f415981f71e3e462c8b28dd905924a3c9ab922706da35e40b09510a2132c3c9888a6525823a1c5688ae9114a2e9c4598b6522d221449479385029e055456f92ff1f3e05941b58ff722122db47589530a48b22ec98888a90c5e2dfc3158ba7116629945b2905510ca42f443088bd10ea34743e881f71a2a444458792a715be505a790c3c3118a18bc5bf8b6511624d6c9888a65146650a49608e871e422b4431588b3115222bc9aa8071245e47f48448ae9160a4b245ba905127ae18fc1e483cd21f24914829945510de2192829d3d726aa0f0c462862f11624d6c9888a65146650a431588b3115222bc038922f23fa42249608e8715a22ba47908b0516fe2d949648b7520a2491403588a50846018479d8ba70c7e438c86785330792480c66d944b21f23a6c80687f71fb243448298f250aba4dca792d3c71e4a3baa829c3d117ba2dfc5b288b126b64c445328a3328524b047438f2115a222a491791fd21122ba458292c916ea41448ea91ed161e41245b8901123864cc47dc8f9b20a6471461792b31f1a2294211925d275a4aa41e48d4b079a34ec7c38921115e231487c8eb5264253843d1870118523ab461a8c4318c23c047f79421238e3fdc5b68adf24e652ca780c8b1118a3c0441f8ea92412427443190f7205a04fc09e8feb0f9a4a7a756d31100621a5c347901d1e02510a939c8a9114a108c1e483cd21f21f341b5836720fe218c97f92730fea3ab4a4c868b1d2d491698888a90a660f445ee83c3118a18ac5d391d523da22bc03588a50846018403893ad1e7618bc5bf8b651f36414c8e288b10c7e438c86792a90792352c1e68d3b1f0e480c66d944b21f23a6c9fc8741117a491480687f71fb2216c4298b0f15be3a848248f9f16e23fdca49901116da470c8fb933123e23ee46179341256630ac8758d7d1f1a31846f28de728de30d4961932129c2417495594b2a587231470f932b161e4eb47cd9053238a336c8cc936b21ee4b0c9fe8e9f1f49491639a94551012201c7135355878623143178b7f116218ac5d393d70c7e22bc87192a9262222a429983c91a960f3469d8f8707a22f74901892119b6512c5328b6521f2447458788bb186a4d54922900d28aa4154404880710f621bc45e8c69199e481c43392ad251a1f449e38d1d26d62b7c8b75355915e447445d9203262222a408a88a526aa1fe439f93e2a6ab4c4445488af022a22942118e9b20d622f49ea87cd1fd6044408b8e29223a22ec31788b1254650a45bf8bdd240628cc5328b6526aa36dc14a82b9224e4ccca03802d028605040408ed906da4cb48968e3329d635ea9aac62f16fe2d94458931114ca50a445788a9022a229421190411db14f5e9eb93f926aa28cc98888a9115e0f0c46290f91d3652343a083d122663eec94088b127be438c82c926922060f0c46288af16ca4c444548a65291a336c1e88bdd21f23a6c9409355226622c45bf92a90792352c1e68d3b1f0e50a4211873f00e2410476c862b174e2b7c9ad8e6525823a1c5688ae7160a4b245ba905123aa47b47cd9053238a22cc91791fd21123e7c7d58b712022470c9988c2f2566438c8678fbb27be24843a08c69117a1cd49fc8b0f1fee2db48fb91f12682524c6be8f031bca379c9558d1d1b324a9ca548e672412464c6288c4f205a4ed4117823b025204b48d78f1e9b3322a42118a651a264cac1af855d1b32492477352ab80c201c41e188c521c6433c458948d07920f3449093f921f23a6c3e6836b1f024aac939934d1176024404d909305de3f4c9fe8dcd21c243dc42995209afb31a47dc8c2b21d6318479e8b7f16ca3e6c82991c5185e4acc457807120822b7c45e8d7d21aa37aca65940326b9435645890d5298252da6bed041116252a46be92092201524e1e188c50c562e9c5b28ff716da47dc8f8934123aa47b47cd9053238a2dc480891c3266230bc95988b318d222f41b3831506320c841ae8d1d292622ec61a8d1325ee4b0c74f92092171440e9eb93f9262222a43a0948d21f24d541e8913311623a6c7dd93df07862314457928121c649a482c842328524aa41e48d4b079a34ec7c38b7f17ba248466d873f146629945b291031c523b64666932d05c249240a1907aa2074f5ca4683d117ba0f0c46290f91d364a043158ba726aa44cc5bf8b6515be22c49ad8e6526222994519942925823a1c5688ae7160a4b245ba905123aa47b47cd9053238a22cc45790e3161e41245b8901123864cc461792b327f222a43a08fbb27be49a482c842325520f246a583cd1a763e1c867892118d222f466d873f248a440c750900d1b8a3c0c6f283191be640dc6c78d7b2446410491791fd21123e7c7fb8b6d23ee47c49a095211a3a4e749538e6729523144a009209045e040407a90b720594e7653288a921f2345468987e706be36649ce55218786231431588b321f23a6ca9087cd21460dac83f87a910de3e0493a926d0fea4e0c098868524ad371646288af21c649143158ba716fe2d9456f88b126b639949888a65146650a49608e8715a2) (ReplayFast.packedGroup 6 0x4a9c9578dbf05923c7aa85d31111522d9445d8c352a165384a594ea1a5463cec98888a927ae14cc6da90411d3643e41e1944b07a22484457920307924aa46a583cd1a763e1c9aa92970c0e4f7c5ee8b6515be22c49ad8e6514ca28cca1492c11d0e2b445738b0525922dd47cd8b7f20a2477c8e28fcb114a108c66d88c51d4240340c4818120aa5464634951711662e9c91791d523fa47b48448f9f1f562dc480891c3266230bc95993fd27f20acc9f8925d266e42f48c9909d0fa24fbc8478d1d1dfe00c4016802320763b9c45d8c351c2a4caca4492a6a7fb36d498888a921f20f0c45793d7289614cc49083c924064d541e88e9b252e4f7c7e592a91a960f3469d8f8725463cec750900d2a2e22cc9178ba72082231478f93fd2559545e45488c5114a108c9ef951727f23c7c9fe91ccaa2f545c92e4ea19d3643e41e193d728964c44454853307a22484457920307924aa46a583cd1a763e1c9aa92970c0e4f7c71488b11d424a8c79d8db520823f2c452842317ba336c51988c5161e4cd48a18f1f27f20acc92e91932666427484d8eff006200b401188b3174e22ec61a91db2a3220848fc51db96fe2d9456f88b126b639949888a6528524b047438ad115ce2c149648b7520a241245b8901123b647b48e193311f7222a494691fd21123e7c7fb8b6d23ee51a49a08c2b21d63184457816b1e7622942118ee72886508470a94eb0caa4caca678c69222235f479e8f8923d640ec9665143a62222a49eb853307a22f74457920321f23a6c9aa92970c0e2dfc5b28adf11624d6c7328a65146650a49608e8715a22b9c58292c916ea4144587904916e240448ed91ed0792512c9ef8fcb114a4cd41e189212552352c1e68d3b1f0e38a475092a300c23cec6da90411f36477c8e2842319b6149429888c527fa450c91790d123fa42247cf8ff716da47dc8ee946926624d047dc8c2f18564acc8758f8d18c247345d392ad10423ff493c916910a2214c83f91991c3e4e1492e8d1d0fca3abc9958e25254e442c018901d26ee3764a5b947325254ab65ee931111523a6c94b860711624d6c5328a33285247f48448b6516fe2c3c56f92c11d0e2b445738f9f1fee2db48fb94692682399458292c916ea41448248b712022476c8f6944b115e14cc9ef8fcb114a4cd47cd91df238a108c66d88c520aa4ab441e936b1f02387c9c1932b100e49e483a8ecf1a3a30749539531288a30d4018909ca6d731a45b2935b1cca4c445328a3328524b047438ad115ce2c149648b7520a22c3c8248b712022476c8f68f9b23be47148fe90891f3e3fdc5b691f723ba4cc461792b328d24d0445488a5266a22bc46287cd1a3a4dac75a8807265649e49538ecf2952307484e93532a614dae3e68d1d262222a44529335161e108c5328b65115e4dac9e3938322de49047388c36a55b4c44454905518d22314a8c8e9b114a4cd4587853319b6512c5328b65115e4ab443388651ffa3b3468e880926d64f1c7138c3722dd47364628e9b108247348dc9502a28723149fe88b3108247348a193a4a54736d474d90f907864f5ca259311115214cc1e88921115e480c1e492a91a960f3469d8f8726aa4a5c30393df1c523f2c45888c5223a4a8c83d92472802493c0168081010a22f475082b31e3e376491190c91ede22cc9b0943a9b6b3a6c87c83c327ae512c98888a90a660f4449088af24060f249548d4b079a34ec7c39355252e181c9ef8e291f96229421188b1118a36d46db8071224e4ccc9f292a3248e00b4040924f117a3a8415c8f1f219222cc420936122f650ec806927d206254649d295030b364ee4a40524fa62222a44578e9b20aa1f4c806924ea1934c4445488af219235ec80690549af722c498888af02d643247b78d7b244642a46d5929d216e231c027816103be4b4493a8f61062a3dc2714cbdd16ca2b7c458935b1cca4c445328a3328524b047438ad115ce2c149648b751f362dfc82891df238a22a44578fcb114a108c66d88c51c524f54835811702223fac3e687d1117a31a47e09437161e347457f9049254e3fdc5b892e716da476c8fb91ed23ba4cc461792b326be36dc03882b9224e4ccc9f292a3248e3c7c0168143028222ec61a808106da4d5c8968d831af6506432e8e33265a520c95f535f96ca22c49ad8e6526222994519942925823a1c5688ae7160a4b245ba8f9b16fe41448ef91c5185e4acc63488bd115222bc820935f245e47f48449469268252a497b94012412464c097838520b54d561e192a9262222a49eb85330792352c1e68d3b1f0e0f445ee8cdb146629944578b65118a18bc4588b7f28524d54035807100c222949d68423240e3b648715207a62222a4457935500d622949eb853300c201c49d68f3b0786231431788b128524d6c31f92a90792352c1e68d3b1f0e0f445ee92031242336c51990f91d361fe439f920727ce485445d905d00620c849229076a1c722bc9aa806b114a018403883c3118a18bc458942926b62dfc3158ba71166438c86792a9262222a49eb85330792352c1e68d3b1f0e0f445ee892119b6512c5198e9b1e4222ec0188321053648d483b8dbb27f21d0478f918b117a373c94781f725064cd63e89334a5072c3c98888a9084629945b29473222250dc94187cd1a3a2b7ca7892a69b770f0c462862f11623c8445d8031115e)) (q (ReplayFast.packedGroup 4 0x3d7ca2a912311763d34a648031223a229491a8d8525c6462c0c590e0a02b0f2495490c321f23a6ca48931111520f3446187fb20aa22f41e883c3118a4054458903311663d947f6930310ca45a443792151ebe515482e912311764db47a694c9235200c488e88a524ba48d42b192e3010a434c0c593ca9fdb3a6c1e883cd07923fb446152a9a1f23a6c98888a9255214ac97583d11f754aa69888a65115222bc5b283c32552231487c8e9b14664f5ca25853319b60f4449083cd0792480c5ee8d3b1a963e1c9aa92970c0e4f7c56f88b116fe3f2c9ad9429114a399477e87f91f6a1cfca668467117a4f9c9d290bd0fa222ec4598ba71a3a00c4190911d20ee01840fb93ad286e44449538b0f282d399698888a927ae14cc1e88bdd16ca22bc90190f926aa2b7c74d92970c0e22c49ad8e6514ca28cca1492c11d0e2b445738b0525922dd47cd8b7f20a2477c8e2944b07924f7c7e588a508460f0c9548d4b079a34ec7c3892119b623147148db520824a8c79d80611d4222f482a87d30e821fdc89b8fb724ba3d1c41e88b3174e05ac91793ef23aa47f4587906d1ca64c648f6908920924e0c9958f9f16e23fdc8088b6d238647dc99891f11f7230bc9a092b318563e348758c612a1600c480e92ff246a4524823816506d6020c0cf8d1d251e) (ReplayFast.packedGroup 2 0x7a222d445588ad1d3643e495488a726224bac45483d120494aa61e188c525523fb486190f91d360f4449083cd07923eec7b288c326221fec45490552a3214cc45e901527f213ec39f8ee720124174a484ee78ff62024403886f1dce3f343e393c71f9e536aa48d0c31d36524478f88c30ff6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000100001000000000200020002000000000100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000100001000000000200020002000000000100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000100001000000000200020002000000000100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 97, 113, 129, 168, 188, 253] 0x2000000000000000100001000000000200020002000000000100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
