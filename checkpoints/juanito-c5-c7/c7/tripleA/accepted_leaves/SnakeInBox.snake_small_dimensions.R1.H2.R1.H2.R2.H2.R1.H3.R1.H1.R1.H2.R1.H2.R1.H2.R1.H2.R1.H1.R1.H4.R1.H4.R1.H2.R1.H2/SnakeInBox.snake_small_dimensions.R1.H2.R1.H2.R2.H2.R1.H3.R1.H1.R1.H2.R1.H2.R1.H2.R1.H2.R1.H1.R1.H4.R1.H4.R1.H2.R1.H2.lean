import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x5d03a)) (.fork (leaf 0x113189) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf05d9256)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x11e88c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11be3026e)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1622b4548a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105603262)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13165b4b4)) (leaf 0x1f23dc748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x6a0cc0a813)) (.fork (leaf 0x13a25442815) (leaf 0x151872))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xf95eb3d4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x122814)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x128649276)) (leaf 0x3d83f0780ed1d43905606c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb6d662ca)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10fe18268)) (leaf 0x3bc3806f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x143856)) (leaf 0x1fa3745e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 34 3 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 1 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 27 3 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x340580a012223044010) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf4de23c2)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x120810)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x121e3c272)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb0559232)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ae0e264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xdedb636a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x13866927e)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x19231c24847)) (.fork (leaf 0x13a26c4981b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfe5f525e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd4da2246)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12ce52278)) (leaf 0x3e83f07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xbbd702de)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11562326a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1468dc)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 0 1 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 13 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x7c078)) (.fork (leaf 0x13a2344280d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf25dd3b8)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11ee3646a)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3ec5e8bb)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x108e0a264)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb224a)) (leaf 0x1822f45d83d)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfbdf03de)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x12a64d276)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb956b2d4)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11361f26a)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe75c7250)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x110a1f) (leaf 0x14968b288)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 18 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 2 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1a626c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf75e725a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x121812)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x124e42482)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x11a884)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10d613266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xe0dba372)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x13e6754e8)) (leaf 0x1fa3ec768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1422744d88d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x101dfc260)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x124898)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12f65727a)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbe57523a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11862926c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xecdd23a2)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x15222443885) (leaf 0x153ea053e)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 4 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 29 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 17 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x64048)) (.fork (leaf 0x19a24446885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf15db256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc357f2fc)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x11de34270)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x106e06262)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdbdb024a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13365f4bc)) (leaf 0x2023e46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x720dc0c817)) (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xfadee3da)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xd159b244)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x12964b276)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb7d68236)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x111e1c268)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe5dc4250)) (leaf 0x1822f45c8a1)) (.fork (.fork (leaf 0x11621441803) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x11221404805)) (.fork (leaf 0x1a62cc4a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf5de43c6)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xca58d240)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a844)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb255d2b8)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10c611266)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdfdb836e)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13ae6e280)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe21b42884d)) (.fork (leaf 0x1b62744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1005f925e)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd5da4346)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12de54278)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xbd5732e4)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11662526c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12a824)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x14785e)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x11e22c4380f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf3de03be)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc6d8630a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11fe3846e)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023e4788e9)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x109e0c264)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x12681c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x114197) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfcdf23e2)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x123896)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12be50278)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11c888)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11462126a)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x129822)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x14c69128a)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 6 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16a2744a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf85e925a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xcdd94242)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x126e46274)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb4d622c2)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10e615266)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe25bd24e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x1428d4)) (leaf 0x1fa3d46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13a25446885)) (.fork (leaf 0x17a2744d895) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x103e00260)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x1306594b0)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xc057923a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x119e2c26e)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeedd63aa)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x15222442809) (leaf 0x156ea6290)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 1 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(prev h 36 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x43)) (.fork (leaf 0x19623c45883) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf0dda256)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc257d23c)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x138840)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1822e4588a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x2bd))) (.fork (.fork (leaf 0xc216424819) (leaf 0x105e04262)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xdb5af24a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x720d40c815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xfa5ed25c)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd0599244)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x128e4a276)) (leaf 0x1131ed)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11b886)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x110e1a268)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1288a0)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x145683286)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 5 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 9 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10a20c02803)) (.fork (leaf 0x1a626c4a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf55e33c4)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc958b240)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb155b2b4)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133836)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xdf5b736c)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1408d0)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x19a32c2684b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xff5f725e)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd55a3344)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12d653278)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13683c)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xeadce252)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x15069928c)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 19 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x7f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf35df258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xc5d84306)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11f63746c)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f23a46c8c9)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10960b264)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1c628c31823)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfc5f13e0)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x13c848)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xba56d2d8)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x113e2026a)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xe7dc8250)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x14a25442883) (leaf 0x14585a)) (leaf 0x1fe3dc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 19 2 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 6 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 2 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 66 [65, 74, 82] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xda1341680d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf7de825a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xccd92242)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x125e44274)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb4561234)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10de14266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12789e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x13f6774ec)) (leaf 0x1fa3d4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d638c35863)) (.fork (leaf 0x1422744d81d) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x102dfe260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd7da8248)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x108177) (leaf 0x12fe584ae)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13783e)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x15224444885) (leaf 0x1546a1540)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x73)) (.fork (leaf 0x15a27446885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc3d802fe)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x11e635270)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d45e8b5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1328b4)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x133e604be)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e25c49817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd1d9c336)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x129e4c276)) (leaf 0x1e23b458871)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb85692d0)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1358ba)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe65c5250)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0x14621441803) (leaf 0x1448d8)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 2 3 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x9a11406805)) (.fork (leaf 0x1a625c49883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xcb58f240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x124641274)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0xb355f2bc)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10ce12266)) (leaf 0x10e1dd))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0x13be70280)) (leaf 0x1fa3ec7a8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1308b0)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd65a5348)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13d84a)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11d80a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11762726c)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xec5d1254)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x15369f28e)) (leaf 0x2023f47c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c03803) (leaf 0x790da1ac35061092)) (.fork (leaf 0x19e23c4380f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf45e13c0)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc7d8830e)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x120e3a272)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x119802)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10a60d264)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xde5b524c)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13766727e)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x720dc1a833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12f8ae)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd45a1246)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12c651278)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbb56f238)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x114e2226a)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xe8dca252)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 65] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 13 2 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x19e23c2780f)) (.fork (leaf 0x16a2744a885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf8dea25a)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xced96242)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13b8c6)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb5d642c6)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1348b8)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x14267d284)) (leaf 0x1fa3d45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1d232454889)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1318b2)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xc157b2f4)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11ae2e26e)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12b8a6)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1576a754c)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 1 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x60040)) (.fork (leaf 0x15623c4688b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xf05d93b0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xc1d7c23c)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11c63126e)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2bb))) (.fork (.fork (leaf 0xb215424819) (leaf 0x105603404)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xdadae24a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13e84c)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1a624c29813)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe218428849) (leaf 0x12e8ac)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x128649490)) (leaf 0x1121ed)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11b806)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x110619268)) (leaf 0x10d1df))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x128820)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1438d6)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(filled h 31 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 18 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 12 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 34 3 (by decide))⟩,(bitC h 53 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1201c02803)) (.fork (leaf 0x1a625c4a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf55e3258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x120890)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x12263d272)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb0d5a2b2)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ae0e41a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xdf5b724c)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x140850)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe21a428849)) (.fork (leaf 0x1b62744d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfedf625e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd4da2342)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12ce524a2)) (leaf 0x1111f5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbc571238)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x115623444)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea5cd252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x14fe9828c)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 0 2 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 35 5 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 3 4 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x7e07c)) (.fork (leaf 0x19a2b446885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12c828)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xc4d82302)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11f637270)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1a2334648c5)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x108e0a412)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c228430821)) (.fork (leaf 0x16e25c43817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfc5f125c)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd2d9e244)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12a64d498)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xb9d6c2d6)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11361f43c)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe75c738c)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x149e8c288)) (leaf 0x1fe3dc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 2 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 15 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xba1340e80d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf75e73cc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x121892)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x125643274)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0xb3d60234)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x10d613424)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x12781e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x13ee764ea)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ba2844e89b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1025fd260)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xd75a7248)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x12fe5827a)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbed7623a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x118e2a26c)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xed5d3254)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x1546a128e)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(inc h 1 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf15db3b4)) (leaf 0x1b232444849))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc3d8023c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x11de34466)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23d45c8b5)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x107607262)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdbdb035e)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x133e6027c)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e25c49887) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef25c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x12964b494)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb8569236)) (leaf 0x3483905a0ac14a28842024)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13583a)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe5dc4386)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x12621441803) (leaf 0x144858)) (leaf 0x4007e8fa1e83b06e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 18 5 (by decide))⟩,(up h 100 [108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(prev h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 2 3 (by decide))⟩,(low h 82 [81, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 15 3 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x5a09406805)) (.fork (leaf 0x1a626c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12d82a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xcad8e240)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13a8c4)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb2d5e2ba)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10c611420)) (leaf 0x3b83f0700dd1b43504e05c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe05b924c)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x13b66f280)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17626c4981b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x130830)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd65a5246)) (leaf 0x1f22e454839)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12de544a6)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbdd742e6)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x116e2626c)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12a8a4)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x1478de)) (leaf 0x2023f47c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 3 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [84, 124, 28] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19e23c4580f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf45e1258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xc758730c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139842)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x2023fc7c8f7)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x109e0c416)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x12689c)) (leaf 0x17a2ec4e83d)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xe21b41882d)) (.fork (leaf 0x17627c4e89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12f82e)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd3da0246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12be5049e)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbad6e238)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x114621440)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1298a2)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x14a25442805) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 35 3 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 3 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 28 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 66 [74, 82, 2] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a25449885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf85e93d0)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xce595242)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13b846)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb55632c4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe2dbe24e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x141e7c284)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x19a31446885)) (.fork (leaf 0x1422744a81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x131832)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x130e5a27a)) (leaf 0x2023e47b8f5)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc0d7a2f2)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11a62d26e)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b826)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x1576a7290)) (leaf 0x4c018))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 1 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc3)) (.fork (leaf 0x19a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0x18210418821) (leaf 0xf0dda3b2)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xc2d7e23c)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11d633270)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x106605262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xdb5af35c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x13365f27c)) (leaf 0x1f23d4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13a2540e815)) (.fork (leaf 0x114195) (leaf 0x152874))) (.fork (.fork (leaf 0xe218428811) (leaf 0xfadee25c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd0d9a244)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x128e4a492)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xb7567236)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11161b268)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe55c3250)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 18 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 6 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x9211404805)) (.fork (leaf 0x1a625449883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf5de4258)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc9d8c240)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12363f272)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb1d5c2b6)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10be10266)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdfdb824c)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xc21742884d)) (.fork (leaf 0x1762744d81b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xffdf825e)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd5da4246)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x1368bc)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xeb5cf252)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x150e9a28c)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2702e03c04005006)) (.fork (leaf 0x19e2444780f) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf3de0258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xc6585308)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11fe38270)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b46e8cd)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10960b414)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x13f84e)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15229c14827)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x154878))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfcdf225c)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x13c8c8)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11c808)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x113e2043e)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe7dc838e)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x1458da)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 15 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x12223c0880f)) (.fork (leaf 0x13a25449885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf7de83ce)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xcd593242)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x126645274)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xb45612c0)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10de14426)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe1dbc24e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x142854)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x15229444885)) (.fork (leaf 0x13a26c4a88d) (leaf 0x158880))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1035ff260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x13065927a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbfd7823a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1378be)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xee5d5254)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1488e0)) (leaf 0x2023e4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xf3)) (.fork (leaf 0x19a27446885) (leaf 0x14b866))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf1ddc3b6)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc458123c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x107169) (leaf 0x11ee36270)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23dc5c8b7)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x108609264)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdc5b1360)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13466127c)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc21741081d)) (.fork (leaf 0x16e27c4b817) (leaf 0x153876))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfbdf025c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd259d244)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x129e4c496)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb8d6a2d2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x112e1e26a)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xe6dc6250)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x10ea1b) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 18 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 25 2 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 2 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(conC h 6 (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x11e21c07807)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf6de625a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xcbd90240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x124e42274)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x11a804)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10ce12422)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe0dba24c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13be704de)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1b634c2d853)) (.fork (leaf 0x1422744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1015fb260)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x124818)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1ee1fc3b867) (leaf 0x13d8ca)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11d88a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x117e2826c)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0xecdd2254)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x153ea028e)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 62, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a22844888f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf4de2258)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xc8589310)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12163b272)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x119882)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a60d418)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0xdedb624c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x137e6827e)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1762744d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfddf425e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd45a1340)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12c6514a0)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbbd70238)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xc216428821) (leaf 0x114e22442)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xe95cb252)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 32 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 10 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3a06c0a813)) (.fork (leaf 0x1aa2744a885) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf8dea3d2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xcf597242)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x127e48276)) (leaf 0x3d83c0768ea1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb65652c8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10f617268)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x142e7e284)) (leaf 0x1fa3b45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822f45089d)) (.fork (leaf 0x1422744681d) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x104e02262)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13165b27a)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x11e80c)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11b62f26e)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xefdd8256)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3103204c09011221842008) (leaf 0x157ea8290)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 34 2 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 1 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 27 2 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 2 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x378e6ef89931bc637826f8c0a3014a1ffc6cf84551b6e36826efcddb1bbe37c26f1cddf1bc625a26edcdf51bb625226efcddb1bbe25326fac941128637ce6f987fd08821fec04487f89be702143fd4df192ca25c44bc4ddb9bb6375449c4ddb9bb6326c4944ddb9bae376c48c4dd79bde375c4834def91fe24046f5c06b0ffa104403387f89bcb37a46f289e69bd327646da89da9bcb37946f18ddf13aa270c4b88de912f6259c4b489571296250405387fa9bd332546f28dd71bb6326c6ef8dd513aa25c44eb89bf1bda26ac4c88de9120e24646f58929127225326f6c9c513862664428899a9bd7375c6ed8c9b1baa27144e18991132625fc4c0897912ca37a44838919125224e44a489411286033423787fc9bd326044bf89c5138623fc48080cf08e21ff26f2cc951bca270264ac9b31b5a26d26f2cde51bbe378c4d789b11332266c64a894b12d237844c88de792fe21344c04de192e225ea64ac99b1332250442389429bc7377c6f189509bbf377c6ea893a9bbf377c64d892a9bbf376c6ef891a9bcb375c6f24ddb9bae376c4844dd79bae376447a4dd79bae37746e988df11c2235c46c88c9116a22bc41488b09bcb37946ed8ddf1bc6375464d899712e225ec4ca898112fe242448d892b127625444b4894b129a25044a189391252246448388ff1202034423b87fc9bc7378c6ea893c9bc7378c64d892c9bc7377c6f1891c9bbf376c6ef890c9bb7376c6ec88f69bb7375c6ed88e49baf37746eb88ca9bbb230c6d388c49bcb37944b8897c9bcb37946ef8de31baa326c6ec8dd712d625b44ab89591bba23dc486891d125a24f44a78951128224ec495891b121223d464a88cb11be235c05487fa992b230c64a88c49bbb376c6eb88e311ca23644658d0b118937966f28dd51936378c6ef8dd91bb6375c6e9895312aa250449e892d123a242c48688ff11ee238c47288d7119a008445788b49bbf37646ef88f89bb323b46d488ee9bcb37546f2893e9bab24c46d989329bcb326c6f2892e993724846d589229bcb378c6f2891e9bc7378c6ef890f122223fc47c88ed193623ba6f2cde51bc6244a6f2cde51baa23f26f2cde51bb223aa6f2cde51bba23526f2cde51bc223026f2cc87190a22b26f1cdd51bbe23ea6eacdd91baa23a26eccddd1bb2234a6eecde11bba22fa6f0cc85190622aa6efcdd51bb6239a6eacdd91baa23426eccddd1bb222f26eecc83190222a26edcdd51bae233a6eacdd91baa22ea6eccc8118fe229a6ebcdd51ba622e26eacc7f18fa22926e9cc7d18f6228a6e7cdcf188937466218dcf901a31026e1cdc3164d37366e18b249b97370c5914dc99b862c826e3cdc3163d371658e8dc3900a2c6a6e0c00910ea002a6dfc00910e6002a6dec00910e2002a6ddc00510de001a6dcc00510da001a6dbc00510d6001a6dac00910aa002a6d9c0051086001a6d8c001107a000a6d7c0011076000a6d6c0011072000a6d5c001106e000a6d4c0011062000a6d3c001105e000a6d2c80f100e20826d1c80d100a207a6d0c807101e20726cfc805101a206a6cec71d0015366e38d800a9b331c640054d978e2e002a6cac7150015364e389800a9b231c440054d8f8e1e002a6c6c70d0015362e385800a9b131bbc0054d878dda002a6c2c6eb0015360e373800a9b031b940054d7f8dc6002a6bec00b0dc200226bdc00b0dbe00226bcc00b0dba00226bbc68d000d35d634580069ae71a240034d718d0e001a6b7c685000d35b634180069ad71a040034d698cda001a6b3c66b000d359633480069ac7199c0034d618cca001a6afc663000d357633080069ab719740034d598cb6001a6abc659000d355632b80069aa7001c32a80049aa3001c32980049a9f001c32880049a9b001c32780049a9718e40014d498c6e000a6a3c6350005351628980029a8712c40054d41895e002a69fc4ad001534f6255800a9a7712a40054d39892a000a69bc493000534d624880029a6710d40034d318866001a697c431000d34b621780069a5710b40034d298856001a693c429000d349621380069a4710940034d218846001a68fc41f00053476001841d0001346e001841b0001346600184190001345e00184170001345620280029a27100c0014d1187de000a687c3ed000534361f580029a170fa40014d09862a0022683c3130011341618880089a070c040044d0185fe002267fc2fd001133f617d800899f70bdc0044cf985ea002267bc2f3001133d600482f1001533ce00482ef001533c614d800499df0a640024ced852e0012675c295000933a6149800499cf0a440024ce584e20012671c26f00093386136800499bf09ac0024cdd84d2001266dc26700093366132800499af098c0024cd584be0012669c25d0009334612d8004999f09640024ccd84ae0012665c255000933260028253000d331e0028251000d3316002824f000d330e002824d000d3306002824b000d32fe11b8000997b08d40004cbb82b2000265cc105001132de0818008996b04040044cb381d20002658c0e7000132be0728000995b01ec0024cab80f20012654c0770009329e03a8004994b01cc0024ca380e20012650c06d0001327e0298000993b01440004c9b809e000264cc04d0001325e0258000992b00e40004c93806e0002648c0350001323e0198000991b00c40004c8b805e) (q (ReplayFast.packedGroup 6 0x37405d8ebd0ff53e5e0a4814106ad3e56040808d1eb93e4e3fe8f2b01b602347ad4f918ffa200413d8f7d1eba037442081be9f073e0c3fe849d1006066c3fd4f898ed21f7a7c1cf831b361b3c36c8d911ef636747c48f7f0d9e1b5c7c581eb0902214c3fd808301ae0abc7c7cf771f021fe40868f8d829e216c0aa4f7590063dd40b082089f1737ac0348f769f13366c36786d91b223e0c7bd88130b4e200c0cd87fa9f0f022c7954f7d84e609ec7ad4f798ece3ab279bc1630a42200a7c1cd9d1b221b3c36b8f831eee3cdc15688531ef21ff40348f7d01ad3de624e8f789e6f077c0f68f3710053e160b3832102a13e0e6f588531ef212743fd87fd056207b40418f2a9f03202c43d86329eff140409688009efb020c3fd4f7b8f8a204a7bcc80303361fea7bbc62d10153dd60f981f51ee71f6440a4f719e56022c3fc4f6f90260e7c1d782e49e9f176c43f85d49ea73d4c7a74f6d897a3dae1fb84e49ed30d5c1a98d071ecf33f46d14f658f8e204a7b1c82b02a13d86384870106b13d7e2d885b9100205a43ff4f5d85820b146cf4f5b817603046cf4f599002070465681c49eaf0e7c4094f558c2e188440c4f5383f616cc4004f5183ee08044018f4f8b761ffa7a6c06901ad3d2e0648ed71b3d3d067a087770ffd3d2616588169e8f3d1c1c488149e8f1e743d48813070620027a2c8110e0239dc3c94f438f2620427a0ce7706d62042651c7f9194632ac0134f3f81c21ff279ec0551c153cee6bb8da09e731fe46518cab1c16010c3fd4f37893a1ff279ac78b10213cce0e188009e6320543f487690b721f72797c7fd091a21e42454f2d90221bfc3c54f2b81ae1ff2794c32502993c9e40587231b3218ca792c22510113c8e194839e9e431d1c3a48da49d03133c7404f1f8c9619341a94f1d8ff2103c2f283dc9d071ffc74185549e3720443aa87ed0f153c6633d828f1011380e40887e71c053c5e268851509d93c563fc882d1e2700a43fc4f11901217941fb87050c821832787c6a31d4d3c1e7838bc49e0b3c146094f0d9e0e2f1a785cf0717913c267828c149e0f2f046dc8bc29e0b303c6df8c109d4313d47504f0385820a7c1734f018ffe16b429184651db635846af85529d673acc5ec4eff9d662f6a77eceb317b93bee5f482cd17d53be6617833b18613bde1a9835719ee3b8a77ac2a904c13bce14f837d06420e9a778c7ef1de20a7c4094ef190261fa440a832106fa0e7a777c813053e0df41d24eed902606440dd83a09dd70d6c7718ee99b7a0be2773c0fd016d3b963fe84690d2a122a771c3310656368a770c1d306423b4276fc5b10bb53b762c088009db710e42218da09db31aa43538813057a202a757c815077e3abc1988da29daf119c06588009dab1d543ae8ed3873a204a768c7ef0fd2204c40a8ecf86fe0e7a766c24105c93b2e401849d0fee174a764c22b10113b1e404822910c608b2762c28304f2367a761c58b0b5a176a760c28510113afe3ab83651025394e729878b1b0a1be46d24ebd84fe09dc6cf4e718b3e0dfc1c488130e761fbc7384ebb90061fa466cc5b90bb5335e40a8cd719b20f0a702c8110fde381275cc67b016d3ade095831b029d3ad634886991b413ace5ea8dbb17ad3ac625c84ee9cbb13f472e4eaf877e341c1e14ead8f222042755c7f9010e04340124ea990261a6c753c73b0f853a9635b8da09d471f6c40a4ea189e6369274fc0d71d3b01843fc4e9b8f1e226c3c54e939b7a1cb47494e99881e18a274bc6750ce2368274ac04307f21fe273fc66f1cfd3a4e2f686e89d230b8c1708ce119ce367a73fc8150fc219cc73f4e8f84860d4c170839b0f863a3639e832710153a2e173886705c53a266908da09d0f35946d04e858d623682741ce571d0313546d24e7f9b421ac43cc87da9cfb1bdc37d8da49cf707c40fd8e0c9cf30f8c3fc4e778ee61dac3ff8371102939d61bf83a09ce70ac415687fd082a202a738c7550f9139be3e488129cdb12fc25a8da49cd70abc1724e69822a0532733c3810f522052732c1531cc704940958da29cc3205440987970fca1f746c587c89cbf0f1440a4e5d8a02049c6d28dbf1b45396e13e82751b3d39661e188149caf1ffc26785250aa9383e4018e0f0ba539562e988029ca720443c888990f1d394663c8c889bef37dc5d04e4f9bee2e7a726cdf71739392e6fb8b9a9bc337845344e499bc2299a723cde114c939166f08a629c8737845304e419bc2297a6f2cde513f137a66f489e49c7f37a44f14e3d9bd2278271dcde913bd38e66f489dc992b32544df4e37992a26f271acc95137538ce64a89b89c6332544db4de39bc626b2717cde31355377e6ef898e9c5b377c4c64ddb9bb6258a715cddb12c137d66fa89469c5337d44a24dd59baa24da713cdd51269326e64d89269c4b326c4924dd79bae245a6f7cdef1209388e6f789029bb337644794e219bb223c26eecddd1191387e6ee88c69ba7374c45b4e1d9ba622d270dcc7b1141386640787609c2f201c2f84e15901a0dca709c7d506620dbc1e24e118ff2009441180269c1f03d43fd4e0d8bb6200a705c02b0ff1382640885650eaa1e4a703c6fb0f2538163aa878a9c071da43c64e0185c2335c1724dff83361fea6fec7010f1537ee2cc879b0f8937e619783351b4537de5cb8db11731378652d8daf14b9) (ReplayFast.packedGroup 6 0x205a7c3cf871b3a36441248241048620247e587f91b363e644058faf1f723f0c40187fb06423dfc7ec83651f9e3f3440881e51f623f0429087050ad23d3c3c58f430c0e139c2a481950ffd3ee66ce8d910492090412188091f0e3f646cd8f9910163ebc1b28fb91f9a20447c184151eee0acc34a82e706c615ac40887050f163d0c74b87fb1b663d7440a8769032a1ffa7edc4bb09c93e1e3fe80f7048609041248fd703c60ad47398d5b0ff13f66121824104923f5c7ec87fd01ee0ad40f18e731ab61fe2739c7fd03c620244058d911b3a17943178deb01ae020c3fd4fd99fb23f5e120880b04923e646c88d9d1b363ddc7c08f7b1bd61fe40f28fd7082a39cc3fe80f71f0d3f667e6881104862024120880b04923e646c88d971b3a366c7dc8faf1f961a8c76c87f903ca0e841ce83491f8213d4400837f1bfa1ffc0ca87fa9eeb1ff46648cc7198a07347ba4fd79efe0c840f2810d029d3f562a987fe9fa70fdc3fc4fd18f760e727e7c80b0c6611f43174fbb900216b47dd4fcd83421fea7e0cf7f1f813f2e405840f0bca18ba7e4cdbb1b413f1e29481750ffd3f16627836918a13f0e0ef8f7f02c23f061908f629f7f11c42398f769f7b31c46394fbb8a463b727dcc0ff093e200a7dbcc4f1cee31427dacc4706ca31226fec8151e6235ac40185c104113ebe40986a31ef53eb60e288009f53067c3fd4f999f32140427a8f831b2236740f38fa91f5a3ebc401858f0b9237f27d9c08101ba32b40c84dfd8ffa03dc40982b11ab61fe47d08321073a0d941ae83611f6237f47d98f8d1f6a202412182e1050a1fea7dac8110e0a3e443c582490cf60b827d9c141031a3caa6fec81102a604440848dfd10121c147b54dfd9022090c1708f69050e37f27d8c15f0216054a7d7c19b0ff53eb62c6880303361fea7d5c32102a53ea62e5880303361fea6b5cd6b1029344e086806102a933f61ab8cfd06a5343e0aa883502a53df604782609a8b27ec26b89fc9f17134c40c4f639ec6054a7c8c0691f2134de183830b10221c1c4044f999f32173c07f88011b2e366c69b8f8b033a204269bc80103aa05841044d47901618b4449862a9a3f0a841558d9e9ac70b1c6664fa587ba1fe27c5c1f303e207d440a87ff1ad71da47c74fa78f96204a7ccc80103aa3e646c88d9b100621fc2e485c30ffa3e9c7bf8d6b1f163e94030810d1f193e766ec8dee9f4b1ff46c88f831b3a1fe47d28f9d1ac6205468f87fb0342204268fc7690ffe06543fd4d639ac61ff415782b51f02347c6a380f71a6e0b343e986bf0d860f3c25284a29f3b36746c887fd055e0ad43fc8f811a8e365c12482b11b36204c3e582ab05423dfc07b8d3710023e0c7c782cd1f3a20446a2878d05c60a1c33d88089f3b0aac150880105c63e7413a885f1f3535163fe80f71f061d5c6a28109021e1c1438088091dc60b8c7cb8f7d01c135166ce8d910ff23e0468f880b1f0606440b7816902e2367c3ff85550aa6351468788191a2618ac302880904e60b8a7d2c0830ff535ae401887f0ffa03dc40081d51ad601a479580830ff5356e3fe80611f0d35ae4018f83100207547cc887f0ffa03dc7d38f7f1b2236746b588091ab609247c88fa503063e326adc2e51c020b0c6ad8f749ad7200c43f880103aa35ac7cc4f8f8fba20526b5c8010ffa03dc7c18d6b0486356c7ba82c305c9396e59485ef1655345e59d8b3d043a088440b4d6b848635aa7c8c80b1bd6018431785e50ff1356e6628cc305c23af43fd4fa790fe20040ea8f991f0636446ce85070b4e3e9a6b5c2c704e60ba27d3c7fd10260ac407b8d371f4e092412188090482202c7bb862f1ad6356c2f285e70d561fe435686af01160f3c1e880dd0d86129c05d80c11f223d6c6dc82c70d82345c2514f9190260d8c77a8ebd0ff53e9e3fe881305620b941708e0105863dd413f87fa9eeb1ff47ad8d9f010203727ccc8011b2e366c7cc880301fe3dd27c5c2b1056a204c44687ca9f3f3e7c14f82a91eba367c666c27305c53e7e17282e104f63d727cccf8310fe17242e187fd01ee3e646cd8d971ee61ff44008d911b3a3dfc2848f9f06fe204c2d18ccd1f163e3408687f91f4e0abc15a8f819f023dda7d3c1831f493e2e3fe88011f160ad47d34ccd8ffa3304400838704923e7417282e11c020eac7ae8f95199a09ec7c980dd101201a40dd880b0322190c7cb4f9d99820aac7ce82e31d7a1fea660c80102de02ec0e34f9d90020b147ae8f5b02de071a7cfc8010ffa3e647bf81c101823d640e28d9b1b2e3dcc6c88d9d1f4205a43ff8f9f04923e7466082ab1f260b941708deb00d23e4472d82811016202440888930c561ee4382878a9f3b20040e281690ffe07040608f591ee63e747ad82e319ae396c7c488109f33366c6cb8f73100207e442f87ff1f323e7e3fe88011b2236747cf8f7f1f4e0abc15a8f8b1f1d3e9e3fe8fa501061fea7d2c7fd01ae03746f5806900c2202c3fc862f0bca20247d1c2431efa0b827d0c81305620c841cf4f9f9b36365c7b984f90b4e204c15883a1073e0d941b1835d1f3a204417282e71f120cfc12183c7101239dc33d87909f33365c6cd8f7f049220047b9885f0ffa3e6415082ab1f3a0b8c7cd82770ff53e6e4008f5b1f36367a7cec801058a3d747ad8f9b82de06fa7ccc8010ffa0b9417082c11f2a))) (q (q (ReplayFast.packedGroup 6 0x40c45e95033a0662f427eecfdd179d40c68188f0aa06740cc7864fdd9fba3c1a818cbb5206140ce5d990329fbb2ec47ee4dc5960e371281cd039204540ee81d9034a07b40f481b504fa09e412a7f0cfe11fbd41268248acf2099414655390509bc337848124e499c924112723ce47208d391672290549c87390c82b4fe59fca29147204e39938e38e2718c99d1c61375e6eb8df49c4b38947144dd79bae3752712ce251c4d375e6eb8c9a9c4b389448a8e2311b6388270fce1f1c3622ca7a3cf471f8143863ab83651025437e63a8c771ca143760ea88010b3a204c2cd87fd0b22078440150db83461fea807c5a3201d3ac60238eb09ca7394c4085065863e41927becdb71ef93dc620a8f709d873b0c4014ef59b6e3bd2709cf511c2537ee6fd8812a1b337cc22250d79a6e0c3270ece1d0ff9378e6f187fc9e9f3d3c4014f159e2a382a86acdb300f9434e6e08316a1a3071c40050cf83822002866cdb5020d432e1df8814a193161440050c78bb2200a862c5dd1005430e2eb8802a183175440150bf8af6200285ec57d100142ee2bf8800a173089c40450b78fae205285ac0270ff142ce2a787fea1631e3440850af8f2a2042856c583100142ae2ab87fea15315543ff50a78aa21ffa852c4890ff9428e3e188129b6336c431d50a18c62202a84fcdbb0d1d4276315880aa137370438f50999b6a12ca6f8c0951be1425e6df86f0a12b18444044dad9b5a03aa849c3c1102942461e388149c2b39dc70a508f8c5e202a846c6331015422e6de86e89b5736ac0374e9b9d362042844c78f1021421e1d18812a10b122c3fe5083890e1ff2840c48f0ff941fe1f287f8a0fb0f843fc507b816e1fea83cc0dd0ff941de06f87fca0eb36dc130507381b21ff2838c0250ff141be6d58420a0db183c404506b8c262022834c60d101139760988e5ca0cf05ac29887fe99f305440a6812b024a33e46d15065855a0e9a831c24106a5418637c8f42a0bf18a44054e679e8e399c4004f419b6e197a73bce771e8136be6d7815aa0bb0ab482dc24105c1416627a87270a2137766ee88dc9fcb3f9453750579fca29c282acfe514e53f8e7f18ac0a0a73f8c56150519fc62afa7f0cfe115d5413e7f08aeca09b3f845744fdf9fbe2bea825cfdf15f941267ef8af89fbb3f745dd4f839f062f8a7d8cfb1181537f66fe8c1a9faf3f5c6114fb59f6a312a7dbcfb718a53f167e28c60a08f3f9453a50459fca29da821cfe3158941067f18ac6a07f3f8c564503d9fc22bba81dcfe115e140e67f08af2a06f3f7c57f50359fbe2c02819cfdd177940c67ee8bbea05f3e0c5f2502d9f062f9a815cfb1181940a66fe8c1ca04f3f5c61250259fca29e2811cfdf160540867e28c629bd337a44fb501f9f6a313280ecfb718a937966f28a109cef0da473b8810a03704a402b8f8ca033204c1bf832107453ac602080491d621fe280bcdeb00d2018440587f90bca1a6c31450159eb6070a809c36506ba1e2a808c7fd054a030406e500f8ffa07ac2d3858f1a2620040868061032206d40704e69898212ec3fc80611cd1403626087f8a017139c69d84e4a0130a2c3fd50078e02401628f84e49ee31ff46f584131ee1400e3b48814a0033a046d284b909d13ffe6988da09ffb1c0438483529ff71d1c1ab4ff98ed21f6a7fbc72f10153fd626084bb098a1fe4030814e9fe73a042774ff188ca3b727f7c8151fdb0dfc4004feb8102367a7f4c45f08ca36827f3c3df0ff138be3ff8da51d0214cc2aa4de399d633c406f4e1d99ce33bc06f4dd3818a367a64ac1950ff537660b481710ffe15843b48def9d0215526f6c97112ed37966f28de99bd21fec6f68ddb1bea375464d8dd71bde37646ee88dd11ae32544e889c31c5602ac4ab4ded9bda377c4b889769bdb32544e98e3713a237b44d34ddd9bba374c70d889f113a387445788251161325664a8de31c5a26044bf8e2f133221344cd4fe594d63cdc5364fe38ff6068c55e4fe19fc2204c57281ef15cd3f867f0880115ca16745734fe195ca07545734fdf9fbe20047f0880315ee07d457a4fdf9fbe205457b85bf15e93f8657b8f5315e93f7e57b8f5115e93f765db8db717713e0e7c187fd17c20ad45ef4f8397c23b645ef4fb1980e36f46044dfd983234dc60b4fd7983e37046104fc59f8a20047eb881318be399c62e4fd798ba317c7e28fc18f4a20027e2cc5f1e8e31727dacc471f6a20441af8c489f6b311c6248fb50eae204a7dbcc4f18a23edc7a0cf4110293ede7db8fc51021365e3828f6c9ce70ac415a8f7a9f9705b40c84f999dc6397a7e8c3651fa13afe0c883771d7e1e2a7b3c35302a60d5c67c81091ecd333e3fe80db01ae20fc17082e51c02333c6778d9e9f0f36446ce82490482090c4048f8705b60b7c7cc87f91f9639ca7e6ce770ed239627e1cb290bce2caa7eccb3b167a17fc2fb88189f3309044058f991b22366c7ec8faf03ca366c6c88f990482202c7ec8faf064236741248fc31f9a204412188091f0e19ec16f82db1b2e3f047eb84f5082a20047bb86a3073e0dfc6fe87ff0e0a065c3c54fd99f0e0b7c16d8fd90ff93f0e7c382df05b63f0c3fe8fd983c6356a7e1c16110063e647e688110ad2090c4048f870cf61c143c583490482202c6c88d9b1f5e07947ebc3651f0e0b6c1ce87bb1fad3ee63ff8097013a) (ReplayFast.packedGroup 6 0x103c794880aa2d70ccc1968da2a2d3362c6b55167807a205a8b2c12d21313a7e21d8e9ea2c713b443b84e6a2c31fe4020820d00ca3aaa83fc80102da04947d64d2f8e421cac74050818ff21ff421b90811a5e41fa8afd0b31a5a42a28aec3051b45456e22e846310314566594820f1655455e516812d145545563d087231cdd44563829114a2a7349c8a95151a2a21fea7c5c4d11f15454e6908fd4a2a3066c4014f1f9a6e3c7c7fe4d658ffe1dc46b290b2a29f1ff47ad9078a29b3b8c6fc8f30a297082c77451498a0213f46d25147901208fc7925145840e39528a1c24319f945066188df9185d44fe5b78b6d226a186440c513d93fa04644fd512f825244ba742c6b51d09448e1b29122a27736d479051398e0a44547fe51379302030c4bf513596de18945b6513390ba0642898cd3d1a7642a269fcd3f1cf13a1e6948e869a833504859512f80ae053a896c7f91fce21ec83f512b8ed23f52894ce8109cd3ece7d987fca24f200483390aca1ff37ac87f51259e6a42c43a987711b41448e3de8ed2a2433fbc706511f97d2442c5f5511d98623c84617511b9bd601a4030911a9b0b3cd46c28eaca2373e942f2880aa2331a4c88bc73b0f9944561218808a2171af48854e938df23a4a889c2131dd144466478816a21f1dbc844510d87560d5a87ec8011cce3fbc87e510b8d763682884c8011cba42b2883cb6f0c3e2db2873cb4f1696439487351059eba0b9a881c7651e85439e5b28b6116f62ddc82a904717562ea48738e2717f637d27f7c5ad0b723fba880c241199d43fe286814ca1fb148c8564d6da0be423c6aa8d6d1b4143ee6f5905e9b1f42846c7905ea1f30a3433c88109e3f3c7c1228808a1ef202c34d864920bd375e2058818a04b40945ba4e3b96b22dd27dacb5916e1414e5978b409c4b38945a34dc5965e2d1a824d0491b893e0e7c19052a04f2a448295051952241426fecdfd15013f967f28a809faf285c518502f942e28da786c9ef140138e64f78a069f6f3edc71c4e319c6238e2812d025209b4134712ce25206f40dc7868efd9dfa3e0e7c1902f1bfb37f4814d0291fae409c7da8e3aa01f16a48074fb59f6a3ede6f68fb69bbb37746eb4e2b9bba38aa6edcddd1bb543a66ee90e8a04b3774812504d9bba4132712cddd1c4940de6ee90369e1b37747864efd9bba3bf27c1cddd1f0540be6ee902e9bfb37746fe50299bba40a27ebcddd1fad409e6ee90269c77377471d4fb59bba3ed27dbcddd1f6d3e766ee8f9c9bdb37746f650f58e9617ca879c74b099943c63a58400a1df1d2c3a250ed8ef21d8a875c33d061d377e19e811c9bb7376c6ef50e99bb62622715ce2b21d13e767ce89849baf375c4c250e99bae262a6f6cdd71bd940868108c6c993740846354dcf986e373a714cc351c5140ae8158c2c9beb37d46165031a062326a720ce411935439e8188bf29bef2e046fb50579702415a872cb7f20ad438e5a98b689f832d445b4503996a62daa6e1cdc316713f7e7ef8b38a07f40fc81c5035a07e40d2785cf0b2069386e5458aa0a03f2a2c5514de194823782816ca41205937966f28a289c6f37945134e2d9c5a38da6efcddf203d3e767ce89749baf375c4ba4e2198de31ca70fc8af1c3d388e4588e1ea03b22bc80e4dd5916240727d8cfb1185540ce8198dd4993740cc5fa4e27a0662fba7eecfdd17d937567ee8bf09baf375c4ae4ddb9bae376a7cecdd71f39408662d90209f8b31647e24dcf987e373a714cc3d1b9d374661d8dd0a05730048154df597fe40aa818cbaf206139065d690309bef2e546fb5057972637da727cb911c9d41565c78e4e9c9b2e34726504797163932725cb891c9541165c38e4aa04b40945ad504da09a2d0a812d04d167d38967128b30a09b38945964dc39632370a7efcb171b85373658a8dcca0972c4c6e64dcb9622372a6e3cb0f1b9537265868dc8a06f40dc6e34dc59612371a712ce251b8940de7128b0aa0732b8c81c503595c240e281dcadf2075408e56e903aa07b2b6c81e4f0795b240f2827cad7209d3f8656a904e9e1b3c347f0504995a23f82712ce2520913c367128ad2a07f2aec81f4f0b957240fa820cab720813ace55a9040a0872acc8214eff9562410a829caaf20a53f8e55690529dfb3bf47f1505195523f8a712ce2520a13bf65558e259c4a2a3a7c1ca931c4b389453f502f9c4a2a0a6f0ca571bc140b652c8de09c9329547244f0594a63922723ca511c8d3c265278e469c8b29347224e43949639126fecdfd1c853f965238e429c4b38947f24dfd949238967128a2ea05328cc712ce2514293f5e50c8e259c4a27fa813ca031c4b38944f64e3b9c4a27c271fc9cf1c7d38f64e68e3c9f6b3ed471d4e39939238ea712ce251c713ed671289ca9c6f26a471b501f934e38da71ac9a51c6938ce4d18e349f6f3edc7194e31933e38ca712ce251c613ede4d08e259c4a260a6f6ce25130d376e6ed8dec9c5738ac6f64e2592e638944ad4f9d9c4a257a6eecddd1f39394663b8e509c3f227470f501d913e387a6e7cdcf203937466e88fb69b9f373c80f4dd19ba23ed2815d02b204d3ec67d88fd6a05740ac8144fb19f6237f2815d02b1e113ec67d88f04a05730148154fb198063ec2818d031205940ce819902e9fbb3f747c15031a0623bf2819d0331dfd3f767ee8eb2a063)) (q (ReplayFast.packedGroup 6 0x139c44084e8a51f17f459d528d8cde19cc6d0528b853a0b0417251599b3e3af415382e0a3e747cc8ac87f8a51340c48198df597f637d28bac9fd22ea27ea8ced19d10214a1e26884d31eaa3a02942cc391df238a2941c6fd0ebe422a940cb3d0bf22cea93fc7ff0a4642aa93ec2ab1ce63d747a38fcca23701843fc84c1223549ee16282e2a4f33d7417152779bd63caa93ac35724e70eac7ab5271855e3caa937c5ad100149b635190a2a4d73a341a94ef586c63bd2831c31f20c549a638291151e4938fe86e85890b462004409837f1f4137863fd8285008241ea826c8030ad2395276bc8030b1a431a8cbc79b1d4534160aa8d050299490e16082e6a48b49149219196a3bb477476b50e7a48649148735033a48a40ca920d24123ba413281bd24123ba40da77ed24123ba3bf2814d1dd248240a271bce371bc140b671b902c9bbb47746ee4e2ba3ba38aa7ced1dd1f3937b68ee8dec9c73490471c4fb7a3ba3eda6edcddb1c7d43a68ee90e8a04b49048ee90249c8349147204e25a48247747124f83a48247747c15031a48a40c2815d24320553c369208f0c9beb490c6fa4fb1a4863ec2713d2451c4d3f769228fdc9bfb47749208dfca4cf49044f95265a48227d26f4cde9141d3fde1578ff724c134166828cb71b45498e2b49006a4c30ad415890a2a1c343841af88109cf73d4440a85b90b621ffc73d88009caf159c3ff87691cad485e40485e5242d497e0a68153193232ec40b525d9d2a00fc27351af90261d548d7525b9cee1da472f52598c3a185440c52578606368a92ac8150ed242da929c43d0982150a928d22722263b8a85ec8012176222485e524f9bd610540a651ada35a1fe2926c2150bce2022925cb6f0c462db2924c8152196424c67f837b1b4538b60cd8802a2270c148894fb59cee4222834c5e720d13d062f08f409c97411472592471f69379e34b8de58f463dea833c17120ce200271bcde91c6e284c6f289fb10ae27f26edd1dd1bb6266c4cc8de71c59491e5c191e3170949165e590091799490e6148e8d184d37a66f4924193d204444f551dd91b2477440483fd11ad477646c87fb0092235a6f2ca0d1bc938b68748e2ca2b345648ee8808a39337ac8e4523f84720d6a8f7d15723de20028cbd03320562fec5fe8bf7232e3f7291ec8131cce421a91ac7350e6e48d2746c3231d1a204a91dc7250e4e48d691a880aa4732ca410a8b2aa46f084c08b8ee8a02b40544004da99b52205a64bcf2b192e41e28b5c23922d548d640982bb1da53e667cc8814a46740741e48e1e9f4b1fe410690709a4b41f46928fa4a463402482d522f996e0642684ccfd1a120d5a916c35706563d9a915d14902a5416e157905aa453090c1a9522786ae218c1ac5225930211ac4bf518b902a457c8c552239b6a3b8a910cf43112a3ab28e9c50f23a613b44048d3723fd487e25e87f8a43b3a0429690a8a437066c3fd5219a29242b272ece5d2191485e1fb9068a42b15847014f4d85763d326c0c4e51b024602909c8110ac248463b790b09e333c6433b82e2a41f17bc82f520d821e482e0848ee2a41304940848154a3a7474c2764d23a106348c84252079aae35847f45205a2ce3c92901c4c71d0717b484551d5a3aa3a0a648cc91102d48060dc90aca3ff08fc1928352a3fb3fa476e51fb986244ec61751f9974a09245d1513ba27637e28f6c6a323da202a8fbc137148547d659e8861167547ce594821916553b5e874898112fe11a476b51f19302119c4bf51ef945a39745154eb7829e3adc0928da2a3db08f48f351eb89823fca8f4cbe917d60b4c1678d9ea3cf46ac34e82e0a3cb255c05189589daf25c47158ed712ad478e5b7886516d946863ff85610ed242cc8af91a09daf25c43fd8e2b21d225644bf8ed7239d4786094805902a1477e80e83cb1c3d46b640584132359477659485eb1655476e0d68f3ea3b3471476e51d7967a087c59d51d58ab61ffa8e9c87d09dd3fce2ad8ff2a35f46bc40951d1968a2d728e7c44d1be1473680e83cd1c3d472e7ad91c2a393121479551c789d6220c2724d099a12368a8e2cf2b109a038a8b5d16b06b5470e79f883320f146ce54a91b2a383015c05f8f3ea37f46ac34d869d1e9a202a8dec2a3056e367a8ddcce31b3d46e626184b71b493b1e04f8c931b3e33447635167808a459a806ce950082403427251b78b7a1da485451b592ae11344ac51a5952a46928d9cfe31fc1468e23491a2a363204c85188911f4d46be3cd85951ec946b6405864122e546ae76c86a50ffa0abc4055169902a1e5c8b451a98f361e5c6ec8800a34f3c4440551a59fc63f846e451a39e9611846dc8da0a34311546d0519f8ede3d0a8cecf35111e42ba8cdc5e91e81466602c805f102d465e5f486b917d5465673684eca32702946cf51919dc6424a8c7c6f72161463678c8285230642c28c5ce851d45462635191878482202a8c2ce810ede42a28c1c70510113f2622a8fc91b3d45d626d91749a7f1fe42f28d3f1e3945be8b78812a30315847409162a2ff1c042b08d2f22c545f621b843f1b4134b63cc87971d0242a48598d2d1ac236828bdc811102a1ffc3b48ead1e8639fc36286f70df63a8c8bcc7971c5d3a1e6b88e86a2ef2fa45f582c3058e367a8bac4d91b4945ce2f2905ea2e31a8c405516f8b321e6c7b2516d9bd6) (ReplayFast.packedGroup 6 0x4a728c3c6a3230e479a9a9c7af24794d4640987a11ef53e3e6cc8d951f1d4d3e1248241101610547bb4f1d8ff2130478e534d9002148c7f485931db947d671180191ba947e69a0934716f6415482b8b4b1df230e471491f921ce411c5aa8b7723ea2d145b14ea597d23a945f5534b855e41da9a4c46d10014d1e5a78b6516ce2d548fa8b48a537389c7ee8bfb25354d166c98f7a9fd702347f553438bca35b294ed3411b8a2eac5b192d316ee2dcc823904525394d065d28249174549ce939835aa5771c9439a8e8125224aec2774d8789ca361c948533f9eba424a99ece8d0f6648f299dce631ecd4ce68d5880aa32f20542de9196a42b48544084d659aca3a7e8af8da09be71ff46f98e9ea62720442af9312a66f428c6c68f64a633130421d93189cdf204c7b288971cdd45568aa8812a66b2d148238b6316ed4cce6b990a0a3ab1ffc6bd91d4a663399c1bf8edca65f20043b4881506fe3ccc9568fcca65b19dc404532b85ae424a994c2772629432680482e701e61fea780cf0121914c9e1be829f1ead4c9633888089c7f168471f87fca16b382c41390b4a6470ecc1ad5221a44220428cfc8110dee467a990d14921913eae79b85191f554c7e121828505620b8298ec321244d4ab66778ce125594c6e7a1854909d9451669d8f3722894c662958542a62f4aac4045315858a0b9a989c8110ed21fa47565311900220541bf930fa0fe3e62753ced9055e0ac44058ea710254c360788e0ea61734dc73e922306b54c268488f57067e0b9273dc2051e6e39ec70653078abe1dc48585305a0121fec07982e0a6071fcc34d8f7aa12b425440453019ce60b5c7a39092a5ff157c761527b81e6341c68f827724f54bf613f90749a0f0b94170827f1eb942be28c85691c1946b601f8047235a20228d5c0691e51337e7718f9919be424a6ebc4071bad3b6676c91ab0ff9472e6f58ed901aa420a8decb5723ea2d5297ad2f5102206843fd4f938ffa3e4c8de82b70102472a76ac81306520ab47694ff190021e8c7f852f99a3e3e4a69dcd3b0ff547563b791d4a5eb1d5497a880310264be424e87fd03d20ac41908ed4a5f343843aa881325f207941909086a5f31d5497a88030ff6204c97c82b1055a0aa414f87fd1db242bc6838fef032a1ffa683d2f51006126c24b880b0eaa204c73387fb0eb61d6429f85370a7214ec7a787830fd21dec40a837f10023b748568fe908ca11c46dc8d9f00fe341c27284ed1d2a06543ff8fd523aa4a1c8e78d911dce351c7604d07833e1fea857d2f51006147c79b92f5100617442e292f90eaa204c15887fd1db20e4415482ad0726399c3fd8d3b0eb61d648578809244e48a48a182850486341c18282e31b460eac6da88151e424ac47b950af8e0a150429d87fd10164bec85790a4a5f73cdc927840f021a1fe2857d2f5100617442e287fd0eaa204c73387fb0eb614dc29c90af10020dfc40a92fb1d463a1c0ca8fd4a5f71fec3b481950ffd42be3fd8fe90ce242bc3b881950ffd42be3fd81a1215d4be63aa881303ca1d5440983211da9401e1fb9006a5ef364c75152f583361fea6e7c77d09be42a28c1c041230600fc74a84e49f633ec46e74de99bd22892932cde91445376e6ed9264a5e7255c4ac91e5239e1ffa8d5d1ab057e204a69dc0f50ffa127c07d8802a3a7142c8e94ec781263b1a6c1cd831a7549a669b9268a5e3066c4014de79bce204a91dc729247548d639c9234a01b011c80651b7a36e1ffa7a6c1ed1e9945b6206916ca507130c94150afa15e20428e1d1c30ff9448e86e9122a1ff044487f51cda39a1fe2963d047258d4bbe7a38fa6a5db1cbc85152d396ba2d7c9698b56a5d7200c28f87f51e9d4ba639786431d314b9e409872f0fc63dea972c3f309d13c763fc843d07ee3c72971cf471cbd4a0e39985e325053a963598ea49f8747cc7e1880a9f833f0487352d1a5a21ff2970d0e1071e3d1c73752df900616b486352dd90221c142b48f34a5b339dc96c52db9e8e3d9296ccf470f9e3d4640a8f511cb14b5e53d906714f9472e3fe81cd23953a266b48e89215541de83b87fca5ab1db46d052d396aa47d48294d3d96f2393c95e91f89a77369469d8d3d21554b460e6914ea59f0b2440b52cda0fe368a836cf471ce5425684a889320d944063fe806922014b2e6ad87f8a5933a0494851f9a50a47e4963cba91be94b163498f7a9a831ffc3b48d4122554b0e05e8dd2a5831f3c75652bf9c9e37d45d492bda08e39349238b729ab71ff40f18d5aa5771bdc73652b990261a4c6f25077a0ee212c79552b799aa367a95ac8590a214ace75192b1858e4ac2895d12b0ffd4ac6161910b1b66367a7c9c7fd039a3e4a957cf471f593a6640585e51d314ab66528d9ea557090c14282e09a77360c69d8da49ad342a46b490aaa15f42bc44590b0a553092417052a78ffa3cac79f82b91eb54a9673b8193214d4a8e8728b7b20aa2eac5bb9047175240c45b99045174e40cc81592a197fa3bec7ee529f902a1fe494b8e231baa3d7400c8eaea53b2ea45d3903124893d2e4c0897f23e23d2c400529b97f24a667d88c32a52f1fe471180171ba9499e4ab809512b138f671e9266a52b28b427b8a2a9beb2eac8188e271be94a3e9478b3ca1e319f41ff90f10cfd4a4e1db82e2a5174a2c8ac8ebd24f5361e6c38e6ca523)))) (q (q (ReplayFast.packedGroup 6 0x4a266ee8e311e1a3f5c7f28b83100615a45829051209237145b192d316fa4a245bc92bd26be3f0c9b09103206249148e6936d1c4a41148de9024a7b34a6c6e851039b4a39f488153d7a3523a8a7bcc8111b424a347bc51e583c646fa7c1c1950ffd34360ca87faa227044c889507d9016428483e8d0d24b14d2e034934aa087398c8218da2a4071bec3999202a6ef03b49bb5043870a3eb294ec10d253941066f48f0526ce4d748748e33247228145108a391e124da454f89711f3a38c47868a1d146a390c9b88a9b2082408c82593630ff63f5c7f28a9720863c1c6e393651bea4dbc6e48fe11fc63e0c8f28aa4a7ab348469390a6a7a70f641eb84e8a77f2e0c67493bea773202c5c193b8a7a34a1c7c05147a38602ec8a352b7a61a204c7588e7d237e4cda8a3c7fb10123b1411f907b2172451c67192b6a79f07340868191279b018479f81b51f193e963978d2f1f4a202a9d3ce31274d3e96276916309ce04443fc8e9500c63e92678d3cb0ffd378e4098ea521454a2682a8e4f248e2dda725c1e31e6e043494e4e25a6be4b5c7128b5f16f24af4725936126da4a2270ece1d1bc63962673cce71cb233c4675907899cf339c6779078a7971fec424907aa7933a8428853c79c6648e2908c8110dea484285bc8110abe42da9e2cf531e654f0e5ae92a2a78305540da80e2a3a3474495153bf96da37d29dec55f25bd4eee40185651ca94ee68838df4a76f200c2b28e0c9f93255c4ac80a51f914ed669d80f1218d4ece0eb92a69bcb204c3488de49e5b3cb44084ea59db21a6c83b806910153dce40a8e851ee542de3b492209ee720547b990b70f321dd46d05343901610ec9a151178d36445a996cd3706124cb4702539b9d6a4e6c6d04fc992ae25648da92671f9147a68f48db31d494ec628c90c4a75338c49d450b59bc2329c85a53af8542490a9d6cf3721894eae07982cb0122347c17353a5a74a41229d4d049274f3c349d2cfc120a14e8e91c8e331c6a266c8f88ddca08f411c9b053a19c623c329cec8130d224e729cfc79f1f4d4e763cc8fa6a7371e647b253999eba0baa76fcedf10054e5e516812714553b7e3f28edea7273f5c6e48fe526de41445a5904927254e563b89088a34b46949b7539396ce4e429c7c0f3263d388e19b823b06b537563fc8dd51c46003c0098816a72337145b192d316fa4e428fad1f50ff14a06404934718723be47148b4b1bea4a049c753919bee4afa9a4d3491b414e3e8838da0a71b36f46d1538ba08a4db288cc7a322314d569aa8fbca713371c9b24d3d945a4524515535b90122d547ec935aa367390c6e4937123654a064048b55250234f29c3c981258625fa9adcb6126b54b3e16592cea70b390c9b8538390261f943cd8e6ea7030ce46d7537f9b924dba9bec85f21214dee0bd8faca0e73cfc4279072a6f3398c6d1831902a14dde05c8f3ea6eb0c6418e8da2a6e740bc7219371152a3f8c81e8dc726ca37d470dd36f1b9249067f0904f159641448ab8fc19fae3f9271ece811d1142d685a87f8a53b01840a64fb19b8a2d8c9698b77257a2dcc9b090451c4e4db45fd8fdd17f23ec477c92989f873f0c94e52d39f864b4a91cd2391c794d069a08fc0a5474d0495152d7a5ae48e47e19240a06f4b5c91c9036a05348e48144fb7a4723eda718d2391c61370e7e18dc2a04b3f0c96b92392049414e7e190529c834d047204e25a5ae48e47124dc59f8637127c1d2d724723e0a7efcfc31fbd37f691c92d71bf93f9696b8fe4a05b40b496b8e1aa03f4b5c816901ea6e34b5c542536f9f862cca9b6d341174d37a66f48a3c9bb7376c505536b9bd228fa9b4d2d7150d4d9e96b8a88a6cb3f0c59a53639f862cda9b0d34117514d7e9a08baaa6bb376c5044e5b96c22d145be8e5aa693260489b9348a66b005485a50e7859a1b6a7ddc8010b123eea890d12110053c3e40985ab1e1d37d69a08b4f16962d9c5bd90551bee37d48738ba9237a4cd2876d0ed0e853bf696e867710213b3e7678812a4673d3c8608d3b1e993cb633b8f2ca04f40b46ed8de91f8648e496b8a3d1e0a2a2454e90e91c6638f45058a1f14723c245438a992082408c8258b37140a286c51a8e43150a2a548218f071b8e2cd49a38e1b206a370c87187f91bba38c47868fd71fca409c7f08dc916662d2c5b08b7d1bee4afc5ae8b451b8a3f6482492331df94d6e5a28e5b96ba4afe9a092bea27b026c0508816a4cb01a40a84e4b9c76392a71bcddb24724b5c7e193411412287c51c8f09150e2a6477f8e2b1c6638f45028a1b146a390c5428a951fc640f46e38b3510022b3489b8fe11bba37247188b331e1a2d2c7eb8b611fca2df48288df7209237145ae92bf96f24afa8f9c80102de200405d8f329bcf16646f34ccd858a33326f7cdef0ffd374e6f68ddd1c3e26044bf8f4b1956374c3fe502d9bd240b48f988011c6e4a5452151f39bd2455c8164de99bb637a450491f30ffe499489e8a12a3e7376c6f48d4514113f0e7e1880923e6396c405502d947a40b2830c8110fd61d4483053599d9e204a65ac14d02a232d46844ddb9bb648e64e28d3b1385396e72d92390ff147fe69b870123fd34f65b08b4516fa2d746fb8d3ca6af362c963cf8f1eed34069a08dbf1a02369459d924b16922dec5b0905516ee4b1a9aad28519354a764058b832496) (q (ReplayFast.packedGroup 6 0x7fc0fe92cb159a4da45528a8d14263c146a2935d1002455c51c936b153a3acc811913721d2266c9e38a05143628d47238a991dfe3c1c6e69389169e290c9c28a951fc63f849bf8b4b16ce205462b8c651ca23ef464d9285205a3c2c6e1903903c620442ae8efd233e3cd44048b571a6e1bec8ff8b6110162e0ca048db5021248246d2901b00ba492c68b91d0a8132054771824306a9501e4098f050aba500c70693f5093a1fec04181e31a7646fc2508499100220449b392cba1c21d443da87ad1f96403c8a687f92596501636b927127a14b2e69b870506aa090c4045367902a20442ae88131dfa467c79a8ead101247fc73b880b261e4ff47a38ee326ce3e9aa01d3f50daa4fd42e18f5310261fec04181e31a7646fc24e88011e0a157499c90e11f96500c8588e770a923abc8b182d92595500e40093f51e0a15740f188130ff6020c69d91bf1ea6170c99c90e1102220547e58ee31a6e1c141aa82431011500624e8d3b0ff6020c0f19270a673204c7b28ead1e8e412e73b930ea7eb1fec78281e31022157440992390336430482685b90b4e4fd418e929d0ff2412c33b8809060a48a2825d04b10214fd640088150106078c40893f50cee2024366911d21c23f2c77192270632090c9b1511da33e078c88e810927fa4ce288ec809102a3b8c88e922710c64ffe18c9362a7fb204c6da907f248a4bba88ec809102a3b8c1218354a7eb205440081e310224fd48708fcb1dc638dc858854924b613b48b181110ff206440db8d129c6f34dc38283551b8f090c40453f59022204c79a8ead23fe39dc405930f0d363d1c9fa9138a09744e49f690b09f9704247e553639dc64d8c6d152399ea6080c8605369832a1fea8ffc70523fe20229ecce4d27164f629b3ce8d244d4d96034832519693e5e1aa8f9706064de29b1c30306a94d867318f8ca6bf365c3fc4f058ffe06543fd4e499f1a3cfc09281bd1f3140ae1ad814306a93906720902aa6d74dac7244de99bd23c12786d36b1e09376e6ed8a209c73376c50f535da6ba287a718ce311c713ede7db8f0c9c9f393c9af4e4d9c9a4d826e6cdcd26c5372e6e593649c9339249b34f059e0a4d9a723ce4726d13c2678493689c6b38d491c4de39bc61ff2752c69d1d494f369e687fc9a3f347c3fe5103a2062042821d04310014cb62b2932ca623079498852f9a5f21ff29d5c09927553b1e0f68fa099bf337c40a4dcf89c6373a646cc8d1d8d4fe69fc88029fff3cdc7ff5271a4e21ff29f3d3e710054bfe97f8802a77b4ef44015377a6ee1ff29a5d34b0ff944662cb9118a6df06543fd5327a64e204a8eac1950ff537ce21c8df2a60f4c1c4084d799af24752982c67726094c0e9818812a15f42bc4014dc98222132a9b8ce8d0e7d390e7468740a187430c4015383a706204a889c31d222541ce83987fc9bcf379c4094f4d9e9a1ff27e8ced91fa138668708e18a5db204c2d492ec9c672b34400913721d238cc91c8a05143628d47219371152a3f8c7f08dc926de4d7450f936b147239249b38a9d1d66408c82593631e124da454c8eff1e0e371c9b28b4f16ca40b47858fdf21c638da976c8130d464bb2837c40920dd4fee40a87ff0b7220442b4917b27f64302944ca2d026228aa9cdc8130ce64e6a66acb05133644dc8748e332472376c6a28a05144228e4784936915323bfc7838dc726ca286c51a8e4326e22a547f18fe11b924dbc5a588110ed23d0c37d8cd5251238a488e91fb099e3ac467d926899ab03cc041895712b2499c05780a524d2335468f53fb8ed215a49898f431cfe137c8af517990264e747d3917925194fe62d6858f1c193ade03483251d6d4fde0ca87fe9cb720245ab91d71cb5347e68f92d09e631e5c79853f190261e649f853f59d1a3e9a9f9cbe925622faa9f8c6931f4d4fbe5b2934716ad3ffe281813102a5391672293709d0f3a1c6b88fff214d4f4640593d122c54fb62a49162a4e301a493853dd8ff609e49ee4f838b723e0a9f5c8130b1e4d42884c8010b1e1e8488453e9822206429f3c5a91d954bde40a876925ee49529f2c1b710014f8e8338f5f225546ce546902d1e163f7c5218de91e0a4d9c54e8eb32046412c9b18b4f2072067c8d58a131706286c8d953e18222042c274529b83c604340459132a58b1e6496253cf81164f3a8c7c765231d415682a935ea6db412c9b15349902a1da42dc8d8d1f1e42728efd1df0ff148964bf922526913e764b88f9ca48f20543d388150b7a35aa6fbcd612165415e82b8df7248e2dea8d9d1b31be946d68da8da112ae11544ac5045a51a3ab266cccd910054af66e292d316c62de45b992bd208a4d849b6929a99b3157466c53df9006156466c53dd814a41ea6c6cd8b1b1a3cc26bfc8110df635fc7a14e379c6e37d488392f2a7b71c048c05025a6361ffa8ded0e326e54e4e4008acb1a7a3f849c951c99db2472276fc8030b1e3b7a8d9d36f146a46ca901c751240538966f48f0526ce2a748168eb3207e3f7c9ae90e91c6648e45028a2114723c249b48a991dfe3c1c6e39365169e40e450d8a351c864dc454a8fe31fc237249b78b4b1bea2d9c9c8904920a23f947eb8f0d1c6237744ab8959089e114c89f53a99bba4ea2922c7230e663692861d0c3110a431a9c1c58f270540c640185190b4e38327e1ccd11dd14c3628c85a72619) (ReplayFast.packedGroup 6 0x48de08786fb1a6e2b345468d4526ba20048ab8a3926d62a74759902302c22c149b6902d1e16370c89b90e910264f9c4cd93c7140a286c51a8e4715323bfc7839389169e40e45ab8b6520ae20243fd80831a7620540b2815d03c6290c80d9385152a3f8c7f0937f16962d845be923703fe39248ed8d1700d22d144058b8316ba41545bc92a3208e492c73e91cd1f3a4e847eb8fe520a241248298e3b271640cc9508e40a46f043c73b8809102634ec0f187fb010646fc0b093e710b605744008ce7246e1fe467d8deb00d204d44058cc11d8a48141a386d71d921c8c9228e811d6241ec79290b9042246ea902c80904860d6a67dd01b1012020c9bb8f3f1f1a02ec0de81b51d8a3f3492d8191197e0d1c67d9204a46f043c3fd808303c6018491b80411e7e3e341b380bb037a367c7628fcd1b8f338483d53399e0a15747568e771e6a3bf44098eb71a76078c3fd8083237e205462b8c651ca23ef464d928510224fd40b093e726d22a945099339206234dc40481e30ff6020c40a885b02ca05744008dc703fe475c084814122d63cac79f80bb018202fc7628e9da2ce3a7440b51d79002020c40a81ff16ae05845828acd151a35149ae9157147244dc874899b278e281450d8a351c8e2a6477f8f072712290c9c28a951fc63f849bf8b4b16c24dac54e8eb320464db45a78b65101240b47858dc32072216c0b2815d03c6406c68b8b4516ba476c034880b17064a8c9258243261539260f1810d00c2476e8ed8f8c9b8f34dc40981e3010646fc40a8801261e3d1c7d38dc700d208fc724920b06b5371e405872304864c2a99ccf530b864ce275bc81518ae31947288fbd19364a14782855d1022204c9fa816127ce216c0b2815d1002078c9b490c1209a3d4c2d38eb721c21d443a987b90f6a371c33b86790f0e1fec404808323ae043c1828ee92226406c8a587f9101617bc3698e2321f6500a8ebc1e31002020c7e590d123ae0c0c6d18dc11d02460427687f9022201849b051d784860d6a6e3d0e10aba05848608f53160a216c0b2815d100220446e38345066e43448eb90b10a921fec8b187f901e64f3a8ebc1e31002043c80d90e11dd22b345528a8d142635149ae915714724dac54e8eb320464db489b90e913364f1c5028a1b146a391c54c8eff1e0e4e245a78a43270a2a547f18fe126fe2d2c5b385b70b6a40b47858dc320721574382877d10122d5c889914b04222d843fc880b170617bc3fd80830322419c0b780f3050a500c68f8deb1b72475c82f909d168a191c5ae92872546429c883913f089636826e3c1e31022371c858854924b613b48b181110ff201840458f8d21f306dc0c84dc79a6e1c146e3835aa1a320040f18ee3066204240b681251f964d8406890d09d6f204c9fa8161102241342d38f050aba43047a9881527ce216c77e919f10123adc87c87fb0d9a4ff467180610082084c9348eab27da3d0a671c1e31002043c80d87fb0106202436690f90da603cc93887fb01e61fe440483051b7a020c42d816502ba20040f188131016090c1ad8337280637ac09a8cc11d921c8c9228e811d623c9485c907b0422338c68f4ec9901620247d38f8120be36642f78e811b4a3ac479254038ff603cc404937720e63cac8b3881701823a76646907aa4d301041099268a7fb20248cf88151002078c9fe8d3706064c6c7a181110a924d848b18e9ca7fb202440081e327fa01a411f835b28063b8a9fec80903c6202c9fe8ee304860d6a75bcefd10123c142ae919f10264fd40b08811209a169c8608f530b6e16d440a8c5718ca39447de8c9b250a4f9c582885b02ca05749b48aa51d5a3cd473b854b0a9234dc37d8eb71336205440985a71486043c3fd808303c6200480d8b571012455c89b8acd151a090c1ad83371d921fe4648806904164ddc8b382851e4932464ac8a131a8a4d7451c90e9278e281450d8a351c8e2a6477f8f0727124e1454a8fe31fc24dfc5a58b6126d62a74759902326da2d3c5b3902d1e16370c81c855d10162e0c4b88ddd27423f5c7f29051209237145ae92a32496369425c84ef07e20fd489f4ec990120184020821326ee3b24648802c9d6f34dc40a880103c63c14409930f1e8e3adc34d880b00d208fc1ad914d28070cc408493609d6f34dc0f188131f4e090c1ad930b229a0cc439181091d6e202a9fac7fb0336204c3fd808303c64fd469d91bf094212649b488111e0a1574a018dbd021e0c74a0485b919b240c48d5814d253a37ac3fc920f0cee1b143688809244e50043c387b527a150062dc88110ed21574409919f27f645e419d87b11f11483e40588110aba4c4c70190e10f6a34dc78f920f1dd150269fa86d528060c7408781e310223c142ae881328124384a0090311c1a46ac0a6929d0f6a202c6f587f91e220c141a98ee9259717bc87b540190021fec0419403021e078c9fa831d281243840c8816f1022204c40a849d1a763c142ae8f530b86500440592cb216215248b187f9253a356c39d927ca5970c7489c54099e0a20442ae91391e69500e40987fb0106078c4008f0528063364a0492ca9ec33a347b054098daa4fd2965c8110aba4c4c70190e10f5a34dc3828fcb229a0d541218808a80f4a1c6b25403960a4fd424e88130ff6020c0f18d3b237e128424c880110223c142ae8815280640c470686d5280e))) (q (q (ReplayFast.packedGroup 6 0xc641219362a677459c83d4f739c923c14409858f0aba486c96f50178a323cdc0f19016a45f0d4c91683051a1204249174e379e0a39249fa88130b1e078c2ae8efd101238dc69d87fb010646fc8d886d51d1a3cdc4088f3504863ff271bd21b25bd4fd64098f050aba4fe40cd87fa9c9339244098f050aba4da40f1880127ea14642e287fb010638dc7bc86d521c23f2c40887530ed23cdc70184df0e0a373c8af880920ce064408782431f2e37e47718f729c6f39243fd8083093a34ec9fa85191e6e20040f188111c6e43849e78fcb0ff24cec40491c30cee469a8e1c1e300d20c948d5926523863e4c08781ad037a337a99dc80127ea146471b90e103c61fec0418fcb102a3cdc99d8319063a090c9b14e37902a204c7248d3b03c61fec04191bf27ea172c28c8efd21462024746933a9c934da4782880127ea20442ae88131c921da42dc8f7921c21d4471b918b1cfe457c74086c725ed462e40887530ed2380c26f918b0f5a430c0cd87fa9c6f16e440885191e6e078c2ae8e370cee1fec40480831f964e6c18c831d04864d8a9cdc5191e6e078c72592270ff2482c0878305235605340c88ee906a6202c6f58dd90bde1c8c87b4e3783c62044701911d0e0a3f2c71b88089ef316e440887691e6e157440993131e8619cc33784df0df6457c7bc939b1d6a3a149ce85cd28023d82724c80127ea3cdc0f18811102a392433b87fb1012020c6e590e11f96439c18c831d04864d8a873c6771012146479b81e3244e482c18292289b97204472486771012204c6e585a90d3a20549fa85191e6e20040f190a31d1a489c9058305245139264098dcb0b521a7440a93f50a323cdc40081e310223c142ae911d1c9243847e58e3710121c148588e7726ce3a34192831d1ef6202c7718f470c82439c84853678a323cdc0f18e4b0ff23c4440591ab24ca043c1208d089c9320448518f351d1a44e26e5d3f51e0a204c6e5881121c2200428c88151e6e078c72486770ff62024041933b1f960c6418e824326c5392687088150a323cdc0f188110aba44747e58e3710121c148588e491dc6405e087831d2356392c4058f110ff1392673b8f370a3220540f190e1223a3f2c71b88091c923a34192880b0d363c4432086db0ff2405c166810d20e6432c0d481909c93146479b8e4b06ae1fe47888241101538de71b8319063a090c9b1511d81061fea71bc1e3244e482c182824306a5482e198920b1cc9372e4088acd26d22a9454693f50a32290c400915714263c146a2913721d2266c9e38a05143628d49c28a951fc63f846e587fb01063bf4404855d233e205479b88130d9a38dc99d8e8d06320c9418e8fa71016447472487f90486480c9b18db51b4a36643698f80a6773cdc40081e3244e0cc4195922904860c1499d4e3781e61fea6e5cacd26d22a945468a131e0a35149ae880122ae28e49b58a9d1d66408c9fa851914863c2454c8eff1e0e37346e58b4f1dfa2d5c5b288090aba467c8168f0b1b8640e440a8c5718ca39447de8c9b250a3cdc0f1881110263cd437d91ff10162e0c34d9139048638dc7468319063a4d8c19c90a326ce36d408492090b9a07fc6d2901b00ba2c1468b924b26fe2d245a28b6127854fd640081e326d22044782855d10264fd40ae816510b605849f38eb70ed216e466c90c1206234ec24c84a10ff6020c8df91c122f243843a887b50f5a3f2c9e787f91b1619dc36286d10f0e20247518f8927a2460419d823f1b820d6c92bc30524ad362e4008f050aba4fd40b08eb70b72430469d881110264f9c818936902ba059442d87fb0106078c8df91c122f2438466c87ad0f6a1d4c3a887691c06362c3658ea29b171c144048d37100234ec9e787f903c61fec04191bf094212642dc87690aba362c19d83bb21a23e24087914b0d921ac440594071f01362e38288091a6e090c1ad51798aba16e486087fb1a763364408876910263bf48cf93131e86202433c86c51a6e1beca00917906b61ec411f82391f12202c6c592451d023504758913d20f53ade75b86d51022204c99c90e11d6e1fec0418d3b102a3c142ae93f502c24f9c42d880103c64da49bb810f032248dc2d381471cf63cac79f81bb280a202438290b105b23f32a02c813021e438469d81e30ff6020c8df83052226452c77487f91016104c39d85ef0dae417a91bc10f03c620043fd808321c23f2c40887511a7646fc25084990aba05849f3885b02ca05749e7923720361fe41a28337068e3baca0287f9100243843fd8083032205bc83387511a7620248a582111016347c36b82850bde500c6f5905f21421c8c94391811cfa1df475893dd214d4dde0f188010ff6020c8708fcb1a7620542ae881102c24f9c42d816502ba3b8c91b85a7028e051473d93771e563cfc0c880c1017e06ec92d8cdf21623d6c69b870519960d6c40482391d3948de408875121c234ec0f187fb010646fc25084990aba4f9c40093cf0ff248dca02c3f70e0a139c85885491c1a1ed4a025237900234ec9e787f903c6020c8df88090dae49c4121880b06b634dc9e8872323014ce675b86d51dfa2024782855d233e3adc3fd80831a76205462b8c651ca23ef464d92851022204c9fa816127ce216c40081e326d22a945098ead1e6a39dc69b9339021e48dc2d39031028e39ec75485491c3a202c95b91472295) (ReplayFast.packedGroup 6 0x16b484391f3100241fc9f38ec51b3e47046708cdf20f6043c77482231ffa0d6c0ae833722ce02e41688daca6d31fec0cd8dff064220547889233110e07a470693691da60e9c2c78feca6d30ac46ff4f119bfe48cc44387fb1e22066c9b485b9032a1ffa9b4d3691ea60c841b183610ff6020c0f48c970ffe3fbc2d68f57100241fc8f993e720224fda64bc1950ff54da67a9836306c207a4152838d1d5e1ffc2dc85ad20fe47cc9fbccdf1b3d3c463fd819b2466221c6ff90c11e224fdc36a93689e231fec0cd8f112466221c7a78dff24661c149fb832110121c0469b8c9704860d6a64bcdff03d21fec0418f2b00ba325c919881506c60d843828809066e3b8c19c8f31071e4d14400907f229e07fc9b34f3183d21fec40a83210e0a20247ab83ab050a090c17653f7a7ee1fea788c2b11bfd464e4ab895924ce464a757c1950ff548ce3fd80f3246549967a9835d06c23d0c73b93110b7206543ff52338ff6066c86d8dff03d2200c919880b24ca3cdc28c851f06424a743fc8eaf1e2219dc404931d1e621ffc9718801277a0e9c769837f1cfe20529dec32121c20d741b08f432416400a971cdff03d2200c7888eaf1e621ffc19092e31da6163c36a93bca5c73c4433b8b57160a2a34971880324ca14645218a131bfe07a43fd80831012147c79b931d1e621ffc6a2935d1e1a2a748168aa51d6640fc7ef866f0ce6489487490db0b5a4dbc4cd93c7140a286c51d8f0915323bfc81d936d21c60c8494e87f924662e0c40589711ca243841ae836106c6467c62b8f431f921da46ee8815274247a4771920b205e36d40848acb270a3eac7838a95024e32e49c48fe3145a387c5a78fe1206e4b5c5b2937f1b8a4b4c71d905716962d8c5bc8e4d27162df47278e271fba2ff4720935518ce4794901858f248a36943d087cc9e6306543fd4f8580ae038c64e8f849e23200c93285191bfe07a479b8321253a1fe428f92331016436c3fd808320263c4479887ff1c06090c9174e03902a06847014f31832a1fea73fc7ff0b721da49018e7f22be133c7408f211e614dbe401849d1dad432e80487ff0ff6467c3e687a10f463694800928d0a5a3a546d990ab232641ea757c2b11bfd4d9e13c9167102e027c83d4ce199c233947a84ff986423fe2932d2331006436c3fd808325c637fc0f4832124ca1ffc9b38eaf21960e9c7698fef23ca4f9c9a28d5b10024dbc3fc50cb9d5e4d9c93287ff1bfe0c84919880321b61fec04192e303d243841ae83611e8639dc3b48815219620049888ecf1ea647949f390c11ab6126425086d11e9a1fe2865c8030b5a1b548604eaf856237fa9b7c8032182126425086d10d8a3d347fcd23d20323fe440a4f4da2c6133c26a880b240649149e85367a4ca1ffc6ff832121b61fec0f4901326ce0e9c76991210f7a068479a5367856237fa932c1950ff548ce4018dff03d20c7c9198f370a32147c8d592650212043c684823f101219dc9b35233a1b637fc18f82bb10061fec04181e924663d349f38f571fde4dbc3ff53cf9a1a1ffa837cd0321254b8e0cf87faa6d343841ae9312a6973bf44044dff9bfe067c3fd504d8a324132782cdc525a54d162af93f89bff37fc40893450ad2204c782934b26d2147c9fc87ff032a1fea9a5c19b0ff54d16401819b0ff54d569aa88149bff06843fd4f059e0a067c3fd4f059e0a1ffc0ca87fa9e0b436c7828801102637fc28f87fb010606840cd881127ce4d14079934aa42b0c941059239821e0c1477453459bfe204c86d8f050a3e1fec0cd93451caa169c86085b9102a16dc91c80830342204438092150cee20247d293e71002202c322869b0e9e0cec97190e10ea241bc3fc80f3279d41be40593d107ea41ba971c8131e8a4b8c7d353458daa48563fd80f3100248543fd81a11022436c4098f051bfe147c0cd93e701064d2a90acf050ff60684408870121b642c473b919d21c2485440a8f7910263dcc6ff851f03364f9c400880b0c8a1a6c397874f06764d14757923921961b6a757c51f1a76126425093cf1d5e1fe29a2c8130b4e4d148ca4dff9bfe200a865c2cd21953abe405864527a14b069608e0c9e0b3c140cf87faa6fb2054771937d1d5d3c167829150a32b3a048ca4f7990221bdc9094f7390221bec3a8919ca7eb44fc95e8dd09c933a049f04f05a6d206843fd5369a6d22044782855d1026078c72485ad0b1e4fd479b8f730ed21e6c7bc918f0cee1fec4048083276a46fc90d8f7b25be3a343629227232e0cec7c4518f90261e6c79b858f0b5a20442ae918f1c0647fc6e7880b0a5a49149814f739ee61b5471b4cb79596389271bc8131ee634ec0f187fb010646fc24e88111c6e1d4c3a890e11c924fd428c8f370b1e3c142d693690aba32dc8d38809202e1c1490890b1260e470c74683251bca4d444058da11d023c4429790ab0ff234a468993cf1cb9470e4048705202e146479b81e30aba392c3fc8f1107ee202c80091ab24ca470c884854727c1469e782936903c639242d688130b1e20449fa85191c6e3dcc3fd80831a7646fc65b875121c2205479b91a7021e0c74182911323560644917814d02a63ba43fc880b20ce37ac0dc85ef1b9e43dc90987ab243132de40888130ea2438479b8db5021206448338cb71b9e054c9098e8d26a236928d3ce4927ea205479b8ee3244e)) (q (ReplayFast.packedGroup 6 0x3c3454e8eb312e2499c7158cc7198a4e1c6ee8e35140a286c51d8f0915323bfc81d936d205a40fc7ef87ef17ee45ec4058b8324064e7c0888185021a043c084920d23de28d49c28a951fc640f49c48b4f2072471c4048b57050a2d949ff9345159a3f849bf8b4b16c22df482a93db26aa40ac6fa8d37249646029edca131a8a4d744b887fb24ce38ac6ee8e35140a286c51d8f0915323bfc51a9385152a3f8c81e93891fc24dfc5a58f0d153a3acc81d936d205a40fc7ef8b4f20721c0480293db1d2a492c83d8df51f62329c8248e1f20a23edc7e053ff9e6e147c9ff51c79ca220549068109021e044438283f7268e401c27491c720ae4d5481584cf1d023cdc6e093ff1b462d5468051b3a4063a34397872306ae3a049858f3722c54e7e72888131cfe436c3fd81a1033606543ff9155102a38b493d8a43154a3bec62b8c6522f6202c9018a8d142635149ae897124ce38ac6638cc5270e377471a8a05143628ec7848a991dfe36cc58287ef17ee4e7c87087530322419c0b78801159616b49a28f07230a3cdc28f93891a7a4d548d9924b220e3a046b48da0a73f204c86d8e7f0ff606840cd81950ffe455440a8e2d24f6290c5528efb18ae45ec4058b05151a284c6a2935d1e1a2a74759897124ce38ac6638cc5270e377471a8a05143628ec7848a991dfe40ec9b68cc91b6640b481f8fdf0fde2fdc8cf939f10122d5c14292ab21c60b8c76c82c9059646c44008acd22ae02ec0b7901b1e0e28d40c89389270a2d3c54a8b651fc6415c7f0937f16962d845be8d1724c23e9c2d48f471e7e4bbc7cd805d1976205c8b3809320f5345e728881518ca204c746872f248a4d546da92bf1dee2d740ae81651a2d46c676c88130fde163c9a291b11fee3cdc746926b248a0d5c1829222a73f204c3f7919f24061c141fb92dd20024c1474b87231db24e7a8bdccc7198a1fbc71682af064a01a48bd93ab255643846568f5b10120644400870507ee04440879345200a3cdc65a53ab855e01a407151559ca2205473f87fb032a1ffc6a28aa50342315c0cd8a131486204c3f790db18ca090c120880916aa202c5c191550ff204340308f8d275644449aa8c9721c21d440c892130efe49b494e900f067e0c746828dbf1bfe1a8c7d78f47243a20040d393c0a43b1ffc2d693eb243949b63f78f37068e4d1440081b5036e069c99580e2a42704340c890671026436c0cd81950ffe01847c682411016445440a81a10fde484c858926d253a403c19f831d1a0a37fc7d78f471c26496c86381a708ea4c84400526d8fde3cdc1a39345100206dc0d3925a992f204c71692dd20124ebc64b926d1ab544461a8834b25394eae3fc810d00c23e34120880b0486202411d8247222a1fbc74687230e66392c94e8e81268a05741a3925d1002382c80d93ab233a42c487087b5032239ec0db925aa75738b48048eb9275644428aace511c5a204c86d8e7f0ff6066c0ca87ff04822e0c405824316aa202488a8249102a3bec6a28aa5160a068462b89711426290c3f78c6517ee2a341fb9203242e17948048671275e4554088810d021e4f8480291ef1d024d54391936f2022266c8e493eb1c6545567288e7f1c5a204c86d87fb033606543ff82411016090c88a8249242e205480493af22aa1dfc87088090bca0fdc835920317062d5477d8d45154a2c140d08c5712e2284c52187ef18ca06448338d1526de266c6ca93551f22163c2d6934525723f548548def1d2e13749f58d211a5647241f34f919c5a2fdc546880122ae38ca6cac24906a20d2c28f93db029a1d3c6ca8f909a2b202c2f2920307ee1ffc74688970e4636047258e81200237bc79b851d0a2e13a42fa85fb0b6e43fc40c90a11a2a187473c93d51d2d455672888131c5a09044059203048620241fb8b8316aa445412488151df61fec0ca87ff1a8a2a940cd8b050342315c4b88a1314861fbc86d8c6517ee2a348cf90011afa1c8c8aa880122ae4dbc4cd8e3326aa401c0888f82a6df202c3518e98a2ab45544094f838482202c3f7834b0a3e3e0a73fc19f0ff54f0699593c09bff01846ad8f3f05420aac16b8e73195a3d1c6ff8d9ea4db16a493652ef9002204c7ba91f31db24bba9dec75121453a4e3a88e92a5c704e40998d08a7ff4ffc91753679b6605bc6568da11002379c839514f9eba4df2798cf5f1bb14fde73b87cf1f3145562c79154a02334946b6538da0123cd27ffcfff271a452264bce2d1df61fec4b8881317ee2a3476c9261236216a4400899b0336455c5828e32a2f738b407982af24624aac7f6d2dd10113e0e397870104920d44121874f253a053440487f91f22480c6ca8da4a6d349ec40a4f1194724daa6edca051bb5443e25a88110ac239b473e910e9c5b38b43fd92338342066c40887f7100546163ff8d7b230948ee39387371d0138b6716881103421fea91ad2352476369268bcd17168937fe1b69090a48f1ffc3b486fb0dee48743a392469c5b1fec07987fb1c5a37fc9198f111e6e0c8489c4f119bfe3c443fd93691f0648cc44383211fda066c6ff81e9074e3b4c8608e0d1dbe448c400819506fe06848bd4fed856237fa90ec7ff243a36929b4cf11246637fc9b487fb03d20c847f683a71fde06543ff4fed8ff63d4c0cd8321102a1c144048701110e34dc04181e9054a0ae475787ff1fde) (ReplayFast.packedGroup 6 0x38867108e50a2ab4554401819b0ff53a7e7408e9ea2ab455407987fa9cff0d5473f8352a70305740909380a6cf090c4045155a2aa21143fd4ec38482202a8aac7fb102645542d387ef21b638b40d0819b032a067c3ff8519215e41347618cd91ea620549b38185246a445493d813b198148d608888151ea614642d387ef1c5a13b498d84cf09aa15243a892351b4a42c48048f8724f60b8483691f29f0f044440a85a70fde09047c3880b0a2248349808f70a6cf204c3f7819b22aa169c0ca87ff0a32336440a90db1d8620047169367222a1c1493d880902de4aac0c890e11d4d4d9e40987ef033645542d381950ffe146466c881521b63b0c40090af1ea638b49b3880b0e7634d493d816f23e64b840c84d359026455486d87ef033606543ff85191d8620042d38cd9102a4d9c85785b51ea64134121880921b6067c6cb87f90492204c405873b033606543ff8cd9102a3b0c40090af034238b40308d35201241cc7b98f711ab6038c8648f0f0d4602ec7ae90e120be179c7be4f73902a3a9c98090e11f963b8a839ce2d201201844058815102641cc6ad80e321923c3c05d8f5d21c2086c7be5073863a0924405873b1db23a9c98090e106860d1c0c88ee902ae179c0da905f249e41ca69acd970ff20184405873b1a6a3cd48588f73242243842a4919503224a4492e816f07f60fcc838927d1eaa179c7e78d5aa6cf1fbc71682af048249ec170816f20123afa703c79b0b623a8a9d5c35b10b60d52684ce8d248a49ac0a98db5060a342273fc31d1dc5455640987ef21b61fec0d081950ffe45543b48e7f0ff204349d587511c0d39fe40990db1cfe1fec0d0819522aa4d9c735880b0ffe16e43f78e2d24064eac088810f021246cc9ff8809050a4aac17182a10556465c69b870120564b8c923913b229a49547a38d631f35465e3b485b90fde3d0c3a992b125ee49548cb91811bf2200479b851f1f2d4ffe3b485b90fde42dc38283f70ea642c42748f19260a3a0415592b125ed46ce4098e7f0ff645549b38e6b1016480c9d58109021e061486d819b1c5a49ec8d98809050a4ffc1718edf077a0ec48f951b39026436c0ca87ff021e068490691b31c5a49ec6d981090222480c3b487ef0e0a0fdc803919d216213a497186931e3213541de921d19814eae728881321b639fc3fd81a1032a45549b38e6b10161ffc3b485b918ae284c52187ef18ca38b49d58e2119364acc404828525560b8c76c82a105564f5c98993831e8620045668d370e02406c9f8916919aa37640c853f18ffe467c3fd82850ed2204c9f88fa70f2e440c6f78e2f1a8244c46a18df11ac241ec6f08da11d2a35648964cd596ae1fec0cd8b05151a06543ff8d4526ba3c3454e902d154a3acc81f8fdf20464db4871915714723c2454c8eff1e0e4e245a78b6520ae30e47168809050a06844b890db17ee3a34935835b1e6e05740b28cbf1e9e33540309402a7af43843a9819125624f5a959c7690b721fbc85b870521c21d4c85881911e324c148d482ab25654eae40990db1cfe1fec0d0819522aa4d9c735880b0ffe066c3f78e2d24f64eac404828525560b8c76c83bd076247cc2c7879b27064d149738e7321c23cdc746922ea75736cc3ff87690b72204c3f790b70e0a467487086930322419c0b78def10021c8c9f54e6b832a1ffc0cd81a121b638b41578e6b27563804677915922f6471a9b3c7fb032a1ffc8aa87690b72068440987ef21b644547a190e10ea2090440593670ff2043403081911f1a419c8d48def0e463dfc9008801279a16a47d752018b1e48029b3c8131cfe092486d87fb22aa06543ff85b90482202c12188090ed21fbc0d091151e861d4487090b107ee1794835936703224ebc8338d151bde3e3c7c091c9211d4d9e40585e507ee1ffc3b487ef216219c47a187510b72044408693e109ca135426784d109a63a0428e9245202247247c0861b1eaa4d9c2249153225634cc7f353af902639fc1248e2d21b61fec0cd9155032a1ffc2dc824110163be43b487ef034244548589009275e3bec12188090bca0fdc835867116aa2e0c7a1875121c22a945468a43142635149ae8f0d153a3acc5828c5712e231945fb819120ce4f8c8d48d151bde42a49b78d952496266c61c8d2510022b347c8913722ae4f34811928521d228e49b68c9b278e3c2486f8a05153231a450d8eff1f8a28d47838dd1270a4e2454a93471fc62dec7f0905526fe2d2c95e904920a23f947eb93a11f3a37748ef89571ada02946f5816f25f134962f283f7032a1ffc0cd81a110261fbc2c7934525724fac73984dd26ce47246ad8d24a2ab39fc3fd81950ffe35140d089711426290c4098e2d102a455493d8db3198a331c93393871c56377471a8a0514364e7c3fc9297021a01847db91c710162e0c6a89367216a20229b3c70523393546728819b160a06545528a8d0ffe35149ae8f0d153a3acc51d8f0915323bfc81d936d205a40fc7ef902f270a2a547f1903d27122d3c81c8e2d102a3bec0d08c5710261fbc6328bf71aa23534883937326aa147c397934526ce20040c880bb21c24bb4839519d8fde3a5c8ce93070ea636828e3c7f9021a38b482d93ab016a32ac78a539f9ca2204c86d8a431cfe1fec0cd81950ffe2a9471688151df6068462b8c651f7a326c8aa927b160a2a345098d4526ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc3fd4f959f2a20543f4915506ba438494d8e2d056240241708243101242dc7da87fe9f2b3e5407987fa9f2b4a6c7169155056243241b18f5d1b663e541ae90e1194640240f482e124620924121880b1f6a20243ff8e970abe4c5428c83211f42336c72587ef0d261fe48cf85e507ee480c80087231e4e1f3298ac19f0ff5499688393729947328c07987fa9947328c0cd87fa992b1fa485b4ca39946020c3fd4ca39946200c716929b2012455415882e705c207a464a856924ca399c12188090cea3ed43ff8fef262a169c2d2858b1eda3cac83c88010ff20dfc40a87e90ed23a8c958836320ea008c77653159c5a4a6c804915505620b8412188092462202c6518803049207a4190931522e63b4a98acb05151a3254509915503d238b494d9009100615a415892651f6a1ffc6a2935d14863c3454e902d154a3acc81f8fdf05c2090c40486750ce22d549188b831016328c5fb836106c60d741c78c5718ce4c543f487f51dc220549aa880115963bec882858d244a408c6d9899b20f2356c9b68e9719561fe487191071c3e0fdc82084e5098e47ba98ad15506ba0d8c6518e2d05620c84891880324ca07a494d9009192a15a47da87ff1fde0b8412188090ce248c44058e67049242dc7a78f43102a3cac83c8d5b262a0dfc8828deb25861fe40c28db320d2458c2f285471ada3dd485f4fb5832a1fea932cca3100638b494d900922aa0ac417082492462090c4048cdb90160ac40f48fa122e71efc3e085a91e56356c6f591730ff132560cf87fa9947328c04187fa9947200c65185691c5a4a6c804915505620b8464a87ff1d76205466d92651cce44841bf87fb0fde090c4048f6d0ff238b494d900922aa0ac4170824310120b9c0f4832100c23ed476980e323060d8c9568eb899b738b48aa929b20120ac44018ca30ad232543ff8ebb102a4c5417382c11df6284c6a2935d154a2c14170824903d22fdc546902d14863c3454e8eb3207e3f7c9328e671fde44841d783a906fe43143f787f50f1220045658c6718ae408c3fd897124620c84121935526da202c5c18ed310122d54871836106c619c433a8cdb1eba4e1c8c98db31bba4e8c6d08a05220e286c51d8f0915323bfc9b993a11f6e266c94f8fe909060fdc85e8e991eeb36446c05265992a1ffc401856922aa0ac40f48fa106421fbc9a283a70ff638348709264992b06543fd4ca3833e1fea66dc2b121d24e1c98a932919b625bc4ab8e2a9f6b20042828d5b00c242f423380e2a5374a6c97887faa5374a6c8aa82b103d23ed465185a706423b4a651cfb522aa0ac40f48ca30fde0c847694ca39946455494d85190ad232543ff912103361fea651cfb522aa0ac40f48321074d3ed67da80f30ff53ed67da929b1946169471691550562162c4008f750b4e0d741b190e10ad207a483c92d11f463804404911525ba3a6c768881507163d7498452739a6e445493982e499473ed48aa835d06c643842b48e2d05621fec65192ab10121c148448feb1c5a455415892ab10121c1494d85190ad23db43fc87e9102a4ca43f781e91d8e3bc47708061021a399c6cf8801238a41a46c3819509ea42f43ff4ca3a2aa0d748708e2d25ba4c7c404510d902a0db416290909fd7067c3fd511d9ea644727dac0830ff54c261729309222a3ed288ec5ad23e53a0e2648e82a5374a6c07987faa5374a6c8aa82b103d244741908ed2a23b447497887faa23b0614716911d22aa0ac41728feb0ad244341909138a21b45541ae90e1223a4a6c8098e9b0fea3b1c40a838b22193fae0b0911d1c5a455415882e11fd60a143fd4feb82be15a45098b051e6e45541ae8c5706c60d848708e2d0562447470082e52536319c52181e917ee2a34816880916aa1c1496e8e9b21121fd47638ef11dc220549aa8e6706f60e2c7f58d9f15963bec93982c9059641a427384e52016328c6a2854d1fde151c9ae8aa5220247647868f0b10162e0c0308135153a3f7c3fc8a2b1d66131c8c08a392046492c784936d1532438c77f90e51e0e4e249a38d01199e05cc6d14ca38ffe06543fd506987ee1fe40308f3901c5333e0ae81651e6e38b45fb84e709ca402c26b85472202202c5c191d900ae018409a88170ff2131c6808da3003643328ecc8011c5a0ac40f491d9199d44064008e2d056207a4880806923b316348ec511da23a4bc43fd51bda6da46f288ed1551c5a0ac40f4929b223a0c84769836304862024120880b0fd2205477882490ff6445404180f32652367c90b87f9021a01840718f3920d2328a88ed29b22aa0ac40f4911d06423b4a88ed11522aa436c809529ba5364bc43fd529ba53603cc3fd529ba53638b48aa82b105c2447414287faa23b447440487fb22aa1fbc94d8cc11c5a0ac4170837925ba1ef42b487052162404c0f481950ffe1da440a927b1b66449475f8111021a043c08487f907ee401c27292e31e6e0c849164ebf8fde3afc7d9906702de49bc7f84cc1833e1fea94dc7ef22aa0ac40f4929b100215a488a90131d861fe4045810d00c2064466080f30ff5330607181b50642053a761c243222a092490b8ec2a46b0d840c8529b8ff6066c120880b0b1e09243f79155056207a42b48243222a485c80987f906420e9c725929b22421ffa8aac1e322a9394640181950ffe146497f5355a6aa39427decfbd1ca1) (q (ReplayFast.packedGroup 6 0x3b8c2a18ee91be64cca9f3c7fb255647940f18e8d10221fbc8aa85650b463cdc9f38f2b026a4e341d39121032a1ffa9c6c5a3102215943f78e7b1e6e1d547b28f47271a1ffc9a2937a9b0b3fd46e3881124363a348aa85651f72381489c881122aa15943aa87ef1b0a1fec95591e503c63a342d18f3727ce3cac034880b248a33c47b28ce726d133c63fd83a7224206543ff4dc790221fbc90d81e31fea3ea47d287fb22aa15942d187551db2371c8048cf1263e48c412182ab266e3d944058fb51e8e1ccc3ff919f1d02369475881871a113ac612187fb0fde45542b285a31e6e39ec9a28eb123e63a4483d4cf18ff6371c80488110fde486c0f18ff51f523e946788e8d22aa15947dc875522c2489c9b2880b0e661c8c8e08eaf05724cf415287ff27f6467c19c920d066e36940a68d091b6a015c02e8863229a3ba4111907b191a205c04880991b3d47067dc8ff51f523e9467888110fde486c6e3916126ca202c39187331d1a078c94e87f922aa39a49138ed90aca168c3aa8f652382382469b8e7d1e3e36d48d787ff27f63a04292920d1dc6429c2a1814d1dd234846f593338bde4ccc94651af832a1fea8e0c8110fde45542d18ed90eaa3ee47fa8fa91f4a33c490d8dc722c24d9440587230e663a340f1929d0ff239a491386730ff640242b2878123821ffc9fd919f1d020ce49068da5200205340a985251d2a015c02e854320f646bc1e99165100147060ca87faa6cb078c90a823f26c945863fd900903c63e9474688110fde45542b285a30eaa3cdc9db916110161ccc39191c11d5e0ae415283950ffe467c7408f95223a36947588d9f247f338483d51c1902245542b28f3727ce05740b285a30fde1fec8048ed903c61d547b290151c1234dc73e938d0ffe4fec74093450a4a429c758880120f6470404d80a1102e0cdc91f538d832a1fea80acf470fde45542d18f37276e159473d87fb201239dc3c087cf2632403472f93cb20f60d140bd87ff19c23c949a28cd12029458640887ef22aa168c9db87fb0aca1d548b0938d1f6a13048124dc790221fbc90d81e31fea3a343fd91550aca1d547028ead1b8e0a1473791389b8f3ea48aa88110aca3fd47d2921b1c0a34dc6e393cf048649aa9e7ced903c61fec40887ef22aa168c3aa8f37276e339c7b28eaf054a0e543ff911d1d89339e40887ef22aa168c79b93b70aca4f9c73d87fb0eaa3ab473b81e31e8e4b046738ec5223a4f3a6e3c81122aa15947028d370eaa1fbc6c2921b1fea3ea47d28e8d1f724e344059245245220443f791550aca1d547568ed903c61fec2d18f371cf64edc9b48f651d5e0ae415283950ffe44746e38fcca6d320443f791550b463cdc9db856527ce39ec6da87551d5a39dc7028d3703c61fec7a392c125b24fdc673810f1dd2084468687ff223a371e2678d9f1d62371a9c6ced910221fbc8aa85a30eaa485411f82bb266e3ed498593fa9f4b20443f791550aca1d547d28701271933c640887ef22aa1d5496e900919e13fd68aa88110eaa1fbc4048ff524c2402496e526183c620443f791550b463ee43aa8efd25ba416c338926110164aa488d91d59e561a8c657d0a30f9a0c8465ece67074d3fd68aa88110eaa1fbc4048cf120124b72678c8110fde486c74681e322aa1d542b292210ff633c477e870520b6202c39987231fea4a7473487f907ee13a474081950ffd3fd682d880b0e0a078c3fd91550aca3cdc0b28ff502ba39bc79582e705c2038c78e8cbd195e04340a78c9d102e00ec8ea907b0ffe323c8c08e0a9cdf1fbc8aa85a31e6e4edc82d880b0ff61d541588fb51cde1ffc7a393190f9e44749b44cf1833e1fea7d2c7fb22aa1594380851f1f4a40346784f6b9022149c7b59044a6873b641cc90a2a63339dc40185651e6e39ec1a39319276d446e0308fd322353dae3b885271b413fd679b915500c204d43fc8ff51ed5446e8aa8deb00c2446c9a187f89f73062c8aa53198f9e397a8d7c8110fda1d547b291af0f464c6440a928d1b420cdc75687711f713626380900c9f2b1f9466c50058e06401298ac241042e4e62725cc6526a94bc62f38ee899474a1c6a35155a2aa1fec94dc1a110214d1e404934720ae2d545a58df516c244d45be935a9c5b15749fc5155a2aa38b494d8ca3112a20249c787fa9947328c97885191c9603cc3fd4e4ba5e2328c8aa83211c961fe471682b103d24c54769929b1f2a402417092310492090c40587fb1012020c2b48671240636240c88fab22664f926c4c80b0ff220242f283f720d604449f08d891f6a1ffc267924526de49dc80851339cce06448998fab20ce1ffc7f79201230a452298ad31501e61fea98ad15506ba438494d8e2d05624bc4651900905c2090c4048fb50ffe325440a8519151a290c716915503d20ac494d92f11f2a4024170824310121fec041931514260d8c8648ced1f6a1ffc6a2935d1e1a2a748168aa51d6640fc651851f0716392c7c28971232638ac33a867116aa48c45c1880b048e32f41c78c6706ba315c7338bf71df60b2c1bf83b1058a44144008acb26aa066c9c38dd31b664e8c8118b051d2e28146e1936d220e286c8718a3b1e122a6477f937327423edc4cd8e1f203a16347f4801d217a205c0c281231f554c560cf87fa9f2b4bc48aa82b103d23e5419083a6a5e34bc43fd4f959f2a) (ReplayFast.packedGroup 6 0x20443aa85a324c23cdc3f991451cf63ee40b0813723ca383497f8de302f63eb27d2cdc30fe645542d19261228a4ecc7d252df8ff606543ff52618ff6067c93091550ff64ecc40892df27964de46e1851923fe20443aa87f30b46066c7ca4fb9839a3ee2930d3cb26f245549d988110eaa370c3f992610b4646ac0c7936526954b7e9e5937922aa4ecc6e187f30b46044425d91aba3563e940ee81d11a764b7c40053cba2aa4ecc40887551b861fcc2d1880b27963aa419093cb0a3242749bc9155276620443aa8dc30fe649842d1930504923c7c1a98f1b265a1b4498d85dea60b370c3f99155276620443aa85a310164f2c754873b0d364de43fd8519260a3f6c77e91ad034a4c3277ecfdb1b861fcc8aa93b310221d549bc93cb0b46202c754909d0a324c1477e88090ff61cec88b869b03363e5498686fb1d2a40346be8ff2a61b1fec6e187f3261a14648aa93b310221d542d1808320623b2c7a98fa920ed3f6e6e187f3276620449bc93cb0a321fec0cd92fea60b075c7dccfb9100142768aa84bb279538c66a38e3121394f2e3fd80f327663e929bcc7ff032a1fea9d9c1a10ff5378e7a38fef1ec941de2d6880120ee3b642dc8f531b861fcc8aa85a31bc6418c9d953bba77604249bc50639e8e3fbc7bd53b399ae4eca71ec7a10f4638f29c7cf8b25ca20629bcc10f26f138c610a88089b8745542d18dc31c6220443aa85650fde1fec9c788092442418c73d93cb25ba3cdc9c7880905624c141a3925b02c244829e5d1551c6220443f790630eaa370c3fd938f101203cc7d280830ffe3cdc408856525ba1c1480493cb1d2a047c7ed50638ff6370c1588e3101e63e94831880b20b61cec8aa88110eaa168c041938f10121fbc96e90090ce24aa488d818b23a9416e0f68dc2a0c71fec07991551c6220442b292611b86418c82d8d371c0938c60d087faa1fb0dfc87e529b97ee20549aa8efb268d370e3fd8dc30fde4a6a6e1cdc322aa158c3fd808301e6168c71887551d4e4aac40487051c0a416c170880b04921cec78781a124424b746af81e322363caa702d00905123812718d29b0ff5370e3fd80f303423e92991d32305c537366f48a9d1d66408c71c8a391e122a6477f8f071b9a40b47858dc327122d3c81c8e31143628d49c28a951fc63f849bf8b4b1bea2d9c9c8924b209245d49d34da9859636a295cd2b9220e1c8c9b9917527413e0628b8f80a76f4a3c5a253bb829a0c749b04f818b5e38328f2c08323c9498693087fb01e63e02930d155097649827d4c7cd1e8e3ea48aa5261a4c2066c3fd5261a2aa168c28d873124c220443aa85650fe24eec9db92b51c1e455423f847b0a2215b42a14e0fa2aa168c3f8926110221d542b2851b1c1e4ad47fb8731276e3d7c0f18f2b24e237ac030880b0a221fe488c90591d2613cc2b6856f1d42394c2a187cd0de6355421d92d51e853d7e04187faa56b1fc428d9261102245542d193b71ea6159470793bb0eaa078c3988801256a3d7c79688090ff6020c7528de30f9a3d1c9608d8919ae4a9c7d4cfa91979335e66b923e9f53034c09f90ce997b1f347a3880120ee04fc0a58fad02fa32f2960c811276e4eec96087d10da21c043a74f5fa2aa168c3f8851b0e62078c93088110eaa15949dd93b71ea64ad47fb8f5f1f52205295ac80122aa11ec95a8fc70a853ea67d488010a3620448aa93b71ea61594707907724e204fc4058e7102f63eb27afc7fb22aa168c40087f124c220443aa8ff70a36078c2b293b71ea63ea4707873127763d7c95a907700c21fe483c80c101764f7c3ff8ebd05c206648029366a56b11fc24192b5255e1f327d4c0830ff549860d087fa9d5b329c7894fb983b64fe27fac49d0db540162b184c107ee40127c0c7fb03423e968aa81891f4a1fec0cd8802997b428c65e87cca01b010480687f91cfa36647c04fa59f4a3fd43fd88110fde45542b285a31f721d540f18ead201249847d49015237e428c3e68caf05760e6c75782b9271e0a94405929d1cd21ffc33987f92406447486587811e3e3e046cc8d731d024a347b593d50a85432e40887ef195e428c1cd92271016480c3ff8f430ed22054198920d029a054c6f590cb1002399409283051dd24b2c73f50cb8ffe20443f787cd0b5a1e8474090ca9f2b204498d93b6a23b20442b287010a3e4c6c0cd93b6a02b1fec8048fa903c620443f791550aca168c3aa8f371cf6058442d91bf1caa4edc85187cd195e0aec75782b9271e0e54152901510161ffc368911d1c123e549a28d9f1a6e1bec83f8ce119be41ec08791131dd23a543fc85ef1e4e47aa756c1e31f4a3fd43fd88110fde45542b285a31f721d547028d371d5a1c048df90a3195e0e6c12183529d5b20443f791550aca1d547568e771c0a34dc0f18fa51fea1fec2d18fb91e6e39ec0ae816110b64edc96e91bf21461f346578eaf05724e3c1ca92c125b20a943ff93fb2632397c65f9345223a48344008ec51b3e44bc66e82d122ce42e28dfced9237e4aaa7d2cff51f523e9474687fb10221fbc8aa85650b463ee43aa81e32436371c95591e51b0a4f9c913929d1cd24d943fc880b0e6634241d38d0d0ffe4fec8cf837f241a200491590fc9a13202c74692270ff64aac40887ef0aca168c3aa8f651a1a1ffc9fd919f241a4914684814d1b6a149412488631bd6))) (q (q (ReplayFast.packedGroup 6 0x436c0cd93f91f4a1ff49758f5310fe418c83f88011d761c0497a849d0936125c69d884522c6133c2a484d709aa3d0c85890611b4a43848048cd71d2a498c088819102de4e04945880b25d24f4431f880904923e2c022803d05c60b246d4528b84824a2a66bcdc110fe418c7a9851f23ca127469d8cd71dce49ac9df8f7b1b261d3c12482e125163a449748cd11012495c792526b82de32949e250f18ffe1dfc30490a71ac2114c8784e579022479c34b9009224949e675e92789ddf3bbc0bf93269ceb204c1b182a91ce94ee69f78efb17ee3f849bf8b4b272241248288fe51fae4e846ee895701623c0c82e93b925e54bd686d87fb033606547d287fd10fe127497a8e570302061c0c58d3b0ffe2114408926b0fde171c4098ed5064240648438ed3247a200487e8ed91f76148c237847124a635e42a187f9237236446ce8d471c623efc40482491bc23e7c0208eaca4d71fec7d287fd25ea3fb49358e8d25ea21fc24e8d3b23120c8485151899db20b84190886922e2204a935c7fb1f4a1ff40c5818125ea12747f68d3b24d63b6417091891da549ae97a8fa50ffa1fec0ca87ff1022436c0cd8845033e062c0c3818102f621fc72b926b1f2a498479b814d1bd6054c28b85c51e863cd46af919f0936125c64c932f098213748dc8535096e14f43fc90ab1efe4cdc852804100ca34a487e88091016421c74b92451aee1f32997ce951bd613a426784d30a8e494c2a187f908de3b6c02080651012202c92c8d47248a204c998908699334bd47d287fd093a1fec0ca87ff1022436c0cd8845033e062c0c3818102f621fc72b926b1f2a147c9308f3702a6053464c8deb0a2e17145218f430ed239dc79a8d5f1fda467c5098d45133247749e38a05143634ec4b88aa5160a315c773932f237232ec6478cb32332048409188010a463c0496f4cb38ed239dc6598ceb1f9a0b9c15492db102546669e59199102e202c650805b06a60d5c17187f91e3a0eac92988090a460c149874c8fa5ea3fb4773887f0ffe0284647809f012649fc400812520324a0c2928da51b7a4c4496d930ea5071ffc92990ab0ff23c54740925110164a0c404527fa37221fc3ff852324fe4b7c92984cf1d023b6c3fc8f151e2636ec405924d1b3e422c66892451da532ee64c887f0936125c24e8d3b197632c49498c930a464b7c0d884431db64d347f8923c9927324c59d80a112b24d7451d936b1e122a7c80f8eb3207e3f7c4008acd22ae06bc0d69023146a25fc9b693851bba2d3454d93a120723bfc7eb8f071fca4e2454b8fe31fc24dfc8c382e125560e9c120914518ca4a6c40551878126027c6d38fbd1df62fdc8c38d9f191a0aa41538c6510162e0c64d913f23f1461e5fb8ef31992392a997cf7f266e43f48328f03074e421c40582a90e461f343d08d9910024cbc6a3812103fe32349494f959e863fb48cf887f1a7620447068f950a9246e42738e951dce16b44009019230e16b47a98de3266e0e9c154932ea4d712747f6887f1a7634dc3808705222a20241708ed927560b8c19b833907720b2c1db83ab24d63cdc1a08e0d210e16b49e28fad20fe32747759167255a3b9a935d22924d6398619090a29caf1ffc40888150fd21da42dc8e5719b23d0c73e8f371cc20c8489c506f90260c8440a8f531fde16b483f8f57210e0aa40bc8361259e410c16b906ea60b0cc49824e5b864234dc88a835b1cb60b8a982c30327554ea62a484e69cb720541db92cea59b3d4c746831d0632418c9665035821a01947944e9f8ed23a341908f7b10261e643cb87511d3d41be8378f509e231ff48ad8f109bd316a47cc909d1e8e3eba71cc1cb032139d640981cf1ce93c8e1568f22a59f2054400837f26224cfc6818cff275549261908815002200540068ee31dee4eac924816502ba4b3a7fec8111e6a44547fe4e2b9c564f1c71c8a391e122a6477f8f072712281450d8a35270a2a547f18fe126fe2d2c6f48a9d1d66408c9b6902d206a3f7c5a7903927de415c72d93911e964ea28c8c1390321402e40586a309ce402c26a84d3250e49146a3908d0c7a375a964c4bf25913ebe74683211f5d3ba628c8f371f56054c7468fae9dd7334440a8eeb1dd20b5c8c853bf86423bcc7f78d9f05520e9a97fc51f25fd45de2d2859f22aa1ff28cdc7fd214a466c7f44cc9998633248bb829d277d4ba640586a325d1427679b851924160d5a9b0cdeb082a4d828e5cdeb0ffa472c841918905d546ae16591aa9d533a3479b874d1ded4f166e187fd0aba38b49e28f4ea6973a5c90b536581f203bc40b4f119bae42126edc3591cbe15a473d50e9a1d24f1c6ed8f11153a2a947598a391e122a6477f903b26da1ffc5c1880b0a3a145c71281cb159546ae16491989c2317942f38e10a6f320047f48da10f4642ea6aecd5d1abe1f7a949d3cb102e091c9498356a34b4e148d29346a79708ec19b835699d720541658091013239641738ceb1b3d4fbe5a793eea5ff1fc472a533f90022054731907f1eb23b8c99f51e583b2072c7168800a68743849a14fb99f4a200a8decfdf237945165c2822f17053e968aa818b1f493fb68048289050a3fb27d2cdc310260c847d28dc310260ac476952618b3e12ec28c8f949f4b370c0f68812a5bf148c97a85429b87436c6e153b3a2aa158c6e1d1551b861fec9d992df1f4a) (ReplayFast.packedGroup 6 0x1ffc6a28fa5133225c49338cc70ffa33147a58ddd274247749e38a05143640bc9c28a951fc649049bf935d1476391c54c8eff207a4e247548e8d25d61fbc43f884521b633642d68e2d1e6e44e48db8357245a48340c8906702de48668c29218a36f20443f790db1f4a1ff443f87fb0336067c7c081950ffe16b45828aa5142635149ae899923ba4f1c5028a1b14764dac97a8a8d153a3acc4b89267198e33147a58ddd274240bc7238a991dfe40ec9b6901f207e3f7c5a79039093a126c24b884518ae0904121880b17061c8c94d8e810ed246dc85990b120ce025480481911dce3a549f04cd9a4d61edc63288110ea21fec0cd8b05032a2a940cf8a130ffe35149ae8fa513321ff48ee93c7140a286c51d936b25ea2a3454e8eb312e2499c6638cc51e9637749d0902f1c8e2a6477f903b26da407c81f8fdf14864e1454a8fe3207a4e245a7903924824dfc5a593ef1d523a3497587ef093a3bec5fb887f108a436c62b8801274a05bc9c8819126aa04340878cd90ff2427412091150486202c404872307ee3922935c7fb03362c140ca8aa5033e284c3ff8d4526ba3e944cc87fd23ba4f1c5028a1b14764dac97a8a8d153a3acc4b89267198e33147a58ddd274240bc7238a991dfe40ec9b6901f207e3f7c5219385152a3f8c81e9389169e40e4920937f16964fbc7548e8d1b664bac40887ef093a3bec5fb887f108a436c62b8fed24d6319499b8f651e8e32a43fc916f244220049d2816f2722064495d9355021e3d3c3b4909d272744547a1522190221fbc71687a31e6e3ff474b9220a2df3e943fe887f10221fbc7b28c650ff6067c0ca87ff21b6467c0cd8b05154a284c6a2935d133247749e38a05143628ec9b592f5151a2a74759897124ce331c6628f4b1bba4e848178e4715323bfc81d936d203e40fc7ef9385152a3f8c81e9389169e40e46d992eb093a3bec5fb8c57039647944008acb1e6e45bc3d18ffd26aa3a5c9c98e2b101236f4944939704864d8a654cfa50ffa21fc40887ef1eca31947548e8d0ff6499c6628db325d6127477d92f5151a2fdc4cc8971033e06543ff8d4514262a940cd8b05108a436c62b810d195206440e591e510022b2c79b916f0f463ff49aa8e971c5620249cb9250995336cc40887ef1a761fec422816f195220046f087a324be2022935cfa50ffa12743fd819f10221fbc7f681950ffe436c8cf8ea91d1a36cc97592f510fe34ec422819b03ca417440592450e461ccc93587f9021a0644833816f195220046f085ad10123fc492fce9725b949ae26781e50fde12e46ed8f3727f2448427788011d2a49ac83d4ddba27240041fb922190123256121922e9d533a346d992eb10221fbc7d287fd093a21fc24d84971a761fec0ca87ff108a066c86d90e102fe06148cf8fed25b63aa43d9905d06c20e6440592ab05ce0b8439d924510120b2416582cd048e36d464a92dd24423a5c7718e771bb6496c1a68f5324be493c7a78da70126145c92c8ee7213e3a5401d846f1a7d3aa67d287fd10fe20443f792db093a1fec0cf90e11fda06140bf81791d1a066c5828195154a284c3ff8d4526ba26648ee93c7140a286c51d936b25ea2a3454e8eb312e2499c6638cc51e9637749d0902f1c8e2a6477f903b26da36cc9758efb203e40fc7ef8bf7108a436c62b8c65266e3d9475487f925763d3c8578f37148644e47fe916d270a3d0c54a87690ee23f8c9aa903d24824e249bf8b4f27de2d2c81c9391274a1e8c74b917d214a15e42ba8acb145a38aa9d2c801159a455c9d252bba4ce331424e8bf71a8a284c62b88111ea616e42d685c51e664d544008acd194a455c7738e952576360452187051c553aa67d287fd10fe20443f792db0ff6067c8708fed02fe05e40ca87ff1a8a26644b89267198e33147a58ddd274234ec42290db1d523d4c2d685c51e6632946f08ee710123a5438293a924413aa63fd819f032a1ffc86d88110fde43848cf817f1d1a066c5828aa5142635149ae8fa513321ff48ee93c7140a286c51d936b25ea2a3454e8eb3205e391c54c8eff20764db4975901f207e3f7c24e887f0936125c62b8f4f215e3cdc28b8a43227240d49c28f4310162e0c54a8769248a3f8c6da903d24823aa49c4937f04862d3c81c929aa5b743841c792daa5d720443f792f51f4a1ff443f849d1a761fec0cf81950ffe21140cd90db0a3e1c0497593f923ca200466b8d2f22fe1cbc27384ed0ff2202c088928b00ca05bc79c8191278a43846f14cd78ff606543ff90db10221fbc0cd851f27f220047d287fd25d63d4c8f2870125ea21fc422906320fe335c3fc810d1e4a05bc0c890e121461f347a1836127ed3c9666b87f9021a3e943fe887f10221fbc86d87fb033e066c97581950ffe418c7a9851f23ca3aec38092f5093a34ec422928b10163c94321874f0676424c92d8e5f05820b147a190b120c23af48708191277e419c7bd8d931d02139c92e92a50c0e3b9c8e78d731f9d3c9666b87f90ff6067c40887ef032a1ffc28f91e521b6066c9fc8fa50ffa4bac7a9887f20c641fc4008ebb093a34ec422880904860a149558ccd1f3e01046f082e31d224d0c85182c105920b2c66891130ea232347928eab1f323b8c1a7830300aa016c6d18e151cc6205c6e083751b5e3a046ef811a99af1fec0cf88110fde06543ff851f23ca)) (q (ReplayFast.packedGroup 6 0x3aa47468d3b198a4a2c40587230e6643843a987ab1ad21edc6328a4323e23bec5468bf7133225c46a28a13160a315c121922724520b8c18283b923de43a49aa501d942635149ae8a3b26d62a747598f0915323bfc81d936d1e0e4e249f7910716f6415480f903f1fbe2d3c81c8c651df230e477d90db251e0fdc5a484e907aa40747ce93a1257240bc942938519362a5486f8fe318d249047e2937f1ba24af482490511fca3f5c8148a2b12ae04f40978123015e028404d8817048e36aa6b4c7ff1d0244e464a8809230a419c7e9c191021a3f4c9f051858ffe3a042d691851ad2376c7f487f90b0e3b740968f629d5320443fd819b0fde394452181950ffe067c71685ad1f4a1ff48f88d3b093a4bac662928b1706202c77d92f5151a26648ee93c717ee21fc4b88d4514262a94582884521b6315c754831d06423ebc63290a31bf64fac6f38f4726aa43843a98751236a3a048f78ddd21d237347828acb0a5e457c2bb8fcb230a42ac73b8f991b4a34ac0d593e921313aa63fd81950ffe066c0cf88110fde38b479b85ad1a763e943fe849d198a4a2c405887f108a436c89c8ea9233e3fb485187cd1ffa3d0c78181e50f461dc497d91cf1f3e202433a8e970bc63fa484590a509ba14bc7444f9f84863e7a8e7c7a30f421ff43ff8e811b4a14b485591cf20f63a5480087f91bc2202433a8fe91c7a4292754d2eb0ff606543ff819b033e20443f78e2d1e6e3e943fe849d2272394452185ad23e234ec662928b10163bec97a8a8d17ee21fc4cc89711a8a284c582884521b6315c3a987511d5231947bd8dfb1bee4d5422f852f230a38f469e90a521d24bea754c7510ea6438479b87ff0b5a202c0f287af1de6325497d8ebd10123aa490c82491d32417c3fc85e7021a3bd40c88d9f20ce36e48fe4ea99e6e4e4c0c881b902a5331697588110fde3e943fe849d1df64bd454689990ff606543ff91dd278e2fdc43f8971033e284c0cd8b05108a436c6d98cc5198e499c7a58ddd1d524fdc7168e511e6e290c7829139244243846fb928703ca05bc9c98190a443436c3fd819503362c140cf8a131f4a1ff44cc887f093a2fdc3ff91dd278e4bd45468efb25d636cc4b89267198e33147a58ddd1d524fdc40887ef1ca2290c7828e2d1e6e34ec42290a30f9a3ff40f287a324423a5c9a19316a50f4bac3fd81950ffe066c0cf88110fde4fdc7168f371f4a1ff424e90db160a284c4cc887f17ee47749e392f5151a3bec6d9897124ce331c6628f4b1bba3aa47288a431e0a44e42d6849b092e211487087530ea237dc0f287af192a202490c824904823a6440587f925f604347bb8191250e419c6e2cd6923f948661ab922d241a064483392189bef20443a887530ffe16b43f793eb1bce3a048928da10efe37da782c7ff0b5a20443f78aa518ae0c74192832110162e0c63290a31ef637ec9f58de70ea61d449aa8e811b4247bc6b48dcd0ae62b2a9fbcea90ff6066c5828195154a067c50987ff1a8a4d747d289990ffa47749e38a05143628ec9b592f5151a2a74759897124ce331c6628f4b1bba4e848178e4715323bfc81d936d25d63be440887ef093a3bec80f903f1fbe2fdc43f849b092e436c4008acd22ae3c1c7eb93891c8a2d3c9f78a9520723f8c7f0937f16964fdc2e285190a2e290c9d28f051b8a4e445b1928516fa2de47278e7b06424ef49fa4e7b8ff64fdc28c8e7b100205bc0e58ea91b664bac40887ef25ea3e943fe849d10fe34ec42290db272606440a690e1268637ac7f690a30f9a3ff4955905d1012351c6b98e96a7eb30e43ff8c5710220c94190880b170631948518f7b26aa326c3a987690f2e3a7c86f8e8118d242cc7e2845127e94e4e08687f9241a043c0e5909d244e09241208e9910114fde73d880102de072c75492eb10221fbc97a8fa50ffa21fc3fd81950ffe21140cd90db1d7638347a990631eb241fc9fb8191021e483409c8f991cc633fc1ac53f79022438485187cd06420d8489c93f71e8539ee400816f03963aa440887ef25ea3e943fe849d10fe34ec3fd81950ffe21140cd90db1e6e39ec70690631eb241fc099819121c24d0c7f690a30f9a0b841b093f727253aa697588110fde4bd43fd819f032a1ffc422819b21b63aa493585191ca21cec39a872523ca20044058e8102de474c0a28190a4d73a343fd819b160a0654552819f14261ffc6a2935d1f4a26643fe91dd278e281450d8a3b26d64bd45468a9d1d6625c49338cc7198a3d2c6ee93a1205e391c54c8eff20764db46d992eb1df230e440887ef093a3bec80f903f1fbe2fdc43f849b092e34ec86d8c5714864e1454a8fe3207a49049c4937f169e4fbc5a5903924d61d4c3a887ab0f6e319466c81cb23ca200479b85c50a2e44e4856852d1b220904121880b170620245aa9281248a4a3c5b08c9b1ef22d145be90df1d2e2d7482a8c69220e2de47e28b7327b1364640887ef1b663a3489c90ad159620045219267198a3bec5fb89710ffe35145528c5706ae0cec6c88a2d26f24c1c3388d5d1c564d526c8c7ff0a5a36cc4088d910ae23a046d28f790ede425c80490b31ace344417180951b42115c1668459213e43bc92c9370a15b20043ff8811215a3b747f88d911fd244946af8dee99b349ac3db8c650f5620443a887fb03362c140ca8aa51486067c50992f5151a) (ReplayFast.packedGroup 6 0x341c7a9880104860a14955930505c64b347ae8cd319a23f2c91c8ee31b4637041c2925b1e8642c43a8860b2251434e7a988010fde127443f8d3b1012090c14292ab260a0b8c96682c105920b2c7ae8cd319a23f2c91c8ee31cc6368c913838521a605740b290cf193e459c40b8c8d1dcd341e7a987ef102a34dc3829115275620246838331241a0a1496682e326463d741d5930f19a63f0a6ccc80b082a37046cc8d9b269e351c2888809097a4c143fc91131b4546063fd8d3b1f4a1ff424e881525d633149458b831016066c5828195154a4bd4546819f14261ffc6a2935d133247749e38a05143628ec9b58a9d1d66436c40887ef27f22b34811936d205a40fc7ef880122ae28d47238a991dfe3c1c9c48b4f207221fc70685b523ca3bec5fb849b092e211462b8d7b233e3de43b786f709aa46048708753201213b427381111d2a0644773906721e2429c6b080a5089a342c9df8da1227e319492c93551bea4dfc7f08fe3152a4e14521850f0a1a3dda7a8ca430ff6066c5828195154a067c50987ff1a8a4d747d289990ffa47749e38a05143628ec9b592f5151a2a747598e2d159a408c9b6880122ae34ec24e92eb198a4a2c5c1880b10221fbc77d8bf710fe126c4b890db18ae3d4463290df1d7638349aa85b51c49437e7a88c6514861fec0cd8b05032a2a940cf8a130ffe35149ae8fa513321ff48ee93c7140a286c51d936b25ea2a3454e8eb31c5a2b34811936d1002455c69d849d25d633149458b83101620443f78efb17ee21fc24d897121b6315c79b85171c4a4d543b490df21c2428c7a18e8d2271437e40887fb032a1ffc9758f5118ca315c0cd8b051f4a26643fe849b12e234ec24e8cc525162e0c4058aa5033e284c6a2935d23ba4f1c5028a1b14764dac97a8a8d153a3acc7168acd20464db45218efb1002455c5fb85171c4a4d543b485c51e6e072c3f7887f108a436c7e590df1eba0ee491388090e0a42dc74f90b0a44f090c913930526e93a7e6db83b91e6e072c40587ef033e06543ff884521b619c474f92fb06ae092416b92fd0bce363c6ed50dfa1b61fec0cf8fa50ffa127440887ef032a1ffc9758f5118ca315c0cd8b051332126c4b88d3b198a4a2c5c1880b154a284c6a2935d23ba4f1c5028a1b14764dac97a8a8d153a3acc7168acd20464db45218efb1002455c5fb85171c4a4d543b4918d18724a1464d90df18d23f146e885c51e6e28d47238a991dfe3c1c9c49385152a3f8c7f0937f16964fbc0e58ef910fe2114171911504863d0c858880916aa1d4c3388b611d3e2df482a9243198638bc95e93a52742377497992c50e46376e6ed8f310321490e40887ef231a2a943ff92431d3146368c68810a4873bec5fb8d451022490c1718ce9222a2db47a18b7b0ea641547e492bd1bba4e849d24e9990221fbc77d8bf70ffe3514552919324f2377488a8243274242c44048b55274a2d845be9055257a38be92591071c5e3a5a7a8ce2d1002072c3fd8d3b1f4a1ff424e92eb198a4a2c40588110fde4bd443f849b092e067c0ca87ff108a066c86d83211f3e0dfc40487051ea23d0c85890e10f6e0e9c7798fcb0552367c7ae927904923a643fc810d0322419c67085c525f6328c8544ce18e0a202c3f78ebb1c1a33847a985b51d72337c8498e9506864bc48054f5190020dfc0e587ef21b639dc3b48db51c1a3d4c7a89311058a3d741b393be9b6b1da473b832103963cdc6da939302a63e04092914e9b6b3cdc3b48e770642072c39192451b6a3d8c6ed8f81229f0d8c1b0914e9f030dfc1d381910552069c728cf5d1f99376e86d8185021a376a7b1cf370642436c7d58f63030a376e6ed87f89c5b1fec69d8fa50ffa12749758cc525162e0c40588110fde3bec97a8a8d17ee21fc24d899912e2067c50981950ffe066c582884521b6315c8f885ad1c5a39447c08f3714863aa474687230e6644e46b4919f1fda3ff47a192451a7a1da43b8852d21d24bec7a387b31f3e202433a8fe9230a161c0c284fd02a53d1e3ff881122723d0c3b887691cee467c69e8aa5142635149ae89990ffa47749e38a05143628ec9b58a9d1d66290c7848a991dfe40ec9b691f11df625c462b8c651eca4d547a391cf1c4a0b045658fcd212206c49068152a1d31ffc6a281e521d2392a6b4c7fb032a1ffc0cf8d3b1f4a1ff424e92eb198a4a2c4058ea90e461ccc7408e8d033620443f78e2d1e6e39442d692f510fe211486d90e10ea61eac6b481cb1b8a1fec0cd8b05032a2a940cf8a130ffe35149ae8fa513321ff48ee93c7140a286c51d936b25ea2a3454e8eb310221fbc7288a431e122a6477f903b26da407c81f8fdf21b6211443f849d25d638b479b8ea91d1a34ec662928b10161c8c39990e10ea61eac6b481cb15963c1c9c48b4f20724fbc82b87b718ca3a049e591390b5a47c45c18ef918723bec5fb897118ae14bc2968da51ef21dbc80490b3240e358485d8da11b76441c5bd90551f3a20245aa928f169240745b087f916ee411c7138bfb1c824a1464d90df18d23f146e8929917f23f749c58b7316ba2d149bf8fe11fc62a549c28a35205e28ac8f793a1027a37744ab9193015e086c755501d8ffa47c44cc90db081e42941fb901d07b613a27cec81121b61fec4228195033e3e943fe887f093a4bd4975819b0fde39443ff8e2d1e6e)))) (q (q (ReplayFast.packedGroup 6 0x4cd43fc533fa5d6204c86d88111f4a1ff443f87fb032a1ffc0cd8ebb102a079424e8e0d0fea0c84843836121c20ab45c1880b1de20aa48c98c67160a4bd4546819f142635149ae899923ba4f1c5028a1b14764dac54e902d154a3acc81f8fdf0936125c69d897118ae4cfc4008acb23e2408c6ee936d274240bc7238a991dfe3c1c9c48b4f20723c5c5168a2b25124a549cb84fb1486368c9c28a951fc63f849bf929b04864c1278bcd450552464c6ee93a1055a2e0c4058ed918ae4d5440a8efb17ee284c86d8fd7198e391493c8a950492090c7f188091fc24ee49bf8a431bea4a6c20a8f172496143c964910f0c0e417a99fd2eb1026436c4088fa50ffa21fc3fd81950ffe066c75d881503ca127470687f50642421c1b0818502f243841568b8310163bc4154919318ce315c9aa85c71f7a326c77d8b0525ea2a340cf8a131a8a4d744cc91dd278e281450d8a3b26d62a748168aa51d6640fc7ef8bf70936125c69d8971108a455c51a8e4715323bfc81d936d267e07fc0fe903d159a3c1c9c48b4f2072331c93c8249048608ec1238809257e4e846ee8ded130225fc6ea846108d24d2a95fcb5510124fbc82b8acd1706202c9aa88151df62fdc5098fd71c8a2a547f18fe126fe2d2c6fa939125362d8492593a509a22df495f8a4309da2d749db8e6c998f4fbc6a28a13198e3d2c6ee93a11fae391454a8fe31fc24dfc5a58df527222dbc5b69135209218648288f8b1bfa458c94b503d902a07f40ff8aa514261ffc6a2935d13321ff48ee93c7140a286c51d936b153a3acc8ab8a351c8e2a6477f903b26da2e0c40591931db2127477d902d207e3f7c5fb887f0936125c69d897121b620448f881b1036637749d08fd71c8a2a547f1903d27122d3c81c8f3d26fa39dc1da908920120b8c12482430476091c40486710cea3fa46728d9f1b66322c74b907b220e0254653809326e642cc91d88171486055c02a935e99cb402473b8aa514261ffc6a2935d14764dac54e8eb322ae28d47238a991dfe40ec9b6902d207e3f7c7eb8e45152a3f8c81e9389169e40e45c1880b0ffa127440a8efb17ee21fc24d849719ca443477393611d2a429427384e522a613442698e97227e49649b98f770a1e290a9bec81503fa07fc24e8d3b21b64df48488cf5066e433475e8d9f24f2090c1238347101239940ab8d970ff2015440b809f00763b9a866c33719ea07f40ff90db219a435400d801f002a205c3fc81651cca4a4c6cb8ec0a19b436c0588ca701260b8c8668247068e135c40b815722c601543fc4f3d893a3bec5fb887f0936125c50990db05923d741db82d505ae0d5c0b28c8b1dce329c04988172476458c79e87f8a47735149ae8a3b26d62a74759903b26da2e0c40584d109aa134c89f9373148610540a3923b1c163a0c25e93c89917284c6a2935d14764dac54e8eb320764db45c1880b21b63a5405784e709ca435426884d3191644fc40b93730022487c521533f855a2e0c40582a9064220540f287ff267e47d472c8f991eba0b5409281c919563294866907b09ae3a5427351f5954a284c3ff8d4526ba26643fe91dd278e281450d8a3b26d62a747599157146a391c54c8eff20764db4816903f1fbe25c48c991f11bba4e847eb8e45152a3f8c81e9389169e40e440a8bf7102239dc844900923ea49e41719323198e0b2416583b319fe38541ab8e6306ea05740e490eb194a031c99d90d6a3eb1ff48f891571db2205477d89990ffe35145098aa504860b5c40490930ce219d419883471dc6482c7f493611b2e42948fa91531bfa4a04828904f26fd4cfe15481e526224cfc9678d032655383686d88111f4a1ff443f87fb032a1ffc0cd8ebb102a1274975881303ca4bd469d88451c1a44847a985ad20de200473a93f92322421c87083611e8a4c3a8c8c29f100207941a5839724f205bc8c88f58a7f3204c1908f56a5d720447d287fd0ff6127469d87ef25d63b64351880b27f243847f6824105c14fe67d287fd25d61a8434b87fb032a1ffc86d88110fde066c9fc880123ca4bd469d88451a0e36cc0b78da103221dc4086918d0ff2479c8f693251d85341e7d287fd25d61a8c405881121b621fc3fd81950ffe066c75d8815093a34ec94552eb8ff6066c86d8fa50ffa21fc40887ef1c1a3d4c0ca87ff27f2200475d8815033e479424e849b092e4bd469d884525d633149458d0721a6337c6de8cf3021e0c747288cd306fe0e9c77993bf055249e41628fcd19c242c2728c81121c24b6c1b38e511e85337e40887fb032a1ffc69d8fa50ffa127443f90db03363aec40a87ef27f2479470692eb198a341c7a98cdf21c24b6c8258f4299bf436c4088fa50ffa21fc3fd81950ffe066c75d8815198a1fbc7068f5327f220048f292f5108a3f2c669837f19be4efa669d2f50ff606543ff90db10221fbc0cd93f910023e943fe887f1d762054422819f23ca3f2c6698d3b093a38349758cc51a0e4a2c5c1880b160a2a945468a131a8a4d744cc91dd278e281450d8a3b26d62a747598acd20464db4816903f1fbe455c51a8e4715323bfc7839389169e40e42da849b092e315c632929b26fe3f847f18a95270a290c39d8f0f1ef61d446cc91812329334e40887fb108a06543ff819f25ea3e943fe90db10fe066c75d88150fde4fe48f28e0d25d633148698d3b093a) (q (ReplayFast.packedGroup 6 0x20440ca87ff25561da48c6851f1e6e34ec71690b7244f202412182e307720ec41de907f244d42de716880126b24aac3fd8ebb0a3217142e892f5032a1ffc42290db10221c1485b90e10ea23d446bd84d51bb23f4a955cfa50ffa12743fd819f1d76147c77d819b160a065455292f5151a284c3ff8d4526ba26648ee93c7140a286c51d936b153a3acc28c8a431e122a6477f903b26da145c79b8bf7093634ec4b8884518ae4aac76c9359198a204c633832105520ab49aa880b1706349c1218ccd245e3d2c1b08ef7213a4e5c65b4d279d761fec0cf851f0a323314409832125563b649ac8fa50ffa1274156880b25f60aa414f919317063cdc408913918ae319c9aa8efb03362c140ca8aa525ea2a3450987ff1a8a4d744cc91dd278e281450d8a3b26d62a747598a431e122a6477f903b26da145c2e285d1205a40fc7ef8bf710fe126c24b897121b620245aa90e31a4e404c6ee93a126e6492c883913f1d2e134c1f992dd1ef242542748d111b05404e409898112fe47c423488011d2e404c80c4d27954a1ffc6a2935d14764dac54e8eb31e122a6477f903b26da26643fe8d2709a644fc9b993a11bba2604230897e9a4f349c6a98d4f21563a2469490a49a4f349c69890a4998b4aac76c93591f7a3e943fe849d0ff6067c75d851f1df23bec0cd8b05032a2a9497a8a8d14261ffc6a2935d133247749e38a05143628ec9b58a9d1d6614645218f0915323bfc81d936d1872145c2e285d11e6e40b481f8fdf17ee126c24b8d3b12e2211486d8c5710223314716928b10022b344058b8322ae3c1c51a9389270a2d3c9f78a9520723f8c7f0937f16963324632832105520a7c1cc8f9f2272464c4048b55268e2d849428b7d204241547e28dd11b6e37749d093a5257a441c89f917109a60fcc8af93e11f023eaa8b8d125102136de4c0897f08de468c33a87531e81332677d8bf70ffe35145528c5710224d5494d8e25199237d41218ccd130225fc6cf9107227e11846db8da109a61dc422890b2a6b307940e588131c5a2002955cfa50ffa12743fd8d3b10224aac404870526b207940e588131002395c8b88e2ca6b31fec0cf88111f4a1ff424e8ebb0a3e34ec95588090e0a3bec0cd8b05032a2a9497a8a8d14261ffc6a2935d133247749e38a05143628ec9b58a9d1d6614645218f0915323bfc81d936d0a2e17445fb887f093625c486d8c5726b2395c4058b8326521a8c1908faf1c5a31944008acd26aa455c712898112fe11846bb91259d2e449272bcfa50ffa12743fd8ebb0ba234ec0ca87ff21b609049458db31cae3312994d3590ff6066c5828195154a4bd4546819f14261ffc6a2935d1f4a26643fe91dd278e281450d8a3b26d62a747598ebb0a32290c7848a991dfe40ec9b6902d207e3f7c24e851f1a764aac5aa90e30a2e174424d849718ae202c5c186a3198a38b44008acd22ae3c1c51a9389270a2a547f18fe126fe4a6c632932906fe0e9c87083631fda3c0c6cf53598ff6066c5828195154a4bd4546819f14261ffc6a2935d1f4a26643fe91dd278e281450d8a3b26d62a747598ebb0a32290c7848a991dfe40ec9b6902d207e3f7c24e851f1a764aac5aa90e3102220243828efb0ba23cdc5fb897121b6315c4098c6706424ca49aa8eef26b23b4c40090e1030a0d8c80991f11fda05348c98d9f0cea19c46ee82e120ba36cc6d093a1228a49944054ebb8ff6066c58292f5151a067c50981950ffe35149ae8fa513321ff48ee93c7140a286c51d936b153a40b45528eb3207e3f7c24e887f0936125c69d8971108a436c62b88111d762054975881318ce079470687f50b8e3bc49aa8321267e3b847ab927326524aac7698801159620245aa90e1030a0d8c1b091f12046464c6cf8ddd26da4e84871902f1c8e2a6477f8f072712415c405824120ba3dbc05a900921121dc492491630a8e4cc4237847108e6466a924c2412491415e9f790571a8a47c46ee93a1102a204c955880906423b4c9398efb17ee284c86d8cc717060904766905d23c63dbc93a80b516f647dc7eb8e45152a3f8c9dc8a431b2e49263fc92491e2947de4048a2d145613fc27d91f71fb24e145a48a9526b63f8c70d4cc7a52a331a99fd2eb18ce436c4088fa50ffa21fc3fd81950ffe066c75d8c571c1a1fd49aa8815093a204c0f28ef10b8e3bec58292f5151a067c5098d4526ba26648ee93c7140a286c51d936b153a40b45528eb3207e3f7c5fb849b092e34ec4b8884505520ab48c9880b17064cfc1bf837b1cce0e344008acb23e2408c6ee936d274240bc7238a991dfe3c1c9c48b4f20724c2c9d592951fae3c5c6638e450f0a49e454a82491fc6485c9dc8fe10ff2290c9bf810d253606442789126a52b28b4515929509f6290c8d253aba3263bec5fb828504864c1417192790756331c9d5915da72e4572985cd370e0a445440493ab050a0eac171533fa5d6204c7d287fd093a0ab45c1880b1022436c43f87fb032a1ffc0cd8ebb102a07947068ef10552464c3fa832118ce315c9aa8efb25ea2a340cf8a131a8a4d744cc91dd278e281450d8a3b26d62a748168aa51d6640fc5fb8d3b12e22c144229087030a0d8499f8d370e0a1bec88a9139261620245ab91ef24f24eac9258285199a28d47718e5b1e96391c6ee8a9927423bfc81d91bd148610540a39059097a) (ReplayFast.packedGroup 6 0x21145828a131a8a25c42da85b70b5a20045668dc30ffa266428e8e09233e1d4c8da81cb206a1fe47978b8521c22a94521915723ba4f1c5028a1b146a4e145468a951fc63f849bf935d14723c2454d8eff1e0e4e247868a9f1d66408c9b6901f1e163f7c77d8c9519fa0d5c916880916aa33e490683f71bd606442749081036e15248b890652162118c6ba8c650cee3f645b7935517ee4d028dad0e1151a072c8ab8a43102a1a7435186970f762fdc40591b518ca3bec1208325206a4d541ab922d245e48344048b550322409c0da897ea33f382486d87fb033e3e6469d819b1f4a4bfc72a8f371b861ff40ca87ff218216b44008811209a072c2dc8815108a467c7a18f350ee2152480484e91bc63b6434e86a30d2e1a844058da104820c946d9909d262a0bac1a98f5d19ee4bf26f1cf371f4a16b440081cb0b7220547a98de320fe39dc4058325206a1fe41fb8809047e0d4c18183051cca05dc8214e778ee239dc6e187fd1f4a20040e588151eca4c446de923502de36d27b2c7fd1eca428c74692fb210642146918d591e75382686d87fb1f3234ec0cd8fa51caa3cdc6e187fd032a1ffc86085ad1002204482681cb1ea605ec70487550ee2151492985430ff23b6c81a86971016378c7998ee525f63a347304f99a1823d4c3fd81950ffe16b44098fef1002073c83f85b9102a436c80c90e106c23e647a2906ea09b45dc82650c19a7625c43fd819f032a1ffc6a28a13154a066c582884521b6315c40890c1218e3cdc28c851f0a3a145c86e8a43187244e47d2881318ce0c848018a8d22aa1ff44cc91dd1dae4f1c4008acd140a455c50d8a35270a2a547f18fe126fe3b3c3b48f43216243846ab90191f96388464d91231daa48f47fc90871fa20aa44058b831ad61b1c9f98bf71ed24d1c7148c2f22821d1c6de8dd924694d1e9ae8f0d153a3acc811936d203e40fc7ef8a391e122a6477f8f0727122d3c81c8e25268e34e44c04f699f960c841218f69064236f408792152472444c91a814d10161fe46ec8deb0bde4d22767c7fb0336436c69d900322aa1ff476b88012182147c28c90c71f4a204c190913921ba3cdc40a90191d9e0dfc87083611e8642749058e7705ae4242801d0db1a761fec0cd90c71f4a44e486e81950ffe20440c585890a7620047a1901920053e966e18fa4a273436c69d87fb0336431c89c881327663e962d487fca27320443fd8d3b21b6066c8608f37064244e291ac10f246934ee3fd81950ffe436c4088d3b1f4a1ff424e887f1d763cdc2e885c50a3e4aac40a8769231a41747fd8d370e0a445426f880922be42cc88592f5262635846d08d551d1d4bd640890db0ff621140ca819f1a764bd47d287fd093a3aec2e885c50a3e146495587ff102a1da48c6905d1ff61bec88a84df22be42a4833910b03362c145528a8d142635149ae899923ba4f1c5028a1b14764dac54e8eb314863c2454c8eff20764db4816903f1fbe1c145ab90e3216620247108c3917ee25c462b90e10ea6447c8da8d651b42468497b8e071d46359c6f08e7d10022b343d78b3d239a072c8ab8f0718ca2d346f68191146a4e2464d8b652742043c9c28b49274a47ec54a8e291fc6386c9c8510b8ffe20543b48d4d0f323a8c88582e29ff7417486d87fb1f4a1ff424e8ebb0ba220440ca87ff255620543b4918d0a3e171479b8d3b1e8642c43a987511ff634b47518f210d763a2a790c7ff102a1da47518d6b04820c946b284cf1e420d5a696cd2d0ffd3fee82e88110ff606543ff92ab102a1da475d85d121b63d0c3a8875321c242c40cf85190b8a3e943fe887f0936125c97a8d3b108a202c7fd8def081e1fe40868d4b0f3646a471c88009a97103c3fc84070ffe20543b485171ad63ebc7518d4b25f6375c7c581e5216635949628d0b08a634443138de120d53fee405905d10221fec0ca87ff255620543b48ebb0ba2436c7a187510ea642c47d287fd093a463428f85c51e6e21fc69d82491ff63a048af90b31ac236843cc8ea322160b8a7fdc8150f2e35ac7d78ffa9bdf1ff440586a30ffe20543b48def1b1a4b1a6f7c7fd10161a8c40a87ff1d0237bc8af90b320ce35846d087991d463a1c6b790a521424f4c3fc90d9021a4934223819121ea43cc0e58e171002181c2968dc909d1417686d87fb1f4a1ff424e8ebb0ba220440ca87ff255620543b4918d0a3e14642e28f370936125c97a8d3b10260794190905d2272202c7a190b125f643847e893531aae3b4c6b58ea305524ac4171824904864d5c4048d7f20be351c2f18d6f280d35fe6bf8e4321da3862955c7fb1d76174479b8fa50ffa127469d81950ffe436c40892ab0ed246349ac880b23fe417472b8812a6b3436c3fd8fa50ffa127475d85d1102206543ff92ab0ed2463469d93591db21a8c8c482e710260ec40f28f56a6b3436c3fd8fa50ffa127475d85d1102206543ff92ab0ed2463428f8f371a764d6498e8e2d216e26044bf846908c2489c7f4c8110e0a45c298ed35921b61fec7d287fd093a3aec2e88811032a1ffc9558769231a147c28b85c51e6e21fc24d849725ea34ec42288130642417489c92fb1e8642c487093531aae4064843880107620eb4171931d049220243388fe91dba419c29781911d2e044408687f907ee179483e93e0a16f4d6486d87fb1f4a1ff424e8ebb0ba2))) (q (q (ReplayFast.packedGroup 6 0x382408891cb1ea6346c68c863d0d4640d45c18b05159a2a945098d4526ba290c786915714723c2454f8eb320464db480f8f0b1fbe26648ee93c7140a286c51a938515363bfc7839389169e40e428e8f37039616dc2da8c5725f647841ab9083210a348c19d853d1fd22a346b88d75152a36c46a390a11fc618047f092dd1fea4dfc3db8c65253540d679b81cb064a40d4794823122b60d4c84e87f91e3a08cc67b921725fa0644804867702de4e6268dcf530ff6066c58281950ffe43042d68acd154a20440cf8d3b209a290c5098d4526ba20048ab8a391e123e646e189990ffa47749e38a05143628d49c28a9b1dfe3c1c9c485b721b63e9472a851d239616d468c8d1b1fb22d2470481111e1a2a7c759902326da407c7858fdf169e40e49f792ff1e6e072c2dc8815108a315c4058b85064a40d4687915b21fe1fe40928b5509822d845468a951fc63f849bf8b4516ba353c8428d231fd235d45b792a31dee4d540c88c65036e41926a7ce090ff6067c408819b1a7641340ca87ff218216b440081cb21b63e647d292ff1caa3cdc81a87f9098204446878125064a3d4c8e58d4f0a3a370c4cc87fd159a16e440a85b70b6a25c46a28a13160a211462b8ed90d3a1a5c8da91711fda36cc175909d1dee4c547ae4f539ea609044054f538ff6066c58281950ffe43042d68acd154a20440cf8d3b209a290c5098d4526ba20048ab8a391e123e646e189990ffa47749e38a05143628d49c28a9b1dfe3c1c9c485b721b63e9472a851d239616d468c8d1b1fb22d240e592ff1c1204441218b5516c209242708f0d153e3acc811936d203e3c2c7ef8b4f20724fbc7a9884518ae1a8c1208deb21064214691853d1fd22a342348a951fc63f849bf905502f24b6c7994deb9b861ff435185ad1002072c6f592fb27763a34708908d1a9241aa6a7cd4f1a9a3fa28e5c80904863e646e187fd0ff606543ff90c10b7220542d688011022066c69d904d0396436c7d292ff1caa3cdc70481111012456c40586a323c24c14966515b864a08fc8f0c353060a0c0c7324d199c12044486d87fb033e3e6469d819b1f4a4bfc72a851d1e6e370c4cc87fd032a1ffc86085ad1002204482681cb159a16e440a85b70b6a3d4c4b88d4514262c144228c571a32202c19291e1206a3ca468790ff0ff20494260915b1db21a7434b86a122e246d41208db3086e3fb484e8ef7262a472c7aed2fd1eb9456e0928121064a1ff48428d231fd2456c6d38241279646ac77b936521f23f3268cce0902221fec0cd8b05032a1ffc86085ad159a2a94408819f1a7641345218a131a8a4d74400915714723c247cc8dc313321ff48ee93c7140a286c51a938515363bfc783938921b63e9497f8e550a3a3cdc0e585b9102a16dc2da88450d4634647ec88191692369c9dd9083210a348c29e8fe9151a35dc54a8faf1dd23f8c09581251fc24dfc5a28dbb16aa3254121922919ee4d8a6ddc7fb102234ec7cc8dc30ffa1a8c0ca87ff218216e440a90db033e066c7d292ff1caa3cdc8268e0902224eec8428d231fd235dc7d793cb0b5a20040e58ee9024204a49b28125029a35d423491071b76420c29e8b05159a2a945098d4526ba290c786915714723c2454f8eb320464db480f8f0b1fbe26648ee93c7140a286c51a938515363bfc7839389169e40e49f78f53108a315c5b08b5d228a3bdc0c8816f036e3f3416291ab277e2e0c63292a326a93f364088fcd1e3242c28a2c815108a09241208247228a428440b92a30bce03bc1658dad26aa02c4048809918ca3bd46cf53bb8b7220546e187fd0d463cdc7d285ad1002072c7a98deb25f64eec9048f8d1d1a39fc19881210252418c123823b1e92424a68cc7fd0d4634644084e098ff6066c58281950ffe43042d68acd154a067c5098d4526ba204469d904d14863c34400915714723c2454f8eb320464db480f8f0b1fbe3e646e189990ffa47749e38a05143628d49c28a9b1dfe3c1c9c48b4f20724fbc86d8fa51caa147479b92ff039616dc2da85b912e2211462b8e09151a2a547f18fe126fe2d2c8cf90e10ea646d47978f8b048620245aa8b6120aa4e3c68ccd19080e3c446919124a0ab09045c18b7d20aa16e440a8efb1df230e47de85b70b6a347468d913f1fb22ddc5a2904716ba389c5b992a327164a149aa8fdd204231945fe8fc51fde0c841d38dd105ba4a645fb8bf89f173e2c3fd81950ffe43042dc881521b6067c7cc8d3b03363e9497f8f2f18ae21145828a131a8a25c42da85b70b5a20045668811209a370c3fe89991caa3cdc28e8e09233e1d4c8da81cb21c23f2c3a88f531bd239fc8428d23245e0d5c9168809067604b47f48d7708c635c46ba938f1b6217d474084e907ee180c3fc903521413a062678e81248a426a7c5c7fb032a1ffc86085b9102a436c0cf8f991a76066c7d292ff1e5e315c4228b05142635144b885b50b6e16b44008acd102241346e187fd1332395479b851d1c12467c3a991b5039643847e58f53049237a48428d231cfe48bc4048fe90c7a118c7888f8b25c939fe2dc88151e6e39fc6e187fd1f4a16b440081cb1ea633fc9664de9902a3cdc73f8dc30ffa072c6f592fb277633fe18e8cff1bd13cbe405824121b61fec0cf8f991a76066c7d292ff1caa3cdc408904d10160c940ca87ff218216e440a835318ae) (ReplayFast.packedGroup 5 0x2d3c81c8c5718ce4d549338bf71a6e42148418d2308b6119474b9295151a15049ca8edaa52b1ff42c690db0b5a431428b851d23e21fbc3f487f5210e45dc4cc88151df635145828e2525124a5273ac7fb03362c140ca8aa5033e284c3ff8d4526ba3d4c9198fb913321ff48ee93c7140a286c51d936b1a7620443f787e90fea45dc7848a9f1d66421c811936d12e2315c633935524ce407c81f8fdf102a3bec4098bf71cea073c1bf906f1c7e16349d68a8d146a3bc477090191e462a649c291931db243844058b831dfe2a547838fe327123f845a793ef26fe40e45a58df52722441c9d293a11bba26044bf847908c2468c74b8f40a0df3d4c40887e90ff648cc3f7819b160a0654552819f14261ffc6a2935d1f7226643fe91dd278e281450d8a3b26d634ec3fa91771e122a7c759908720464db44b88c5718ce4d545fb8813102a0dfc0e78e7522ee3bec6a28b0521b60c84837915720323c8c862818b030a0d844058b831e6e146428e8517151a39949058e25221a3d2a843c8151026436c5668acb0b1a16b40e7837f218a3cdc1908519210e3d5c0c2836102a6482c84e81b12655499e0cd8fb90ffa1fd43f488150fde204c0ca87ff21b620241219267159a2b2c2c685ad039e431479b83210a32450c1a9922d060a398a933c19b24663ee44cc87fd0fd220543f78bf70fea499c73a88010b1a4c12933c809033606543ff87ef0fd21fd49199177102a3ee49449266a60b20240cd81950ffe45dc40a881303ca0c84982932727630d8c1548ed2a2ef204c86d8a4303ca41bc8bb93b0a5131ff43fa87ef0fd24c149d6c58d22ae2002982c243102a4c149d6928922b9499e4048243050a499c0cd8fb913321ff477d881317ee067c0ca87ff1a8a284c5528b051c562a340c085a106424c9a933c95724ce02b474853279012090c77d8813033e06543ff8d4514262a940cd8b0521b64c9c860919306fe0dec7f78e2b1002431454685231e6e14640c390fd1af2450c7b381271ffd34de40a81950ffe066c69b8705222a4eb440990dd22ee16345218801159a0c8473a837f22ae430677d819f032a1ffc6a28a13154a066c5829327210e464c0c58a8d1c554eb640990db03ca0c8483793ad06a53d4e4088f53222a1fec4088f530e0a202469b819b032a1ffc86085ad1a7620047cc8dc30ffa436c7d292ff1caa3cdc0e585b9102a0d4c192880b0d464c149664f53a1b61fec7cc8d3b03363e9497f8e551b861ff40ca87ff218216b440081cb1ea6346c351904d259a33d473f504d90221fec422819f032a1ffc86085b9102a16b4400819b1a7641347cc8dc30ffa436c7d28e5525fe)) (q (ReplayFast.packedGroup 3 0x28ec9b58d3b10221fbc3f487f522ee3c2454f8eb3210e408c9b6901f207e3f7c4b88e75100247c440a88130b1a436c2d690c506423bbc8c98ddd274240bc9c28a9b1dfe3c1c9c48b4f2072079428b851d18ae319c9aa8fbd19363bec5fb92fb1db21a7c7698f5703162a3454a8e25252a3f8c944845b1fc24cc49bf852f25014bee4088f530fde204c3fd819f033648cc7dc87fd1cea20042c68d3b21b606543ff85ad218a0c840f292fb160a2a945098d4526ba26648ee93c7140a286c51d936b0fd21fd48bb8f09153e3acc843902326da407c81f8fdf12e247c440a8eef232637749d0902f270a2a6c77f8f072712) (ReplayFast.packedGroup 2 0xff606840cd88031022436c3fd819b032a1ffc69d8f5324661fbc3f487f51f72204c40a87fd1cea20042c685ad218a3cdc19081e524ea202c5c193b11a8949d64098241055a49d476680b305d535163fd819b160a0654552819f14261ffc6a2935d1ea648cc7dc89990ffa47749e38a051436))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000100020002000000000220200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000100020002000000000220200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000100020002000000000220200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 57, 97, 113, 128, 152, 169] 0x2000100000100020002000000000220200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
