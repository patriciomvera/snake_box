import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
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
def ports : List Nat := [0,3,63]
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


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd43a6)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11b806)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11e635270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x72064)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc758730c)) (leaf 0x1e62ec59833)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12be50278)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 121, 25] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023f470881)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xba15422815) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125643484)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c728e3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x101dfc260)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x109e0c264)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf15db256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbc5712e0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11462126a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x104177) (leaf 0x12fe5827a)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x114a27)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10e615428)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13b8c6)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeadce252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb355f2bc)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11a62d26e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xd2d9e33a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124898)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1328b4)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b826)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11fe3846e)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12de54278)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdd5b3364)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10d613424)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x5)) (.fork (leaf 0x1ba2744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12d8aa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x126645488)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1298a2)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11862926c)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 33 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdb5af24a)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e264)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12c828)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11d80a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a844)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x144858))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11562326a)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e899) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xffdf83ee)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe0dba24c)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfadee25c)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11f88e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x129e4c276)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427811) (leaf 0xecdd2254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb5563234)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11c63126e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x15a29416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1376674cc)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x107607262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d53a8)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf24e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7506a)) (.fork (leaf 0x14227c4b81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x12ce52278)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdcdb2362)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c470881)) (.fork (leaf 0x1422744d895) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x125e44486)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe7dc838e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11762744c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x104a07) (leaf 0x133e604be)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf1ddc3b6)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbd5732e4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x122e3e272)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114e2226a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11620c05803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121812)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe05b924c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x175ee42a2))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1348b8)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e82c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc4d82302)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a824)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb4561234)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11b62f26e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0d416825)) (.fork (leaf 0x1c629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1318b2)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123896)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x136e664ca)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239454869)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2b452825) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10960b264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf05d9256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c124e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x113e2026a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13d8ca)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10de14426)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc357f23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e4648a)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141f5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe9dcc252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb255d2b8)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13783e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf3de0258)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbf57723a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x124e42274)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x117195) (leaf 0x147e88288))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13683c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12222408809)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x130830)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xce595242)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x132e5e27c)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12789e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x6a054)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc6d8623e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13c848)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc214426849) (leaf 0xed5d33a4)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb6565234)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x137e684ce)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a29451825) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x106e0640a)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee5d5254)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762bc558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x73066)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12c651278)) (leaf 0x1ea3b4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdcdb224a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac33863)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ce12266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e470881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf55e3258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x125e44274)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1622bc5382f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x133e6027c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x109e0c416)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf1ddc256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbcd722e2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12263d272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c678c7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x114621440)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcbd9031e)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13065927a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2023c4748d1)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22e454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x134838)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4581300)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x128649276)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11a804)) (.fork (leaf 0x17e2bc5388f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11ae2e26e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x123816)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x136e6627e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd7da8248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd219431825) (leaf 0x108e0a264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139842)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe3dc037e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17a6ed5d8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11361f26a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x610a212422843084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc9d8c240)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13d84a)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12681c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14266)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x85)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126e46274)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ae27c4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe95cb252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1de2c45782f) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x118e2a26c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12c8a8)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d88a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13a8c4)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622bc5588f) (leaf 0x17e6f55e8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x115623444)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1005f93f0)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcdd94242)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13e8cc)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12781e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc658523e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xed5d3254)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb5d64234)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x138840)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xea1941a825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd4da2342)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x137e6827e)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x124818)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10760740c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeedd63aa)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf37c)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x179eec5d6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12d653278)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 57 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b324a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x126645274)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x129822)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1de2fc588af) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x117e2826c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x102dfe260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12589a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10a60d418)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf25dd256)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbdd742e6)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12363f272)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def45e6))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x114e22442)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe05b9370)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc568ab) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5b036)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12e8ac)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f80e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x12964b276)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12a8a4)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb4d62234)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11be3026e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xda19416825)) (.fork (leaf 0x1c62ac51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105603262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd45a1246)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13766727e)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x109145) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20230440841)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10960b414)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62744d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf0dda256)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbbd702de)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12163b272)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee5da))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x12f65727a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10e615266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x87)) (.fork (leaf 0x17a2844e88d) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf85e925a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1181f5)) (.fork (leaf 0x13225c4a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea5cd252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb2d5e2ba)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1378be)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13f84e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdc5b124a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1338b6)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbfd782ee)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x125643274)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe75c7250)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1308b0)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f27c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x6b056)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc758723e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13c8c8)) (leaf 0x1ea3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xeddd4254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb6d66234)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11de34270)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106605408)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3344)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13866927e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24040ce4f4d85fe1e9c4604f4b80fa22dc43d88be9e9322f438e8e7d0e413d1e148828d1d353d1613582711d3d3d0e6be8d8c9de73bcc5cb4f419de62e5279fcef317253cf67798b909e773bcc5c74ec39d862a9279ccec315453cde7618aa09e6b3b0c54f4f339d862a72762cec5152d3cc67628a929e5f3b145484f2d9d8a2a3a795cec5151938ae7158a729e5338ac5384f279c5629ba792ce2b14d93c8e7158a6a9e433b845314f1f9d9a284278ececd141d3c6e7668a0c9e333b345054f179db6280a78aced913d93c4e76c89ea9da73b4c4ed4f119da6276276aced513993b2676a89ca9dbf26f476f8ec9135d3c3e76f89aa9e1b22ac3234f0b9156116a784c8ad01f53c1e45480e29e0b22b40404f03915200f2780c2090c8a230277fc8c310ee19743ef4efd90ee210277dc5871266161277cc5130b093bde2c585070aa53bd605a88b29de72e2c7548b8c9de322b475f80f89b5b22cc0588dad016d3bbe20d8eed82561552775c8bb049e36dc12b4ee9916a154c49685509dcf278c4f28ee588b201d445e4ee388d622fa715ca671d4e29a2762ca8915163afe28e851f116e03dc4614ec19d862b1c5648ab5156e2ac45518a9514fe3b3e53a88f914ed3b2e5538aa91d8f045c29d88b49d872a647578a9a9da3125c05088b89dbb28ec0528a3c9dc33b845268a3b147a3b5c7708edb1d9a293476e8a011422288c7708a4f145628d276bca1511e2285a76eca3d147627cc47689f49dc33b8476e8ecd14263b6c5028ed713e23b4c4f08ed11d863b1c7658ecf1d823afc6c58d8912e13afe75f897e9d833b044c64ecf9d9e265a765cecb13493b1e76389b49d873b0c4e24ed19da2274a76ececd1db63b647698ed5144e28a450a8a171422280450189f313ea27b44ed89cd1dba3b2476289ad135e26a44ce8e2b13353b764de89b71372029c76e4ee1945628e276fcedf13323a8c4cd4edf9d8a267276ec4c911653b365038ead14113b6e76c8ed713dd3b6676c8edb1d9a3b2476289bf138226e44d689af13522674714899a9db73b544e74ed99da6277276bced71daa3b444e84ed79da6277a76ac9c71d562722769c9d51d4a275a768cec31d9a270a761cec71d8626ca763cecb1d8e268a765cecf1d962652767cecf1da236246c3896e9da33afc4be4ecf9d82262a766cec31d9226c2761cec71d862682763cecb1d8e264a765cecb1d9a361c6c2896c9d9b3afc4bd4ecb9d822622764cec31d8a267a761cec71d862642763cec71d9236146c1896a9d933afc4bc4ec79d82261a762cec3131e3b147638d811afe259a763cebf12e93b1676089829d873b0c7628d831b0225a2762cebf12ed3b0e4c28ec1915a260275fc8a912e53af6004892b00153aee004892900153ae6004892700153ade004892500153ad6004891f00153ace004890f00153ac600288e3000d3abe00288e1000d3ab600288df000d3aae00288dd000d3aa600088db00053a9e00088d900053a9600088d700053a8e00088d500053a8645788ab119d3a7e45688a911993a7645588af11953a6e45488ad11913a6600588a700113a5e00588a500113a5600588a300113a4e00588a100113a4644d800a9d1f222c0054e8d9112002a745c88700153a26419800a9d0f1e5c0054e858ce2001a741c66f000d3a0633680069cff19ac0034e7d8cd2001a73dc667000d39e633280069cef198c0034e758cc2001a739c62b000539c631480029cdf189c0014e6d8c4a000a735c621001539a629980069ccf14c40034e658a5e001a731c52d000d398629580069cbf14a40034e5d8a4e001a72dc525000d396629180069caf14840034e5589ee000a729c4f50005394627980029c9f11fc0034e4d88fa001a725c47b000d392623c80069c8f11dc0034e4588ea001a721c473000d390623880069c7f11bc0034e3d8882001a71dc43f000d38e621e80069c6f10ec0034e358872001a719c437000d38c621a80069c5f10cc0034e2d8862001a715c405000538a620180029c4f001c20080049c4b001c1ff80049c47001c1fe80049c43001c1fd80049c3f001c1fc80049c3b001c1fb80049c37000c1fa80009c33000c1f980009c2f000c1f880009c2b000c1f780009c27000c1f680009c23000c1f580009c1f0fa40044e0d87ce0022705c3d5001138261e980089c0f0eac0044e0585de0022701c2ed0011380617580089bff08ac0024dfd845200126fdc227000937e611280049bef088c0024df5844200126f9c21f000937c610e80049bdf086c0024ded843200126f5c1f3000137a60f880009bcf07bc0004de583da00026f1c1eb000137860f480009bbf07940044ddd820e00126edc1050009376608180049baf04040024dd581fe00126e9c0990009374604b80049b9f02540024dcd812600126e5c0910009372604780049b8f02340024dc5811600126e1c0890009370604380049b7f01a40004dbd80ce00126ddc065000936e603180049b6f01840024db580be00126d9c05d000936c602d80049b5f01640024dad80ae00126d5c055000936a601580009b4f00a40004da5804e00026d1c025000136860028023000d367e0028021000d3676002801f000d366e002801d000d3666002801b000d365e0028019000d365600080130005364e000801100053646000800f0005363e000800d0005) (ReplayFast.packedGroup 6 0x1a8443d8fc49f5b33041798caf186222f42c88d290b1a2df46b68d651692328464a8bef1aea2d7c1ce839306ea34747db832f06a60d64195832919ae35744688ced175e35447d68bbb167a2f245a88bd716ce2fac5ba8bff1706305479f8c2b175231045dc8c55178e2f545f38bfb1822309c61e8c5118da31fc6488c9f195a32f46688ce719f6342c68c8d251a6234f44748cc1195e350418d8d4d053a356462c8d6318ce35a463d8d73191e35ec64e8f43195635e465d8d71199a359c6718d6119ee3ee46aa4fcb9a360df47e38c5b1f5e197432b86510cbe335c74e8ea1175e13fc2de8e4d17762c2457a85e7166a2f245868af70c122cf45eb8b0b163e2d445f58b2516422d9c5ff8b39166e2dd460a8b4d16962e0c6158b6316c23cfc5b98b7117522e045bf8bb91e7a3cec5e38ba517422f545db8bb517ce2f145e18bfb17a62f446088be317be309c5fb8bf3188630346048c551846307c6358c3f187631fc6288c4d1922319c6318c9f18f631dc6568c8f191a32f464e8c9b19a232ac6548ce7197632e46668cc919c6337c67e8cf91a16341c68c8d171a4a348c6988d2f1a7a34e46a78fcb061e35046a48d5b1f913a1e46388bf1f5e3a1c7df88d30e6e3a3437f88491ca63a727e0c8bf1f5e3f047438fbe9f6322d440c88c1104214dc2fb87710d161a4c45e86c91f6e195c1a98e9d11a216f475985e70c123ec27e5c34b032a0d3a7e4c35306b235746768d6319e635a46818d731a2a35ec6908f431a5a35e469b8d711a8a359c6ab8d609f8f22ec7278f691d4239f43504fc59f2a3ec418f4fc3918e22fc3b687771f7e3f0432b86511d3a3a842de8e530bc2179c4248841094e184439488d31d1f3a3c2404fc1917e1cdc37f8e9d0b7a179c2b385651f113efe438887511a53ef633a8fbb8cae1afa7dccd071a92345c69c8d231a5d3ede18f891506413ed673e8ea09f673e8446088bf0a6e3b9445d86a30d4a3da47278faf0d5e15f43048fb11f2a0c741de817f02f6079c4684f9584163e527d8c353065a0ca446881a303ce05b40cf4faf917e1cfc4af87389d0b3a147504fad966606bc59a4fab9e0a22fa7d4c8b11dea183c24383e107c6178a7d3c0f5073605127c4c6c112ae1afa7c5c8b10bee3e2a7c2c81910423e144604f098c7e216c3e74f5f9ebe22f27d0c8bb0a023a7433a86350d453e5e4618f6b1dfd3e8e4628fa31f2e00bc7d083e111713e1e6b18d551ad235846b98d671af635c46bc8f429e0f22d42a685590a953e8645b8619116222d42fb853707ba231c2db81c107c6179a7cbcfa3116e00bc45a817102fa22c46d38da51f2e17dc29b8609118a0f847d04eef8b6e179a7d1cfa3005e22d47cf818102ee05c40be8f9d11623b9401888bb1b6636d40198eab1b4e36a46d18da511d622fc7cb85f70a6e23142a68eef1e0e2064410858d0b16157446081e71f0e22c401788b50bee231429b88bf1b66368c6d28ea31b1e146c28b819f11060f841ee83e3118e178c7c984871d3a3bd432d86ff05ce1cda7c3c8c305e63e1c1c9839707c20f741f183d9118e178c784848711a20b8477a4f07805e22d47cf818102ee05f44588ee5006222ec6d98db500663aac6d38da91b4636942fb85370a9a3bbc40c88210b1a162c46081e71e0a0bcc7c38393072e0f841ee83e307b2231c78488d105c23bd4243860f0bc53c264608ee51d720f1c1a9832307ae0a747ca4f9b916e16dc43c85c49f473e8c7cd8ebf1b2e36646c88d8f1e1200c445d802f116a22c42fb8f9f006614dc2a6881911823bbc2c5858d10423b947c588c51d7e06040bb817d1f3a36cc6da8eab1b4e36a46d28191032a079c45f8f0505e63e1c1c98397065a0f741ec8323118e3e5414e82a1052e0b541708f069e133c2407e8017010a3e227d1cfa311713e963828e9c9f470f844624fa187ba0f8c2f38ef18b6e231a783c8d11d720f5a7cac8bd0dd61dc47ae86410e453c164618829118622c44628ea31b1e0f744638f931ed63bfa7cdc02f116a3e7c0b8817d1f3a369c6d28f9b11623b940be81711e0a3afc6d38da503ba01fc07a8f97005e22d401888bb116200cc2fb8f951182206429b854c9e0b22c401788b50bee00c445d80331b32365c6d38da91b22363c7828083010a005400b80e501fa3c1c77888ff0a6e3e1a7cfc0e10a1a23027cec07f116e11b445f4f9b917207640e34f998b6e3df27cbc1c711713e56462802f116200cc45a85f7117e369c6d48f95116222d42fb83870a6e15327cacf9506fa14dc777856b1f213e564618ea31b1e0e8c1ee88c71dfe3dac7c9c701091a16fc2224f9185f20bfc7c7ceff118d3e3633a86330d453e2e4588765092a12da7c4c8b7117e11b47824f87916a153441088c51f0b0bcc1be4f83846608b474d4f819d423da432886c69eff230418d83231bb20d5474f4f7d916e21ec2e24f7b9d4e16c427f84f89ef303d41a24f77916e03a40d04f758a2e15f27b9c8bf0cb61cda7b8c73f12aa1cf27b7c8bf10ee1bac39b4f6d9d7a22444128873113d3dae3d487ab1d393da636986cd1d413d9e45f8293051e1cdc7b2c877118d3d8e25d88b09ec31dec3c088d29ebb1d1c7ae4f5f9e921c847aec74b1d413d6e25f88b09eb3145c3d584f89eaf161c49f85809eab242c2e14f5390ee22fa7a8c6e90dda3a727a7c8b70342)) (q (ReplayFast.packedGroup 6 0x2d045718b3d1e662d645aa8af916a22aac5b58b69161a2d9c55c8b7916ee2c8c5ba8acd170e2e1459c8b8315c23bcc7a08b4d1e7e2bdc5d58ba716c62e8c5858bbb17722dcc5db8b2117922f1c5c08bc5166e2f5c5ea8f3d17a62d2c5f58be7173e2f8c5b08bff17f62ed45fb8b71182a30445e18c0d16fe30ac6138bd118463cec6218bdf187e2e7462a8bf318a22ecc6358c0918ce2f0463f8c1f18f62f3c6488c3b191e2f7464f8c4d193a2fc46568c631956301c65e8c77197630746688c8d199a30dc6738c9b19c6312467d8ca919ee317c6858cb91a0e31cc68c8cc91a2e32246928cdf1a4632646988cf31a5e329c69e8d031a7232d468a8d4f198a348466d8d2d19de34dc6808d4b1a26356c68f8d631a5635a469a8d731a8e35ec6ab8fe31e853fb66a883cb1aa53fae45e8753056224541594fc58da23efa7c3cfd916b22d545b58b6916f22ddc5c38b851de63d045d58ba717762ee45e48bc717ae2d445ea8beb16ce2f9c5a68bff16ea2fec5b18c15170630445b98f3f185a2e045d18c411e7a2edc62a8b9f178a31ac5da8bd318fe2f0c5f18c9117a22fdc64f8bdf181a32b45f98c29197a302461e8cd1184a31446738c3918ce33ec6268c7b1a16318c6478d1918ee32746928c8d195634c464d8cbb1952333465c8ce3199233dc66f8d0719e6345c6818d231a2a34bc6908d3f1a5a353469d8f869f6b392c7da4e8f9d423da433a862f0d4d3e6645a858b09f615527e8c5370c0e16342c24fc39d4622fc3c68ec1006600c445d802f116a0f744588da71b523aac6cb8d8f0eda1ddc17183e107c622e42fb8f930a6e3f0c409868b0d263e147ef839d0ca2195c7e88fcf1d3a179c2f086110c0e15942538fbf11a615547cc87291ca613ec4248e8f1d413e6645f873d1d1a211a7e1c8b5117214dc2fb8eab1b2e3eac2a7858d1cbe16447e14ec1917e230c760865d10ee3e647e24fe98b1a16444694fe59d6e3f927f3cceb06b233b27f2c37f06a20e4c1d64fe39af235846b38d709fc335041e18d429fbf1b2449986c69fbb197439b4fdb91761a8c4ab86a09fb3357475c8d5e9faf146c3ef4fb19f6222ca7eace571cb2152a7d4cfa9118a0f8445c4fd38732230a7d4c8b11f5222cc77187951f9722cc2168fca9fa31a2c34986c29f9f16fc2de8e9c9f9b3dac4204fc990f23ee628d85c49f5b1c047d64fb38bc625342f44fbd91761b4440986a49f63133449c84ce9f9722cc307848709993e1e6ac8d491f0d3e8e68788211a213e9e7d388b09e2b22c42fb8487096d3ea6462802f116a22c41ee88c71b6636946d18fa911623b941ee88c71e2a3e8c7ce80ab117e3c1c3c68da71b6a38344588ee5005e22d401888bb1b6600cc6d48ea31b1e0f841ee82e305c20f8c1ec88b9118e3e4c7e588190d161a4c4608fb1127e3ef27d8c8c31f0a0bcc1ce83931f621b247d988b69f533ea447588b70c3239461f083e3117217dc777c5371ddd3ea645883e1117217dc29b8fa89e0f22fc3c6802f116a00c445d88b10066369c6d48ea31b26363c1f088b90bee3e4c29b8f0711320b8c7e288c31f0a0e7472888b9117e19d437f86570d921afc39b868d0ae618b441d85e69ca33a742de8e510bce15742aa4fc59f8a22fa7d9c6570a2a3a727dec65d0d913c1e3c688b5116217dc25b82e31e0e394445a8537091a3ef42a74fad8dfe3a727e2c51710ee197474e86ff0e6d3f2e45a8ea31b1e17dc29b8f931e0e153c7288fbd8ac2157c7de8e9c9cc339347308ea09e0b1b3c36888d29f1b3e3445d4fa7896e24e425a4f159e2a0f8445c4fab916a15344a0854a9d8322fc46188290cba21dc7cb8f998e021cda78acf15116e18247ce88bf1f320f744634f999f3222da78ac033006222ec01788b511623b942fb8b5f0a6e36d456e8da7154e36cc5288f211c56369450a8da3136e3b7c76a8ed31e2a3c5c78f8a23145628d477389e913fe3c7450f8a331496297c7948a871d8a3b0c55989a91e1e26ec7648f1113ce27ec78d8a1b145e291c52d8f27150a3b0455a8f311e722ac45618adb15de3e744fa89f71e3228645168a4314ae3c945408f2f1e6e2abc55f8ad915d62c1c7d18a7514f63cb479a8aad15762b545738b03163636dc6018d9b177a3aac6cb8da91d46363c47588bf16da3ea405682e505c60b9c1708a3d147e29547918a791e563ccc5558ab915a22b8c57f8b1716623eac6d18db51b4e3e9c7824fab95962b345708afb16262cb45a38fab1f962c9c5948b1f161e063c5798af69f972d0c5ad8b6b16f20f841ee83e307b20b141658b49118e320c60c8b551f262da45bb8b891de63f2c409881f103220847c288c1073a0e4c4918fb1096e12d47e288191182208440f8813117e14dc2fb8ea31b2216342c585491f82195c3288e9d1d4216f427c84e51c9e39342f38fbf0e7a1844375883711a622f475c8fb706b222327e2cefb0b0615542eb86090c22181c74386570d5e1ac474e86a909f63f127e5c8bb116a22c47728f8b07b235b41f18d6507ba34cc46383e11692328464a8bef1aea2db462288bf18de17dc5af853717b22f2c688854d0a9e16342c8858b19fe2df46948b851e822eb47e184b51f42230466082f3195e3f2c7d088c105e622ec67f858b0b1a34445b68c45117e17dc7728bd9073a0e4c1ba8fad1f661bac7ae89570e7a) (ReplayFast.packedGroup 6 0x3c8446288b30176409401888bb005e22d47518da51b463aac0198db311623c8446288b301763ff40f088b90bee14dc44c90030a9e3ecc2f3858d0b223f3c33a82e7117e195c37f8fdf0d9e3da47e388bf006222ec458877709523f0c7df90209f8f3f1c7d484b4a04b22dc30c8e50a04714dc2a750219c8a1d0280fc8b301763fdc80681e3116e22e443c85f70b6e226445f85e50bce123429e8f6b203b3eb4420501b8e7622fa80ccae315f1405e59981ab166940563c3875a9ff71d0449b873a9c7f02e44594e6f917214dc2f44fa99f5222fc45d8fdb0f1a18bc7378e3f1d413f1e45f88bb1fb63f1c3c68ffaa0271c9445e50118cba20a47c44ffb8c5e3fec737c8bf0cae39bc39f4fc791623ea47e384b49f9322dc30b84630b763f22807c65d10521faa806c8b303b202ea805c53d2013140427c50078a2e3eb2802c8c310ee3dac3f1500385c622ca800cd271d6e34a27ffc893113d3ff645981d501753fee7208ea09d8322fc4618ec11052197443b8f6b1f2e1fa428b85131f5a1d04742ce451d093fe66758ced0ffe20047504f07917e197443b8f069fef22cc0ee80ba9feb02ec4594ff39d4218ec3924ff18c2e186477a4fef916623ac05a4fe390a23b8e422894d10953e767ce8ee3116539866158c409d0f328475a8ca29f2b35547ca4e4d8c7e23027e0c8b303b202d27eccfd91ac53e567ec8d609f271fbc3f688d29caf1e4445f4f7b8a6a145c7bd4f878fca230a73fc8bb1cfe3a0c3504fed916a157c2b6854e9c9322c42fb848709713fae1058fea9f33224c4398615113d3fae32188c09cbf22d42a78e5f0a993e8e7d188b49f8b230c3f089650fc93ea67258fa91d413f567ea88b49fbb21dc7ee4f21918a3c8445f8791015a3b8c45883e11f9622e27e4cfc9116d3e8624184449f47399c731854a9e0f3eb439b4fa991763ed474086a09e2f16ac27c4f219e4223141ee88c69f7322047dc4f219b6a2b740178ab51b4e2a9c6d98a511e4238ac5158da5142a22c47738f131e2e3c7c5118a351b4626dc76f8ed51da627a44ff8f1d143e28cc5258a5f1e522a1c7628ec315662b1c01989a91e1e26ec7648f1113ce27ec78d8a1b145e291c52d8f27150a3cc479c8ab115862b6c5778a3d1482295c7928a811e5e3cdc5578abf15b22bac58388b31f3a27d44fb8f19143228b451f8a551e4629f47968f35155a2aec56a8ae716062c6c0558fa9006236dc6d48ea31e0e231445f878d192a2db462288bb116a3e8c5ec8c0315ba22c45e58d9b177a3aac7608e0d1aea3e8445f878d096612a43b6877705c60f841f188b90a6e3ecc2f086070b7a3f3c7d686570cea1cdc7e28fde9f4332141f088b9169217dc44c853716be35947d08813103e20647c28d291ade33fc4608cc107360e7449182651fce2b2c68e8caf17de2b3c5718aff162e2cc417082cd058a0b2c6508c6f1fd6194432e86570cbe335c7e78baf15ea17842f38af9091a18243038b131d3a22dc58f8b7d165a2c9c7cc8b4716863a847258e4908a2114c62d8b35161222f46188b3d161a3f841e08b23055e2ce41058b9b1fda3e1a7f5cfaf1c963ebc45a8537117e0b141658feb0b163e642aa8fad1cae1cdc7e88fbf0e8a1d4445e83c105613fae7ae8feb1d413e8645a88b90a6e17dc45f878d1f56153c7ed8e5f1f6a3ebc3288ea108a6111c45e8fa111820f0410582c505960aba783cdb515ba00bc55a8da7154e36cc5288f211c5628ac6d28a1511623b9c7898f171e3e288c51a8da3136e3b7c76a8ed313d227fc78e8a1f1466292c52f8f29150e3b147618ab3158e00cc4d48f0f13763b2478889e713f63c6c50d8a2f148e296c7938a851e623ce45588ac315b62bbc51e8a4114ae3c945408f2f1e6e2abc55f8ad915d62c1c4598f9d13ea27dc78c8a19145a28fc52a8f2314fa3cb479a8aad15762b545738b03163602ac4628fd9117e1e3464a8e0d1aea2db46228031117600bc45a8fa317b236dc6018db515ba22c46d38aa71b522f2c0198d9b177a3aac7518d8f07ba34cc7608fc3190a3c1c1f088b9169217dc7c588991f2614dc5af84b7096a31bc6b282e305c20b2c1ec8bef194230646b68f951026207c40c8f851a5233fc4608cc107360e744918fe7159634746578acf15c62bfc58b8b311fa22df47e086510cba195c32f8cd71f9e3a745d78af50bce2be43048b13163e2cb45938b4716862d645aa8b6b16d22de45bb8b87170a3bcc7a08bad17762f245eb8beb17fe30546158f991d4213947268e4f1d0e3efc59a8c5b0dd6354c59e88bd18622d447f08c4116ce31545ba8c6b170631fc79f8c911752327c5dc8cad178e32f45ea8cd117ce339c5fd8cfb1822342c6138d19187a34946288d3118ce34f463d8d4d191e356464e8d63195635a465d8d73199a35ec6718f4319ee35e46838d711a2e359c6918d611a5e355469c8d489d0f22fc2728e4f1f7e1cf27e0c8b5117214dc7e085551df6175c3088e869f2b3f646b288b5117217dc5af8537169232147608c95188a22fc45d8fa3156a2f646cd8bbd1d563f6c7d5854f1f4233fc2c68e5f0b2223046608b7d1f8e34a41798fe71f2a316c7d78caf1732194432e86570cbe398466b8fcf1d3a2ebc59a8af50bce13fc2818afd0c12159c2b48b0914ea2c5c58f8d1d15962c4453c8b3116562b3c5938f2b168a))) (q (q (ReplayFast.packedGroup 6 0x3a9422250e589aa22ca871c4cd116543862f488b89daf13444594ed38bc622e284dc5df117143061ad835f11a13c9e79388b12182296c5158a5114a6297427088b3147a2904517909b142a3b4450b50c1a1823b4c51e8a3b145628bc76b909a9f8f31647e38c5aa1bf22e42f089450bc9437645c85f71fe1436e09888b4a1b3231c43c85b720a9435e04f809d1d35435645f865d1edd434e45884191c91434645981dd009a02c2867cadd0b262b7a784cf091181433617e8e9aa19702dc45950c99d4619e421584069df3162c77c50c79eae39642c78ea0a18b231448d837ca12f425c4dd4ed39da629127f0cfe11a99430e7f08d48a1833b4c5234ee79dce279a843d08713ed42fe0d381a511763a7c100902f04ad42f66018273180941f6752829120f942ee59985cb166942e662c874d18b542de3c188b2a16b22ec1278df504a142ce2cf815b1d4242c67588e9ea15f2dbc78e8b6ca15b2d045a18b33166a2c9c4868b1ea157300c36a8c04a153171445b50a784a622ea852c60f0bbd428e24f85dea14320ac1ce88c2a13f081445e509d9182218443288bd040a0c6a76fc8c1040a0f0418d4edd8e921d144694ecd918208041aa831e9db7211c76cc6eb11793b8645b81a3033d3c7630988b903ae076c45b861b11653c7e28d857c9c5722ec71a8e3b0d413b1615f874d11793b0e1a488c29d9f3a8c2034f9f81be3e7c45a5099a1323b3c7618ec51e522a1c7158f1f1e3a3b8476c8edb1d9a298c5288a65142a28ac76e8a1714a6279425288b09dbb27ac5018edd142e28545298a5113e627d405184c111653b7650889fd141e289451a8edd14913c7678e8a1f145628ca78fca2b1e3e28d45258ee114c93b3e8488ab2a1332b245639099156a3b3c55b50999e522a0c7988f391dab42445584f299e523b547698a4b21323c7c51b4ed594c23b4c5228a3b147a297c52988f314a13b4e84c8a2b1465426e78d8a1aa1333c6c78e8a209e373c6c84c909b1da63b5484b8edea1373b9c4f45099a10e27e284bc9b7085e26e284acb7b1d662df2849cbbd1d622efa824cbcb20922f2c11e8bcca09322ec33d8bcc9caf395c4598c9305ce325272bcc931cae3252828d05120922304688881b1a1d414645d905120922304687881d1a21414645a8d0f07223442824cd0f1b6e34427f0cfe11a8641246a04fe191823f846a190511a813f867f088c69e2735b475d8d6e9d9735d475e8d769e3f3c745128f1f210e3b6c5004f1d9e3a3b2c7738f129d97421c4fe4ee79dce22c2848caa721222a9c76588b90a822aa2848c8b51552046c462508f917e2ebc32f8bb0a11b065c45b508b91820bcc7bf5089966606f459a508793e63e744fa508594a2294c841c4ed09ce3a82840cbfd1822304c6018c0517ee24745f7507f91621074454803a9f3722dc28d86091f3541f6038806aa0f7103425b50799d4241de7568e9ea0eb104c2aa50738a26160a836c6d720d941c63ff87e8a0df33ac1b48ceca0db1b74750506b8dee1134222506989863d8a833c2890daa22ea832cceb06ba33b2831c8bd20be2574391506191821f4c4a887d4a0bf1c6c45e4e598afa39642c0505d85160a0474f505b91760e447755059916e03b480f505782b604ba82ac8c7108225744245053834222da828c3b9209f4124460504d9166127c30784cca097153c45a4ec79d8e150445c504990be0eec4635047916613447d4904589b63a82817c8bb034606940d48e9f04fa40bc468504382be058474d503f9176095c77588c106460c6c6fe903ea083216c3cd884aa07f376474f503d8bf6073445a4def9bde3a7a81dc3810712234281cc65d0e8140de25e88b0a06b23a40c55033916a043c45a80d7028e04da818c1a501ae0632817c8bb070209fc12b502d82c201aa815c8c1070a0bec18d502986aa0d5c74f5027917a1c844a887229f5322cc2688e41099940867a282509e9b1c7445e4e85917e1d047428736a03f06940cf4dd5832e06746ea8fd1834e3a7a7ffc4e909d6234a75cc7f30fde1fb43f88ea109c613944694ec199d61fd46764db7870e2312706c0d91f6d3fde27784f111a5409622684b69f4b1c1c7d24ff1917214f42de85e09b4b369446383dd118936a633e8e9c9b4b2314458802f116a36941f09003917217dc8014fe19a82350c7f088631179369646288b1005e22d46d28da31b6636a471f88b3016a23ac45b8ff11ca13bbe45c85f711323bba6d4c8c507c200bc45a8da9116222e42fb90029e4322e430585b70bc936a646283e11d4636946d18da91b4e36cc458802f116a3c8401888bb204a20847fb88b30176206446088c5103e204c7068db71b6a3aac6c988b90bee14dc44c86131f66179c24685b71f9e170445b82e707b20b8c17081d1117e3b0433a86570dfe3e147f28fdf105e234434686cf1d720f1c0d4862d033620ec75f8fff1fa2234a806c8c307320df27fbc8b3017623147fb900d03c622dc45c85b70bee226445f85e710f614f47d683dd1082407c7a688c307360df27e1c5f70bc140960179025118a22c445a85f707c222e2812d025005e22d4458900307c223127e3c7570ea63a82801c8b90a6e121c3078fb29ffb0f0415750238fee1fec4694e8f9d1e22ea812c033005e22c445a88c5204a162c1f088b90bee408a812c02f116a36946d18db31162) (ReplayFast.packedGroup 6 0x31d28dbd1b5236e31828dad1b1236a312a8d8d1b1236630da8d8d0af23623082857d08f215e302a847d049211e2fd2824d0491e7a3cdc79d8ba0a09341245f04f3da35a3cf48d78b64a35b46ac8d68b4ea35746a48d58b3aa35346948d48b24a34b46948d38b0ea34b3c8c8d28afa9e473cac7918ae49e5742447958ad0a1233ccc8488abc9f0736446c78ea3009e3e0c0164f859f0a231283cc28b0db61b8c1409078a16716640ab90b29e2f22e42a2860f093a177a753c5430f3e3a9c28b85051e2d402e75387a50b7a402a8fac61f08b93f8641886489e270ba4107505185d20102843c3e507a13cc67988a41210e414452c4f339e623ccc7898a42a00340047f051c9a00247228e2d1c5239147ce6748cfca3e3339c67e51ef99d233ea8f6cce719f547ae65e8cd2a3d332f466851e798fe3b228f2cc5718d9478e62a8c6ca3c3315c63551df98aa31aa8eecc2b1885476e5ff8c14a3b3300460a51d79802305a8eacf2517d53bce5ac8ef2a3a72d6c77951d196622d128e7cb2f16893ca65988b469e4f2c1458c5099a1322bc278dd09915dd3cc67988f1b14393cc650c8a309e8735947a14f399aca35a28e6d1cd15b13b568e68ad6a133473484c8ada9e6b3cd455f51cda39a3b5479c8f311e4e3ca454251cd9e6a2b128e5cf3515813d0e6b38f429fb335647ec4fe19a7e3f828e4cd3d1fc1430e69d90c2a38f34e486150019a1a40028e2cd0b2001425e6849096a387341c84b4f0f9a0a3c3a8e0cd031e1d46fe6618e57a37a32ca764cc911d913c466478f109d0f32347438e5719353a1e7438ca8a37b46ec8de8c871cae325a8dece87194946ee63891b998ba46de62391b5986646ce60e91b1980e42be5f8908fa0922f72792cbab1e493cb65d38f2c9e5f2e8c7975093973e3cda824cf3b2092424c5ce908f1765424e8498bc0a09341245e74ef396d63bca7a0cb691e813cfe5b38f3ea12b2d8c79e4f3ba35e3cec84a8b61215e2dc284ad09516fd46be5a591ad966e46ae59091a99616469e57b91a595c23c8e5668f2ba1222ae2799ca57210d424682890911e663cac53c8a551e4542468488aaaa0a328fc789ca1914593c664d48f189d97269c78c4f439e863b2c7898d729d973b2c6bd4f439e8641447898d70a0a33b2c6bc5001a00234948288d18a00340046985097a12e348c8288d16a12f40046974f0f9e1e34848288d149e1f40046964ec99d92395c64f4ec99d0e32b2788cf111cae3272788ce8719553b9e7738e5719313b9e7438ca69e4b3c94773908f17753b9e8498bc89e4b41245eb4f2d9e5a3c948478bb89e4b424c5e34f2da0922f52797cf2f1e5a423c5db4f2da1262f12797d04917a53cde79b8f2f211e2ed2797d09317853cde8248bd09de73bcc79b90af16f13cde84a8b869e833d0479b90af16ed3cde84a8b849e7f3cfc79b90af16e93cde84a8b829e7b3cf479b90af16e53cde84a8b809e6b3cd479b8f2714fe3cba79ad091155d421e8438f351e5a3c9453d5087a1222ab278ccf19210e3b9c7888ec91e1e425a8d1c41b1161468618388c305fe1e84460519f9a36428468e519d8f4a14142d8911ea3371e3445f502f834e40ba6f7cea91176095c7758def03e93b6e1db83c507823b6a6eacdd5116d40b6752807d20594666753811d01de0332838c8c30ca641c28cbcea90d0219643164f999d4a112422250738b1641ca851c8b90c1e428a83ac8b50b1e41d284ec85d213941ae752906aa06b069406b90352061415e45a803720ad402675390089d733a948164e0d91820d5c7065041a082231a80fc8b701d2407a7ffc7ed0fde3ffc75c5025916212348124fa19d4a3e827bcc877118621ec43e8f79116d3e461798f909d7b3af47cc4ef79dee22d27accea71eb141fe83f88baa32b22c425c89351eb5464e757835701d6051c06c8108a32322d409988f50269463e30e8ebd105a1e4c44f4fef9fde38fa7dbcfb711813dee3d58f7a9f673ecc45c518d9d5a026a8c5c345118546262e388b69d673acc31151878aaa22d28c2c2af1179460e754862ca3033adc41a517f8fa223028bec7e1118545ee3f488c2a2f31f8c46151779d6219ca8bac7df118545ce3f388c2a2e312dc458516f896a22c28b6c4b9116145ae2f288b8a2d3178445c51679d5a12028b2c7231179458e39c88bea2c31d0445f515f8e3e22f27b6c7851ed9457675481f4a2b71c8445e51599d56110a8abceb50f31455635588baa2a71aa445d5151863623028a7cea70199453615688bca2970ac445e5149856a22f28a3ceb505e1451615988bca2873a940355141849e22ea89fcea3005944f612688baa2770c8c46051398632230289bc31f118144d618e88c0a2670c844605131868e230a897c34f118544b61a688c2a2570d2c46151299d5e0422893c1391169449609a88b4a24704dc45a512186fa231288fcea709f144760cd88b6a237067445b5119833222da88bc19f116d445612b88baa227095445d511184a222ea887c54b116944362a988b4a2171a8445d51098a9a22d2883c7d71181441635188ba9d773aec44e51038e7a22fa880c737117d43fe42288c6a1fb212446350fb9d7a227a87cc841118d43de2f388b8a1eb1f3446050f39096231a878c847118d43be42188c6a1db02cc45950eb816222ca874c4d311653dc67b888bea1cf)) (q (ReplayFast.packedGroup 6 0x423a8fcd2791e324a248fc4f3b9e3249e479d51a99e3249e48d451b5a4f24a2478c91b4a15f49e478c9289215e307a8ddd2791e3246ea8d6cf1924f246b2994d2791e3246ac5a64f239e3249e47914f2b9e3249e47954f339e3249e47994f319e3249e479851a59e3249e48d28b289e4f3c6c79352019e324a2493c9200a38b467c8e25001a33e40028e4d19f2391425e8cf9096a387467c8e151eb9d9647aa8f4cecb23d13c4696d8f109d934b6c6408ec8a64f3b2c65c53259d9632ea991c48d09223a727f5c7771d753c067808feb11794c86079914ea63f436c6da9122a14b429445c531da51622fa98dc8c301ea445a98cc8bd1d3a4c343198f4ca62f240c8905309a02e2d02823c8b31c4210848235075916a41d4209858f26114c56977914711a14c4e3b98ebaa623196494b530fa2be253c8ad530d8dea1bdc74e530b916a461c984c93d209541e6601907918094c1e21688290d7d4c1659981bb16694c0e11a823b1d354c0646385b710f643e297fc5b7116d4bf652984e114a14bee50a8a17091622c297cc8b90b6e22e4790860b1286177a97bccf719f23b0466b8cdea5eb17fc88452f399d64b4c67652f1a4f23c6479590cf20314bbe136826f11a14bb634192eb8efe1d6a772cf0105563b947a652e9918a0e2c0879120a5cf22fc94583cca5cb22e476990f7093a3f3a971d0bd17ee2f645f152e1a33e339495a91f32392470c96fcfd9238e3e5496c50998cea19e474e4e0f8fea0d9446152dd8bee22c278dcf191e364b74565928d1c1e426296eced521314a369558ab49d97231465791a119613c6653a8f9f14ed467e8cf88c4a4f349e478c91a31d9549e645a92791e3222c420e8ecaa4f322ec76580391e314a2694488bd24f24a3445d52db990a320c95ed2bd11614b666b58f429c1f3cd48e65261a4c222f2761c8c323163b0c707926ea5af433c55b52d5808a369489f52d3901a202c75052d18c5e193c8c14e799cf245ca73ace7d1cea4582740ce811cee4582967c4dd09be234a966c8bd1e02115c7a652cb926a404a964c8b31d42108c8234fa188c63e82963c65d0fd54b1640d8db6a58722d440c850b1f5536de6db88c0a58307f495fc21722b94af695e877905be22ea95ec77511794aee01a913e9f6322cc2348fb09cb7396c2bf4e799cf245d295ccddd1d3d45562c585111df54a1694291549def22d42c585071dee24c48c34e458b163a8293bd10124ee45847228ea0a56f11a488052b599ee33e47f38cd519bd4ace59985cf16693cc65158f30a5632f8c5fb52af95ba168c56f52ad99d6203467652ab95ba053456f52a9a4de44ea953c8bf1eba3fec7b8865508c23a82952c4651d393fee7fd88bea547230c761891722594a8645e8f0111520832718cf1f0a3638c294fcadd0b3e2b7a94ecb0916214a6e59985d116694a6606e91329c97404c7258f4ca52f18cc8c15295917e1ae44118edd22c14a4e0b381691d354a4636189530d894a3e56e859915bd4a365cc8feb17354a2e43b83cb11854a265cc8f01173549be1a9926ea50f45847229100a23f13ec88f4e319c621612942c93122a54a0e21688b2a503447c74e527da4fa22ca93fcea11eba19443a1527d83b243aa93dcc5118cd49e65cc9257173549de45f865122c23a0436452759ed23a8432886c8a4e733346718cf6a4e33b1474f526f86a22342936cb11164d49ae22790e6a02310b48085269917e3d74750865122c1499e22590e6a4cb102c7674e699cd239748c45263a1ca24dc76b4ff3917a3d7c7ae84551fe549867ae8ea10c764592874c8b309b21184874525f917a18fc4348f4ca4bb1194873525b91621dc420c88b108ae17fc8b8524d8bee4932827c3c5209d38ee71d8e3722d9496637086df11a5495e78082071179495685083a10d7d494e31c9196a4a3447447e911aa49f3a749208ecea49b14dc2f5524b8b7e48ec91c8fcea493151c08a909aa0d322c422690691f41491e84d894322d5491645a838b01ba491408c90daa48b22d41c580dd03f648fc86d5243881e3b3a81ed03d039245aa920c5450a863a7291fc1111d3548f6318864b230548ee29f853d1d3948e62088ecea4673a6c8219232a46f3c747ce90e2a46b03c48a7523381a2042c8a75231a222244c889505b9dd6416c40e88b4a01314f4804522f9d36410c8cc522d8fe21fcc750522ba3420bcc18088c110ba43ba914cee51161489e45a814b006e4642866c2fb219948960e781df11a1488e46080dd071e081476f8921227148860fc915ca43322ec01a9218a43f07f48ae521d81de453a90dc14702963a7a90cc8bb040a0e3c8a05217848e092474d52158f461e9474e52138f46195c8c15211a4221d8c16f88bca4231d9c45d4f019e02190445d520f985e30e2906c8b90a6e17cc87b520b870608c4890520991863a7c81480e72255481e6628ce0a40b331466d4ee7996a3224773520398be31ca900d1b1189d47fe61a8c4ea3fb30d462451fb9812307a8fcd04917e547de5ef8bf2a1272f7c5fc5095a12a424a8d3cb39169946be59c8b529e7746945914f37961a2c8a79ecb0d16513c8e7918af8a123424456a51b395762b528ddd091159d46f655d8acea37f46e467891bf19b146e672b91bf19b9395e72b91b9237a32da72bce57198d46e68dc8ee72376322a8dcd1b72372) (q (ReplayFast.packedGroup 6 0x446aa13c1a9034623427ccc45f1f31509645b81a501da4d5aa11c5ed0c0e43daa10c8c7280e43e2a0fc8b109d610548b7541d89c613a47fc51cd96be4fbc5ae51eba3d64734a0d8ad2a39b4734575541b95ba2b7c4838acaa6bb33ac9ae8ceca833124492154179c723a826efc1851bbe061aa0ac2032271504e0af8305264150464848182a28b22e43048547213537c66f68df1228937fe6ff8df92289503e109915c9b83126424e8e9c9ba711348735163917e44044ad9162a7733a7c7e880732772374c6e0918ca81b22ec16d82051dd53dce45f86ff1ee5502e45a858b0a124432a04c65d117d501e38188bea80b18f49655403917e3d74750865522c1500616e88d09f6322cc3c58fb0a7ff062c474818ca7fb01cc74f53fb917a451447491489e530f8446251d1a3a23ca45998b3516562c7c4868b1ca7f31d7c378875a9c8f45b47239170a7ef3ecc76983df118d3cbe46390ef129643ca992d31b22d1479e8f393249d933b2499251e99d9247a279fcf3f1e5d3b5676a8aeaa3d747345765325a64a47aa792d325199d3a1e7438c5f18f13cb679692891e4a2fb29facf2d17d14c9e7968be69d0f3a1c9934f1198fa3c42776d1a31dd94fce768848b11654fc645f8885079622da9f7c1cd116a180c458531b9da212844594f519c2e3d42973d2e7079d4b06120828d25814dce9b988c4a48f076492350e19172183c870528b90f622dc43b928b2635411e70f9046a62319d498852538f3a494a909c6ff2425482e90588c4a6ff413c43552bf84864afa9a3c6fd268d4cbe36d905d0dc64cba9bec41126f941966758ced20ca4dfa9aec37326b948d61829234a61f4c3c45e5317a62e2312918d23111753c2e9148f0a9e1b495c78651b3a39646ca9f6c8b300f6432a9e7d3cf116d4fae75f851b20a6075445b53e990ee43ca9f3c86121e14f9643d90f0a7c70c0c9f0c3051d354f7e2d790eea7bb216c46353db8c1216dc92652bf86064afa9eccc7b1e214f5e216857ca7ab10648d19140a7a74bbc88a53d18b1e160a9e7c1d51e9d447e287911e9da33b4445853cda3ce47a29e5cbdb17c54f2676088c2a0cf4eac83388d0a78f3cac791901925562b2a9dad3b5117e42e445e4dc59166432c4738ff49b8337046e28188a78b318c9e1d32718ee3a1a928cd9f1b2e22dc7e8807b24a14f064038ceca77f2b740aa8adea77b030427088b29f8322cc0298fc0a777494445b4dd39b9a374c0c453b99b92373c0c453b791623d8c49690369c8b163c72253b598b20b0c62d53b394a6294406088b125fa22ca97bcda71d354b664608cbf199233948f991c51fb24b647ca91c725ee470a9cecdc927394ec64338ebaa75f3b4c4a49168a75b3f9c7fc88c2a0cf300c8338c04a75730146018285275342ac45d53a7980642ac12588baa74b300c48e8c04a407480c77353a3917214dc30490f6a74323141c593a09b5319fc6d453a18a8e44829cfccc119914e766e78186a73722cc3c390e2a7331e1c3b0875aa24f22d489388e522454e5e16d88bca72b22e484d893b21ed4e4e27388b0a4d7230c1ab80ed2545499e2d3846724cd3d467a8926aa72308f433d88baa71f22d420c86032211372e0c28dcb03154e3645b8b1d21764e2e5938b3ca5eb22d420c92f4a4e7470c9929272a25b4d3490d4fd1834a3f428c5d18b1be644b27dccfb9116d3df645b84670b763df29c4c6f90dfa3a729c3c8c10782080c84550ad968642b458e8b26a08321dc8205385885614e49c1c40d1d9d4e06959929b1d414dfe1b088d0a6fb14e4864537b91621d9420c916ca6f322ec853891122214d761ac837111863a7c3ff935ca6ef4c94666536ba4524daa9bac4531d414dce1d0920aa6e3230c1cd912ca6df0d8c3fa88c2a6db3e748805235823a48d29b5cf9d21cd4da62db887b10993c0622686371d39495e92b8f0111753f0e45c923b1f854d7e70a8e1126be22e29b3c60b215145fe8bf88c0a2f3230c8bd893f22f14d962fb80d111694d8e2fa845722e14d869698eab1d3d4d7e2f9923b22d145fe8bf893d220d408645d823120414d767558ea0a6b722ec4608205207d4d6632d9182a66322e499890f70b6e4d5e45b911711d644729aacec72241491e45c8f1d03ba4bfc923535390523bfa81cc77f20714d462068fce9f1722c420c8f8aa69f03641ab8324a69b3bd46e190eaa6972fbc6068c0f21562f6c8fb53499166432c7f7807b009240a29a3c49b24b94d1643c90f8a6872b7456f815702b63a7a822c4d920894d0645d82050706450299fc8bb03fe445276bc42d1dad4cf606780e7229d4cee46083831dbd4ce66e78dc903054cde45a80dd006a044c86d5335918e21e47e6533382f605dc8a85239893a14fc2149238a6633c743049116a27b22ec89e891922254cbe7578ea0a65b1db43bb88d2a59b22f443092cca2bf3c0484c9182a59722f4965915ea65722e424a889721bd438624390e0a3734b6c765927925123c648dc51e7a5b6479a773cecb25b63b9a8e0d19f2381395e78c8ecb25b649e49448e5719c13a1e96d8e86a3973c648e55095a5124252824cf19251249e48248bf89e5f4a2479751ab9e3249e48d58b529e5b4a2479651d5a512475276acf191da93cd678c8f34a12349e478c9090a39b3c648e651b1a4f24a2478c91b11891423e78c928924f2) (ReplayFast.packedGroup 6 0x480c6655517a3fa54568fb91faa78f4f1c46053df918e21849ef55138c2243eaa88c5012645543e2ae8ee8aa1b22e42db93a2aa1701ec74f55099806496460254df8352068c45d940129bd541e7cf910caa0b4f548b854b5a96a2302a81c2db26b554063c494ff8efa3fa2a7ec8b50b16141c8c354fba08a4652a7cc5b529e553de45a858f0826412aa76cacb29d938d671a8f62a9eb1cc483554f388ce374aa78d079181953b68dd94eca9df425c96f525f88ae497aa76d01925ae4beaa75c78f21f54b2671092c8a0a7068c8294fa1889a3e82a74c63f1e993c3e2cc859f1d4146fe0689412a5b74c741e490f29d9722cc30790e89bb74fbc2fb8ddaa9832ccca608b34a1cb41148238421126e4392a53c8bb2802529a96ccead1d4144fe0769128a78f03749e34e5b9cca396a9dbd3b7206e107486d4da59b4a44fa8fcd1f923f546de717916e9e331fe43fe88d2a4f310ac2be51cda39a22fa921c42924854a263ff8ea09dcf1b6c75051cd8cba22fc3c584691102458aa19c8c319aa337ca1951c7a38e3e529e3d04f10b64542a4ad3ef039245a2a5ed4bd29294beea5e92fb278d5316a6292fb297a4734773928924f23c648db8c72a98f531c96c52e1a98e4b82978d4bd25f64bc28dcd4bd25f653148e691b8a33f5314a5e92fb239a467c78c8ecb25b64a2493c91bf1e1d395ea6294bd25f6473472b51fba98a47ea824d4bd25f6473482451aba5f652f48d551dda98a4772730d4c51cc1424697d9090a363531497d94bd239a46c28fcd2fb297a47e279dd2fb297a3cea8d4d2fb297a46a28dad4c5297a4bec8e691b4a3774bec8dd51ada5f652f48d65329a5f652f49944f23a5f652f47914f2ba5f63caa798d2fb1e614066a5e9018a34b52f497d91a49e4f52f47934f1ba97a3c6c5828b1aa4035314a5e92fb239a48027ecd4c71fb13e56a638f94a9cf531461154e5a97a2c02a71d4bd15f95386a628c26a9bf44547758dfd1fa153760e581492245536e3b8841d22e1497e3b8925ea4cf4c8c93354d98cba45ea89fc043227d3e1e46185130fe63e1a9e9d40127a5535e01a91409f073a6c86b80351f05535603d90eca29f034c8a754d3806a027c7c154d1806a5152857c1d1017a4fb2874c8b3090e1e2c87492c8a11f52f4a6292fb211e47eca6490aea5bf531c8e492dea46f405c58e4ddb916a035c8938ddb03154b4e9b78ead25a5416645b80ed116e069482c92372239533e59f8b091e6d53369b79130a99706cc46851afa35e3cfaa21c0dd288553269d28beea98f22fca6388c31aa2220c6a954c79aa24fc46a954c59832531460c88bf0dde306aa62c8bd0526306a856cb2d2159530e7b1892f1eb553060dd81b71d3d52fe45e86e70ec2456aa5ecaf329762bd2984c8b7163e2cac98454bb82d622e42dc8165116d52e61ee88c6a96f00dc88854b5a27623ec89b54b3818e43b2a58cdb91d3d51de45d877128ed519666f8c6328c952be86b88b2a95b00dc1389378a04300dc810527398ce49caa55d37719c552a634086831d39529ea4f9140a47f046491f4e83a06a3a0aa52c7610e4d528e8fb94a1a34e4252a4fd1a3007222d2a4ec2052229526e2498683270952668fe92029d073f4474f8073031939de73b8e8322f1525e1029138a92b4bec86788b526864ecc9e35493966606c459a538b9612405c588938aa9230be41db9298a91f246c16a548d8dd622faa45c3dd118951e624a9478a9133a749c49182a90f406c7ce90eaa72f501c37d86eb272e0b528ccc0d52331521697d88b314764bf47954ed19fa2414a799d2fb1e6622c297dca15142e4bec76888b2a9072c4c593943ca90310b43c586caa8ff4c9c5fd505f917a1dc422b905ea4e74f64939529991820e1494c547d8c22209c87d547b81b6061a799cf331e624bf451e54798bee3b4aa3bc40f22a53c0645e92cb1e02409aa3ac035116a468c9854dab8d0a1a1c8b84f879f0e25548b94db39b6636ec8534db19b6236ac85354739182080476688fb227551c681b8f63276e00e49f790daa8030b64a00546f91823a7c1018f7ea8db22e42fa90dea8d722e42d790dea0bb300c82e8c04a8d33cfc59e8b50a8cf300c9978c04a8cb4f0c6645459a8b243e2a31c0351d3551860699150a8bf46146e69148a8b722f422b945a9e7f473479f5095a39a42527a0d1cd1e81474e8e691d29de74734779508fa39a423a8fcd1cd23f142be8e690aea8bb23041e080dd227224848a8545b917a21847a65459928e43ca9ccc4892731515e24487650eb5515604f804d227d467628a919ca8a722e42a190a2a8a32314179944f870a4482a26c4191169512e4588771083245c2a24c8c710c21bac87f529381ba072494980710309511e46388970df643e2a22c8c101b60d5c899529d968242b485d929ca8870f040c2536fa6de383c74f51a1a34223129e8c42527a1510656e85a515bd50fe60186e3180950f680b8b3ca6c3383c9b0543b8d0610ac35f52c5871a4b1445d5439918645d44b0917ca86f109437186c0a86b33541978cd6a86733cc67a8ec1198248129aecceb19da20049ae4f7d9e3a3df2a18d18712624432a17ce211c4a4982a16c5171f2d4dd69ba88bca8573ac47505361a6de4d826eccdd922753d7e23290e2a6eb4dd47af5145917216dc8a25405917a1d1ca0254299b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f046754e819d023a82ae8cdf71fa1438e217805321c5573e07a908cab9b036c74f55cba366433caa655c99ed64d626facded1bea09a2a6ad4d519d555de4598121023a3a6c86b9576ab8f047474d55c580a60b8c36a8268a6231ea498855c3a1e225948775325838a4c92ae0c49522d156fe59e8f40a1130f8c462557594a629440639574a7574eac8445575a76655d4a8f5597a64e565aadec8b1082a136c8b65363916212449b155bb818e3a7a721cf331c85428685088c4a0bf256c82f55b998225382adbd4a1217656028c4d0ab17b5449e0a391269c8746ccaa64e31916e230c28d8e31215342a47219188a2e72fbc85595149c87390c8b955b5a5364c1485955b3aa5a423a734ce6926e956c67ae859d1db939a631d92caa78f216c9e34e79a64651b28b9d1731cf239a4750539b947a423a941d2832735552e4598a3d2a9556be1c280dd07820c92797d2151e5d516e3b8945a9e733ce47a15103a206254c80d5015912e4052ad6d3b524053d7e2cf857eab4f3da4ad3551faa3e294a808c78b20214c1e32e878b260d37063078543248237047af541988565062710ce1f1c41405624f90149e23318c788556f8c1e55baad5d3f517f556a66328f10ab4f109436252759ed249d421292909e3f18242a284271e3d4a069209280a2cb114c8b2554b963a22dc5848acb156e28ac79991bd2a9622c2ad2ca531fee2942959c4530e961c9a8dfc111237d552eaa58f372565568692095a11d39568e21286e32521568621586091e3d5366461887729b15626461851b2b11567e45c85af0bea4caaacec51322f9566e9208f58aaaf2f6c45d95472ad6300c602955723ed4e369c695289e5b16542cb88d2a6c722c43b8840f26c54acea5092b3260a3cb45298a51210a031c75894c0a1c317d487055999e6246f2acbcbfb2b2b3044a725593988a47f2ac8c07d2285563e2788a509f6322cc21686171f6156366658cdf19f2470c8008f391e8654cc8e08cf319ea3f9c65f9204ab172f64ac155899186220432e9438aaa72c245888f3d2aa5561e6298c66ab0b2b740ac8adeab07424c8559546a18733cc8615581961246a4a50923726515516a1382832a8955fe82792ca9bab367c03d8dd49c0322ec16c82d51c02547284ad357223a3e747e554cb9c4638749ba54f9891a53e2844cb33166a4224a654f2d956e22d4a509329253642ce8598adcaa4333ac9b08ceca3e72b747878adea98f3c94a638ce31fce33dc8f99520a52736546c79292a48719e42429242a3a7474c7964ef39de63cb28ead1d323a9477677991d49e733f6479c54e1a9c24772a67d4e1187d5396a708c3c9dab3b54a7251eba3d653927a0cb571e81538e57494e2a76f4edc4585295905a1aec94a54e9a9d222f2a79c6ed29e5392e72588bca95b52b445d54dda9ba22d2a6dd4db116139361c588bb258a0e147268fda9ea338447a853879b3e366c9c3515f9c32386c8af52e7a5ce231a92fd25f1179530ea6188b0a9235244460511f8a6a447a776cf9f1dd94b0617a92c0a47319e491c555faabe533a8d3d1a7212949ce6289272a107052c83b4fb9916e16d423386091f71499620f9264a85f22c48b7942f21053c6678c8cecaafb01240638ef4a6cf22dc2349366a3f747dc8fd8c3aaaf7319c6228c50aaf308448ae557780fa43aaa68c23b29a1539e400837329e353c4a73502d80e240b2a93c0772a4d3cfe79f93c2a7631dcc9d85329a6524252a68c10d29a155d61b6836b1d3d55ce2fe85f11f2554eea9d8ceaa9ab1fe46765523a79a319ca9153bd91664ef4a6a551390fe544aa41cb3d235d42be85788b2aabf557ca414db19b6236cc7f74e379c6e4652aa2d5451fa13cfe63190e5988a3132710c8b31c4243928d5d1ab1e7d4d8e9b188b0a9d71874a7551658e964592ab8d0191e79469e79d9017234d55be213857caadb470c861556b981e539a87bcf1d21ed55a63049394aacf0744937555faabe2cf2ab2c2db05a93e5652980c714a1430e80091c11fb2430c79c8f951e85558e460913b11ee44d2ab0c63b0d9a454aa8fca510192547aaafd0bb163d52f6a5e9094a0ef33ac6768ff906e60dc483b517b91861fc4329917aaabb0774875543da87a22daaadc371227555667928ce2aaaf1b6c14090952a5a52f6a9a91a6aa9728ac55b954b20323ac4a5e4ee7a51e41e2a1fcc03180a50fc7734e359c6a45c29a5d4e7274a4d2aaaacbf72a8d554ea679017167955460a18aca9dc322dc0e78ee0aa9f2d547a0536f99d64dbc6765059a84a4162aa6cae729c5552e51588b1156e22d480c92fb251e4212aa4c26b267d42ce8598adeaa8f3034a73553f967a54faaa2c27d284d550e8de9018aa8330e4626553f97ee2d4479f8be2aa7b242488c553baa3633b2a9cc18711ea0622a9bd01916254f5e30793d6aa6b406479b5533a1863e52a51d4a323f554c660694e7187153a642d94e8aa5f17d4a355381a9823ac49c0552d95ba2b7c9a18ead1e1d533e58994cea66f22d40e49336aa573ac484254cf963a4e3459394ceaa532d4479f552780da450aa92c8bb006e09c48535523a7b247b49bb8ce319ee54868e192deaa3f032c468551daa3a22ea9e9c8bb045e4f4aa8ed11511ca444a8d6d1ad2129546e1b883731d3d455630491549c9718fc42d8e4aa5a733ac9698cecaa33) (ReplayFast.packedGroup 6 0x49f47014fc19166014c7e090f71de93d1632e8f6e9cff4a2c45f55c18bee57028bfc8c122fe0f744588e7f1ef152c646390ef21e652ec9454f79917e22cc1718053118e216c84483a120821bac9f288c3116e03d40ee8f7923420c1418190ef25b652ec928901f29623d1410a82689ef3231c42d86eb211241042fb95e11ef21e8c3d28f29264614dc86f883b21a53de645993e5116e077446183db01ea014c2fb88c7074243bc87992db29764a2c7bc918b24a23b84846901f0352085c90d807d29623d1489e95c7243a05147cf85370b26461a89ed1a30832429c89e82d9207538ee3d687b1221139fe45883dd118e0f848014f4b9e964232885cfcf21dd3dc673091de9f4f1dfca54875aa763205c9d8516799aa0d0466b5361842a09ac134517f918222ec40c863f11621dc420c8fdaa5ab01e49dd52a39fa209e4a13521b821e486c0a24ebb8bf23aea85bc053216d4c7628b8588a7c321847f954fb9162121c2fb8e5f116217dca7d55e1848a57827fdc8c70b5e2184ae155bb91664ef4add4ded90ee41528ccc15f2331379674d90432331579e3b884191fb53cbe463885b1e5d37d62fb8df4abc314dcaf053e5918e16dc9f25399a9524e629c7c1872452512aaf0c3dd118e22fc37595e1271e4224af38de523420bcc461887720aa37b41ee9089118e22fc3758de52342579c17988c310ee43cc1f08ffa9bdb22cc0ee8053117e0bcc461887705fa46840fd925705c6435c8758f9d00fa43347518fcf26b21acc7b94ffb9162121c46388bf10ee17dc3758ffb2bbd37969c795e72bc237941ee88b1118e0f848014de59166077402981fb05c655dc9b954b19166077402983a105c6435cabb8ef5269a52c40a24ffb8f16197486a8ffb09861c243868f62abcf42249c795e107ba231c45f86eb0742230442d9041118603d4af383dd118e22c41f09002abcf22cc0ee95e723423794182930121e643bc96d94bb1bda4a2c8468fd100fa4f84ae390d71b49579e1d083dd11824104af388b303ba014c46180f5118e216c45885f70dd6495c17190d310f63de498e8de1254655dc0a2859325aa52ec41d928b211a45fc0d381ab1fa23e74406936124363aac7ae92b308a64c2c2589166a5ab231c42d90ef1e521e943d18df5a64645a2869c8c710b622c42fb83a121e643c49748f290f4a1e8c9918fcf1da610342b4930a9bdb37e46f64f099e3a074caef53e19bca4f82829c1cf20a53aee3b78ebaa307460c7e7538fabc20f7446388bf0dd60e8445d9089271e46846f2837b27be3c2443b904121e64154460904f29760bf418688b10bee1dc420c83e121a622cc02981dd21ae0b8c9a68ef521d637d403e90cd25aa3a7c7e88eaf030e48a4155942ea1a722c420c87710bee22fc37590d31f4e577c26384c30e1a3dc2784c3dd2112231c45f86eb271e4684980837b1176578492b83a111860bcc07a8f8511823c2442d850921de43cc96d917f297621c443a88b10bee1dc420c93b12566442c73f8ea11d1238f471d8e2b0dca234c24385d71d6622cc0d593569bdb37b4898538fa11222ecaf083dd118e22fc3759257074222c42fb8771083240949c7887720822304a2795d7117622c43b885f7117e434c24383e109b2137426f93f70c2a131c2618f712bca4e2aaebc3dd118e22ec45982e303ba014c1d0908910ee10642fb83e12a46575c45d92571d5237847e795c528ed575eabb95d711761dc492b8fdaa71f495c1ee88c7117e22c42fb83a12bc24e3c459805311761dc417190f503ba1064812908907c23b9424a92851fe255dc6d495d722093b961ee88c7117e1bac45888bb271e22cc17185f72112495c77285af28b64c9414c82a305a93b9663783e11692495c1ee88c7117e22c42fb83a11a6657849c788b30dd622ec3b882e321ea10648128a2b1e6642245ec90b9188a3b9463783e11692495c1ee88c7117e22c42fb83a11a6657849c788b311761dc417190f514563ccc8448bd921723114827885b19824794a5d85b723322c7cae54ee59dca513caf494bb0b6e46649b88b1f1982572aaf4c3e1118e22cc17188c301ea17dc84490f121de45a498e84912546485418891e4a8ef19e4a3b5523918e45a482a84911ed5572eae58c2f05320a8c0fe8de3a1ae0b528f2c3db07b222cc0ee8053118603d41d095e7117610642fb9089264a4d347f791e5258a575ca2295771d3e030c6f151e5a4ae3f6a87ac8bb08321dc437588c110b62064959910b1ed243d4460538f91620f848015371918603d41898315062e216c40c9371030a4e3c3da92daa7cf231c2d793e6a103053c468538b91761dc420c910b2096397c71e9402ab97405c58491cb23d62c545958b412a9e4c9c4618fe719ae3c9c8e791dd19fe399c55a95cb271654a45f1908117fa53948eb8c5129c24794a914e67821e5142820c8c70dd6410287ac50921ea399c2ab55e79bf237b4af155e58e92207c40988d29d77223c42b8ebaabc7230c07a912aabc30f7446388b721120f8445885f72a19380e87b90ea9bc7230c6f08de304d244ac16a8e0324dd577e2fb84871f654a1692b8de103f64a12aeecfe719e5576e74f8f45009609a2942c8bb0ebe4a12aecc5930289513e087944eab8f0484ae355d7a58a4482942c8bb04d219dc36a9285117557560dc81b51d3d574e67f91c2a783)) (q (ReplayFast.packedGroup 6 0x58060d2814722515056a8d94151d3d464e0d29192a82303741e09411288557a60d395e8abff0bcc74f9029040656ba938cc5b276a49c2797c3e11171376e2fb8ddb1e5d57f62d7885d21f94ae698f92b8abf715742ab55f9916a17dc9ea9108abef1ef496355f5a93e4442af9c8bd03fe4cfc6fdcdfb27f557c681494b4abdf07e48c255ed89ca3a82af5c8b305c6014c9a6526f91820bcc9378fb6a6e301cc0c355e980e6060aae5cf9f1f6d4de61c593789bc70b8c6f14de783fa379c6f751e5a636125416a50f5a1ea231a818d4bb0b6e16bc81888b6a0eb22d42fb853720e94a1645a853728153b4676888b69dcb231c44b86fb21eb4f944b19300a5c316bc42e90fea73f22fc3bf88770cba1bec943505b9032416aa4ec8bb07065272a63cd33298e3c94820939f25c151de03995389b6f20746db52bda32a3d6c8b69229257a461297fcf1d03b2077445c92ff2729571645c848728d94e2e08a85471171550e56588b5156a433caa155e58ea21d5446954fd8bfe53f29acc63526b1575e4149480a98b46c490194c51d6742e46185439918620a4a1c4f598b7a3d62715c1f7281d483645c85af24194706aaf9528abbb54cca1992072bba470281dc77f1fb93e2e9148f8aa6db4db47fa4fbb8efe3eea90ecc65278544f69149184a07340e445f52dda7de4b74038923f263d55160d281a72a8a09fc1438e9ea04322ec1c58d971b3240828c5c275284d3dfe1a19356a32f3dac74e8fa5232d3cbe9138e9e9f8303a490d4dbb874208c497455bb8a8e4482a30c8c1070a518446055dba8be40faa27c3a1289d428e45c924121453d3e0e5818a9f8b0e847e2556d87364ba2940c517250140ae46080dd205550ce66a8ccb19be50cc67c956c9ce719dc9fc529d96224c24596929ca6a33afc28d908cab13230c41495889f8b49f4a2788b4a03322cc74d90d7009e4d3289fd0291d3e3f4489f555f9e66472c569954d16264694aaf9018aad34904ab453bd877a4a6296fd1c325bd460e36a86c49b670f8c1ee9054a9bf435c8165579916a14dc77b52b38ee24aca96ac8b720863f4496a50eda59e45b2994cb1f26513c6678c8cea9e8b1e2c2308742aabb22cc03e955c9c5f3a6c90b9454a49722c43b89024aa47230417990292531521e1f088c49e530e6c7c24de5a19a37928b9cbd922e54b7e84492dea6fb117c8735343a686433c45a5117916e3a6c82180f3222d4d1646385b72689578e45a93ef01ba436a9a0c8bb05b64d027bcd4bb0b5e54e2a23c8c710ee511a91bc65d0f161afa8d5c28f2841554e1c288c4a98f335ca6388c2a0333ccc8e58ad32a9a46f480c9553161246a48d59237235d578620b930aa4fb091493e517f91621dc420c916ea1ef036c1ab91349c07231c42d8e02a4fb14dc93e88b305c642241ee88c721ee491c029917f2bc222fc37588b10bee3de445885f707ba231c45f86eb24fa22cc171908921ee491c029917f2bc20e84a2584190ee2113422991952bc621dc32e937d1e5222dca4383e12a4643749889099218a492cabb8e2f0d7a500c7a28eaf1f3a43ac87682cf2af13de645d8f7929be230c43b865d1e5222dc6d991a105f60bf482a90f321ae43ac7ce807d1e8a406c86686b30e163a8c8c14db3a1120f7445f88b10bee57848bf88b3118e491c45d8f7929be230c79488b70cba0e0c17180531b6622c41ee8f7922fe0e0c45982e300a6231c84495e104e24ef26d9d115277a36cc1638ef4a77b22c42fb88b3248e0f84a5a919922d23ecc9de951b0af615d47e253bd916217dc459934d277a435c8ca8ea926a1537e45d838305c60e8417983e1296a4ebc8b4835106aa0d5c45b94bb07b603d4a6f8e731e9e01ecaed5579aaf256eaa43c8c7117e1bac45991a105f60bf487990d70e1a521a794cf29275d4df69628383070a397c8258e391d4218ec7ed55e38bee22cc84483dd118e45fc46182f307c24ebc8b488b72bc6466486b8ea926fa3f3aa2bcda928ad49f61ee88b1118e0f848014e7386a2537c1989116a49b183c92650f787ba231c8bf9089263643dc8d082f31186436445b8e731166014c17181dd117e43ac37588770cba3e7403e90f921e6440480d90cd0b7a16fc3858ea31d3a1acc9ac4ddd81b6377489c4f459e8a22fa739c487116143de98d83dd118e42241d090f71166014c1718e7303ba22fcaf1887724fa4c6c87b88b300a639cc45f95e30cba0f7446386eb05c607748758f9d10ee406c7f7917f21124b141c18385117622c42fb848d0922441420c87711bda43cc2ed870d0e1e397ca17527da6aa0f8445885f7091a1244a918fcf1d5255dc86255e391660b8c02981dd269a3fbc8bf83a1118603d4af182172aee051429b859324fa4312af1c8c32bc609a46dd9028a4fb4b141c18385117622c42fb8419209539ce1ee88c7211222dc73990d90f561ea499188b09ce743dc1ee88c7116e16dc45982e300a64c6c8bf90892bc20e84461944f116217dc24684911ce64d5493e8fc107b20f6c6e188bf118e1bac9f28f2f209e52d47bf90d3818603149374e7387ba231c2db917f21124b141c1910520aa21ec45f510591761dc420c91050c6639ca882c48d0bee48ec9918e53221139ce7399104a1ef121c4584e03a42a43ba6f6c8c71ed637b26ebce5f1d4137666ec91509bbb37746eb8144a4fb) (ReplayFast.packedGroup 6 0x9dc8c5515ba89e2302b2fc42d2cbd3d2e9f8887b1e95418e45e906322b6495c9e3566f87c222e2851c8b91f9e428ab2dcacb219e596ab36d29d2a9d3d163a58f44acd710bc1338f88a85b230ca169196acd33f3c92654eda9da3cdab33d1a127e20ec477156658be217f446956638cb65222aa1d54324e1476645a840d261550ee32e882928755796af28c58a25f230c10a8355225d475e8eb91d929922fea76bced71165575e32e95d6a37b3ccc8de566188d2597e3c584d6aac3558445d565d918a0e2c890543da87a54a2896c13b2259596e569954cacb333ac760830911815236a4692daa2bb08dc8ae54478f36511ab2bc5370a8e514445a565587c2231284dc3e307c2426a80ac6772029594e08c9450aca33c743049118a8e751cc7e8564f8c9a18c4a44564d96562d028c6c0bf057246329c0cf95270155565f790ab2aa94b66a2092d8a59338749644dc18bfa223c7f552c99c3e4b22941c8b30f06183c9839283085a1a0c34084651b823dd474e564ba19e22d2b10d621118d592645d903507164084aa48e9eac8f560c61c4e339c661b228bdc8c30f3645ea813c4b10956409a887c8b50832443a9e7c07b279d591646385bd288d46be3078e209e773cec80b91aea4c7498c459551d83fe54727bbc1a51eed5796af28c5aac87230cace8513287244eab20c7a90cb2457ab1fd04f076e570aa59c8b3008e52cab1ecf9f1dd1444e0a888d09b6b36d4889525d8e024972b1dd04f076a586ab1cd44307820374039931f1c194d9e45b85b726cd4ede7b59620a8e351c49db88baa9f722ec45888b50bee106492587712bce3e3431d923b29f5536ea6d944b21b54c8606a9320a58722d42f992c2ac6f3a7484c9418ac6b22ec1c582312959556e46082032ab558ce17990c4a01b46843cd900ca05723040fd902aac632adc55a8129025644a27ddc6811f754aee08c823f25753ea6459849f0f0e3ea276ccf9f01ba3eaa9bace251c3a388c82783b707824dd476c88c6abcf579c45d562f9162496c2ff8457127245fab16c8b508324b0a6e7c6550e9e4582880c78b0cba4a1c8808f6908ca4264aeb559d900256726e1cdc31b9e446296cd2af25b24d0ab15ce9d0cae5222881d103117d58a67e38eab24e1558eab188c6ac4f231c37a8e02ac4b231c3758e02ac4709246d25563a42a2174b0d514380de01dc8a14e0d9c1a558aafacdcb2a453b3e248848d2429523e17082d7291d453e74d90cd229d484682783af21f938461018ec5229944767ce846922394a5e84c9296a51722fc94591009fc31a0c3bf8fe10df638443ad83e3118942366ce90789c2320a47f08e1111761a0c84688c50472484432e877f08563b3c1c588b5270a22c2846c8c50a8a0f8445c553daa7a4232767c8bb0d7e1b2c76782732be94326a5d90c89c5338a4905562190ee4fa44a390f89fc3128c45c83e1118938a6133826521d5564e9e1959318c9384670888c507c222e2864c3b321f138462518e112192225c37d84a325da1a0c32e877f0d2a38a441486ca9c23385470892409e1b3c349bf8fe110d9558e4608e9f2052558aa57d41d1e31442645a923b221136466c98d91085e10b4a5792baa82f46547239416ac3f49f445a4f75885a20a47ba555fa7de06fc7d94ebd904a3af2739c7871ce541a637b9068a5ab077402981449e0723041c28e0ca5f722ec11c940c9d7b1e4c75e5341917608e49a04f5b9eb6530ca4fd49f1175486645d823f243153b679994eca6e30f049b852f1a5e24bec45a50f79182511448990f6a7e34fc44618883117d4a6e80b929b116d3b6e1db8edb118d40ee7ce903b117d3b5676a8add23d63cd455b8ab5120a2b7a8d1c8b523463c0a6edc5f51bb5379e6f58de6a82b50544604d959b2a4b52940ce13250153eea7d88b49cd322f43b88e68a8130b8c8cd94091f11406680c88b2abe757cc45d4f239e46557a717d5c71c5d470679191c0aad355a445c4fc59f8a2312882d105116937d66fa88b8ab4f387cad355c99c3257226e0cdc1116539e673c88b8a9fb53f445a556daada2312a27d44f1189578e2fb95e2a6b31e749ac4e678736399aa19c3e1118943de87b88c0a0a7414c45b524d890e4932ae0d5c11171577eaef88b8a8331514a0c50e1a1c222e28b2d1651179516ea2d88bcaa27209ca89558dab1a50caa65ce252995587685083a6ac37231c87e895f21dd3b8e77188c69eb3150c7ac4dbb9b76231275dc81f1d75466617e9198a75f4ebc45c53b18c024ec2992d08926494c4637a9310a9f31bb4a7c5271a4e23162b0cc8bb05b648629f4d3e9118d407670a8e1b118e21dc80e56179b36365c9a14d9d9b4236749a15615916e410c76854979d7e04fc2c1509da09e218484e88bd1242525a9dbcf6327de4eda95cd1332572448ab09d44325ba4ee2a11d423117158469168ea10caa45e2b07c8c101ba583a918c8bb006e48c29bec44726f9583e1c78edeab17562c45d531787064c5aaf7d5ef117958363cd93e89ceb39d475052b7917e220495b523184e248c2aa1ceaf1f8d53b6a769542a217442c46355c3ab86231a7a9cf5322c1582e45e82051ff9581e46083c12c0d582645c85af1cf1581e46081fd2055572e1ac95caac0b43348ae501985c64062a77ccf31a6653ba897c8c3225e24048955603a08a4af2ab1c2032ac5))) (q (q (ReplayFast.packedGroup 6 0x230445d820524325182b7acbef2b2d57f6463879b2bf939fe45b8fd11cfd375645b8d971ba940563b28fa520294e2e33a938aa6f34de445d56f3a0d6113439887269b731bec9754daf9b5e36e47f7508d9e6e52845ed88bb2a2a423484755cf916e0774ae7507b918240a4b5f4e139c26385483d56c59596497c8dd96c4a3eb47d443754bd916e2c7c80b94bcad635ac4664541da83a4eb42758f18ade3183c51e52e3ab2a4b8ca7256ef964e5bb680b9468add72c24b595429916622dc03d9428add3081412c56e79dc61eec8bc55e1916a2064a058e452bc23a82897c8c3073244bab72d44528dd4f869f088bcadc74ecc9a15695ad2a2c2494e4dc597c65a729b3d367297150a6a148dc4aaf355e445a51558a6e4552abcc5f32af15b868de953529422fbca8a9675211d5b7e32c88bf0dfe4ade45f878b256d4bae3b292eaadbb2f9484956b9ad7222fa7ebc8791fad50e6461887928715b6e79b9535276642ca9b0c3a500a60b8c9b0540f9d363d1ca07538b8c6a484aa85c8b72a163b42763cec7271622d2b6cc8031d4153a63b894e8ab6356c445c56d7916a0e1498f56d5916a043c1c59226ada733ac4048cecada322e4ad085b32ad14ea64638fad21e9417682e93a8ad9f231c37f9300a9c356e4b6494e0ad9b121c307924d249222d2b2dcf332cb62adaa3dc1a528f551de0d39476a4bf2b2c92f56cbab2a5394b64d4c917ed4a2e7e88ed11f3a4a2aa30ce9b219a518298bc2f3073208c498b56c787b22342b62d53725ae46ca8cec54323395b0e70b8e190b7e37d2a39c1a7205251cab60cf1d03aa4fdaa66c7db29995afe46082f329695af6460838501ba52d489c91a105e6413c9f488c2ad7717dc45a83852bc537c69f79170a2b746843cd915aa93f1074a4f541b87c22312944c8c322fa56749444f339e665534a71941b237937fe6ff8df122615ae63bf8e32ad6f501c9f488bead6b52849a19534ad6755c4a3495292d4b405cb5256b1a78658a463156af9f5a4fa2b10cfad2c414a8ea5090e3aa6a4a3479b55b18bee39bab0fc8c51b76587a796c7491e5a56c2ab7c5452add500e9439402a0f74c8c2fb907aa16f42dc871518ba31609ec7e8518ba3164a8ab56cf3b2611446e0e881ad00f6446ab55c8c50f360f744635163917e1e2c8b1562d8bfe58b2b54d1bd2a6949e69209278ad4f123c6e956a5963a54d2b51c39b24355a8645b8b1f202e2c9cadf4f319e625534a71941b2b31497eb4c8ad329c6596c55b9598a0bf417c45e4e43916a2ad48678e42a0bf18fc434905f24bd59b6793966c9de73cf479d91d126123bcab1cd63911694246b4c9090a9cb304ca7254cf9826533aa70cc1329c1475e60894cea7eb4fd48eb569fa7ea2ff2993d32723ad5a769938bfc9e832cfc7a05529967e54a276aced51629379e76a8b169e373b5478d51eba3d62c5279dd1eb162d3cf68f58f1aa5e34bc479e4f37a5e23cda8d9d2f116253cce79991b2a3973ccc8e54f319e6246ca880d101117d593eb278e9c9e473c8c79d4de99bd2379a72ed1a11cb94ede9db88c6a25b04f48964e119c2222f26c8c23b1b2158aea54962aa52f386c94b509da13a23026cacd971b294a0670d9280a6bf4d7c45c4de18a6e181c2f785eaab6f56dc45c4e419c8222fa8dbc7ab236d51361c1944cad135a244624deb9bd63784198913aa87350e44615633ac662312b06d60d118d594eb2988c4a88f511c4634f779eee22daafed5fd118d4c860af9320aa93552445d4dcf9b9e22faaced59d1185589e70c9626a6a74d4c46155a79c3a569a7ccc6ed1f3140b604e902cab933854ae45459a8b2231ab35d0a12cd53e8637b8fa0ac47027cb1150c9a3424322aafd31b2abd399e73388c4a83319e4a0c53598cfa1be49ac52eb8cee4baa9afc49126bd3f767ee88beacdb4744b364ef3aa9e3bcab36d66d1de55a6e11d9454ad333cc48e55697916e2c7c80b964cad2b22dc58e90bb2c995a4e7d69300a25f230c179912e9ea722fc32e8f52a373413c1db8ee29eeb150c7ba55b78a8642927bac60f1ee946a68d495b6a2e745cc45d502d852240b27edc3e121124e52a18d4311169440e850839b1f2d557645982e32ab939063a58e41220539761798e5d1f215a467ac8517236e3e7c9638f912d214f4641493d0a6530f744624e5d9cba53628dbc51726a538b671691b6a4ef145c8054ef59d5a54ea7becfef1efa3bd2719ce3324ed427e46088bb280e1bac84f95daa6db3bd48cd936cab6f56dc994555d9166014caae50b1a7663e548589084abbb23046608cc9256a470c80095dd1e71513645d92c5070a51347ed4e579cae46e467a569186b244caad0c8292b41453e91f914ead1f3c74906568d918e1bac43d8ee29ce7127c44b8e72ab93386c7d695c8ad17412c7cf92c522a15a261c2810f21895a1e45984270c1e498a719ce330d7d5a1646392f99172121c97c568391621064723568195ba2b7cb0b859f25a54d2e9a59546ac670e6cb19567f8a8e43128fbd407118d50e628d9438aad7551cab594c923ed59f645e86eb259959ee463870121e93e862dd8fa0a5c321dc9704ffd917a01c47fe53dd85220a549ee88bca9bf091ca6f9216acf3195c45f5677a7220914983567594a629449d9939328cd59ce2e781ab116d4f9e46386eb27cd59c61008e9ea78f) (ReplayFast.packedGroup 6 0x53dc6db9444a36b0f8446250c3917642ac5ec8cc1118230c45f78b0927b252ac8618ceb20ee3fe41b988011f2a4a6cb1491b523c23a1c90191e923e25632861d3d9237a22ec8558bd9198230c45f790c31f8e3114b3991e323fa5ad48f48f251982487466493c32bba480c7e395432ce63e54a6257719862473aadacb1d164e22dca3495b52d65596e8e5965aa40b231c43d9204a893231c43d9448a0cb230c66b90651fb14c26a5593c52b59379e6f39308ab5b33dc6648cdf29dd481637590f0a3df337c79c8cf923dd519667b8c4d28ca53be9bb94eea12f48746648cdf19f2472479c91c7212e33cc90295ad26dd5166463887b1f5a5162bb7ce61239d5db6ad59768aeb34784aa393cd2eb1467eb9a919eaeb347b461c91c52b0e5d62957cc45117e367495790792c525db28e7cbef188a473c45f576dab2a467a8e7cbe32e6a2fdc8f191cf2ed74f3461c91ed2a8e47146cc8e1f1e72550c939519fa3be5d82bb3d27b2eb33ce49ec9758a68747a47ec5091a38a42429dfcadd15be4efc9a181532ecd430ea558cf7238647849e293cd19923c9466f90c2aa2f545c7434e579cae467a871d4a12b155b8ea9a96e321c54f2e8eb93cb2d915da6adc94e1279742ac9e5549997b2311445f8bef1e6e5314a50961722e6550ca4c5767856e0af44685765ae5e47f2b58ccd7118633dc67c8ceb19da4ab466f83652d615ad661888bd278a487462c8c5b276a47f415f96b522e55d8eaa38e1f1ff15d869e69280aebf231c43893e69e8747a461c91ed189a47147888f42aebb13fca18575b988a473ab5ed1e12b0e47a4b5e4fd9a3da3f62800d1c5200142468f78f38a103478c8fe91e92b5247b4a558cf725bd4ade32e92b6a227444c7559080a51b3cc49469090a71312549c452a58f164a947835759a95654caa07cc39239d46967e38ff9250349ecb5e5273a4e6471a6caccc929c5462e5f791db23124c9a840cc5918b649c416082bb21015d4645d8bd92ea1473e8f18c4d279a473cb5ed1ed27b23f668e28f43a956400679c953399ee47be8e191c69d0f318c7435205a40a33d2792cf2523dd4f0e7928ce4a6ef4ddc8f754e3a6ee339279acc5318d1478e62891e2a39f31446344f3d9e7a473a8e8cf3d23a13c6e78d91d09e4f3c9c8e851c59a6647128e4cd332391471e69991c6a1cf48a4873519fa33e3b5479a8ad3237a538c58890ad2a9e51fcaca8c5118ce4f649bb8ce3164e51a45f18bf72a8e30e46268c632786332466f8cf9212e54cc78d91d123aa4c9c73091df279a47c48008f431fb235aa7a1d0891e855b1eb6388c4ac7358e446057198bb65c62b31d6631d3953369f894cca8e751cc4605491a9225af2ba0d7411171436686c88c6ad275a4c4634f2d8e8a3cb2b57d6af118d5886b1088c6ad6f5adc4634f518b5a3d42ba9c6812ea55cf6b9e88c4a9d353a445e53c7a78e462aa3cd47911715b0eb6188b89faf3f5c4615361845e4d8294bce19252d427642e909c9b1f363c6ca4e179c2e4a028d9d1b323494e0e24893829feb0a347fa4e139c2622c2b53c6f32d4d54f6a9e88b6a237446c45b5317a62e2312978d1b325e146de8db88c2a6430bdc99056279c2a589a971d2e32e6946ce79991b2a6074c0ca07554d8b26412aa0ec60b090e5072848d0912a995d5e131826105a95ba61c796e8ae7f22ec5ec973e9f131e2c7c45755918e21ec9f350fb905a43eaba9c77f0cae1b2aba8cbe32aaa30e2ba7cdb722415d3603c8ed0ae97387caa15749a36e58daafed08907ba57f2ab2c22f2ac9507621184db2cc13d462468f50aa3b22ec16d951ca9272fbc51e94932dc152bea5784e528395d1e36089590d895d1602396a2a5eb0e0c962838525ea22ea96fc3dd1a6633fc96f53838a7e4e0a8d6d547235a4d2aba1d32f29395d0692090a4ab2f2f6445d8bef2156565ab9fcbe32aa93c163068f04ae7b0e0cb19573b8d9a192c36254cfac0e5c32a49d5152ce6524c83c542ba55e5104a1556c9a3ae5b24a67573994a613b452856d3a7825b4c46951ad947a46b2b9bcbef211a42ac8fc573597de56acb9551adacea46b2b99cbe517ee4d2ab98d18923f15cbe70f9514ace72cd4b398b32ae5b36846cf905c9c3f387470f943e9c4f3894713943e9b33365c6cc905caac7231c3809562ae5756548c49702ad1b4854b4656d9918a0e6c1799688a303460440296d8a85750ac9a1572997b2562c84994ceae4f47e461d5725a3765bbab85cf5d2e155c8e463887728915c8643086eb0e4d5c561ee97152e255c7e01a90cca5c3231c3cd8fad25c15c76ab896ecae3755ac61c513d8d3e44f2b8cc5dd203a48eab8bc81320955c562d788c6addf2c7cb7788b6ae2742241f0916a9b6b59d4aa34dbd9b7a36d2b88d2bb1d353f067e08e9eae1f54dcb50513d917a1a7416d8205227a45c2aaec8b321ae557474d570da05a3792b85c65122ed5c2661895949fd717d444788591fd536e624a8db8a7c322f437593e09b73225c6dc5707a63607148b44ff5846a48826e1c8b3116e01ec6e18ff49ec71d647b152e3ab564b8ab82cc590582316ab81cbe32df9444e62c8c5b2a860b0415d9112addf54dcb775701aa6e55c2b7fd0932ad55bf6b4f96caadf73eb49db56f9918e4c347fd56f7918a4f8cab650d99ed64362a30c3c12dc94e269c492eaa433)) (q (ReplayFast.packedGroup 6 0x22cc51e88c1218622f41c18edf1f3e08141e0913b18622c24515965b1622472c8f5929d236a4a4c2db96a1116e405c58f8b2715962ad48de88b5219e54d4a4197350a6e22c42fb91d123a6462c730894d240d3bb64618cd507ba0f641ed8eed117a22c416d88b5040a0e0c11c93d50bee506484c96371fda22fa776cbdb26824bec85f8cff2ee241dca9d858f1dda4dc26c8c8c10782488c46188292c1e0b6c11c9607247e433490c80351b224264b1b96e90cb2460a9c1c42b27053fb6461865910523e5cae486990d223fb436250c3a52622c445d90c31b7222fa861c8b1236a4a4c2df85bd117658dc7549419213223146188b091456596c58891cb23d64a742db96a117b247448e9918b1cc22c7c59388b7202e2534a5d8cc1118222f463783dd218603741c283d92c26230c66a88290cb2569c1f08b4928d24a441ed963905fa0dec67f977119d633b483790772cb220043ff836f263e072c46882d71ffa3a6cb118ecb117d58e646188c1070a037445e83c122a2495cae488bea523230c32c8f6b10523354460838501ba0f7475494bb117a0f046608cff200622cc816923f2ee241dcb1190cd229e454475f9641107a45d2b09c8c1070a22c480b88bd14560bcc781938722be22cc51d92fd090e183cb09929107c2400a948c8bd11820f041799299070a2f645848ab71e6e520c94888c105e60e140e481152c714a46769967f19fe0cbc7185613870a03741e093ef2c25457e1ed918ca1874a4c45888bb283246d42df85bd21322314b1b83dd18de30c45848a2b2cb62c448e591eb253a16dcb50959717b247448e9918b1cc22c7c59388b7202e25346608acb116a2ad486785f70a6e10648de953519fe520cb9f8c391c6220a47b586592b4e0f845a49003297a22cc51e917323fe3cd486188bd205a246c45d88c107ba2f646378e3110521964ad388b51d520f0417988bf10ee3eb4ae4915f25220ddc96293211cbe3b648258e8f1d36435c89a85931d5a36941aa913ea52320a4460915122763e7c76c8359230e1a3494887eaa1873354bb88ced218622fa948c55f25214a4e94988c4a9c7478c62693cd1e6a4f649bb91c51e72471c8e18cf729c633249e2921d2eca550a949c3e11171590e46188770cba20a472e96429c63330446088c319ae3f9cbb850a99186196499bc8c31ed63f5e46188291fad5bb6b7695b4a36b46d446283dd118d46d646291b5117a23041e088b1266e22c48548e31186228ac8e58b0923d6596c94e91d1162222c48548f5f2d42474c8c58e61163e2c9c45b90172112493451e88b30a6e17dc86783dd118246d41c188bd040a0f0456582f31fce488cb5f83511dbe376455a8f9f237a54d4a419735240e0f84ae04e319186422429b85f707ba0f84b6190df092222fc7b591b7203a4c8a99bc8b52c1e488c99b88b91c6222f446088b52c1e4cdc45c96070782488c10282db1ffa48649c488bea66f22d41c183c1266e4a4c86652079456596c5888b27219e2b2c55a91bd2a6a520c4608383117a08146608c3117de22c463783e104720f641ed82db169255d49ea91a9117e31148c3973323c6162c61c93cd2c525cdcac38c4d23fa4f649e292031992481c9e192b529dd3d7e29b86091fb542a61f088b8a757551c9a593ab29413ff645e82911ff938c6461882923420e0c45b88790c12146c7eb8e3121521964763853724823d7c752971f23215ae6b5c8513258d46d646291b507ba231a8dac8c51456472c58491eb2cb64a7458888b1236a55c4aee88bb1cc622f445f938987c24224a0c83dd1186581c46080dd070a0f048db8fcd10ee40447d688b321f240b48d087a9247e4544991820321be4fbc9c455dd986222ec8558bef17b228ac8e58b0923d647448ea91db1cc222c473183e11692553caee88bea86b0f6c8c655dd917a0f8484483dd11820f041799299070a4e1c7f3960701ba33041ed95dd117636e46378b49202e2f6445e85f7200654344598b1f205a2c9c67f923f28d24314a1a9770abbb463445984870c1e5b3481e9389abd24ae28c6c3d911820e149c391bf2c0e03741e0902d247e3a6cb1195231fa201ec03995e9039646349374e6387c222e2b28c07b2ca155c646288bb116222d4ab88e631f9a22fa731c3e111713f36844853728320f7446191b710ee0f847d696c31f9945f646188b50a26162c8be8e63230d55c661891b5202e28ac8e58b0923d6596c94e8acb156a46f458888b5219e55c4adf9597118a22ec8558bef17b247448ea91db1cc222f446083c1198222c47f39389283217dc29b83e116924caca348c6f2e7e0f7461c90892a1a5b0ca5e917319fe47fcbb88f3519ae4f647b588bf211222d42fb932b18de14dc4608fe705e6330480e8df5223e36dc8f093c5279a332479292df27864ad2811c4f120454e2646283e1117146d646288bb116246d445c9419271257747dc88bea71322dc8da88b11172182477788b49f7322dc461851b10523ee2aeec8c1070a30c451591cb161247acb2d929d1692553c45b88b119fe22e430488bb21562fbc5ec91d123aa476c73088bd078233045888acb05e63f9c94c95dd116e22e43048eef1161577655b91bd2b6a42241ee93951d8e577445c8543283231bc9c488beabbb5dc4a1a90c4a88b3e54a604f5f884a3d7a7dccfb91f2d36de45a8fc72c52) (q (ReplayFast.packedGroup 6 0x22dc80b8b11163e2c9ca34973523c658e45ed88bd27520b6c48d8c6f17de2b2c8de967b1872313479a93d91d9248746f48c5918b64ed43ab87532a42519c8f98cff2b1a4004a629559278610b43c58cd7199220a432e8cbf2e861b026f4cc3118de0f845a493a9117e3114b1c8bdb116246d4861908907ba43d45658a2b237a22dc80b8b092cb62c4458f8b2728d259ec61c8c4d243a472c8f5929d2a9e5cd479a966d231639848f193d91d920f6c1ec88bd17de37a451e84870c1e400c45a900719fe425c8fe960b22ba5a048599001034e01cc9e18f792b3633228aed4bd2a2a300c6cc8e1f28ce5514969807329c6566c7bc560b890e183c80383e1200622d484483dd21ea2d245f78b092362437cb0587a30dfe17c42fe94bd2c3643e4a8a884f10ea54226f4cacb145646f445891b5218643d445b9017163e2d246188b0919fe563490191fd292622d4b5a8ee6a69f0e2c45e82db07820bccb0c82051e8e3a6ca2f934f1bd24572b0bcacb145622c49e2921d240e46ea711cbef17b6596c5888b2728d22f8c5fb8acb2a8e555cb3a91baa98b28ac45888b3147a481ca62559b878232fa803c46109b2597aa49cacb145646f458f88b716922c2445890cf200652f4a49521d97de2c249e2921d18b2316c9da91fd0eae1d4ca3391f32c2559ee5f78bdb17c62fdc45b9017163e2c24b9995572c97592ca5e50f58b6e43d437f967aac73311445f8c311456472c58491eb2cb60f845a4966d253a553c8c58e6107ba430c8448c6f236a2fbc5888acb116242aca0c938b19fe3f3cafd91b1116a2adc4598a3d237a59ec45b8b1f2d6a405c59394692e6a5ccc8f18c39189a3cd49ec8ec92c72401c62c8c5b276a1d5ca9090012ab24f0c66b8cc90f363bf465f961b0e023eb43e5959aa00f46d4861908907ba33fc6378c311456472c58491eb2cb64a741f08b492a9e22c445f938b28323f3cb3d88b7202e2c4458f8b2728d25cd45f78acb2bf62adc8de88b5236228f4b5a93a92e6630e46228c4d1e6a4f64b36918b1cc2478c76490ab116658e4ac688bd200e388c7568e25210a480c8fe91f92c2e3674b4095ff29324002803cc45117e31bc8da8c3117de2c245658a2b1162425c8fe960b23f24eccb9c95212002556466b88290f3621dc9168efd200e4b1aa4cccbf1b29563666593c320023f9c7608cbf19ae3bb4ac6560b917a0b6cb4090b3200201ccaac93c319ae33243cd8877197e46acb055097a406332c9e190011fce3b04a908cbf19ae365c7769096ac73311445f8acb145622c49e2921d18b2316c9da920723fa1d5c85991f8acf759ecab44efd8f363bf2b5ac8b7202e2c7c5848a2b116252f4a5096dba51e3cdcb6d8e2521094ea661893a9116e405c1f08b49161228acb2d8b11163e2c9ca34973f1872430c8da88bb19fe22c4a0c83dd211231bc56588bf188a4e2c6268fcf2bf622d455b91bd23625ad44598a3d186228ac8e58b0923d6596c94e954f2b2e2c4459394692e7e30e46228c4d1e6a59b48c58e6123c64f6476488bf117642ac5ec91b517de2b2c45896391c4638747128fc7210a526466593c320023f9c7609681197e395ab1ccacb145646f461891cb161247acb2d929d2a9e565c5888b2728d25cfc61c8c4d1e6a59b48c58e6123c64f6476488bb21562f648da8bef11625b6ca50917323fa58e49da920721665484a629290a3630f8484484870c1e5d04b89846524ba12b4b2f4e5799ae395a948d291200158e68e58b0923d6596c94e954f2b2e2c4459394692e7e30e46268f352cda462c73091e327b23b24b1c92032766332ca9096ecabf717dc29b841910324e546fa900b0a0257ea9d4d0c3236a22ec458941907ba422430485b71fb6150c9d488beac73472c58491eb2cb64a74aa7959724f659b48c58e6123be4f647648acb237a22ec8558bd917de58e48d894a119ae45cc76091fd2a3240028d8cb092ab247c4ac6900124065a04a909305236158e6a9a92d71e6d5466a8c93c2a523332c9e155a7a166584ea5e9514a11b423c947908ca3072fbc5fb95552aad568e84291ba9dcf2b2c7738d9d2dc13b9e5f78acb2a2a3b9cb7052079f2a5ce4aa14fa599ee3b04b58510f916a433c55a8acb145622c4b9896e1210a2f6c284858b1032443a82dc8b51f8e550c82d940aaddb4f0c800cf2520013a0e8a08eeb1d0556d6ada96ed2e3a4b5c9784e8382463a0ab98cbef2e62423a861d0c311893bb69bb91f11d82335a861c3e111714a4e8428f36a7933f9c9e451b5a36a52e446251b5a36a22c494985bf0b7a430c77688c5118222f410282db1ffa3642776d1b5252616fc2de8eed295222c486188b5118a526c7e78fa5240e22c445a85370bee22f446082f326763e7c1c18495040a0f0416d82392bf2568c168913cab470b44aed520791820e0c45888bd040a0f0416d8239240e445445f88c30cb2526c7b588290efe590c43b95a31d0a5362903cdb9117d3bb646088bd218608148da92930b7a16fc45882db1ffa3bb46c888c49ddb230445e90c305b631bc6188a2b23962c248f5965b253a474458891b5252616dcb5091d32316398458f8b27116e405c2de85bf129a52ec6608acb116222d455a90cf0bee14dc8de9535290623141c182391dda23047f388b5116222f4861820507820e0c17983dd227643dc1a883e12006) (ReplayFast.packedGroup 6 0x335c55b91bd1f53311493d91e923da471479c91c7238633dca5593d91e2231bc6268db92cf630e27a1c8c105e621dc19791b9253138de37b92409d13430c46188bf10ee36cc4624e779186197441488b1085a121c3c58f450d8239dc8368e89208a3a84b328e36a3f323141ee90c323f2216c45f90892c3547e684491f8ac972fbc584965b1622472c8f5929d2d422c7c59388b7202e51a4ad58acb2c955cdeb9b8c3aa3f323141ee88c11162430c7ec88c523f23f9c45b83db117e42e46228cc10c1e28f430386111456472c58491eb2cb64a748e88b112d42474c8c58b1f164e405c67f8bef15964154b0d887710e2215c66b95091e860f844624f43969238cca3485f72b565da445a8ab723be46348de8c2f2d6a56545f2927b23063d0a719c8c11fce330451591cb161247acb2d929d23a22c44b5091d323162c7c59388b7202e33fc46288b117de2b2c5a4932b28d231bcad5976923be4f348f691c51e72471c8e18cf729564f6493d964bae6a4f2c617915f2752592cb9951f9917e230c43b8db2a87722dc80b8b1f161250ea8abd4d5295e3c6476e876b22ad50ee61c8c3b185e50ec8fc533f9d0e531a8abc6dd0efa455aa2ed45d0556510a9f5d257259536468168d90a8fb16f42df93112c6d50ee8af8ab49f0f113492e5347889a4d1a9ccc6f127313f667ec88c49dff47fc79a93d9117e42e48f093c51dfd5bb666496ec9dff4f34a634fd987c222e29c0d7392701562651e88b311820bcc5f78b09145622c4b99958923522fdcb9c967117c63abc87b8bdb209e39a2b38c8c107064ecc7ca967120f556265f795889cd33d74734508d97b62fbc565908cab135cccaa396752351514e675935d06164dc60d39370a55323041e0838325514ea646082f3078246f48dd8ab527663e541c296e4abcf22ec31f88192bcd430e46290c307ba231a861d0c3118946d6243860f200d5b6e51588b12db654d2861d0c3236a22c49d494532b123f6477f88be9dcf2b2c51591bd116e405c58f8b091dcd3bfe461879b1052125445e8db90efe1beca6c8eff1f0e08e4941943b0cba21dc16d903b28fa20a445b815d27d63a147559075286e3f441c5933ea8fb225ca3e8829273e3a1471984250d025d1c7e7906d2ae64caa7ecc8bf218659547ec88b3085a4ea43078fa91162125467f928319ae514c44b88bd0f0e0b6c11c8c31159628ac51d92fd23762d24ac488b7202e2c24b2d8b11163e2c9ca3490152cf630e480188b5237e411c8da92f317b6472c8f5929d2d425cd48e891d3231639841ee9343117a08147fe934ea68732fc62291e3189a3cd4ad493429dcf5ad47734fd9a8a6430c9d48897117a22c445f86fb05b636e45ed8c31161228acb2d8b11239647ac94e95892d4222dc80b8b1f164e59545a494692e6a47448e9918b1cc231148f18239236a2fbc56583dd205a3f64ac488b7117a40b41ee9017161228acb2d8b11163e2c9cb2a8b4928d222c49d490c3117e36e45ed8be328a6225c24a877f0df60b6c61891cb23d64a74b50973523a2474c8c58e61188a478c11c91b5219e17dc29b949b20063fc4b61947919fe3a74a5492150c22181c754923d24261d6c92b87690eba5b4c887838b237e518c8a0510fa4ae28f45f78bf7159628ac4588ab520ea443c82d91ad23fa49ec61c8c4d1e223a1c76490012ab24f0c66b8cc921f658327ecc8b5156e0e2c8df934f237a32fcb3d8c39189a3cd48f495a91fb21a0c3408cff1f9e3bf466b94ab23e2471479c91c7238633dc67c8ceb19da4ab4b408cdf1c1e41e4a5e8cc92c52545a7ecc8bf0df61dfc6dc8897092a1d6c3b4875d19fe3f6475492131d36495ca6b4fd99fb2184430396d326ee471479c91c7238633dca558cd7288e3f847e74fd9917e33fc37d877f092a225c3ad875d0ed23f649e085bf0be2490476953c1917e1bec3bf93c126ee471479c91c7238633dca558cd710521e6c7b6865d10ee3e4cb5c4fd999fe1bec3bf8495112e1d6c3ae876926563bf42f88cd727823f62ad4cbef16123c44ad48c5918b64ed48fe875728ce569a87dc7c9197d4f069e096d31f7e43eab0bca5314a2481c06480cb24f64f64832521d916a0bcc10280dd2dae40a4ad75589a1864ea48da88bf07ba3b92a29d0c3275222c445d8db9117d4056a0c8897202a16f4a2953a9a18646d45848a2b2cb62c448e591eb253a474445893a911863b043cd882919aa31bc61888bd117e56248db94d91f0e22dc58f96a10fe21fd480b8b2723a6462c7658e61205a58e445d8bdb04720b6c1ee83e1169251a48448cff239e32fc1e08383040a4bec3df87b90f825adcb5795f328be3a8c2a28e9f219a57e406b8324ac73230c414879b1f0e53643f8865d236e50649c58fad1f9e5d24991937d1d423da421284150d820f843c4877d2ae6437c4478fff1f2656362cd9158a40749ec9ec8ec923fa480c62693c52b194ea69d48c311456472c58491eb2cb60f845a4966d253a553c8c58e6112360f74861908918de46d445e8b11116222fc622963917b643d445b8b1f202e2c9ca34973523c6487455a8ab7237e400c4598a3d205a388c61c8c4d1e6a4f64b0b8ec9269e32fc66493c31f4a3bb48e48f39238e33fc8e1521d988a30c451591cb161247acb2d83e1169259b494e954f2316398445891b5218642241ee88bf21ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216c3d287a326463ea45658a2b1162430c7ec88b7118a0f8499c91f91c0e1e943d193232b622adc8de879b118646fc42d8bef1612596c58891cb23d64a74b508b1f164e405c5a494692b5647448e9918b2ed2468467f8239071622fc85c86eb21123f6c8d89713249240f487895bb248228f42f885fd10e221d48508ea5089a41ac7cc96b50e621cd43999733188a4f2c8ef927b29d21e6c461885b01ba1ecc96583c12bd24872a74ccbf23d253a416d973718de36e43b082cd05a20b4ca5292570c7a44548a09259286e527c01a97471d4240dc74d842f0ada3abc6f780c11ef953a65658a2b116230bca0294e9297e30e48f98bdb18de5b849014fa9917650643b8863f2c6e4c34226906b0e4e22fc398908921e15cde66b8a2b11624f64a5591f1238a3ce48e391c319ee5ac46758ced255a5a04626880b210a5cda703d33917de2c24515965b1622472c8f5929d2d422c7c59388b7202e22c48618fd9118a0f845a494692b5647448e9918b2ed247e48d08cff118233041c288bf21721bac70390c3117e1bac85c88c5118222c47ec80dd19824ce45f78b091456596c58891cb23d64a74b508b1f164e22dc80b83e1169251a4ad591d123a6462cbb491f9234233fc565960f185e5cd48f090891fb614dc2a385430a8a2adc8de92451186335c7f38fa89c0f22ecb9f8db9279631bc70383db231a3f9c6178c392112246c7ed96bd2b7637e466b524591820e148d087a92c7e3dac991902b22a23a9481e8201248a4ae401a90431b9537e6460832f2c7e4a62703cfd9116222eca0c90c3118a3f6c2a1930d2342246c46083852b76151c29b83db2112037446187a92c7e4c8c94c91512e2640f47038df92d765b5cb0e92b9075257a478990512542364c83f5339a3f23f6486188b12672216c3d287a3264622fc375908921e2483c5f78b091456596c58891cb23d64a74b508b1f164e22dc80b88b121863f6446283e1169251a4ad591d123a6462cbb488bf21722b2c8fc93390f461e944a290891bea2adc8de860f147a5ad45f2918327964784303932322d217f430886eb10b643c4438950927e20f6448d879b11860f6c78e91a119fe0e2c622927b2e4e31bc6dc87610efe0b3416882c905a61d6c5ed94a92a2a3a94226906b18763e743988c4d2a7a432c6d687271e2203b492b87b31d9244548a08cbf205e381401a911720ca42bc6f75727a18622fc85c8bef161228acb2d8b11239647ac94e96a1163e2c9c45b901711623f6446283e1169251a4ad58acb23f24ce43d187a5128a42246fa8ab7237a183c51e96b517ca460c9e58cff23a2474c8c597690f36181c99191690bfa1844375885b21e221c4a848c4524f6478466b93d91d925c9c86188bf21722fbc5848a2b2cb62c448e591eb253a5a8458f8b27116e405c4588fd9118a0f845a494692b562b2c8fc93390f461e944a290891bea2adc8de860f147a5ad45f29183279633fc8e891d323165da499186eb10b643c4622927b23c24f6476494950f66531c9e28c4d187230ec6178ee728222f6c91487712c6e53d43935727997e52ac8f891c51e72471c8e18cf72d6233ac67692ad2d02313440590852e4d483e45d87710c7e5bccb1b533997de2c24515965b1622472c8f5929d2d422c7c59388b7202e22c48618fd9118a0f845a494692b5647448e9918b2ed233fc4608cc1267222ecb9f93cb241e0f6c8c68c2f187222fc85c8db923c2561c63791e927b24224a6393c5188a3132907cbef161228acb2d8b11239647ac94e96a1163e2c9c45b90171162430c7ec88c507c22d24a3495ab26725cfc9e588bb0ee2506466088c10c0e18448e891d323165da48fc8cff118633543d587a91ed64c8c22688bf217236e47cc8c6f241e22c47fc8e350bfa455a907d0892712483cb5e53399fb2183c51e89451162430c46283e123f222fc85c93392bc22fbc5848a2b2cb62c448e591eb253a5a8458f8b27116e405c45890c31fb223141f08b4928d256ac8e891d323165da48fc91a12c1e30bcb9a88bf217247844608cc10c1e28f44a28cff1596225c6dc95c117b6388c55b8c451dce30e48de927b189a47f48f495a9267d578663790891e3217dcb6190df09223dac66b8c451c653c665f78b091456596c58891cb23d64a74b508b1f164e22dc80b90c31fb223141f08b4928d256ac8e891d323165da48d0960f185e5cd485c91e119824f34460860f147a33fc5658ab7237a5ad4b998c392b0e4f64a6393c5188a313299cd0c3117e1bac85c8b091456596c5888b1f164e22dc80b88b11fb223141f08b4928d2472c8f5929d2d4247e48d0960f185e5cd4460838501ba33043078a3d0c0e25143088f1d17de56ac8e891d323165da467f8acb118633548db882912ca1ea4991908922d237d4a4a8edb0bfa2adc8159151237a5ad492b82012e6630e499c8f1922ae1dacaf05339ad7a31bc7f0903b059a0b4ca1690cb1d4a4ce491f92b8abc345947fc51f9918a0f748fc4e4b8ee2392caf051f9a3f2231445890c31fb23a2471bc85b21123f6cb138e3721dd3a268fc88c511623f6474488b50a6e3f6a744ca2b23962c248f5965b253a474458896a123a6462c45b8e89118a22c48618fd907b646346178e61163e2c9c80b83e1169251a4b9a88bf217247844608fe7198247e467f8acb211236cc7ed88770a6e) (ReplayFast.packedGroup 6 0x3d1c71581f91fea3bac8a083311fa258c4a85511b929a52ec45b9017163e2c24a12911b2a2a5284a768a5314a24ecc7ca80cb019257fc8324ee79162430c7ec82db118a0f6445b902d07c22d248df838b23f236445ed894d0b7e16f43758fa707b608e442d94bb17de2b2c51591bd1dce28f4243860f200e4d5ca4696670f46485492092e51d464fbc74d8f471c5607e47fa8e83067e43129abd4bb116e2c24a12911b2a2a52f485981a71baa01cc05480af1ef20a6c16a5065997e419288dd4bb116e300c82e9545223601cc83383bf1ef1388e5a48bef159628ac4588e2326ae555a6c8c5bd0b7e51ce9c59636ad63410466b90b9278a531caac8cbf23e25ac4848530da402430c7ec91f9129a230c82088bea4032fbc5848a2b2cb62c448e591eb253a5a8445890c31fb2231458f88b7202e47e4a5795ab23a2474c8c597690b7a16fc4a68cff15962304660920111765cfca0c947d27964c344618cd71fce22fc85c8fa718de5af461c8c3b185e45cc8af88b5156a433c8de94bd07c22d22900ccc111822fbc5848a2b2cb62c448e591eb253a5a8445890c31fb2231458f88b7202e47e4a5795ab23a2474c8c597690b7a16fc4a68cff15960e0c90088bf28e6468441f90b91f4e3f9c1f08c6f1692364445a8ab5219e400c8de8a3d297a592cb998f3f17b642aca3e8cd72d7a30e4a1d9461185d3cfe45890c31fb247e44a685bf0b7a480441f88bf1f4e31bc6608bef161228acb2d8b11239647ac94e96a1118a2c7c45b9017295e56ac8e891d323165da485c83e1169251cc6c888b5200628f4b2591e1279a433c5658ab5237a52f4b9988c119fe524c61d95871e7d51869d98f9528c136464588fd9218623145158b09163e22dc80b91f9295e0f845a4894d0b7e16f4900883f117e3e9c63788c128e63f9c85c883919822fbcb2d8b11239647ac94e96a12b5647448e9918b2ed233fc6c88c2f2e6a3c648018a3d1c8e22c47ec90c3118a28ac5848b1f116e405c8fc94af07c23c648018a3d129a16fc2de9201107e22fc7d38c6f19822fbcb2d8b11239647ac94e96a12b5647448e9918b2ed242e46c88c2f2e6a47849e68b49118233fca3e8e231872561c9ec94c7278a31146264e4799ae5af461c97331c465284a7697392ce23abc7344f1994562c2445890c31fb2231458f88b7202e47e4a57965b1622472c8f5929d2d4216f42df8d91185e5cd41f08b49129a480441f88bf1f4e31bc46094731fce42e441c8cc117de56ac8e891d323165da467f8acb156e3c648de927919ae5af461c97332cf652f494f928f1cd149e641487dd0f5249e47b554afacb62c44593946907c22d22b54c8b5156a433cb5454739162430c7ec91f9129a16fc2de9201107e22fc7d38c6f217220e466088c11456472c58491eb2cb64a748e88b112d42474c8c58b1f164e22dc80b8cff118a2fbc56588c319aa51f43d48f6b17b64904991947f28e622d455a90cf0bee10348de9535232a520cbb483e127ee2d24a4986112cf630ec9e596bd1c0e52bc7238e91262551ce45890c31fb247e4461947d19aa25342df85bd240220fc45f8fa718de42e46608a2b23962c248f5965b253a474458896a123a6462c58f8b27116e405c67f88c515960f846c88b49185e51a4730973528e63f648fc85bf2402230c3d49241117e19744148cd5107633ac676959d0fb2584c9eb8a3ca40333044608fd923f216f42df894d1456472c58491eb2cb64a748e88b112d42474c8c58b1f164e22dc80b8cff118a430c5f78acb11620f845a494692b565da445f90b90dd63e9c637935117b62f8c5fb92011162430c7ec91f90b7e16f445f86eb26a2230473b8fe7129a3e9c63790b917de2c24515965b1622472c8f5929d2d422c7c59388b7202e23141f08b4928d256ac8e891d323165da41ed83d9198233fc5658d91185e5cd47a18cd728e5480645a8ab5219e400ca4991ad18764f2cac391e123d23cfe9ec8f3f298d51ceb5e8c392cf6388c9abd1bd147a400c55b5351ac6e195c94b4f43918a230417986eb070608e4a5d88b7105251f443b865d1e8646e4b2e902b253248fc1a9835906a20ccc19c807d0fd64d449ab81d128e65514a0094b69cef22c48618fd923f225342df85bd117e1bac7d38c6f21722fbc5848a2b2cb62c448e591eb253a5a8458f8b27116e405c46283e1169251a4ad591d123a6462cbb483db07b233044608cff1596230c66a9353105251f443b93e90a2653645ed885117c639dc5fb8a3d2c2622d455a90cf292646b461d93cb2b0e5af48f091e927b233ac83794c706e655d49e290792401584e45890c31fb247e4a3e8bdb129a16fc2de88bf0dd63e9c63790b917de2c24515965b1622472c8f5929d2d422c7c59388b7202e23141f08b4928d256ac8e891d323165da41ed83d91982230467f8acb1b22388c61793cb18724784ac396bd279a4f64675906f298e0dcc3ff83712aea4f1483c952d2376584c8ff4fa7892a1d847d34e77a31e39da8fcc8c507ba47e2703cced1ff21f649e851f9a3f223144588fd91c0e22d429b93390f4a1e8c7d45339a18622fc85c8e07116a3f6429b88b10bee47e4462933907c2422480190df2d8628f42488f6b19ae31147195339918a22c47ec88bf1c0e22d429b91f9118646dc3d48fa987c242246fa4e07a3f222c48618fd91c0e)) (q (ReplayFast.packedGroup 6 0x15142a188c31f3622fc96ecfad08ce4cd2abec39928a157365f1927b17ee55069ec95472a825bb2939d1c51e723114939555ba8f64fb2a2ed45d1181503e1f088c4aa673bd4a99535d99aa230c66088c118b2316c9da90b90eae4d74618940ea8630b6c7fe568bad1650c2a8dc8c12a360f047db955b2b994fb69f6957d1d3d510e9f7838501ba52ec2db944327fe22dc96e8fd09deb3bd4a294ecdac0e48fc460960f29a64332abfc8bd1d5e43dc7ae957ea7db22cc06093eca62b1bac8db9350a7f310646d493f90ef65c5e7f4971711a537366e69314abdb230475285bf247e3b6c8154e2d916245bc71695ecad532b2cb545661945659844585535959628ac45a8ab7237a54d2b46c8b91f9e5702b6dc0372dd15bb68f093c5279a5bb2a82c8b1040a0b6c38c9504a44723041e09222a5af0ce419e91329fb33f6446383dd118954d6a9a92d72db5430e80b946907c22d22b30c8b314764bf4a76572b97de553ca3f972b2b2a51a4b399078a3f30f744624fd9918a0f744588fd923f2598445d88bf218653e4854887b0dd650642db8609118a5a3446082f31d9a10b4243941d08d21e2c803927f22aa144445a85c9070a396c73290a12cfe3bea766c8b11fb247e4b3088bb117e430ca7c90a928325a344608fe7198236e46378fb1217242ac5f78a2b23962c248f5965b253a47445ec91d523b633fc4628b1115963b3429b9241116a2adc98891bd19ae0f845a4954f2b6a51fcb9f95b92796552c8514ecd916223147ec91f90c1216dc7ed56a5ab7e5a947a050a9a832230c8549748aa9730e461d8c2f22e6457caa556619fb247e42db88c51162430c45f86eb10f659841ee8eccacc318242168487283a11a43c590072cc249fc26f85110b92396c2e68823105a5994b894ecda3f222fc43d88b11f62430c7ec94f90dd642e42db860919fe23145f78b091456596c58891cb23d64a745658a3d07c242247af83d907b63f6c6d98b4921ea43c4ab488b5156e151c2a1854523423dacb36954f1182330482790a9071646f48628fa72c1e335c8c580dd1fce4a64ada90a1072631bc6178ecd06a655d4ad597692e6a428c61c958915be5614a96855b20ce389477f568d90b65a32739d6272e813bfe5f78acb145622c4b99954723522fdc8f98be317b64264b9d9636ab6b28f4b5995b514a629449d99393216547e68fc83dd118947e67ec91f91166183c4588487085a430c77f88bb283222fc37592630f16137426f8fcb08ca39cc42d8d911c06485444790ff1f7e1cd44118f889ce73bfc45d91f9116622fc8088cd711623f64243860f200e388486190b91ce631bc5f78b091456596c58891cb23d64a74b5088b7202e2c7c59392fd147653b4a4195ab2e7e4f2c8e891d323165da467f88c5118233049d690a3187645cca5083e11691428e84496bc9dff22c48fc88b3118a3bfc84488b121863f64b2a91f9116622fc3c58fcb08ca1bac24390a3117e430caab904117de2c24515965b1622472c8f5929d2d4222dc80b8b1f164e22c48fc88b325fa28eca7694832b5647448e9918b2ed242e47ec8ee72caa2d24a509733279647848018ab7118a0e2c243860f200e388467f8acb250630bc622927b27b23b24b589737189a32fc61d82f301ba08141e09731211a0c9494791f30c7e3da41ac970a9dff22d41f09002a507430c85c8c392b0e4f6476496b1188a3132aabcbef161228acb2d8b11239647ac94e96a1116e405c58f8b27116247e445992fd147653b4a4195ab218622fc7ec8ee72caa2d24a5097332796231467f88c119820bcc7f3960f185e30e484488b11166400c55b8b490f163f2c23286eb21722fbc515965b16222c9c97e8a3b29da520cad591cb23d64a748e891d323165da4243955717de596c5888b27147653b4a4195ab239647ac94e91d123a6462cbb488b32506404477f555799ae5af4851cc6f0ec24bb47d38e1b21453b9e45891f91166231477391f9116622fc7ec88b121862fbc5848a2b2cb62c448e591eb253a5a8445b9017163e2c9c97e8a3b29da520cad591d123a6462cbb49089118622cc4588487250631bc3078e21200e3fe48088cd5217228ec67f88c5208233041f095569dcf22d41f09002aaaf2fbc515965b16222c9c45892fd29da520c5ed8be317ee2b2c8dd8b492006555c55b93cb211a30ecb5e4effa11a31bc77f52018f12544a8fcd1f907ba23128fccfd923f222c49008ee7240228ac58488b11fb2231458f88b7202e47e4a5794bb17de2b2c98688bf1b222f6c5f18bf71c4622d455a90cf237a524cb3d9547235a2d246018c052e5a3664243860f200e4cbc7e893cea927388c55a88b511623f648fc9201117e36445ed90c3129a16fc2de86eb1f4e31bc85c88b7118a2fbc5848a2b2cb62c448e591eb253a5a8458f9017295e56ac8e891d323165da467f93cb23c2311493d93d91d925ac46268c3b07c2524a773c8bb1b2222fa711cbef14562c2445890c31fb2231458f88b7202e47e4a579201117e36445ed8be317ee253482085bf0b7a1bac7d38c6f21724c341ed823910b6596c58891cb23d64a74b5095ab23a2474c8c59769297633fc1f0838b237e2d2471193cb23c2311493d93d91d925ac46268c39187630bc81683d905b63b9c55b85f70a6e400c51e911b12025234b3387a3242a4c8c75196c11d36) (ReplayFast.packedGroup 6 0x39143f596831d164cb28afd2891fb2503c45c9089118a0e6446088b122be121cb3b96572149457e9448fd9281e231445e8eef1456472c58491eb2cb64a745a4954f2cda2c4456588b3147a4ea48af88b31172422446283dd10ee230445e83c118623f9c5a48cc1161222c445a90cf0a6e17dcae08f5f2e3a52f4b6190df264a0b8c63793f517ca124467f8e612dfa3dac8d590f92aca3eb4ac5911f187236dcac393d9188a3134b765289917e4a2463788b1281e36e445c5289a51222fab30d66129414a26944940f1172422446188c507ba22c443b8fcd234251f482a4fcda81e22c445c88c3251251f47e68c2f1456472c58491eb2cb64a74a078b492a9e59b47779017162222c445c88c32112231494492dd163e2c9ca3493f51cc21bac85c88770ee223049bd838501ba0f641ed83dd19aa33045658edb1b66570c94c91510f521eac67f885710a2495c991916521be17dc2f88ab7237a3e1c51e95352d6a20a432e97492b3a41ac226906324c21d143969739253e544c5f291572cca4124b7e90a31d6e4eac61c4f879f0e5d027e6cfcd117d448e9f785f722453f36a0788b11172230c84488c5251221dc1ee8fcd234251f482a56db84e25b6aa6dcdf129b53f3646083c12512503c45c9089118623149bd838501ba3bbc4589151055650449f791b728fa4c4499190dea5bb0f7484485b721ce53e42a28deca5134a2445f52ef806a4bbc12c55c1917222c480185372b814a26a0788b911625064618940f25124dec777940f117242244628b091456596c58888b125ba439c58f8b271f9a2adc56591bd218622f4b038b4911823f648db8fad200e230c41488bd1182081416d90e91ffa183c76688b2a00f2f645f195832d6a52f451e8add15be121c3079007214a3c3c9fb8eb128854a2661c928918de22c46dc88b8a513503c45c88c3211223149bd8eef161228acb2d8b1111624b748738b1f164e3f3455b8acb237a430c61891cb23d64a745a4954f1fb220a48db8fad25125c0cb7e8bd917ca43a4b7896b4a5133bbc4618cd5281e22e484488c507ba4dec7e68ab711624b7487388c1117a33fc94491b71f5a21dc32e88292b3a3f646188a2b23962c248f5965b253a2d24aa7966d16222c7c5938acb21864fd4730901719825d6c81e8ced0ffe0dc4842952d1d96575c8168ecd0c1e2f649cd514f8f565912944cc311456472c58491eb2cb64a74a078b492a9e59b49bd8eef1172422446188c5162222c496e90e7163e2c9c7e68ab7159646f486193f51cc221dc46088bd07820e1406e83dd19aa4a6489c820517b22f8cb8192891872560c41491b71cba5ad47d69101147940f66188cc111825d6c676880106e658a48f093cd2b454a266608ceb19fe5d6a873c5b70c123f6a96eca2b118222f4618937b281e22e484488c3118a0f7477791cb161247acb2d929d1692553cb368b111162150c4a28fad25ba2c7c59390c327ea39848738db918dd439ea078b491456472c58491eb2cb64a74aa788c311724224462937b15963f3455b91bd1dde2c4458f8b272186439c67f89450a8630c41ee8cd5198223047ec88b1251233ac676837310021ffc1b896292a5a4784a5e93cd17ca575cad18c392b1620a48745289a81e22e467f8945159628ac7e68ab7237a230c43b88c1117a0f04618937b211223141ee8cd523962c248f5965b253a2d24aa78cc11fb222c4873975b187220a432e90e917b22f8cac196b5297a28f456f929f090e401c2ac92892079568e66088c12b0e47fc95ad3d9278a52ac66491f1256a4242aebc8b1210a3f3455b937b281e22e484488c3118a3bbc80b8b491fb22c245658a2b105243a45ec908f147a121c80390451ed2597caeb8465213140f67c89298a1d3230c43b88bd1182583c10282db23423974a488ffd20e23b3487450e7986222f44608b092e065bf45ec8be52c1e52f44148f910ab22b7a96ecfad0b6e4cd496e848d21ce40f4a084fcda81e22e44589419186228ac8e58b0923d6596ca078b492cda4a74aa78fd91172422446188c5117a4dec458900311663bbc8168ecd17b24c9c7309017162217dca868b1f164e51a4b819607247e230429b95c118de5b0c67f8a3d219e0f041c280dd07ba33546608f6b1f9a230c7b58be316122b2c51588b12b064d4c8db97490cea52f42898fad25a2568a7e6cc392eb63f34a5d85bd1f9e3eb49a996411d7e45448a796231de94dee45f940f117222c4a0c940f116a22e484488b126f614dcb6188c31ed64c529bdc8bf281e4dec458941911714dee46188771fb22304a078eef1172422446288b51162400c29b95c118de2c24515965b16222b2c55a91bd1692433cb8e91cb23d64a74aa785f72a1a52f45f28c312dfa59b49fa969f29c22c7cb618cff147a0f7466a901719823dac7e685bd1f9e3eb432d917926f630e4bad8ceb06e62004b1491e12b0e4f349ec94ab23e2471479c91c723864ad466493c5188a31329bdcbe5116222d420c90cf156a230c5848acb14564d2c82488292132294c528973922fa4b449c98ea09f9b22e47e688c4ab8322f41e088b305c622c445c85f721120b2416982d1092a57049bd8f8b22964614b6094bb1bee556a777d40f117242244608fd9116222dc2db86091dde23149ca88b51d8e0914abe940f1172422445b85b7116223141ee8609272a))) (q (q (ReplayFast.packedGroup 6 0xb6c459902d1d9a22d429b85f707c242241ee96c32b8216f488a86eb04ba096c97b91a1219a4fa4751870f0e2a3a747a986b32b914bde4608383267643147fa80d525ed3bbe6188fd922be22ec85e8bdb07c22d244589289117a5a4c45b9017161228acb2d8b11163e2c9ca348be3116640b476696a92942424caa38c39211222d429b96c3118208141c1823105b6445413982e3281a472c8f5929d2a9e5c0c8e891d5264e3984461887719aa0f746608cff236e20a412e8eef05f60bf48668f9121ae3a8c74e8ef52ea615cca3c4ef5a72e31bc8648ef52eb53bbe45e88bb05b623049a0820507820e0c99d90c52bb603546d38f46ad2742241ee85b70c123d7c9ca88b50a8a150cb0791a12d254a261f088b8a2bf23148af83dd118d457e8af928911820bcc462515f917e457c46251fba3f65d6a8afd15f217223049448fe71dde28ac8e58b0923d6596c94e940f1692553cb3688b9211233047ec8b11159622c41ee83992e3a0e1477c8ab7237a59fc8738b1f164e430c9fa963f19ae3114a3e8487092a22cc51e8c6f286a5ad46178be51cc25bf48ef927b279a4f648f694ab19ee472479c91c719fe470aa3ec8c11fb2503cb8e88b921124a248af88b107320e14b3f86eb28fa183c85293f7297616fc2de93ef0bfa17c4a2e842d26a258dc41d88391ce24a548c78f2d259551f6b1f8cd711824a247f38cc11fb23bbc622915f217228ac8e58b0923d6596c94e940f1692553cb36971d162222e484483dd1df22b2c55b91bd11620e641c2967f21ce2c7c59390c327ea22cca1a8c2f1cc2477c51e96b517ca5bf493d91e923da36e463793d9295633dc8e48f39238e33fc8e14f2d9e5a1602b1fc8b1281e22e4844915f07ba58fc248848d28fa37b2b1fc877281e5c747ec88b92512457c45886eb28fa0e6446083852cfe439c06e83dd21123f6cb1f90551e3a44cc96b87a90f560ccca9e8f9d1ba658daafac8c101ba57d277cd71d07ba457c37590b911621dc446092891fce3bbc80b8a2b23962c248f5965b253a503c5a4954f2cda22e48448cc11fb22c4480184190a6e17dc4598a3d21ce50d458f8c2f164e51a49fa8e611df2335c8978c4523be45b424a8c6f279a40c4a5094ed14a629449d98f95094a3a7c757942ea06347b45f296fd24f64f64a558cf723923ce48e38cff238545b64608fd91dde503c944915f2e3a3be489788b11172422429b900311660b8c12296c30bee10648df83990ee2512c86e90df22da5b04914963728a23aa409290d720624fb277cc8b9211222c429b96c30bee0f74a3e95c0ae3b0f748af90b911824a247f38eef1456472c58491eb2cb64a74a078b492a9e59b445c908919822c4456588b1116a2ad48678537237a5c7487393f5297a2f94b4f94e11df2335c62291df271e30bcb7e927b23d247b4b57849518de4f64a558cf723923ce48e38cff23855abe77c8cd711824a247f38cc11456472c58491eb2cb64a74a078b492a9e59b45888acb156a46f477788b5219e5c749fa88b11172422429b90e7297a2f94b4f94e122be42e47ec8c4523be4e3c61796fd24f647a48f6912f163e400c45985f708320f743b8944b21be45b4b60922929765abc827947b117222d42fb85371f66181c308900311665b0484490dd05c65b0c75d86eb0ee20b4c6d493f927da1d2475790131cd218cc932968ca8f731bc9ec94ab19ee472479c91c719fe470ab57c8b305c628f44608fe7202e42245a48cc12d5e51ec61c93ed189a0b4c7888c6f26114e3e51591cb161247acb2d929d281e2d24aa7966d16222b2c55a91bd1dde22d4867971d27ea22c445c90890a6e439ca5e8be52d3e53848af90b911823f6477c8c4523be44bc66b8b1f200628f445983dd25123f9c80b8cc107825abcb64927b23d247b49c7849518de4f64a558cf723923ce48e38cff23854e3e46092c1078222cc17183d907b622c445c85f70a6e10643b890892896437c8b696c1245252eca3d93ed058e435c06a941301e64e3c6ef83772a164f1c9379151018e0a7c8a34ef9a81e22d445888b9211214dcb6185f707ba457ca3e95c19172437c2488deca2bf23148af88bd25123bbca0788b9211223047ec88b1225e0e6412292c12cae570480184870c1e429445a944327ed5706458940f117242247779289117a457c4608fd907320914b2b90e7163e0f7466b83c118623f9c80b8a2b23962c248f5965b253a2d24aa7966d19822c4456588b3147a4ea4a1a88b5156a433cae0971d297a31bc9fa8be51cc25bf4b578c3919fe5d6ab57cb092b164d2c87b96712091457e45e9289281e22e44608fd9116223141cc915f048a4b04b2b96af2006121c30788b527ee0e149c39442ad5f30c451591cb161247acb2d929d281e2d24aa7966d1dde405c58888b922be16dc58f8b2728d24fd473088c125123f6484488c5073222c42df85bd048a595c1ee88bd07823f9c6608acb116628f4a1a88b5156a5aa486785f72b8252846378cff17ca5bf462296af0922175c9918f6b1f5a4e9441490991df24b446db908524f64124aa056afa81e22e48af88b10b7e16f4b5787a92c6d5abe7ec8eef251222f4a0788b9211223148af88b10b7e16f44599435116a17dc4608399048a595c7d986070c2210641ee8877078220a4a0c865d2c6e42647d696af25a25904b4585910aba) (ReplayFast.packedGroup 6 0x472c8f5929d2d422f6c77791d5264e559c80b8b1f164e2d24a3483d907b622e480188b52112230c7d091f917c65a7ca708acb156e46f47ba8cd5117642f466088c10dd642e443b878b253e230c43b88bb11820e3c06e8829040a0f0416d960f2c0e44e4b219219234241c48168ecaa53f30bcb81934718de4a7c32e88770dd63d143c59003116a22e4243860f105210b46768ff909b64b2426b82e308ca5a4c78b956f28021f648dc529fad7a30e4aa39093297a4a3c94f92a6a68f4e642df9346aacf0f8446255e3918622ecaf183e1118955f637593e8a28b4514abe88c4ad2721dc3758ded1ed646e4a004fa19176230411788bd2c324d6c46255e39182400c45a838f1172121c8448f21228a16dcaf188c51e2e00d41ee935b1f4243629adc8c1117a081416d960f1ffa4332939cc6f217a475c8f093cd23da49ca944d28911894a066229280aa0b1c44a825503aa0622ea777d1eb23a14a2645f915f11763f64118928911820e0c77782f3073256ec45883db07b2439c45b935b185e3f648af88bb217a2f6c1f08b4911624a2411888c107063bbc17983992b76439c45b9017161228acb2d8b11163e2c9ca348be3147a22ccb4986eb07b60f649ad957f29da52848499547239647ac94e91d123aa553c993969f29c242e47f3908907ba3304aca91e11872561c8f4956722be22ec46083831dde0bcca638cc11456472c58491eb2cb64a748e8915f17b647541f08b492a9e4c9c458928911763f6411888c107063bbc17983992b76439c45b901716222c7c593946917c65a7ca709693217242f4aca91e1147a22cc37583db07b24d6cabf94ed2942424caa38c392b0e47a47f3908907ba5034a32915f117623041c18eef05e64dd445892891fb208c41cc95bb21ce22dca068c6f21120f84b6185f7217a2d2480b8b091456596c5888b1f164e51a48e591eb253a553c5ed8be32d3e56548e891d5264e538445983d907b65a4c85c86eb1fce0f7451e8cc110ee570467f8c4524f64f64b768c4d1872551c7a18829212649e43ee8f6b2942175c9e89385081a10aca7691950d6641cc528939324d14dd6a068c6f2d2642e47ec915f117642f41f08b4911624a2411888c107063bbc17983992b76439c45b9017161228acb2d8b11163e2c9ca3491cb23d64a74aa78bdb17c65a7caca96a92942424caa38c3923a2475499394e121120f7467f958727b223047f38cc12dda3114626546598de335ca3254c791624a247ec8231073256ec87388b7156e330451591cb161247acb2d929d23a22f6c8ea83e11692553c993901716222c7c593946917c65a7ca709693217242f4aca91e1147a22cc37583db07b24d6cabf94ed2942424caa38c392b0e47a47f3908907ba2b2c43b8cff188a313478894c72dda3a1c63791fd05921d8484793750efe4a7c9479268aacf335c8f68c45189a3c44a558cf723923ce48e38cff238551969ec9464aaff2304179838327665ce47ca967120f6495cabf5465a9563114a32535b91820bcc45d8383046222cc1e0820526764b0416d902d293a4d6cb5f80d504da559c80c540da51242241f0915f11763f6411888c107063bbc17983992b7622c4b6196930dd6125486e8fa6ad27457c45d8fd904624a2446083831dde0bcc1f088b3116222f41e082052d264cecb5f88b701aa0d441a983db07b24b04a06902d27a6422c0e890189ddf3bbc45f4ecd91760e0c118820104d64452777cfd922be22ec85e83e1169222c494488c31dde4b7445b9017161228acb2d8b11163e2c9ca3491cb23d64a74aa78bdb17c65a7c7668c2f2b2a47448ea932729c222cc17183d907b642e4375887719aa4224460838304620f7451e8cc119fe56cc8d082fb05fa43249f490d710ae408c777928921121bac46183dd2b66468443b90550b7a16fc7d388b0a04731bc4148e5d26a6536475f9201204653b4a5090932a8e30e4b5e8ceb20de59641b8836f06e64f4c6d881d12a15408e5298a51210a13bc81155b399fe28ac8e58b0923d6596c94e91d122be2f6c8ea83e11692553c99388b12512230c77792dd116e405c5888b1f164e51a45f1969f29c242e47ec88bb217a3b34617959523c20f641ed8cd521120f7451e88b31982230456595b311624a244618eef25ba22dc375887707c242241ee915f117623047ec82d3236e3f8481d8fa70b7e415499585f7116a0374af692451e3a38a2ad9cc6f279a56cc46183dd251242241f08eef21720f6c1ec88b125ba2c7c45b90171d9a30bc6608a2b23962c248f5965b253a47448af8bdb23aa2d24aa7932716222c9ca348be32d3e53847ec88bb217a56548f093cd11660b8c375887719aa230486785370bee5b0cae09165246214dc45d8383046233aca0091b90622381ca928e1d20ed48c68f691c51e72471c8e18cf729564f64622927aab6722d455b91bd2d6a424caa38c392d7a568c6758ced20de0dc43ff95752b6550066758ced06de41bc06e94bb11760e0c1189401246242fca9d8f791e9e37246e6540185b25004a138f4ea2cb33048e591eb2cb64a748e891d52a9e4c9c5888b2728d22f8cb4f94e12b2a47849e68a3d116623045658ab52d525284849954718725af4ad18ceb20de55d4847537591823ab49ba916524ae40fa766cfd911824a2477788b111864b7445b915f117608149a083830462)) (q (ReplayFast.packedGroup 6 0x1e2c32e887722c23f749438f9d08ca131426594150ee253ec06e810f070a51c43868ee323421eac414968921320e8491b5415a51259bc46388c310ee1974a0388b7118246640ee88bd07823d1c75181210492588ca2a8f6b1dc63a34a0a88b1293e121c2fb8e491eb61ddc78591f526fd505645a80dd070a4224a1094bb26e23ddca0a9178a9bf22c4b3788bb1e0a231c45f88c310ee197489294df2622458c2329748a9bf33fc45892892cde22ec78288c7117e36e463788c310ee311485488b7118246645ec8a2b23962c2477791eb2d2e475480b8b1f224a22f461883c129be555445888bf0f16121c20c85f7247242241f090dd254a3c1c7d684c52c824af2aaac8b5156e0f84a678f33169242247518b112a9e2c9c99394691cc22f8cb81935d2aaa513c8db88291f5a397488055df823e3b1caef52b7a56e22faa7dc8b111761dc44638ebd116a53ec20c92391c923aec4098f6b1fc64b3a854c8c51e0a231cb3791251162230c45d88bf256e1c048544f0587ba2312892c8c5224a0f744634e13acde2312892c8c5117e0f7445d88c3224a4c44844966f1162384c248848d22a5384e458966f1176449446193112e9222c445992892cde22ec6dc8c6f224a42e4461887707ba28ac8e58b091dde2f647098f05116a0f845a491dd23d62adc799929d2a9e4c9c08788c12112554c95580dd23321dc451e8cd519823a942df94f3089a485c76d9055163e33fc8d0915b25265a2494c915117de0f6c1ec8be32e7e56ac1ca957529c24f2c79591e1297a4f348b98c3b2b46428c6179083055637c4a0854cfa99e2302782c8bf116259bc45d88c3224a4c4420c85f724965d228a9cfcf1bd9505e4588771258a513472f904b0c76505a709c8bf117659bc89288b1116e53e485450d991764c4445894f90b6e48ec75d85f708321dc486c92050cf2124470988510e26454c2f586051e09449684488b3251259bc46188bb118228ac8e58b0923d622c445e8c310782449406e9553021e581c8d2931b07c21254248848d26522d246378f6b203207748cc902d2e1a38bc0269623117e197443b8cff1f8259344618f6b021e230406e83c1025a04a4af488291f2e536475f951b06f20512b26cab71e664a74aa795972c9a42a458f5019a03222fa7e0c8b303ba0e84af58fc11b4250548bc5019acde469445884911f71469645e91252c0e4a2408788c12112230c61888b32cde335445d8a2b23962c248f588b1234a40641f09199205a5c345a490d71c5e3a8c0269623117e31146dc865d10ee31bc1ee8cff271222c445d8db918de42ac5f78a2b23962c247778bd9169247748ed8e61251222cc0ee88c101ba0f0466091eb0bee43740968fad282257a49b692292a76530c276954323be4f348f691c51e72471c8e18cf729564f6493d95972a9e4f6cb4b5389956e3ccc94e954f2b2e593458f85b72711406645f8c31234a406455b8f312b2e59bc58e9089117622c46dc8c6f07ba0f845a48cff2c9b30c4949973f117642ac5f78bd91456472c5848eef251259348ea91db1cc231149ae501991624224b3793db116d469645e91252c0e4a2408788c11186554c06e83c11166014c1d0824522b646940ee9199205a5c3480c96231f8222fc6d0865d10ee50548bc51a5916e22fc8929289048a230c8ad865d1fad44966188bd91456472c5848eef23d62ad4799929d23aa2c4489296a1264e398445b9017163e22c4b3788bb117e36e463788c310ee197462288b519fe17dc20c9089147a3354660941b16924a4c5f1970323c64f341ee935d2b16528479b8a5314a25ce427391a50a6e20a48be5125916259bc45f88c30cba4494248848d266d4496b3788b1116a42249ed5083a93e106420a908322495d4694d9750ac9b28f44598a2b23962c248f588b1253a5934a22928d2ce654aa895d12b2cce44c2945d28b116d5d3645b974d1d3d382e46295c72e795ba662295cda5c6573289cca2b11623ccc8018ab6adb7230445e822f05b65b6c1c783c101ba081489c88c507424d6c1ec8051006a4aecb7482cf04de09b4135945f22923f047059224a56b506c801529b96122ad47998b11116a4bc4795929aa6bb33048f193cd19aa23049ae8c3924f6313495a529ba8d24c1458496b328d24a6ca15574b9b325d2a7a7c1a31e9d515e3c186fb28ad3d06aa3934b2e5a389c96c9580a88b472c58491eb253a5934a22928c9e632c2451e8f3116222c7459388b71456472c8f5929d116622c4adf8f4127023cda949cb09147a3cc45888b27116628ac94994692a523ac4a608f951e6d4a4e7988b11145622c459394692a5259cc9494ddd9bba2302ab2c2e32ac9586645e88c12c324d6ab97ccc123c24f3466a88c311825af4ad1972f20ed4a26462928907ba231a944c8b125124c5c45c84871fb2457c45d95e317b628ac8e58b091dde47acb2d929d23aa2d24aa79327200622d49118c2f1cc22304844822f228a22dc8fc8b11163e2c9c80b94692e06230445c84872112400c45a9223117a08bc3078fe7085a33044628cff05e60e649d088bf214a4fdc85c94bb0b7a16fc9f791e1268e31bc9e69281116a488c45e86eb11820e3c06e88771eae49e482b91b92be94a0666b9280a62f3f648af95e311764c5c46055e3918a33fc45f88b11fb2457c94495e3116e2c24515965b1622) (q (ReplayFast.packedGroup 6 0xe0c1cd93552d864c44a0c9152aaff335cabf91cb161247ac55a8f33253a230417983e11692553c7f38c6f116a33041e082051e8e523c95490f72d16054cb388add1e564a6cad595b923be4f348f691c51e72471c8e18cf729564f6493d91d72e665434a5e557f985e55fc730929b233d3ff646082f304720e0cb9e811d07364d541f096c327e6435c86e8ea92c6d44ee45a88c105e608e41c1839b26aa0f842fb88bd0782081416d933b22763ff4705828d244257bc6f58335266605c499853fba6ce22c445a85f70832230c45f93fb24964c44ba453fb91824a247099367116a422496288c3117e21dc32e948b04720e0c45885f7083222cc45e83c1040a0b6c7fe93fb23420bec17e90cd21ae571c7519623009a0de4b749373280e0b2ca1093450b7a3f3c45b90992b924b440ee90d11fde1a5c34c94b91bba3e7474f901b1c2248a48b7917109da393cb8c8dd6a6e722fc46188772dd222d42fb84191166378c9b986751fd94dceba488c2a7f7384c45e82db118208141e08c311456472c58491eb156a3ccc94e928926ce22d484492c511860f845a4954f2cda311445f948b19fe33546378383147a22cc6608dd922760f6c1ec93fb0242588c04f804d218a4dcc938839517de462caba8e612536477cb9a93cd26ba49ecb9993d9295647c48e28f39238e470c67b953b20ee52e4a20955123514fee46088bd1c264cec06a8f9f116a4d9c944823907060f641ed8205078244ec6ec82db1ffa30c451591cb161247ac55a8f33253a422496283e11692553cb368c45117e522c67f8c6f116217dc51e88b31d363d1c754922127f6517caf78df3277e3a7c7ca8f2b25364fd47309757117a081445888b50bee106445993f311de491c89e92bd221252cc2df870126d55d5ebab8bef2e6a4d74b99950d29795ba62df870121f14b164588db9117d5b8e58488b7163e405cb71548785b63d1c16a54b9a69a0b2ca2f5367acde2312709ce13118e0f744624e139c264a249b396d91181384e4628e1311620f8480188b4a1c73cdc8718c389c27231470983dd118d384e944936711825b6445f8cff117642ac70994b9251222d493e8bef17b228ac8e58b091dde47ac55a8f33253a47548ed9487185e398445888c126ce3f9c6608db9217231bc84492c52c66047c7638b492a9e0f74b748e1329724a2445a927d290e30bc51591cb161247ac55a8f33253a2d24aa79597258a22c445d8db918de42e437590ab17de2f6477791d523b6398475d85f7147a22cc46093671fce33042db9301275e4e5486c91050c1a335c4098ff72ea2428ab74cb1f25265ba2962ce1329724a2445a88c1116222ec3b885f7083240949628f8d2476505c2488fcf209615a47ed4ff794a6294437580c1018e13bc7fb907b1dba21449f55487917e42244588e13117636e463794b9217233fc46083c121564a2445a927d17de2f6451591cb16123bbc8f58ab51e664a748ea91db162210643b885f7204a4d9c1798a3d11663f9c66094871162384ca5c9289116a17dc46093672dca1bac45888b50bee22ec3b892c5289a1c5438b9369220a512ab72d633023e5432a43c8b7163e5a8480b83dd188a51fca4395b91692477c94993cd2e7e4f2c93d93d926ee5bb48e28c4d1e7230ec8e395152386528467b8f3729564ecc7ca8cd72dca4c44962944d2476397c31d9084a97352e4944936725aa5b6446052d5917e30c45ec8a2b23962c2477791eb156a3ccc94e91d507c22d24aa793271cc222c470988bb1b7231bc45e936711820bcc4598fe72512330467f908907ba246c96a8121023a0ddc7a3921f1c2622c41f09089116a17dca86521f916e2c7cb8692932582487c0fe91cf2d7e0cdc66b52d5a5aa2fbc460936725120e6c17988bb116a246c7c283dd1c26422467f8c3117b228ac8e58b091dde47ac55a8f33253a47541f08b492a9e4c9c73088b11b7231bc2fb8419117a0f047f390ab19824ed4248848d2b9a22c470988b521120f842fb950cab9b2c7c9498c45239e573466b8f6b2e32397c6db53b59456472c58491eb156a3ccc94e83e11692553c61892d52b2e2fbc460936725120e6c17990c506fe0f641ed83dd1c26422467f8bd91dde47549938e61116222ec6dc8c6f116a22f451e88b31fce42ac6609247276a384c84483e1116a22c42fb950ca76b22dc58f80f525263114b9f95cd187231649da920722264efc7958145297a011ca7152d5a6ce4a241cd88bb116a246c7c28e1321120f8445885f7083222ccaa6950d116d553645a839b01ea14dcaa692d4adc75b8ca505367918a4d9c85488b1224a230c45d93111e0a22fc3c5865d1ede1194ba4536787ba231a782c3e1117142a6a5c912521523c1445888bb117e36e46378c4518622f6451591cb16123bbc8f5928925fa28ec946929d23aa2c4467f83dd26ce4aac1f08b492a9e4c9c730958b116244941f09002ab172adca4296b317c65c0c844935d2b163ec4a5e536787ba33fc4588f05117622fc6dc8c6f188a30c45ec8a2b23962c2477791eb2512449497e90a914764a3494e91d5118622d455a9239290a4bc49b390172b7e506c9938b491cc24a6c5f1970321124be49ae8b1f2546562a9b3c8bf10ee22dc9b396df0a324a92782d41b117142a646290a91e0a231c89288c311764a2446088b12cde121ca6f9407117e) (ReplayFast.packedGroup 6 0x55d4aa78f2b264e5acc7308be32e062fdcb9788c325ba22c2b97d4bd269630e4b978c6f229e3e9a84fd1031c26583c6178a2b23962c2477792f917b622c494492c5117a230484496f5169247748f588c3213e5a5caa793271cc222dc80b8b1f19aa22cca688a3d1982231467f96891b76522c7f88395073e2fbc1ec8c4518de55d49468b11164e51a45f19703239e2fdc9ae8ceb29ce33b2881c8bf1182440c99d82f311894cee4628a2b23962c248f58ab51e664a74b7a8b492a9e4be45ed88b5258a4a2499d927d17de51fc45888b31182384c881908904720e0c1cd935525fe42e47f38eef23aa4c9c6608cff29165cf409096ed11624b1445a96f5211217dc2db93a2addb22dc58f80f51fe24a4c6228c6f17c65da48ef8bf7279a4d2c9e5927b27b24ddcb7691c5189a3ce461c91c7185e470c1e0938725f64d04a81902d19ee3f4403d92f72956459c88c533b91624a2470988b522064be446288bd05b6230410283c111660e0c1cd82f3267608e49aa90892a06576c06a92ff051a3d1c86b804d2971440e46288bf2112230488182f91c260e0c8d08cd511864be45ed8a2b23962c2477791eb156a3ccc94e91d52dea2d24aa79327116a4b149448cc1116221dcb74903924fa1bac85c909f20aa2fbc86488b7163e16f4a3f92931f4e2f8cbb48c6f17ee4d2c9e591e1279a311493d93d9295647c467f88c105f2230c9ae91c5185e3ce497d9532a07322c497c92c51186440c8d088c105f242247099431219a3a8c94482fd117a0f0417d95c7207231bc62288b3009a2f6c51591cb16123bbc8f58ab51e664a748ea96f51692553c9938c311cc20e0c97d82db040a435c67f95eb2dea422445892c5116a17dc2db93a2abd722dc58f81dd25262f8cb81935d26962fdc5f783a12bd63b346ee8e9ea07321dcb7484950df61dfc81c9645295258ac9f48e8d1cfa1d6c3b48f0ca207231488188bea69728f4aa3934b2e5a59d479596e2a2075bd445a92c5118622c484485f722061ea43d5932321be52ec7e78ea31c2623041c192f917b65bd45a49289258a42244618edf217222c445a909f116e466451591cb16123bbc8f58ab51e664a748ea954f264e49f45f7947f163e4a4cbb48be317ee33fca458c4521a231bc76d88b71c2623040fd904325353b6ea5a91030f561ea499183db116607743758877047233542fb8cc11db63f3c20691951c825d8c46083c125f64d04a8191a31baa00fc704908725cd5d8e6179703239e5d8c9ae4edb9186230476d95052b854346458909f116e1bac169903b059a43447f85103a512384c97c92c5116a5bd44618c451182522c67f8edf24fa2fbc5ed8ab5169222c4844909f163e4a4c5f18bf71456472c5848eef23d63ccc94e91d52a9e4c9ca3f9769116622dc0ee86eb10ee08e41c190552afa5ba48dc94bb0b7a3e9c63795051d460484b11969b2242428488194d91d7e37644608205274e30bcaca954726b93766a5a8dd906e2542aa82cc45116a4a2493e8bef156a2c7c9498be317ee28ac8e58b091dde47ac799929d23aa553c993947f2ed2230445b91992172384c1c18cd5118622cc660929b296a3764a828c2f2e06473c9ae94f119d9541611c8383116217dca82970d1d524c8a94dcab5163e4a4c94488b3116e077466a88c31456472c58491eb1e664a74aa78e13118208140fd8c2f1d364a6cb81807d19d633b49ae8f7729e32004a784ff18dd608e41c188b10bee12543b082c91fe23e9c75290251bca07ec9ea509f8dd621dca7c948b0b6e415499a87a90f5614fc6fa4edf847223041c188b3117a0f0410282db1dbe540caed909f01aa01cc1468f47229a435c0268dd10586371c71f919b1ea55bd61f088c4a53728ac8e58b091dde47748f58ab51e664a74aa79327147a384c9448cc11cc2477c9e691ed238a3ce48e391c319ee52ac9ec927b2e064a4c94d8b1d2cea5574b7a4db5956a22d451e8db51e8157566cc95d520cd4b16b3788c4a5f3384c46092f9071e037484488b1258a4a2446296d9291608e408788c32472121cb5d8771262222fc3c5865d10ee1bac86a8f5308ca454c21492430cf2103c92a92e9234255f482a870d0baa536ab5dc8b1258a23049448e1325f248e424396d911862314087908926b600d4b5d83e11e4222dc45f96db202148e646283e111714be645888b5083242249628e1325122304462838307c222e497c84870bee48e445b90dd117e3eb470c96330242577cb668fcf2cf23aa46f29431232a4a5c261883b22c5386645a9239117e3eb43c588b10bee121c20c88c3254a19747a98e190cea572434b86991e2a56f47da8fd51f464012a18c8bd040a50c299dc8c105e64cea962c8c52512384c96288c10472399c45f92891166384c96294d127f6230c9ad93671182433475293112e9222c29fdd3fb117d55d64609575277a547a9fdd2c51c264a2445994d126b64d9c4619311211222c443b97492057230406e8ea50b7e53e476d88b7205648ba962c8c511624a2470988b326ce422446092c527f644ec45f90b90dd6311451591cb161247ac55a8f33253a0bcc1f08b492a9e59b445a927d23162fbc11c838307364d547f38c6f0bee106451e90ab198233fca45973d024204741ed83d91ffa55fc45892891c2622cc9b388b521124fec45f88c1291644ec17983e10472))))) (q (q (q (ReplayFast.packedGroup 6 0x9140ee80532aee3ca4aa651efa8de22c496c88b31c263cd446384870bea16bc30797129ddb2f8c8d3969f21265d62b13c8c70b6e42241f096272ad14006463908907c2589cb044dc190aa20546e053c399924f0c8008eed1d82471466b91eeabff03a4b00546f9e6a4b6445f946f11624b86463908907c243d2753cea725c151be45f8f3525b251bc4588ecf918e21742d7908907c2586c767946ca8df22fc96c8f35117622c4a3788c3211257daa37cc6f17b22c7c515946f156e3ccc5848b11164e22dc80b88b52bfe0f845a4946917c6472cb5696a12d3e3cec8e891d5264e53846228e032e7e4f2c8f18f35118e22ec96c8fd92db232fc9e68cff07b622fc45883d92bce4224afb55e799ae42249b892f92c2e28f4af34e0397b22c7c515946f156e3ccc5848b11164e22dc80b95ff07c22d24a348be323965ab4b50969f1e7647448ea932729c2311445f8c6f25b23cd445d90891c064b644588f3528de22d445f8c4514562adc79991cb2d5a2c2458896a12bfe2c7c59388b7202e0f845a4946917b22f8cb4f8f3b23a2475499394e121120e6412291bf18de231c45d902d2b9e30c442d863f21721bac959948b23be335c67f91cd197e4f34b94927b27b252ac8f891c51e72471c8e18cf72a4251dc14d82a705524afc6f155cfa5b222c479a88bf211222ecafb8c6f17b22c7c515946f156e3ccc5848b11164e22dc80b88b52bfe0f845a4946917c6472cb5696a12d3e3cec8e891d5264e5384622970323c646fc1228399205a473465f93cd19fe22c479a92d9117e0f6484483db118e22ec66b8e271872560ca5096171e6e4dc451e4e03917a30bc85c972919fe477c93d93d91d925ac46268c392b06380ca5057299e6a22ec5ec8b1f14562adc7998b0916222c9c45b901707c22d24a348be323965ab4b50969f25b25ca4a508e03918e1bac42d9089163e22c4a0c938b26e23f3c51e8e0321e254d4246906b27e23e74ae755f7918e1e6c43b96e928324e2c41494731f9e3d6428b95f72c35585e6229617117d473696096531d3557fe45f92d91e6a231c45d88b111664dc6a0c938b1f9e46c28c9c0dd23264dc4aff52f9988a22fc6378cff2db232fc713548b918e21dc3cd885b0dd63b8aa37d2d9116222ec79a88c7117e50649c58fcf27fb42241f095faa5874b0c98585691fb1419eb9f8c39188a22fc8448e26a67b4cf4a85509192c643c295fc28d257d4b6646283e11171389e6268fa4add75c0caca96eb2e5a389c96c4fa5a30a43949e693d9295647c47d290909b335cb46cc90672baa0efc9ff953901ae4ff2933cc4d27b24f149334dada7b2499e7649593aab2422480056bd87c223129d4ca2b15964ea4859576b98622f8cb818bf7230a5dacbad4e3199ae330471890b92d795d66aca97589d674f147599592ac8f469cb234e35916222f49f084570ee238d2baec0791d3d38e645a88b10bea22f49f084570ee24d8c430917f263238e4bae519da71650648ce8fad24ce58daaf3ca2b116230e461d8c3122e6579ca508ab71e6d4f8645e877127c13b1e08a8ec7272942ce515965b11625b14a9b8a5314a24ecc27390b2ac5b58b445a5143916601f48a18dad28dd3cd61ee88c4ab2747fcac950e5a1ca3cd28c2cc4523c5580606b9600aba354e48a595d1230953ae44994eaa1db59948765289a512522c4635289a512230497c91cd2db222d28e6d1cd213e400c45851cd87c22312b4ed69d2d954be697c8bdb1456472c5848eef23d64734b4b91d5116e405c58f961919aa230c84f8e132512330446088b1118a33fca45838304725bd406e9239021e121c75e83e1169244e4aa78b11264e2c9ca348be3256a5a7ca70922729ba42241ed88bf188a1e2c37590b9229e477c7a98c6f0e921d149e6960f185e5c0c9ae927b27b252ac8f891c51e72471c8e18cf719d633b4a6a906f20ee0dbcb328e1f09b6551c8ca8bf7294e2fbcb2c8fc4ac1f583c387957ca29f453c9a352b5a13e4ad445856f5a13e22c445a96f5200541a6458876120d24e62abed1a12af941a645888b9090e16fc834916aa39b427cb0c91cd118558664628e13213e4be445882392c3222d4a199002a13f230484f92c505e62312962c8c3117e21dc9448e1325f222cc9629103213e5a249ad86eb118246847eb908921922f6c51591cb16123bbc8f58ab71e664a748ea8b112d424c9c58f8b27116e077462294d11162231467f948b05f60bf486683e1299e5ba482a955d00fa2d2461785bd17de3ddc9498e611f4e5cac5f18c6f17ee4d2c9ae4fd7918622fc32e909f23423f5a9add4d126b62312b44c8c3213e440c96292f91c264a2445896891b7622fc43b86eb118222cc8d091b92112432432e88b703ba5344462948b05f60bf486696e921f2435c03e85bd1eee3e9c7a78eab1b5a20a48cd8e5d28053d3e11c88c101ba3d3c1c795271b7e54e40c28fd1025a08048538dfd2921549e11c88c12a4e3a7c10094911c020f6c1ec836706d623426ddc8bf1186427c8d0865d1fad5a2645994d126b6231284fc8bf2206230494496d9213d5d166cb9744a13f4be45ed8a2b23962c2477791eb213e2adc799929d23aa2c4446188772206384cb0788bd21721bac94488b311624b14a688c2f118242249558a3d118a33fcb448dbb29165bd481596d5072a0e7c5f78b4907b2) (ReplayFast.packedGroup 6 0x57da90bd2d9116e057c0b088c5242e387c9e18fd911624a2446388bb2c724c149c58fab1cce32fc5ec8b491456472c58491eb2d2e553c5f7947f1dde477499390ab2b72506467f8b1f18de52ec844937127fa5bcc55b8c312526565c8334fab916222d420c85f7103214dc7d592c32a223eca9e1c8b11c3e4a249e188bb211257da9e1d2d91c3e4a24a5d88b1278622ec45e941921125bca9e1d2d9116e057c0b088c5242e230c1cc93c3239a32fc70f93c92112335c67f8a2b23962c247778bd9260a2d248ee91eb2d2e553c9939017163e231c6379289297622ec458938b28324dc4afd8a3d156e4a4c5f1969f29c25bcc61897032b0631bc51591cb16123bbc5ec91dd23d65a5caa7932717c65a7ca709703230a4f3446288b707b6405c58f8a2b23962c247778bd923ba4c9c5f1969f29c223141ec8cd7118633fc637928911625c0c97c961721c5560e56595352942560c61c975b1f4a33ac6769681255a47fc1b290b1211d5bce46387710dd6216c31f962521221234b7953c39c3e231494488b511624b64a5d88bb118e4e2c9fe53c9916222cc46388bb1c3e23149b89288a94732fcbac5305a5b2070c70f5091918e424487c4e1facde23129b7d2d326de387c98294a2a5b34b644624dada7b236b476493c9197e4f0ab91cdb9118d3cd68279476a3df0f845a452d991624b648f78f35118e22ec6dc88bea623231c45e93111162115c4308771283216bc2fa865d2e461bac3d58f6b1e9a4c3c991946f1ea236ac347872d1fbd51be4589311249658dab8bc8b50832316462d8fc70ea21d542c784250da645642749716a3df42248f792d91e6a22c445d946f1c26570c45f8e79118e21dc9f388bd0cba23041c28829283216bc17983e128da12347b596210a2e572c70b4e79918e50642d791b72c421ea41f08e78ab97572c3f555c3a3de4b6445d8f3528de384c45f8f7b916250649008f7aa3df22fc45d91ef21562fbc51591cb2b86596c79d91d117b20f845a491dd23b622c496c946f1c263cd446385af28da1234ae28a3d07b20f6c4609537070a230c1798acb2e2a31bca6590bb2eaa3d7c8739569117a30c455b967f0cea4ea473090a1072642b4aa7970f28d24e1caba952d2365532e45d91ef21562fbc51591cb2b86596c79d91d117b20f845a491dd23b622c496c946f1c263cd446385af2b8a28f41ec83db1182230c7f38cd715965c546608c6f1bce553ca3f95b9299622ec8f790ab17de28ac8e595c32cb63cec8e88bd907c22d248ee91db1596379caa7947f2b7222c496c946f1c263cd446385af2b8a28f4460953711863f9c66b9715198231bc9268be32e7e5c3cb648c31230a42e49e691ed19fe471479c91c7238633dca5593d9188a49eaa65c8bd185e1dc4430845721721bacacb94cb1e9247848f98cff279a585cb9291ceaa5b2b7ca96855b2e755c3eb9f8c391c632f645f7947f17c65cfcb6488c111863f9c67f8e30a49b2c7c9d48b27287954de45f88bb23de42ac5f78bd91456472cae1965b1e76474445a90cf15962ad48de9537215a47548ed88b11e6a231c96c946f1c2616bc9268a3d0a6e106446088c31fce335c2fa8cc118de0f848738fdb1692508c45b8b1f2e1e1844b778cff28fe2f8cb9f97692d925d6c61c9173987630c48b984572ebe3aec8d3917f2b1e5c5aae1d2d9117622c4a0c8f35118e51bc70985af117e570c9008f7b25fe043c46083852c654bfe8db96210f520f8473c55c3a8de230446196d928de384c96c8f35118e16bc45888b52b8622c4b8a8f35118e4b6445a853725fe22eca378e13118647bc8c355c39ebe22da7bdc8c70b5e22c42fa88b5083214dc7bd96211f5a1ea47b595c32646112c42c88531bc245c43b69716a097366cba251878b5e22d4926853708320e6c45f85f507c2246c7ed96c30af615e42b49187209613fc7c296372132050475486570d7e466cabb5715916222cca378e1325b217d430784872e2947be844946f11823cd446392d91c2647bcaa683851162582445f56f98a865164b7c88c2a8b30e64b2b56098c12231c2d783e1272a150c2a2960928b246843d48fd32cfd55362d788b11ebe22d28f7c8b125b251bc70988c11e6a22ec45b91ef2a9a1dc492d9089117e231c46080dd070a218417188b7048a16bc2fa86eb27ce586c7fd93f12342230c1cc965707c20f6cac890e12e0e4e549668f1d226e50a41ec934921a640a2aa6d089117e22c479a88c725b251bc70988b723de22f4aa6959111860f842d7946d092212347b591b72c41496e84488b1116a496c9f985f50832492c22b917f2c5e4d8c17188c7117e37b41f0968e9bdb231c43085af1bda4f9cb0d912f27e2468493593ecab2323041c2824505c60f842d785f507320bcc96096571e0643848449707272a3c74a289653022248fc7a395911bc60a948a1554d917e0f8445a88b11e6a4b64a378e132a9a230c4638f7b0a6e16bc84488c726be5b0cb7d554d916222ec79a88c725b251bc70991ef117a0f8467f8c311456472c5a48e431de62f64b56954f264e398445a90030a6e433c20c8ab5163e22dc2d785f5198223046378fe725820f6c45f8f29159646f4b778be32e064224b23c8b1118e400c51e90cf16924d7cb6183d92c8e3decb7d5647a30a4f345ec88bb145622c466b96172c8e5d6a794c8b505c6)) (q (ReplayFast.packedGroup 6 0x231c7ac85af118a3d7c45a88c3289222fc97092229fd7207c7f555f98f6a1ebcafc4ff3918e1bfc3d18ee2a0bf561c82f4ef7916222d42ff88610dd61dc477b8ff31c3e53da902c8c710c216a4902507997de51fc46188c11fce330466b94492eda2f8c8ef8bf7279a47b48e28f39238e470c67b94ab27b249ecb64954720f20d5ca5a576fa3165dba8e7cbef28fe473c95796eea57f07e495f4f5991720f844624e1fa89222c434c945aa0bf4f146d6528da51a596a71bc60f118e4224b66900d1c6d4b6645c85370bee231c87790df2d86124490a5217a0663a7ab2ed3e32cb95db65f7976ca89351241ee88c4a893512490b908925b2070c82f88bf1162387c2fa88bb118e50647ac946b1f5a12349db5449a8920f744625449918622c445d88bf242e422496c81c320be512470f85f52976231c6dc94192af22314767946b2b8a48ac48d83db07b223049f988b3070a5d243b8845727ce0374baa93f102ea058494c915124ae59f40fe82992e4248fc821948f0e561cbca28962324de59ac1968e0d03a2370aba4c8bb2e9242ac5f7921725b2070c5a48bd91456472c70f905f2af222c445f9089118e231448d8ecf1182230ca5d8e672cb63cec8e891dd23b62b2cae28a3d11660f641ed941924564a3c6dc8c6f117a30c49d48e612ce642b48738f5f2a9e595c55b970f072655d48e0567391765d248558bef17b2417cb398a2b23962c7c79e965b1596379c8ea91db1cc2485c70f957911864ea459395bf116222fc4638db918de467282fc8bb25b2387cba49217117e417c753931102c65122753c8c525b251240b1905f1052485c45d88b1283222fc70f85f525b252ec4638ea710ee23040e190891ef6554ca35848d1ed65884b1d9690a0bf512496c8163118a230c45f88b11c3e485c2fa92d91176231ca0c905f116222fc90b97491176231c6dc8c6f118a230ca248e1f0bea42ac5f792d929762f6451591cb270e22d455a962d1c86106429b90cf038642247af8fdb1692400ca118b1f2d5a3bcc78e86112a9e28f48ed918728fe2b2cadc91bd2dde5cfcb8791731c61417e45e905f27c238d43b8845710c2230420a848d2cfa4c6417985431c720374726817522a14e1e90b88bb2e9222c4a0c88bf118e36e463788c51186512470f85f521562fbc96c94bb17b228ac8e581c32112246c7678b4928d6571491588c1091a22cc51e96d9070a4ea4b2d8f3b23a242b48ee954f23b651fcadc93870cea4264ab49241249a3f6cb878f1d1862115c375886101ba4f9c9ef8fb727e2394c7aa817502c2581c88b923f2ca6588c19696512a454e1e45d9749242e4b640e188b1117e231c46188c51c3e3b3ca5d90892b8a506491585f528d64fcc48d83d928924e1c45d974921562fbc90b92d903862d245ec8a2b239622c445f88c71186231470f8ecf11825b64b2d8f3b23a247748ed94bb211257144598a3d275242b4aa7947f2b7250649158f0321622b2c8dd8db918de17d420c8537219e3d7ca1196ef2e1e30c43b884571d764f9c8bf95611f7a3efc3be8e2d283e13947c05387918a23041c288b3118605d40b7817302c2057cb039299270e48fc74d945121b64ae4850832d06560ca46d18ead00f649d48cd90eb1fde42bc05f8ec2a457231c179922b2ac623028cecb49249a5c3aa24d44907ba2312a24c8b7117e22c470f921725b252ec45d88c72892231445888bb116e231cba488bf242e387c8ce88c128323ee43048fb11b7231bc85d8a2b23962c7479e85f521562fbc96c94bb17b2070c84490e71ca25c4c48d8b492b8a5d542a188b5156e123473391dd147a30c47d68f332752476c99a8f3b2d2a4e34730954f2e1d512645e905f0ee2115ca24936329f2218446088c52cfa468498c8e551ca64bd40ba817322a13d6627e8f58a42f22e41f088c4ae935d241ee88c4ae9322ecba48e1f242e22d4b1788b3116217fc20c8ffb26c6492c46296272c5a22dc92d88c09ff722e41f088c4a42f485c1ee88c4a42f5d2445f90b91176387c90b9363116217d496c94bb17b228ac8e588c710c21bac84481c32eaa5bccb0d8ffb169222dc58f88c1198246844618cd72db23f9c4628cff1596596c1c283992b3e5714a358de71de631148628c6f116628f49f9848d2a9e046476382e3264e3c746f68a532d8a2c9ca1e8be32d3e53848ef93cd23da471479c91c7238633dca5593d924f65a7461792c12085589e4639089048a439cb1396f91181485e45c83e111895d26ba488c4ad7b230c66b8fe72eb55d261ee88c71c3e4b64a5d88bb116222fc1f088b90bea4224a35848d09225d244588e1f25b252ec1f088c72112571445983db117217d45a488bf2d7a31bc90b8cc11182091461888bd17b222ec51591cb1fce4b04a2c90e7116e2c7c794921711620f8445c88c7048a2304a2c90e7117a4b6445b92c10732594c8214f29916a2ad47218419219e33fcb568ef31e52553c5659327237a3984b778be32e06591aba4c8c31ed64074ba456bd918e22ec45888bf1b725af445c52179c3e22c490b8ecf117d485e1f088b89c3f387c45f5305945622c44598a3b25fa3cda70fd2891c3e4c1490b88b71dca0f744625217916222ec9828e1f25b2058c6dc88c6a60b4c141ee88c4a60b4c1470f92891162231c90b908921e9485e45d92891c3e22c490b8cd72112) (q (ReplayFast.packedGroup 6 0x49ec9e693d923da52ac67b91c91e72471c67f91c2ae9b3a6cba6826b28e65472752c60f21353e0e8168f82a09b5c8c3c1904d2a923e7476851239eb2183c4588487197e3d7c51591cb161247ac87a9697116e231c45f92891b2e22d48f7954f156e3cccb369017163e2c44593946927ea512411c810f0716403446191bf07b25b5407a83db07324afc85e82db19ae07740e981cf027628eca428e2123225ad4aa192d3006a2f948218e9b1e8e5a7ca708e730b7a448c7af90f5116e512446192bf118e22fc7ac92891b2e22d41c5810f0276464401a90431162121c07a83992cfe15c47529601064e4162752cf5f1456472c58491eb21ea5a5c45b88c7117e3d649448d97116a47bcaa79017163e2adc7998b11164e51a40ee8a3b11625214b5a8be52d3e59b49fa94e12892230c8df92bf0716043c09d9191006a3a6c752924122625b248c28cff05b65b5411c900d090e074c73985bd2086183c71092d32a8603d466b8c4524f647a48f691c51e72471c8e18cf729564f64637945705a6064c83e51239da64fbc89190332eb2043c463900d116e1becb9195492c924ee46c7904f25b55d6663797591d9e216c87992db10ea21c46cf92ee9d9f01c445b88c301ea5744767817925b64eec6ff975caeb3231c3758cff1f5a30c4bac909324862f6a739cea52c3639cc7674d97916e230c07a839928924afc11c88b10bee14dc7848d9726c222c41f09002a6c322cc171805326c240b4abb81450b264cf445991bf21ae44b299ed30b293e5154717904327c64cf26cbc8b1116e14dc78485f701ea0e64a2492bf0472365c6cd804b2436557445883e12005557645982e3205a55dcb118145208655749f18593246a5d3ca834f0983ba3c2445950f59ebe4a247ac88bf118e22c41f090f4a2635bfc9c58bda9b3f216c4588487118651246cf826b042a07fcaa49131299a09646e0863f0ee24304a4f91071d6a203c87650598f164162a2bd449071622dc11c82db11620b4ca2b95491fa2447474f52ef916e3a7ca3b8d8f05520efc9778e9aa23b44746c790b72e213b3e82793dd2ba301c40b095d09ebf231445888bf1eb23d7c7678c6f118640044608fe71982231c45e9089240a30bc2d78cd7289228ac8e583e116925714a978a3d19fe4f9c45a8ab51c8614dcb568ef31dee553c5ed93271cc248349ef967d094e294c79591cea7bf48347af8c2f07c22d2451591cb117e231c84488bd240a4f9c7218ef32d5a553c7ac88b50a6e3bdc5ed93271cc22ad437593df116233fc2d795c5147a22cca24900111820e0c7678c6f11863f9c66091a119ae57c479591cea41b3d7c61783e1169228ac8e588bf118e422445e920527ce390c77996ad2a9e3d6445a85371dee2f6c9938e61241a3c748678ab50dd64f7c4588cff2a5e124424693f30b5e571451e88b31d9e31bc461900111823f9c66091a1163e22dc85c8cd7289242f4171961f1bda2b2c5298f231dd94f9e45f88c71ebe22f48448f5911620f8467f85af2b8a28f45a4900111823b3c63788c31fce33049028b1f27ce30bc66b8a2b23965b64565965b1bce3bccaa78fdb28b62f6c85988c7117e3d7c8448f59117a4f9c7ed945b17b630bc1f08b491456230c458900111825b64b2d92051596379caa791cb1de6462c7308cff0b5e571451e952f1d9e31bc7f38cc119ae5124a1e967d094e294c8dd91cea87b231c84483e1169228ac46188bf1ebe22f43758f5927be22c480088c12db2596c9028acb1bce553c7ed93e728b62f6c61791cb1de6462c7308cff0b5e571451e88b328920e0c7678c6f1fce33048d08cd72be246ec8e750b3956e46f48598b27287a5dbaa2dc8bd10c222c422b86eb2892516c98786910d121cac3978fde9fb70f845a48a2b118622fc4638f5f117a1bac8448f591162400446096d92cb648145658de72a9e472c7798cff2a5e124424693f30b5e571451e88b3289208e47678c6f1fce330458f88b708ae42e461785f519ae51641718fdb188a3c746f68a532d8a2c9ca1e93f51cc2477c9e691ed238a3ce48e391c319ee52ac9ec927b2e062f6ca2d87710d3645ba767c8c70bea16bc99583e11189400646388bd0dd642249ef85af0f4a40044624f5f99fe23147af8b1f116e231c84488b11eb216bc45f8cd71186512451591cb1d9e0b6c1f08239118233045a4959f2b8a3f9c10282f3070631bc4598a3d188a488c45a8ab51c8614dc867920d27aa5ab47798f1d29fa553caf896bd1162230c4638f590b5e22fc4628ecf21120f84a9794491182081417983832b8a22cc7af9223116a483478e959f04724fcc16d88b705c644bc1cc920b222a512445f88c7211233fc4588f59118a3b3c4608cc107c2567c63785af2b8a22cc11c952f27e631145a48a2b2446390c7af88b5219e2ad446192c105e60e6490595650522571c56591bd2dde28f445b8b1f0bea08141c195f1234e472cb56954f17ca5a7c77993f529c214dc16d93d529fa48343088fe719ae496c7f597171862477cb659760a22b4d0488a92fb1b4e097c12d9487269a4822b5ecf2b17de462cb7795ab2eda5af48d38acb230e2f6cbb590b920f157c646093b31f2a57c2911d449116223147ac88bf1d9e488c46156bd91863f9c66b8be52e665b248c296bd279a30e48f68c31238a42e4bb34f619ec21d743ad4f5f9162) (ReplayFast.packedGroup 6 0x1f146189093294544c6a2488c3073243d445b8b1f1b2e2b2cb6c8f8311660b8c7af902d118e22fc7ac928907c228ac55a91bd161222d48678b49297a596c5888b27202e5aa4a418be5239647acb4b96a12d3e22c483a90492a864cac86e93f31dde474c9fa94e119fe4b4c29b96c3257e08e416d8cd7264651cc8989273197e0bcc1e0912f268252749058da704be096c8218e9b1fde482406a939ca01322d429b85bd20121404a879394a1bb3d7c94488b11eb25b6445f88b5118e0f8429b96c321ba51cc67f90f51ebe28ac8e58b0923d65a5c6cb965b16225a8458f8b27116e405cb6c96a929062b2c55a91bd116a433c46388bf1eb24a247c188b307c22d24a5e8be52d3e3bbc8e993f529c222c483a90492a86230c2fb8c4523be14dcb6083d9265631bc81683db147a0e64a2492bf04720b6c66b8bdb2dfe5b2493d93d91b5a3b249e28c4d187230ec618908f10b6585c65f820505e60e0c9a090bf2bf2482c6d3948d222d4cae7af928911623d64b6c907520924b4c45f954321ea28ac8e58b0923d65a5c6cb965b16225a8458f8b27116e405cb54948315962ad48de88b5219e231c7c183e1169252f45f2969f1dde474c9fa94e10a6e5b0c51e85f7092a4cac86e8cff188a477c4588f59092a22fc46386fb14562ad48de88b5219e14dc2fb8f5f25122c2466b949b0efe4baca548fa71f9e4854b278bdb0eb630c489896eb187249ec6268f111d92564c74391fd211e294c84284b10b164c2a824d0f51ebe28ac8e58b0923d65a5c6cb965b16225a8458f8b27116e405cb6c96a929062b2c55a91bd116a433c46388bf1eb24a247c188b307c22d24a5e8be52d3e3bbc8e993f529c214dc45896c305c628f4461944904720b6c66b827100923e548248c451b6a5b24b698c6f230a16f4a398bdb293a423c65f8c3b19fe389a8c2d1850a6e231cb6188b307b617dc86f9707092236bc7f79625018603146188c3921ca313467f8e271b5a32fc9e28fe52e0a5b1ab69cf59116a14dc46388b12d862d248678f5f25122ad487a88b7202e2c7c58488bf19ae28ac37d849528f21dfc97590dd0c22181c5ed949d29523e9c8478cbf0eb630c461d91ff0eba1da487296d321013e0e45896d9116a231c1f09002adb343d445b944911864afc8df96d9205a3e0ab6cc8b321ea3d7c51591cb161247acb4b8d972cb62c44b508eef23a62b2c46388c3117e3d6445b96d9156e46f458f8b2721864fd430788b1090e51241c592bf04720b6c9448cd714763884a2c94ad2a864b4c84d85bf0b7a0f845a48ed32d6a2f94b4f94e126e2183c2438ed3118e16f471092d32a865c8c5ed95492dfe510cb648cbf188a461493d91e923da4d1c6268f11295633dc8e48f39238e33fc8e1537198de4dc48979442a6e332fc9b88f5f25123d6445f88c728e622c29b8cbdb2dfe5b24622918524f64f349ec91ed295633dc8e48f39238e33fc8e1509ba8b23d6430788b1090e426a7c1d23f1f054d1e61c9347186152b67af88c7117e3d644589449071608e494494ad26e216fc2de9472a6e351647ac860f1162121c84d5459917e22c47ac84870c1e388451d90f51ebe28ac8e58b0923d65a5c6cb965b16225a8477791d31596231c46188b72db22adc8de8b1f164e430c9fa944904724a2466b94590a8a33fcb2a8cbf16925ad45f2969f29c24dc4aa192d31c6e3f3c898927321ea3d7c51591cb161247acb4b8d972cb62c44b508acb118e230c45f8f59116e5b6455b91bd163e2c9c8618a3b289259545a496b517ca5a7c77791d327ea5384944854519fe08e4a2c8cbf26e222c4243860f1c42550c9698e371f9e44c4b6491850baa150c66b906921ca47a48f691c51e72471c8e18cf729563c446228c4ca0d330e48348c309c6f43d47af8a2b23962c248f596971b2e596c58896a1118e22fc7ac88b7163e2c9c8618be52d3e3bbc8e993f529c222c4a24838b04724a2466b8e3718625b2c8c28c4524f647a48f691c51e72471c8e18cf729563c446268c39226246c29b8cf5f118e22fc7ac944904720e2c458928926e252b2b6cc8b107c2400a6cbd0f511863d7c9448f59118e365c45a96d928923d7c46388bf1eb24a2487a8d972daa22c446192bf116e22d408791bf1f0622cc243860f1c424b4caa183e11456472c58491eb2d2e47bcaa79017163e2adc7998b11164e51a451d94852d6a2f94b4f966d27ea53841c580f504720b6c66b8ea51eb2150c45f88c70a8a3eb467f85712246183c4588487197e3d7c51591cb161247ac87a9697116e4a246cb88b523de553c55b8f332cda405c58f8b11164e51a49fa94490472043c1c5900d07b25b5446180f507b60e6416d8cd71476521471096b525a62f94b4f94e124c652ec7e791312d924134637975b187230c442d90f325b621d44388e7f1dc2367a931cf5f1456472c58491eb21ea5a5c45b88c7117e3d649448d97116a47bcaa79017163e2adc7998b11164e51a451d88b1290a5ad45f2969f2cda4fd4a70860f0ae2121c93188c32892595411c810f071640348df96d5257e0b6c66b916b1ce638dc2568e9b1862497402892bb2d964904169913118724be2752d1231d4a3b4ca5d85bf0b7a4fbc819810f118e403445b80f50df65c8c8269549085e3f44b518f35296140ce8198c6f2e9a32fc4638ea31f9e44c462296c923be)))) (q (q (ReplayFast.packedGroup 6 0x47ac9f296971dde553c51d88b111664bf49468b112d42474c58f8b27116e405ca0290b9185e335cb2a8b49200651a455b93f5290a3984b5a8be52dfa47847658fa726a24ab46378bdb2dfe30e4622958724cd3b5e45a85f70a6e3b2c3c5858b1f963b5c9858731204d553e7af92891162231c45f8d97117a1bac42d94051eb2553c45a90750bee14dc72587a30f4a4c8c7ae8e9d1f9e41ac9be90f10e623a8496587ad2815392e6cb8c2f1ebe28ac58488c7251222f442d88bf1eb21bac9f2954f1c862c4445888b50a6e50142fb8e4b17b62c7c59388c5116e405c46190ef25b652eca12947f1872494445a88c5117a3d7c5848f59145649f4b5494af17c65bfca5083e1169149465f78fd924a241741f09547169254faa3fc8b11b2e22f446388bf0dd63d647af928910b643bc2de85bf1f4e31bc46194bb27ca22dc96d9425185e28ac8e58b0923d65a5c777954f1c862c44b5091d3116a14dca0285f71c962f6c9938e6119fe42e466b947f1162365c45e88c7117e1bac7ac85bd0b7e3e9c6378c2f1ebe28ac8e58b0923d64a2442d93e52d2e3bbcaa78e4316225a848e988b50a6e50142fb8e4b17b64c9c7308cff118a22dc80b8b1f217249f4a57970323c2561c9ec8ec92d623114626547f97de3f64a3f9251188a417462691df2b2a417a7aec8b5117a4764206858b1eba38ec965554f9ebe28ac8e58b0923d6231c9448d97117a216c45f8f590dd64f94b4b8eef11865124b2a8b492a9e474c462838b047222dc80b8b1f185e22c47a591a10f461e94ab693232cb63f64588900d164e151ca3493f51cc242946cb8c2f1ebe28ac8e58b0923d6231c94488bd10b622fc7ac86eb27ca5a5c46194492caa2d24aa78eef23a622dc80b8b1f118a08e47a591a12ada596c5888b2728d24fd4730838b1fb20f64806854707322b2c3d287a307b622c4a0285bf1f9e3e9ca39842b18de2f6c5f1970323ce30e4b7f94a12b4a28f4a9a94ed2706294c52893b3210a3e5435a80cb01923abc2c58e9f292e0854860912aa14b43c48528df5147a54d4a508be52dfa5a9ca0c96f2ad4f2f6cb7f8c3923ce31bc3b08fa72d4e4bb43988f00a3cf22f485c91e119fe561c9ec91e72d6231146264f4b9ebe28ac8e58b0923d6231c9448d97117a216c45f8f590dd64f94b4b88c3289259545a4954f118a22dc80b8b1f1162501461790ef21e64b6ca5d85bd0b7e21d443894251f4e4d445ed8f4b159652bc5f1970321ea30e4b7f94a12b4a28f4a768f95276156965a48a2b1162400c8da8ab723e646f4a5e53b19fb24a245848a2b116254d4a7693b127664214ad28e9f100a1424408912f20c143d645f8d97117a42e46178f5f1456472c58491eb118e4a2442d8f590dd64f94b4b8eef2caa2d24aa791d317b64c9c73091e118de33fcac393d923ce5ac46228c4c9e97231411c80f503ba53447a596f69b2f2314a248f5f118608e46cb8fd921ea22dc7d288b52b5640b4a3a55ab9ebe28ac8e58b0923d643d4b4b9449117e3d649448d971fb23e9445a83e11692553c5f788b7202e2c7c55b8f3316222c9ca3495ab2cda462cbb688c3237e043c95583d907165b5407a839b04720b6c66b88c7116222cca4284870c1e1e2c8da94bd1c423f2c9798be52e663e7423296c91da23d1ca9e807102c23ae48c99053197e557c46190f5116e3d7c6cb8fd91f4a22d4a2496d5118e22fc7ac928907c246fc45988b1090e1e2c7e5846505b608e41cd838b021e3b44a9e8161232632fc7ce80f520a601c47a38eb91692405c58f8b0914562adc7998b11164e51a49559485297a2f948e591eb2d2e553c5f795ab2e665b243078e21236a4bcc982966d23165db41ec8cd72cfe15142a18cff28e63eb41ed82d317b631bcbad97711876216ca8a96672e5a575484a555fa14a557c2de947317b633fc1ed82d31b3231bc8fd553d84725bda768c8b311621e2c7e584651f3a121c45a88b701ea51247518035232204ec76888b30f163f2c7ce953d27e21194b3f8543248251cc7d68657216a43249454ed1a14a52ec2de8ed128e642d27d2d0f5116e3d7c6cb8fd9289208e416d92891eb2230c46388b10bee14dc7d2902d07c251d4a4d95c71d5207e41bb93d5261615a42b18ed320164c8aa4dc8b1118e22fc6cb8f5f1fb23d6429b83e1293631bc51591cb161247ac87a96971692553c5f78b1f2006512446182391f4a22dc81692890bee51d455a92932b563bbc8e9918b2eda41d451e8c4507b63c2407a90170736335cb9e902d01ea0e6ca24823905b622c46cd80472c465d140a293e30b265d3c9858ee908323e7c9178dbcae7b5cf465f954325a6477caec93e32e9e448494283d907024f348f692df19ee52ac9ec927b2e6a4f2c61897330dd6216ca5092d91e6e52ec858951f078e407aa4dd49b28f25a342bd85791f75576602695d928a951d6a6896f6abb35764a3a522f83f248ba7d2c8b1118e22cc1f09002aee32fbc6188c392ee23e949b791fe9b2f512411c8a2b23963d7c5848eef23d64a247ac88bf19ae231c45890bd21ea22dc58f9697202e365c565965b16222c9cb5091d32db222d455a90752d52433c8de948327ea3e0c45982e307c22d24a5e8be52d3e5384824954325a64cac63790dd27e612449cb8cff226222d429b88c72d86485470d85bd201257ec885962517b6) (ReplayFast.packedGroup 6 0x5432a8ccf5911625ce49448a5314a24e4c916851b201f56c47ac92891b7222fc7b2900ea5fb56c4aa78b09118a28ac45892fd25e22adc1f09002a60f00d4a245391a72208c498354b7988a52da8fed1c723fa5464ae94f61961222dc58f90171ec152dea5b974b24f555aeab58eb2ab630f744624f8fa36e3e3c99185752b61477e45f8c4523bd449e45a80d7224d47b665f93d923d23b0666a88c3118232fc76091ec9d673134759558dab1a57928efd1df2b7242e4b8452c7acde31ba730cc31188a39827b0d26d1ec137ee45d88bd03fe37eca8e4f61a8d23d845a45663a21a47643e39662ad57144c3f996ab258d47ae9448f5923d6422482051eda3da3a648e3548ba3d6231445d948b117a0b6c7518e1504723a4c7ba88b129923d1c2a2849d117608e416d83e126c93d1e7a38ed5197e5274a18820504b6581474d4ed597b6553c5848acb1daa3c6c4148e931e3e5a5c8ea8e151eea405c58f8a2b2cb649b4adf932729924e9445885450852183c2c0956f0a263af424e8c45117e3a5c637948b117a30c47518f4707c22d247d994691cd617f46e297032b724f34a558fc70b3a5792a55d54f161228acb2d926d28d25324af98c6f117608e416d8bdb24f64f649bb91c72ba652ac6ca8cd5278a4afc6268de32cc25c6a9b2d54f02be183c7d9900327de4d9445a93ff034e5922749c3e111713a5e7f088be9d2b3a5474b8e92a6fb494c246937d118d471e8e38fc923895926aa79648ac23584494455b7917256dc46354b7a96e22fa772cee52c893bae775901ca3d70f74462548ba91622e41f088c4a91723141ee948a9e73522c7ac51c7a38e3ce28e5d54f161228ac8e591eaabe73d647609288a38f3f248e34f759eea231aa75d4eb118d44e689c88c6a54b4a94463538ba716231a93bd277118d46de8db88c6ab935724463542da85a231a8bdd17b118d484690888c6a19343244635353a6a6231a75ecebd118d3f867f088c6a32f465c46354d9a9b2231aa86d50d118d3dce7b988c6a007400c4634fad9f5a231a7d7cfaf118d3ece7d988c6a2831bfc4634eeb8f52231a929c701118d593e2df88c69b731e6c463522990aa231a87cc893118d51de4a688c69dcb1eac46355a18b7a231aa45c8bf29164a227e4c3dd11893dd67ba88b71f9256829bec5bf26f953ae43b882729d55516aa288ba9f9f3f3c46355b78b7a56dab06c8c7112e5834463566fa5123d641ee88c70f3622fc43b86fb2cde3b8c827948b117a553ca2394bb1dca22dca3b944905b6225c87c964511621254914810f071608e47f08db929523f3cb278ea924a63bac8a0803505a257cc81d88b1289222f416d9141293e3bacaf98e9f1bb63abcb01503b9d3e22cc07481dd20765852914d22907ba231ca72954f1fb2512445f8f5925120f74a4588bd2a264afc77288b7237e511ca5d88c710ee1bec3cd889721e6413c16d838b04724084aa48fd12a7201c491f8e9b006a534caa78fd9116622c445f87831eb222ec1c5823907c222e47e58f7508ca56b413982c9222148a61f088b8aa2722fc94483dd1dca22dc7ac948b117a553ca2394bb118e21dc37d879b112e43cc827947710aa512416d85bf0b7a22c424a95131fb20e2c11c92291c2a4d6432d90212a925924b7391791fa25222914c8bf25120f747ac9447118e3f847e75489a7de54e4a448fff24523d8a8c4c84f118d452637d88c6ac1b1becb064ec5917a22fca2481ff1d8a45228a5c8bd00e60b0c8a554c9aa9e3f62a72c8b11b7222fa87cc8c70e0e16fc87c5595ab2a5394a649188a303208c4089180ad332c24b4c91eb24be4a7456588b5156a433cacc9700a5134a24aa7c8b12a9e22fc4628f59289251ac46388772bfa3884460838321120f8445c848d092216bc7b5962121fa42747cf8e16abfb23141f08f59117e51ac46388b12a9e22e424684911ed642248db96209c4323147108f59117e51ac46388772bfa2312710c3e1117151ae1ee88c4aa9f2314aa783e11171553eaa788c7116217d4462908907c251aaaa7c3dd118946be45f88b11166121c8d75611917e58447ac52e3a5c65324aca5513912a544a759ceb3117d3ce68448f38a3c722fc3be8dce9ec30f8446255ad8f0610b4414865d29521b2ab2ec8c504620e64b2e55afabfe3a7a866c205219a56baaacd559118232fc76095ac9d3352acae954b7a4f6439485c94b6aa271e04a894e75a50e39d28c4d18925615c6eb6e971a9eb33d641ee88c4ad4b54c48c4971aa96f30c4a9855459fa25514a5b5701ae025a92749ce931d323d82ae9ccf72ba55a7e5f2969ea38b33fc8e255b9ab72478a730ce6123c5477eadc91deaad755ac61d55d1aba222f2981c1ff26054a9695288beadd35ba446356b7851e5ada908d08924213d668448f58ac7b231c427887121e55d3eba7963c9eb322fc4588f592a9e22cc243860f1c42231c6cb88bd0dd63d7c944885b1dae1e8c7ae8f5f2512231c76b87a50f464684a2488c50472365c45e885b117e3d64375954f116222cc243860f280a230cb2a956d1f0e3f642df8fcf24825a1c21393f7208a396425786b5249d3d7645a85f70a6e3d74b344ed79ebe231c9448d97117a216c45f8f590dd6553c45888b3090e183ca0290f31dae3d644638f5f2512365c45e885b117e1bac87785bf0b7a33fc51591cb1612)) (q (ReplayFast.packedGroup 6 0x36e432e917923d622f4aca944728ee5adc3de87b7245247dc90087ef10525aac45888b520ea14dc74294ff1dd1565646283e11171511eaa78b0923963c9c7ac88bf0cba4a24a1c9697116e405c97895bf23a656049fa91eb1b72511c63795951cc23b047b495951eb222fc32e9289287222dc80b94b72b6256549448f59117e3d94414917b11625aac8428db90cba45e43fa9439163e22dc7c78a3d2a9e2c2451594ed1e6e2ad4aff96292af556c6a508dc0a96f4a247ac88bf0cba50e445b8b1f1eca20a48bd88b12d564214ac0954f202e4bc48e596972b7e47ac61888c51f1e28f45848db914565a94a5b95b12e0552dea5b88be9d834f647648ec12112586a7b4c8c507c22d226e0cf59117e19749449439116e3d94414917b11625aacac08db922f21fb48db96dd17b637049c596372dd24df487c8f691d4231147ff8415084a563493d5595a5123d6445f865d287222dc58f8f65105245ec45896ab210a5604aa7901725e2472cb4b95bf23d630c44628f8f147a2c246dc8a2b2b2a5c0cb4f95b187c22f6c5a4938b294253b479b95b1156d5a96b52969f25c64392ac0d01725e22314a3483e11691433646290cd289155b67c788b3118a55b4a244fb3917217dc29b8fb2a37b3e3c51e954f16124a247ac8a2b116246f4ac094bd14a62944b9c851b27263cca760cf59251236e445f8f6522f21efc7604f8f917e3e3c45c860f1162121c7ac8f65251220a4b55922d22f64114b2f84651f3a46d46dc96111d563b2c8f9865d22ea3afca6c91b7287e51244629003116a0e2c963954f1612472c7938f672d2e4bc445b90172b7e474c5a4946927ea3ce461888bd156e4e4451582db205a54c445f8f591eca4a2441496ab116248b48bd90451f1e22e48da8db92c22536432e9175085a53ac30784870a8a5064204948b1f66158cab986dd22b154c67d68e9d1dc63aa49c587bf247e2f6c65f97031cc24f3476093d921ca54c4b8d92b1297a2fbc8de954929a62b2c0ee9614a45b3e3c45c8f39117a22c480188b527223d9c45b8f59289248b48d78eb11d465064a45902d2ded3ac645f8f8f1172183c4588487245a136cb2f8465235e3d9c45b9003116a23148df91b51eb220a4216878b0cba3ce445e939128923ac48d788bf1eb23d9494488292d563ce445e88c51ed21b8c71e9379260e3a6c74e924126393ac63608eb111623e3c45c8487211256da758ce9d1d3655b608c94d29d373aa48168e9aa45b22fc7ac8f65251220a4b558f8f117222c48da865d1b7248b475087eb0a2e55b4a648eb10d5a3da473d95c929164a92758c8c52ada53241cc8f59117e19747b28829251236e47c788b9116246d491687eb0a2e3afcb558ea11d621e2ca249003116a0e2c79c88bd27223d9c45b948127ba3eb479795bb06764224b7490c92132425416d83d907b65512797cf8f117255b47ac8829117e1974a4093dd29923d949448db9116246d491687eb0a2e3ce445e9003116a23147978e6d271658d2736cf8f1172183c7ac88292ada10b42c088b1090e3ecc45f865d1eca4a246dc91b5245a1fac28b948129925aac7509449118a400c45a838b29d63ce47b388b71f5a3b8c8c48f2f1d5239b48bb874f2cca1684827923f2cba4c1c8c853dd9eb219e4a45504fa89222f416d904f2a9e4a249ee95d09e5f4a947ac556d9eb222fc32e8f6510524a246dc8f8f117222c48da922d0fd63afcb558ea11d621e2c80188b50c1e4e447b388b7118a5124b6a856f1fa2512445c8f59116255b4844833b272a52ec84a4f8f87c223129cfc8bf22923d647b2939f1d0156c6ad88f8ea6fb56c49be4f65ab623d9279cd5b11e715836ad8960cab6f56c4adb54ebab6253aaaacd5b12ab158f6ad8963c9fe756c47f94dc1ab6237044635091ab624242b74d5b12dd14a96ad892a4adcf56c4b73538bab624e2ab67d5b12d9d50e6ad89439118d49dead89276a36f56c48db55c9ab625722a16d5b12859511ead894469dcb56c4772517bab6245ea908d5b124214326ad890c8a6a756c49a94fe1ab623f82775d5b11dd5586ead8961a9dc756c4771539fab624e7c4635197ab62465aa6cd5b129b147dead891f6a00756c48014fadab623eb27e7d5b11f9d3ecead88fb2a28356c48a05149ab624522778d5b11de1593ead8964ea31356c48c44db9ab6236e2914d5b1245143e6ad890f8a8ef56c4a3b55a1ab6256829c8c8c5117e3d649c894489ecf56c445f84691eb24a246dc8f65118a512445891eb0cba1e2c45e8f6705b63cbc95b8faf1ee6494c74f88b91de2182c84492112e265a14b6696d122963b148934e9f87c22312797c8c51162121c7975127a7de5b548938e9e9e6748b480752f1a11256c49788a3d2a9e2c244628f33156e44e4ad88a3d118a22c458f83e12d0944e689c926c9e67553c5848a2b1e664a34936513987c244e2978d54f16124a247ac8a2b11624bc45298a512e724e4c9168e432b623d6445892f12e724a2452992fd14a24e4c91690892a9e2c246dc88bf1eca4a34936925f0cba45e48209519116d390e721926d163e146c8075041ab62512445994d1251222fc7ac9041117a231411c902d2ded4a36ad88f59251236e445f8f65118a22c458f83e111723bc4b7496cf2ad14bc6ad890892a9e2c244628a2b11624bc49468ab724da2c7c1f088b90bee) (q (ReplayFast.packedGroup 6 0x22fc7b288c511625ba49008f39229259bc24a960d1dca3f84a54963d116a48a48cb8e950bee14dc3e18fe92cc53ce679c88bd1f1e22cc77888b7205a51248f588c51eb222fc7b2928907c257cc75491411fe63baca648f392a9e2c248e58f271de25a5c45b901725e256fc8e988c5289208e48fb8f8f116622f416d83e1169251a49fa8c31117e4a249c58bdb2e0639847ac8f651fe645047548c6f10525aac32e91eb1b7222c41718de323ca46fc45a8ab520ea433c2fb85371f663f1c6228e8524f61fac9ec85750aba3b24565930b1e22527c9a08cbea993532407a919b29a24f8c919519ba99222fc7ac8f65251220a4b55865d23ee512479c88bd05b6231411c8db9116222d483a85f70a6e3a143f585750aee3ecc8f2919b0d824a1c74055f3aa9e2c248e58f271de25a5c45b901725e256fc8e988c5289208e48fb8f8f11663ce445e82db07c22d24a3493f518de3d649448db9117e3d94b748b1f10525aac61891eb147a57cc51588b12482586ca5d95a11f9e4c8cb1b8bdb2e06398495f88c51e7222f47c788b31de222dc81691eb1d464f8c1ec83e107b647dca2482db047203d48ec838b1bf655149198f7f1fe9476694488b1116a17dc7d9856923b14afe56594c9257e378c8df88b5156a41d486785f71f6646f47e391d92e365b74b52855d27b231148078ec9189a1fc49e290851e4a423c8fe561b9eb24a246dc88bf1eca5ba492088c5289208e47c788b31e7222f41f092011de222dc41496ab0cba47ac458961b272a48a478e86072422466c17194c901ea15d42b48579201e502436087f50f6e1ef47c9906d0dbe3ba4756951d209656ba908c8c5289208e48fb8f8f11663ce445e82db1eb24a246dc88bf1eca48441f096e91de222dc81691eb1162479416a90df1f86027c9f788b527c60e2c8df90d726064afc0fc94c928be5b5490b4ef1918a3d649448db9117e3d944588ef121120f84b7496cf2ad147de8448f59117e19747b28829251236e48fb8f39117a3b8cae394c9247e22c483a88b50a6e17dc74287eb24524624848920124ee3fa42ae855f0efa373c94390c6a4ef49dc7ac88bf0cba3d9441492891b7247dc79c88bd1dc6571ca64923f116241d445a85370bee3a143f596ab24524624462964f2dd212349be90f907c239bc75086070aba478c8c088d2a4ef3d644148f39117a571ca64923f116a4a2493b88bf1eca5aac45890751f8e30c4622954f1612472c7938a2b2cb64a747c78a3d2d32474c5658ab50cba36e48fb8ee30a6e17dc74287eb0a363d849fa8f71219e23148ec930b1d3a527c20c934117b632fcb81927b23d23c447ab86bd0d6e39d4ae44f7f9f1e22cc7ac83411efd3c4645f8f591eca4a2441496ab1f8e311479c8c312be617642b98b49237a5c6c6268f1126ee471cae98d95278a31bc3bf939f2ea5460636c9180a47f0a3414891eb118a512491f956d2cb9571e79c88bd052247ac462944904723e3c45995c729a25bdaae3c8c51e7222f4148828d2b8e47ac1cd8f59105222fc32e92891b723d948fb8ee3289208e47c788b3116222d483a85f70a6e3a143f5851b0ac622dc985949f2d3638bc9f1974f28253a1645a88bf1eb23d9494488292d56197491491890f6e1ef47429501221947ae978954f1612472c7938f59251236e445f8f65116247ac32e91b7105250e445e8c3122f25aac45b96970fea405cadf91d32b024fd4aca944728ee593cb738c6f26a65adca7f8c450f7e3da4aff96291ee247b493d97031d7e2f6a7b4cf59117e3d949448db90cba45e48f588bd287222dcaca944728ee4d4cb5b87bf2dce31bc7b4954f1612472c7939697202e4bc4adf91d3163e20a48bd88b12d564214ac093f518623e3c51e944914565324a7690bd29425a7c97191df23da3704b524ebfa71658da9a9d6e718de22fc8f588bd1eb219749449439116e5654a23964f28ee52ec7b4954f1612472c7939697202e4bc4adf91d3163e3d94414917b11625aac842958127ea3e3c459902d1b7245e43fa944905b64d4c75f8c31236e33544628239147a28aca1691411f5a4904b1b8ea317b65c0c7308f371e3a15d42e9855d15965324a768adf23b258d4a5090cd1bf63f44a8596dd197e311406b903522525a949e6812727b22adcab595589e6f22fc8f5954f1612472c7938f590cba4a24a1c9697116e405c97895bf23a62c7c7b2882922f622c4b5590852b024fd461888bd2b2a46dca23964f285a4504b1b8bdb2e0639847d68ea326462314b738f8f11660f846378f69205a36e48bc87f5147a28ac7d988b5156e433479b94a121ca47b2ab5d08f2ad54396b6e96a4a85b2314b738f8f117e47ac1f08c6f1eb219749449439116e5654a23964f1ed2553c58491cb1e4e5a5c80b92f12b7e474c58f8f65105245ec45896ab210a56049fa8db922f230c49a991b7147a28ac77187bf285a3d6445f8f65251236e432e917923d650e445b95951dc61efcb738f8f18de3da4aa78b0923963c9cb4b901725e256fc8e98b1f105245ec45896ab210a56049fa87f5186228f4515938b17b65c0c73091ed21ca5c6ca5094ed1e6e2ad4aff9629188a49eaa16d3232c6e2f6cb818e6123da4394b8d94a129da3cdc2ba8fb3156d5b9e45f8f590cba4a24aca94472c9e20a46dc8f6522923f84b73942ca9ff4a247ac88bf1eca) (ReplayFast.packedGroup 0 0x118a42241f088b8a11342247ac92891b72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000008000000080000000000008000000084000000020000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000008000000080000000000008000000084000000020000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000008000000080000000000008000000084000000020000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 86, 91, 123, 175, 207, 234] 0x40000008000000080000000000008000000084000000020000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
