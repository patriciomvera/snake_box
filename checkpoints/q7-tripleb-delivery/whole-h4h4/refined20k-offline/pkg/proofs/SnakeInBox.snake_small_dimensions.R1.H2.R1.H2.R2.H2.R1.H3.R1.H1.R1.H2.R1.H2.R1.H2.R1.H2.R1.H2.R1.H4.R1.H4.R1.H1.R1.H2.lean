import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x610a212422843084)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xff5f73ec)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xcb58f240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13365f4bc)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63cc5d8b3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11562326a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe45c1380)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x148e8a512)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xde19c17827)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x10ae0e264)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12581a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13de74282)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbc5712e0)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13a8c4)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf1ddc256)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1498e2)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 14 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xda1341680d)) (.fork (leaf 0x18628c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1318b2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd2d9e33a)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13866927e)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xb355f2bc)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11c63126e)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea5cd252)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14fe9828c)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x20238440861)) (.fork (leaf 0x1a224447889) (leaf 0x2bf))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdfdb824c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x142e7e4fa)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc3d802fe)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12be50278)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12e82c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1616bb296)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3b83f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1025fd3f8)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcf597242)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13f8ce)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c728e3)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11862926c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xe75c7250)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14c691520)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2444788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10d613424)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdcdb2362)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xc05792f0)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13b8c6)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf5de4258)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x15deb4566)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 12 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13623445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1328b4)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd65a5348)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e4da)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11b806)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc214427811) (leaf 0x139842)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee5d5254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x10c16f) (leaf 0x1546a128e)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3344e88d)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1358ba)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe25bd24e)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x145e84506)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc758730c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12fe5827a)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xfcdf225c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x164ec2582)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x104a07) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x130830)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcd593242)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1346614c0)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee39c6b8c7)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x116e2626c)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe65c5250)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x149e8c516)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x720dc1a833)) (.fork (leaf 0x19a2b44e88d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdbdb035e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13f677282)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11d80a)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x125e44274)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf3de0258)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15b6af292)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x106605262)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd4da2246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x10aa13) (leaf 0x139e6c280)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xb5563234)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e635270)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12a8a4)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1478de)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023e440879)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x11161b268)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe0dba24c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x144e82502)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11f88e)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12de54278)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1626bd578)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 10 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19222424809)) (.fork (leaf 0x14622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1035ff3fc)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd159b244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13766727e)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb155b2b4)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11a62d26e)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x129822)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14d693524)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xee19c2b847)) (.fork (leaf 0x13e23c4580f) (leaf 0x2b7))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10e615428)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12689c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x141e7c4f6)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11e88c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x129e4c276)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xf7de825a)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x15eeb656a)) (leaf 0x2023f47d8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2444688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x109e0c264)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xd85a9248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13be704de)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb956b236)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12263d272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12b8a6)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x156ea6290)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x14227c4e89b)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11462126a)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe35bf37c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1448d8)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x120890)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13e84c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfe5f525e)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x165ec4586)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x640a813024043084)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xffdf83ee)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x121812)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x133e604be)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3946a8c5)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13683c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1288a0)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14968b514)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2744888d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x133836)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xdb5af24a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x13e675282)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbd5732e4)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x125643274)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12c828)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15a6ad292)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x7a0d40e815)) (.fork (leaf 0x15224444809) (leaf 0x152874))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x105e04262)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x123896)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x140850)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb4561234)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1388c0)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeb5cf252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x150e9a28c)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xf61cc35863)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xe05b924c)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x144681286)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc4d82302)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12ce52278)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfadee25c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x161ebc576)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 1 2 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1322240c809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150870))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x102dfe3fa)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x136e6627e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac738e3)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13783e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xe7dc8250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14ce92522)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4888f) (leaf 0x2b3))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10de14426)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdd5b3364)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14167b4f4)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc157b2f4)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x128e4a276)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x15e6b5568)) (leaf 0x1f63ac6d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10960b264)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x124898)) (leaf 0x1ca29451825)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f4dc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb8569236)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x12163b272)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xeedd63aa)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1488e0)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3544e895)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xda17426845) (leaf 0x113e2026a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe2dbe37a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x146685508)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc8589310)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x130e5a27a)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12f82e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1656c3584)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12620c09803)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x101dfc260)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xce595242)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e624c2)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11762744c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe6dc6250)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x14be9028a)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744680d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ce12422)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdc5b1360)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x142854)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbf57723a)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x126e46274)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf4de2258)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x15d6b3294)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1922a444809) (leaf 0x153876))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x107607262)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd5da4246)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13a66d4d8)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb6565234)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f637270)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xed5d3254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10116f) (leaf 0x15369f28e)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023fc4087f)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x111e1c268)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12781e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x145683504)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc6d8623e)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13d8ca)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14c8e8)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xba1340e80d)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10613f) (leaf 0x103e003fe)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd1d9c336)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x137e6827e)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb255d2b8)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11b62f26e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe95cb252)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1468dc)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c2884f)) (.fork (leaf 0x14224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1348b8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdf5b724c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14267d4f8)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13c848)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf8dea25a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14b8e6)) (leaf 0x2023f460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 23 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15a29416825)) (.fork (leaf 0x15a2744688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10a60d264)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xd95ab248)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1418d2)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba56d236)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf0dda256)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x157ea8290)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da394568a5)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x114e2226a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe3dc037e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x148689510)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xca58d240)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x132e5e27c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xfedf63ea)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x168eca29a)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 14 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2402803004003004)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xffdf825e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcbd9031e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x133e6027c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da394668c5)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x115623444)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x128820)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x14968b288)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2744888d) (leaf 0x15687c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ae0e41a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12589a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13de744e6)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbcd722e2)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124e42274)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf25dd256)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x159eac292)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xde13c1780f)) (.fork (leaf 0x13224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x105603262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x123816)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1386694d0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x11a804)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x138840)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xeadce252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x15069928c)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xee1cc33863)) (.fork (leaf 0x14224446889) (leaf 0x63e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdfdb836e)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1438d6)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc4581300)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12c651278)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12e8ac)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x161ebc296)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3783f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x102dfe260)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x122814)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13666527e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3ac728e3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x118e2a26c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe75c738c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14ce9228a)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1722dc1c837)) (.fork (leaf 0x19e2444788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10de14266)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdd5b324a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14167b284)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc0d7a2f2)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128649276)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12d82a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x15e6b5294)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15623445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x108e0a264)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b66f280)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb7d68236)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1398c2)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee5d53a8)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x148860)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be33c4f88f)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11361f26a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe2dbe24e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x146685286)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc7d8830e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13065927a)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xfcdf23e2)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3298)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 21 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11620c05803)) (.fork (leaf 0x1021f43a86d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1308b0)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcdd94242)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134e6227c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63ac6d8cb)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11762726c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe65c5388)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x10216d) (leaf 0x14585a)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15a2744680d) (leaf 0x15787e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10ce12266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdc5b124a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13f6774ec)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11d88a)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x126645274)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xf45e1258)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14a864)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 40 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xee15c1b817)) (.fork (leaf 0x19226444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x106e06262)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd55a3246)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13a66d280)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xb5d64234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x11ee36270)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xecdd2254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x152e9e28e)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023f44087d)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x10914b) (leaf 0x11161b434)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xe0dba372)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x145683286)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc658523e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13d84a)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xfbdf025c)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14c868)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(bitC h 36 0 4 (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x103e00260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd1d9c244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1376674cc)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb1d5c2b6)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11ae2e26e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1298a2)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14685c)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xa213c2684b)) (.fork (leaf 0x19e27c4780f) (leaf 0x2b9))) (.fork (.fork (leaf 0xb613425843) (leaf 0x134838)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdedb624c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14267d284)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12a64d276)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf85e925a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14b866)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x7a0d416825)) (.fork (leaf 0x19a2444688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x109e0c416)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd8daa248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x141852)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb9d6c236)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf05d9256)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f636c5d89b)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x114621440)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xe3dc024e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x148689288)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc9d8c240)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13e8cc)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xfedf625e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14d86a)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 43 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x102a03) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1005f93f0)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x121892)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13466127c)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c678c7)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1368bc)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe5dc4250)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x149e8c288)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1622b41882d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1338b6)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdbdb024a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13ee76282)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xbdd742e6)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x125643484)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12c8a8)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15aeae292)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x13a2540e815)) (.fork (leaf 0x19224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x105e04406)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd45a1246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1408d0)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb4d62234)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11de34270)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12a824)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x14785e)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x2023c440871)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe05b9370)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x144e82286)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x11f80e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12d653278)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfb5ef25c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1626bd296)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15222414809)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1035ff260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd0d9a244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x136e664ca)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb0d5a2b2)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1378be)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xe7dc838e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14d69328a)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbe15c27847)) (.fork (leaf 0x19e27c4788b) (leaf 0x2b5))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10e615266)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12681c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x141e7c284)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11e80c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12964b276)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xf75e725a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x15eeb6294)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 38 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1422741081d)) (.fork (leaf 0x13a2444688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10960b414)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd7da8248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13be70280)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb8d6a236)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12b826)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1566a5290)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2dc4f897)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x113e2043e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe35bf24e)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x144858)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x120810)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13165b27a)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12f8ae)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x165ec4298)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1025fd260)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xced96242)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13f84e)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63cc6d8d3)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x117e2826c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe6dc638a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14c69128a)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44680d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10d613266)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdcdb224a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1428d4)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbfd782ee)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13b846)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf55e3258)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x15deb4294)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10760740c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xb6d66234)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11fe38270)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10a16f) (leaf 0x153ea028e)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2b44e88d)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xda14426845) (leaf 0x111e1c436)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12789e)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x145e84286)) (leaf 0x1da3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc758723e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f65727a)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfc5f13e0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2298)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13a2340e80d)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10b13f) (leaf 0x131832)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd259d338)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x137e684ce)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb2d5e2ba)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11be3026e)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe9dcc252)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14f69728c)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdf5b736c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x142e7e284)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13c8c8)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf95eb25a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x160eba296)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x7e0dc17827)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10a60d418)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xd9dac248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13d673282)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbbd702de)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a844)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf15db256)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x149862)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee39c5b8a7)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114e22442)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x148e8a288)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xcad8e240)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13365f27c)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xff5f725e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x168eca592)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38360a487ec9c1717642f088089c13198444386649c0f19bc3348d469c0b1fd431b87990cbd380e26f87e69c030f7c1df4dfb8d8e37ea6ffc6f70de220226fecd310d6e37ee3658d469bf3138c3f34df784ba35026fac7b30f4e0f1a6f9c3e1077d37c62fe87590e6537be346868f1a8537b61df8deb859a0b2c6a04de98cc61fd2698c7f70d6634c435b4de785420a9c6a24de598a6318a6cecd9d1579378e6ce8aba9bc3367455c4ddf9b3a2ada6eecd9d156935a66b489d09bb735a44e74dd99ad227326ebcd69139537566b489c89acb35944e14dd39aca27026e8cd65137d373e6b289bc9b9b35944dd4d6b9ad626926e5cd6b134537266b589a09b8f35ac4cf4dc59ad626726e1cd8b132937066b9893c9b7f35cc49d4dbd9ae624e26ddcd73126d36e66bf891a9af335e44854db79af224226bdcd7b11f935be6bd88fa9b0b23b46c28d6f11bd36d66c288da9b671f8c03c4db18fbe01926d7c7e3009136b630087f89b570c8405c4da9859235026d3c50b0a1a20226d2c7f90bf61d6439a4da3817a1fa26d0cacf15a2367e30882450fe936765588d4f1565366e3428687101136660a387ec99031fa405c8c81017d365e3cc87ed00861fd2642c7f3050232141444d958fd6160c43785809b271e643a84d91922624546c7c4810fed363624780770fdd35ae4cc8d4d133535964db89b91acf1fb407a80f70fde15143fd4d75934e20f44d44d7193a627546b6c11f0fd935a64e28d55138d35de25d809f0fe136264c2898312ae20dc4ac4d8392da02d44b74d8b9b1625fc4b6896f1afa362c6c08d7312fe360c496893d129e362c6b98d7f12fe360c4c0896512ce255c4ac894b127636244954d7d928220cc4a14d8392de25b449188291249362e6c58d831ae624fc6c089311afa24846bc89111aee35a46b68d711aea359c6b28c6118be22826b2cd65115d359e6b388bc9aeb35d44634d719ae223526b6cd6d11c935a66b488f49aef35dc4814d839ae636046bf8d791af6254c4aa8941128624f4496892f1246249448e890b11fa360c6b78d6b11ba237c46c88cd19e2232a6c1c8ed11ce23a405b8d829b1735cc6c08d7f12d225ac4ab89591b0e253c49e892f1b13246c48988271229361e4ac8957128220bc4a14d859b0a23246a488ca9b0b35ac4664d8389d61fa26b9c9331aa624d26c0cd7f1afa247a6bfcd7f1b0235cc6b78d6b11de23c447488dd11be23644668cef119536066bd88fe9aff35e44864d7d9afa35ec6bb89009afb35e44874d7b91ee354447c4d79920a352c4834d779ad235cc4794d699ada35a44714d6d9ae235b44694d719aea35c44624d759aea35dc62f8c5d113d35de6b288ac9aeb359c45d4d739ad235bc4704d699ada35a44684d6d9ae235b44614d719ae235cc62e8c5b113935ce6b288aa9ae3359c45c4d6f9ad235ac4674d699ada35a44604d6d9ada35bc62d8c59113535be6b288a89adb359c45b4d6b9ad222fc6b58d6d18ae315444b4d6d9aca22926b5cd67116535a66b48d6b18b2315c44c4d6b9aca229a6b4c8b51acf1f8c4584d658fbe228a6b1c00910da002a6b0c00910d6002a6afc00910d2002a6aec00910ce002a6adc00910c2002a6acc00910aa002a6abc0051032001a6aac005102e001a6a9c005102a001a6a8c0051026001a6a7c0011022000a6a6c001101e000a6a5c001101a000a6a4c0011016000a6a3c7e50fc220126a2c7e30fbe200a6a1c7e10fca20026a0c7df0fc61ffa69fc00b0fba002269ec7db001534ee3ec800a9a731c5c0054d378c36001a69ac619000d34ce30b80069a6318540034d2f8c26001a696c54f000d34ae2a680069a53152c0034d278a92001a692c547000d348e29380029a4314940014d1f8a46000a68ec5210005346e25180069a3312840034d17893e001a68ac49d000d344e24d80069a2312640034d0f892e001a686c495000d342e24980069a1312440034d0788de000a682c46d0005340e23580069a0311a40034cff88ce001a67ec465000d33ee231800699f311840034cf788be001a67ac45d000d33ce219800299e310c40014cef885e000a676c007085a0012675c00708560012674c00708520012673c007084e0012672c007084a0012671c00708460012670c0030842000266fc003083e000266ec003083a000266dc0030836000266cc0030832000266bc003082e000266ac4130011334e208800899a3103c0044ccf88160022666c3ed0011332e1db800899930ed40044cc787660022662c32d0011330e1958008998309440024cbf849e001265ec24d000932ee1258004997309240024cb7845e000265ac22d000132ce1158000996308a40004caf844e0002656c225001132ae11180089953040c0024ca782020012652c0ff0009328e07e8004994303ec0024c9f81f2001264ec0db0001326e06c80009933035c0004c97810e001264ac0850009324e0418004992302040024c8f80fe0012646c07d0009322e02c80009913015c0004c8780a60012642c0510009320e0278004990301340024c7f804e000263ec025000131ee0028023000d31e60028021000d31de002801f000d31d6002801d000d31ce002801b000d31c60028019000d31be0008017000531b60008015000531ae0008013000531a600080110005319e000800f00053196000800d0005) (q (ReplayFast.packedGroup 6 0x235c40f88d89ec335e44b68f530fce25644ae8f5f1e3135f64ab895d1afa3c627afc9410116250a7aec12d0fd53d6e13282671a813d663fd83e50ff603cc6df4f578136025c6a04db18fce363c6d84f179e2e23aa6bccd7912ed3c267848c2a9eab3c246144f539af225e26c8cd91122d3c067808926990f1fcc0198c8705053d463f78073042a3c127a7c6450fe53d36606879b181d3d2e59282a9164d3d266a9847d0dba12927a3ca5b0b7a29727a2cb770d9a2de27a1ca5b0b8229727a0c70d0fd132066408d44997b1fcc1408cbd05053cfe6ab8d449e7b2a5c78f8a949e7729a45358a5b14ba293c4298a469e732c943388b269e6f1b544044f358b521fba799c2850fe53cc6121835a9e5f03cc1ac4f2d8fe60a2440e82849d5f3abc22d87e89de7381c7798d469e5705343f64f298d921b144044e019c021ff2793c7f1022a07b40f14f25873a042c1ba4f238882190a790c5550ab6350a78fcf1f1e4208643f64f218bd61fa278fc7f1041a084c3f785ef0fd13c763f881f51ce13c6e3f881f503ba36160c7818d1a81370e24684ee9c9339243fe4d83822a39c26c3c7eb1c4a07e40964d738a6214d43f581f9005604b26c0c6cd0fed35fe14c87f49b1715742af8d429b7f0e847634dc19a9210d2712c0e51c4a1faa6b5c7f30c421e0c3244d658fde15042db85ac9ad31a543488d429aeb2c9415c8b269e2b3c546ba8d691aca372c4da8d6b1b8236fc6c58d7f1b0235cc4ca8983132e25046c38d83128625044c289831226245405284cf0fcd360e48d892f1b06250c4a089851306248c49280b309ce1fa26c1c93d125624ec4a889651b0625ea6dfcdbf1296370c6c489609b83370c6c48dc112ca25f46c589969aeb35c44ef4f1593e627c478a89e11aea278a78acdcb1362374c6ed8d7b9ae227726e5cdcb1af635e44be8f151b82259a6bdc9931af225dc4b6896f1322261441c89829af33c544b189611b0e3c666de89469e2b36f46df894c9b7b36f478a8f191af235ec78b8d849e33364448c4f159e0224a278bcf171e2a1fa4473845b11d13c5e3fa87ed11d2011c4734f1591ce3abc4744f13954635645524f1195ba355c56f4f0f95d618f45764f0d9e1a1fa45d48325174d3c365d38e4f17513c2e78587f9180e1e446024f0b8fe63c2c3fc8c050f26301a785c7eb180a0e1c6034f098ff2309c75f8c249b73310c6b08c449e0f312c6b18c4c9b8336fc4a88dc11e0236044964dbf9b7e3c1c6c88db89e0f3c044954d91922636443f38063122935c64e98d710fe215844ea4da195a236843fd8247159d3c160d987ee9e07296c0ea8a5c9e03248c6c689249dff260c4c2851f0a32351a77ecb1f16662cd45928b27163221745874efb887a136a77cc7f30c521bf421f8642993f1fb40a38c9f02913bde6a38d531a893bd611d826504613bce2fc86489de316e42db8e069ddf19ec4044eed8fea197c33384551dd2351c33a88089dd319cc7744eeb8f2e1dfc3bd4ee98cf2351a773c7850ef53b963c287369dc712a421e84349dc318843c1877a9dbf0b0433887f29dbb1fe439a88850e6d3b6e3f48d0f1a3213c276cc6b10fed3b5e16182bd1a893b563f9838719093b4e3f78e9f00da3512768cb7716f21b6c3fb4da9858a36a2767c1bd0fdd3b3675f87f89d970f143fe4ec98fd21e646cb8dab0fe93b1e12183509d8b1fac08a837f025d3b0e39187251a853b062bf87ea9adb35b42ac87f09d7f1e941e887fc9d7b1fa42798d0b1d7713f46a34eb986ee0dec4034eb789c21f9a75ac7eb02163ace3f580e3029e04ca758c62f0c6a350a757c0450fd93ab6046808f1a813aae19f833d1a813aa61bc837d100d3a9e34186891a8d3a963fb86b7110a1ae2685c7e909e6342c2774ea38d661fda750c7310ff13a7e0d981b919423a760e18d449d37146c28e88089d331d6c3ab87550eb2351c28a851710113a5e5f5875d17d93a5636c86dd1a8d3a4e43d86ee9d23068c41281a49d1f1fc41078e8d8212383a745c35b10820d52744c58d0b222022743c6231a853a1661683e9185d39e61ca8e789d071ca43938d429d030b3c16384ad1cc139fe14b87f49cfb283c5124e7b94b6071452e4e7984860a7a73bc4830b5d39d643984f89ce71aec3fb4e7183ba1fc2737c4ff0b0e17c2736c74b110e1d3a735c5310a5139a66848d1109e9399e60a8d5d182d399642781dc9cc71fc41038e349cc3187c3774e338bae38ca72fc4ad0fd1363603a8d8d0fd139765a48b5e9cb72ecc6ad8bb49ca730c47294e5986620efa72bc5b30fdd39563fa839d052d38f671e8c3a9ca738f461c4e518eae1d544044e4f8e2a0c8c3fa4e4d895a1372725c6270c8539261e4884d077d391e3a687fa9c8b1fc40ef884b1c55390e3f5857f1a4a15f2720c5371a8d38fe0b983c49c7b30d46af8c369c6f38dc3f44e3b8a861fea71cc8810ba538de277887909e138be71787e69c6b1fc40c38e2a9c671fc42f28e3182f60772717c4db10f213626cfcd9f0ff538b60ef87f09bfb37f43fb4e2b83b61fc2714c29b0fe9389e6af83ee9c4b14f43fc4e238fe2083c0f24e2183ca1fc270fc3c30ff9387612c82531a81386e3f680f3072e36626fbc2631bed386607983509c2f161c2c58dfa9c2b1fc40f7817b03c1384e6a6852f0aaa14a2708c16f03c9383e0f2885103bd) (ReplayFast.packedGroup 6 0x29d280bca6114f5377e78b8a4a9bbb28d45254dd9946a29426e2cdc5144935c66b88a00a037279c500501d9ae227ea80fc9e713f5406680c901f16f9406680c901d16d1406680c901b16a9406679e901916853cf66d08f3d165936867878da1162d3c3e78790151bb237745634f0f9e1e2c0280ad0151bbe405c5465015a026405453b5013a022404c53150119e2e40445264f179e2e403c51b4f179b8a3c5c5134dc59b9a37145084dcd9ae237344fe4d719baa35c44f44e6f8bba35647374ef7858619dc33e82bd1ded4156110821ea0470ca40254f09865209aa6dcc3eb00f53c2e20481d89b7b101c1c54dd39ba636f2780cdd312e63c04785898a9bab374c6ea8db912e940868108f089ccf399c8115053a042408a828cbe717f1413e5f48bf6a09b2f9c5fb504b97922f62824cbc917ad411e5cb8d6ea08b2dd45c4504396e62e22820cb75170d40fe5b98b86a07b2d245b0503b96962d7a81ccb21166d40de5918b36a06b2c8c59c50339b8e2c2a6ceca811b3940c65418d9ca05f2964536502d94ae29b2815ca5914dd40a65168a409b9728bc5214f159e2a28726e4cf15143536f64b98dd49ba7374c6de89489ba725144af4de5987a37926edcc3d1881409e8138a049af7409c5014f15a04e3c545034dd79bae27aa813d0271af6376c6e98dc91b9626ca813cdd713dd40966eb89ec9bcb30fc6f24e3d986638f2784cc231e11408e6108f089eab307c7aa4e679806399a810cc011ccd36d65ff8db49e1b2ff46da4d6f974a35ba6dbcba31b6d396e5d08e5b1e1a2eb272dce5b1771407e5b2901d96a2406e59f901996523cf65898da19e1e2bf26e3cacd1b8d373e5658dce9ba32b246e84f11958a3762787cddd1e1e3c445618da115a53c467888ae09e1f3c3c5774d9d952636726f1ca911bc537865478de09e272a2c6ef4ddda02e37747898a891e7a2a62789cf13154d405e539901594be404e52490119466403e5118f17941a37164fc8dcd9ae227926eac9891e0135c67858d711baa37344d589871b8935c66b889d69e1725c46dcc94512b536ee46c8dba9e0f235c6dd4de59bca3c1c6dc8c489e0f3c1c6284de59bca3c2c6dc8c469e173c1c6274e679cce304c7858c0a9ccf399c60d4db59b6a30447858c089b6b399c60c4d6f9ade3c345d84d6f9cb62ef26dbcdb71e1a2eba6dbce5b177536466c88f0d1755364672d8bb69b8f371c6c88da115b536467888ae89b8f3c3c57b4dcf9b9e371c6d08ad89b8f3c445734dcf9e1e2bd26e8cdd11b9e368456b4dcf9e222b926e8cf0f15e537666ec8dd11b422b526e8cf1115c537667878af09b3b36746ec8f3d154137667898aae9bc7378c6ec8f3d153d37667898aac9bc337846ec8f3d153937667898aaa9bbf377c6ec8f3d153537667898aa89baf375c6ec8dc9135e37426ebcd7113b53c067808dd71b9e371c4d64f019ae227626ddcdbb1e0236446db8d6f1b6a3c5a777c44b1ea61f9a774cb9d17361bec3fb4e4f9c9e0c943f44eed8b6a1fd42dc85bb0b6e3bb43028d4708aa19847748eee9df707bc0f681f31df61faa74fce9f0fdd37b63fe83dd1bd940363fe83e11bd9402e6a6811901da037279bcb7716f23b4479b4e999a9e18b430585f29e631fec1ee8f309deb353c77a4ee39a923b8a735cd4d1cd5352e6a5807100b53a6e3aa87571d363a62804cd4d022e03bc06e50078efe1e543bd4d93847e1fec11d82411b261fd2802cf1f0435400e3fe82cf1be538463f881ef1c2140063f384dd10ea37e27ffc7f11ce221140f04ffd8fd604bc41d81309ff71ff41e48851078539a673487e89c7338e43f84ff9878e1ff27fbc3bf0ff93fd61e487fc9fe70d443fd4ff18b621fba7f7c5ad0fdd3fb62d787ee9fd716ac3f74fe99ab217c27f3c5850fd53f966a785f29fc71ccc3fc4fe18e921fea7efc7510ff53f763a587fa9fb7357c3df4fd99aae18727ebc7470ff53f563a787fa9fa7197c3fa4d619ac210327e8c4db0fcd3f3e26e87e69f9b354c2524fcb8d6a1fda6d9cd8d1b653f266a782309f8f1adc3fb4fc58c921fca7e1c6470fe5382670487f49f83199c3fa4fbf8cc21fd27decd4d01b93eee6ad832e9f7335542a84fb79a96016a7dac0b10fcd3ece14087f29f6335240144faf82961fb27d6c27f0fe53eae1a987fa9f530d643fd4fa786ae1fea7d2cd55020935766ae83b89f4704d43f54fa1825e1faa7cfcd5100a93e7609587ea9f3704c43f54f9982661faa7cbcd4d0a513e560db87ee9f2706e43f74f91836a1fba7c7c1bb0fdd3e3614a87f49f170a243f94f89850e1fca7c3c2830fe53e1639a87f89f071cdc3fc4f818b061faa7bfc57d0fd53df639c87f89ef7190c3f94f79853a1fd27bbc2930fe93dd63d087fc9ee71cbc3fc4f7181761fa27b7c0b90fd13db61e087fc9ed707843f84f6983c61fc2707ce0f0fe13d9e27a87e89ecb352c2384f6389f21fa27afc4ef0fd13d8627b87e89e3313c43f44d7d89e61fa26b1cd6308293afe3fc878f1d7e3a827a9c039006e1fcc22787ea9b9337247a9898d131e26144c18d891afa3d4c4c68d89130626144c785030fd225bc4b9895d1e3225046bb89429afb1f9c06287e912da25cc4ae8f191af3250426489429ea73d4c6bc896f12da35f46bc896d1ec23d4c7af8f1912be25146dd8f011b2236dc6b78f171b6a))) (q (ReplayFast.packedGroup 6 0x372a829cf4d20a5399e7a68e669b6b3d346da4f0d9e9a3c32825cdbb209541266dd90489b6f3ba46db4d6f9dd22e646b751b59b762f128d9cdbb178d46c625884b51a8546be0788fbca35b045c08d8d40a35703cc7c74e218fe23da441a8e20a353048c0928d40a34f39ec53451a58efa1e0440451a38ff6351c83e86051c8d46868bf8fbb100d367e1238d9e9d831ee47bac7a31ee93f9e3f58fe710fa3b028cfcb251dee2c9a8a4c6f92291467652d81d314b9466e17982fb100d466612d82611a81465e3f881ef1ffd38fe3fe83e11c7d46563f8810f1e39464e4c285031305464638d907d1f05463e2fb873aa31b1fc408e918b840e3da28c4c5fd1a8d461e5f5915b17d946163f8820901123daa8c1d16721b627dc6e25181a0d20c443774f879f0e45fe15182a5100d45f66f382371ef145ee22884391b8145e603081c3034d45de58887f516662cd48bacf4b16322be45815173941244542c687eaa2e32cbc5988f4b15f2415a8b7c5b909063fba8b6c09103de0ff47ff516b87fe10143fe87cf0fe145a6310877a9e2b1d741b287faa2cb393c3878f76a23f17dc7504dc9a1b6372488f89f51e0e459478a511f9af63c52783d11513c136ee5df90991781436e4d38e2513513d367a687fb21b61fb28b3d1671b763bbc78351678fd6459c6dd911f0fce113478351678fe63c1c01d8dbaa2cb375c8135163898212247b251618fe2022410790faa2bf04541ca83749b7f36fc3fd515d96222c628adc7670eca351a86bc7f10112435a8acce4f0e1a0bba8abc985018a260a8aac24306360bba8a9c7e922a313042628d429c27350c74185431c2534de3f58d431e4214bc67e4cf199e233bc7af4cf59ece33d47af50858ff21fcc6a390850bf634dc7e2514f89fe45362808808a18f431c3f3514b8fd213ec2418f629b5b1fdc6d6914988fe3a8a8a3c8751ce53af63f48d4708aa3af28a2c7e909f6120c7b35143872e0dd28a0c60f0ea544fe3f8811d227b083c722513b8f221fe2697cf4f1a5e3dea89cc7ed00821fb41d080f30236366289bc23d1f9144d638087f6a2671fa422a912ea26300bc7d8512f8fd2123471b4edb8a0e14144044d099a123b6a896c4550fda44ae10787e899533fcc7d4823919523512894cb45208b2d745b790449eeb1c6c7ba4f19855e3512872c7f1040e4392684cd111a123c62893cbe117dd4496504815f1415448e1708b62a243296c2e18a5c9e0327dc80f4d899426285488a89e1203d39de5b58b7e9de31fbc7038ef11ced374e6e98d891e01447e7838f531b754476597911b96062c6288cca090b12282a88bcbeb0ece2fb288aca0902ae282a889cb7705fe2de286ed0dd0fe944465e78be0a21f376c6f2510d946228e2885c20f1c59438e79090e2a213296c2e28a5c9d2b2ddc74a8b78a20f39cc68a8ea2a20b1fe439085ff0f06433a881c23f1fe544061d187eca1ff060c0c28d40a1fb05dc0bc8d40a1f71fc40fa81091c59438e2958f96a08b41148339047172641246db90e2a1f3363417450ed8b6a43b276dcedb1f8d43de29c875b1ee542ce3f785b7216535ae3f985ff1ad543d61ee87bd0ff543ce4c28983019a03446a250f19d863b82877cd471bf6180c36150ed8b762022875cb6f170543a655f90b71581439e3f8820f21cb04747154e35841238d267ecf7f19fa3e02871d04d178e4364870cbd321bf2f8c5f950dd8c1e1e647e050db981a0e8c60750d9a0a63c3471e8f551bb6394c6f250d78fe207d474750d58422201a869ca39149d434623e86bca19f3a846948f7ca19b10ec6e050cb8fe61e0c864c5ff19ff3dec67f8fc4a18f111427e8eb6a18b1fe43c187192171430e3f484fb090a3d9a860c7f70bfe1ec475150bf8fe611243c78f7aa17b1f9c23f85df1fa142ee3f384fb08f2380a85cc7f920fa421283fd07f0fdd42de6d687f6a16b1fcc1bf80351f653e567ca883f1f2542ce2a08ff0a0df061c83750b18bfa3dca857c7fd07c23922856c0d501a6201a855c7a30ffa3b340b98ecaa15310fc6e050a78fde07040748ecea14b1f9c74d907d088640027c2c7f9101239443c58f84a147342c6be8d0320f939b673687faa143081c0f3509f890616fc7f5509d8ae215d4750509b8882370284cc72d0ffa0cec39587faa12f1c8438c8e4907ba1fea84ac0e1212703bc7de509181c2041c7de508f8fde070c0368f94a11b1fdc23b87b121153b566428ed50f261faa68bcd0d1a2e3d9a735c5531cd5422e3fb85ff20c942263f3847b09f6380a843cd471c0e18147e050858ff23df47c185fb210714e46a34d339f0634cc75050818e3a1c7c6a14ef39de61fca83fc4830b723fb672b887f1fd93a6638e8e98a0df0244837500b8306402a83ec7590eb6351a6c7cd8f0fcd41ee3f5815320f300cc7fe4ecf8fde3e3c4158ece9d3317dc74c5077847e3f2264ccc9b19323fda7d7c7ed02aa0e446ae83431f5d41d62f487eea0e70ce419b8d409f3b3e744218f5ca0e3053c0a98d44a0df081c0fa810903cd3a2e74587faa0db1fac0fc80e11eb941ae3048fe4a0d31bec3fb5067970a2dac5a68b56a0cb1fdc37a8ea2a0c71a0c15487f2a0c32f345ef4d9197862e7c6c8505f96a62db282ecb5316cd416e5958b40a0b33c3c58a505795fe2c52788caff1635405680a8f109e273c4c788500f94c2) (q (ReplayFast.packedGroup 6 0x5bc850529196fe2e047a28b6320b94a3e3f881ef1d5a39c2943c7eb08864a1a72fd227232e44fc72f87e6a313169c8c4527d9b8242a493e51898fd215042d29188a51b365c6cc528b8d261fda944c5fd228d4a1e67b8fe69dc7336c771528588b2115c73f5283861e201a8c4cebb1ec5475e3f881ef012239c275bc7e708f613ec75b51918ff21e8c83e919123ae14dc8c4512f8fd21c4c89752818fe2027489f4ee39e423b8a93fca5b039e297293ec03b0fe540ae3f88e7110623da2817d02f2056296c52e8a53148e214c522527b87f63aac7fb4d119f9e34447e8527983de412e0bd81e69ba31fa44b68d791ba53e1e3f98eb91f0d46ce3a187ef1ca241f43a2909ea45f189c9174d6f9ade46ca824cd6f209137866f08dd09af735ec50b5027a04e28628d9d1b32095371e8d98bd49cb7396c5bd8b909b9f373c8748dc7161949de6e78b08a36b373c5834e5b9cb646d26dbcb951b6d49260509248a4eb0e9c3f65273a38212bc3f45227a38213243f4515383fa1fac10085e50fcd478e8f187f1012638b41079152995332a43fd5087a10e1fd289bcc6d226d337e66f9226a4e31fc40f790fd1ed546468c887f8a12f426484b52558dfe4952894c37f225145be8b787ee9eeb3dd43fe4ec19d821ff2837c3fd20dd425608390949e5f1fec1ef8f2e9be337c43fc4e1399c2384a937c6771dae19f477451ffa3fe1fc2849c3352125352e0c280a10592352a74cc6911d3149b690b8ecd0f3a3b2a8b9d1731415406e812901aa4d73c7c2f48e0ea4d3394474d85db1c05499e31d86391a853dc63f4820f1ee149963c38d2ea4c717fc3c18f7aa4c33324403525f86660cd46a0525d99f6351a92dc7fd1d563db292cc7fd07f63db292ac47f24a93f0e2228fc2a4af3aac7e452558bfe1ec435e52538bfe1fca928c6ef1d2638b425e80930fcd493e5c98db69f6301047d8524d870a3582925c1f103d2201a89bd073226d49260518d40a48f11247778fb29b771fac21e8dbaa48b14cc7cb52438ffa0ff476552419c26350a907d20f0ff148fe21b8dc09c27337466c85931c2535de04a80991a8147068e08d770fcd42fe2ff90bea08f411c8244edf95f62c0a912d2251dbe201a757ceaf0fd948f65bf923ba36a2e3c72d4f9598f231c43f78e9d00d63e5291cc75f17d948de5048e89141548d65048161141548ce7ca87ee9d3f31e463887ef04123a7a918c7e71c0621bc75b522f8fe618f43188f8b22fe1fd2916c5990b2e350a915cd2b1a8d48a663c8c77130a260c87980c90fce464c3f44edf964a3b7c59352279d8617dc7f25225964e2c9415982bf24471fd479c87f2a4432c9442e8b26a43f0acc15b88069dbf3b7c15b87f4a43b1a5c3fb4e878c523a1a7b8c0431ee1486e02187eca4331ff47b6885f1ff147b63f6811d23d9362681289f713fe36243f6521788021f5c3f852158fd21c3c7af4e058fea183c70252138fd63e8c4108f98a2af455c25e89431ba625bc4b691930112255c6ea51578fce25648e0894322ad481625984730b2a4812908c10f02263502907c53b0f0a3a82649c1a119260692906c7ef148a3d1c905ca4f14c9479e3fd83971f4e21648f352098fce25648ab51779e1a43868d990e09dfb3bf48bb52078e1e1fa28a4d1490fed3a760e08e9c9f533fcc65d8fa8a40b1a742458f64a407296c52e8f430b8e2022900c12518ca098c01691fc9e7729ac79d8a45149d47fe7b4882d1c5535fe3fa8d7f10ae39fa8fecd411d5a3ec28fdd1212212351a8fcc7e70dfa11247e751f3812a47ca8fbc7eb03ea3e828fac16902d6201a8f9c06f1f6d321e1898806997b32f46438d44a3e32e0c5f98b9317c636dc8f7d1b317a547b61ce8d98a3d711ec6a351e98ff60e5c7f951e78ff60e5c7d451e586c61d743fd51e3899a132c6a150659b1e4192849c119212547867128f72a3bf11d42fb8d42a3bb03b478251db86421fd28ecc0431ca9474e8e987f8a3af1fe43d1871b23a5363e0318d8ea39b1fac1bf91cca3ab456c6a88d44a3a73f8c43e8f7ca3a31b7483e91cf9aa20be46a251cd806a3d728e5c0df03823a428e4c0ef1fe5471e3068fe4a38b010c3f451c381c207e40d04f6f856a201a646cf1f1fe1368e6d18c8d1edd470604584c90fd134d658787f5165e2cc479c8afb20ad33fe7e28cff1a6a351a8dfca091416059c0b68d44a37b0c8403982e89d7713ec75d4ca59eba32947d051bb8fd235f443b8f60a2531fac3fc853b0f263dfa6ddc7eb0a761e147bf4eaf808e3abc3fa51579ba637548ab896c9dd335546a351478fee451c7e54f4d9e9a3ba46dd8b35168e2cbc8944dd7a1b627dc3f687eb13c644546eb89ff142541167a68ee91b76411286ccf4d21b140867a69020a08f3ba48234d919b763ba46c84e5b9dd2396a812d0db20493c4e8748f129e1f436c87491671e1e2c6a6e8d0e91ba1404e86d9167202629ea6e7d0e91b9d40ce87490329af7436c6bd51b9a1b6375a6b8d16721b635c2813d0db204d368686d90e922ce368280ad16721d2436c80a5059a2ce436c87490589bbf436c8b38ddea023436c8b390109e7b459c86d90e91e7a2d0280ed16721b640728dbd16721b6404c53a4dc5a1b6459c6e24dcda1b6459c6e64dd5a1b6459c6ea4dd3a1b6459c6e94f17a1b6459c78b8a50a05337248144dcb9b92) (ReplayFast.packedGroup 6 0x354c6a35135a0024bfc6fc91351c053bde77b8f32a66b4cd46a35167a2ce1fc29a0d05920b53a063878e80a0331a5c93986ef0e1e0b2c6bb87e8a1b72ddc17a8b789faf1fec7eb8d42a25b381c8964de98fea37a44398fc0a2cf07ac1028f68a153115c85451498bee4522874c6771a8d364634587090ddd4a9e5a692a69b27367c3fd8e4710fe364a729cdeb1de9443e5b5924f16fe47bc91d8be3179e2fcc5f08e6717de38f46da910f1eab3d5472952b791163a12930c2050fd9330e7d98f3319864982742c6f90d163a12917c7f306da0d9c1b89275060e49241818fc91dea3e2c9178d9f0fea33243878807057e3f0281dc39922fd3a1625692098e1a1bba6bccd79241144068808e8520754c4698892b6a54f44046bc9311254e3644874916721b640645c64d9da2023a146ce4f4da2023a147a65183a62235e48c150459d0a411286cce8521b1416e880905a9e1f4c446bc92a71e1d404e6bc9311202540f6880903c9cbb440472e4d719af235c280ad3111af2405282ccd79262241626efcd792622377a808cd792622404280ecd79203946de6bc9311236d37166bc93111b8937366bc8dcc9ba735e46e94e7da62239f278bd3111af23c5a814d311205137269888dc9145a290a71ece851c79394e7428e52a67f44045a2533da62228aa99dd31114514ce68808b4699bf182c66f53378dfe430299ac7f50c0a421c4398de89ceb39d47b34fd79d06150c7eb53338fea1c4c998c4571fa53cf63fd87bb0e32183c7ef5135a26a3eca85ac7f3062242d26d0d311220235e46d0905b262e3cf2691ce7b14893c5678a8d5322b534866908d231d4147863fe8e4902fe37aa7dac0351f693f8e7128fe311264782997ca6714623772996d2ab1f4147a61f291e8a657072c4035323992e4c8a866c45121994ca680b8de0a64f1c3c96053259c4a424a7d6c85b1f594c8e727870d05d54c863c292e6a63f3b342ff8f7ca63b0c7c6b14ecf8fde03cc767531b996e3ab298cc5ff25d54c5e587922116213a1674293170ff630b43de8c2e9d0b3a143f75317985a0f9c6174dcba62228ac6e54f3b94aa3cea8ecd1d90fe937e670188711bf14c560e981cf1a894c4e08687eca623287c9878a20a34f1fbc5238a53234d4c3e0be87f10b3605d43f7530d97de2dac94bcbe116fe4a5a985c0cb01814c268f78be2a60f18b43198d42a60b1fe43ac8f7ca29f453c2ee91f8a6071fc41048d771ed54c068078f12a5ff3bbc01d87eaa5fb1fe43ac91d2a5f728c473d8a3924154be60718136a5ef26144c185130a22202297ac7f50642010c3fa839d04ae3dda8e0cd790fd225b48c98dcc9bab35e46ea92089af325044a18d7923821fa27c0ca3b149e3e02979d1b516394bc6312862b1a854bbe3fc87831ef94bb66f381c922fd3f2e3fb8ed9111a3f2a6eacdd51ba6464c4b752eb8fee1bd473952e9891a1b0a850c11d21414b9e445877aa3bf1fdc8a391df1d494b961fe91d6a5c71fec839824323914b868399008a5bf391c4448fd4a5bb389475052db8a6e3b726c1c7f103da1fc40bd8d82a5070c349414ee985f21b6477452d9964a3b5c59352d79bc2299453c52d5964a49be9378b26994f329c6a252d38fe205ec1fe902aa52f48ec5e74de382de3882785c0671e16075a6f0d2a71bc13676953902f14aa3674534903314fa40e46f18e5d236a40fc58e9047166641345a3929721b13c4e9538f12a5a34a9c6f15031a54e40c2967d2a71b3936869538da0a0b34a9c82c4f3da54e3cf2774cee91a894aae89d92ab0fe53fce3f882071c55328e3fd82431e62328c7f952cd8fe205ec0f7902aa1c31fc41fd92ca99171a5c3fb4d2d9a6634b46a34c899912322c1744c9185de3244174512d8fea38248969086a0772c0c58f8efd206a2d1c81d8b5b207e2dbc8238b83209a493c87090d89dfb2c7c77e52458e4a4912646cf4516c544365348f3b1e8e443271dc3e107ba38ec3f74e2d9c5a39946464d159a2a1aac3548cfe9e2b479478a8d44a5874b0c76e52cb8fe2463441690e4a59328242c78a0aa58f2c9433e8b269f0339ec53251d59e2a4752915ccfd24563e026b0c3cf1ac14b1635686ab1d414b0e1c0913b0fe54b0637a861f1d254afe5928b271aea3c6295dc6f525754af683486f5216947ae8f587f69bfb355c6a351d5a3ca4752650c7ef04123e4c6508f04a56f46e44ff8a13145228ec73e92b71ba2407a8f5d1eb1bf94a263fb86c725113a7e0358e9ea3d31fec07991e8a5771c2473052b9840e047c8ff52b78fe2022495b4f8f9ace3e3a95bc7f10412385295acbcf224d3a9e5928ea7164d4ace3fa83a100863dda958c317190d4ab69568f96a55f3c846c587eb0fe21fb40f68ffea55b359c2a187ed0ff60e847f952ab870e1fe43c287ea9d6f1f9c75b886f21114aa63e687fca54f2a1c8a98a84a04f409c4fb89fea2032cf459d86970fed49d693a91010fea1e643fd52a58ff214ec2ff92a39ee6224475050b18ff21ec42dc85b720fa42c46a352a18a12143c6a3529f8fd63d4c0fc8fa2a0eb3c7c0f38e4502de41d294ec48d19e938663fd83df1c314a6e25f84c31a854a660aa8151100d3d9623a8f64a52f2d6c5f98b6f17c62e0c92791eea52b278c80d87eb1426285488a89f5203d39963f88e651c5938d671a87f0a5271ef41ee8fd6a143)))) (q (q (ReplayFast.packedGroup 6 0x29c43f8933317b61fec6bc9025204e4cf46e5895906da0d9c1b88a3103de4b3451e8e710fd225b48179227259e3bec3f78a4514a648643fc8bcb079a0f3c74b8b4d0fda0e341ce8143040a1fd458789f71b122824912880722961c3c99d83150dea4af451c910d190a3ecc3f98afb1e5a27845278a7d014e40cc15d82bf198a4b444c19039262a43745bb91b5202a404472e8a6516c6405c81f8de1221d3bee1b790a90fce4c3c96587eca5cb0dcc999930f21521f9c97287f0a6671f343fe4eb19d624cca854d0a9097242a4939836f1df612b48544efb8fd244fc3f65135a14e3b4a854c7cd215146468c887f8a1eb110c27e90009f8f081c3f752db88ea3c827f2d2931fc9491e21e8d10a50707a49414df3858e37ca85ac20503d23da276cc5ff1db13dd62cc8f74a15342a43fe817b0fa61fc2854d0a9216a1fac92385d722a617742f192db0fd94a1e72482c722954b6e1b7837320561fa47b48cd51e3e1fc43fe836d06ce0dc48a1838d073a08143fd87f524321c3c76683cf079a1fe48a288070f0a1c646ad93050f8e3af472892daa48f1fe43f690b50fd61e1492387d30fe242a437c87fd06da0d9c1b8837306de49d48a1839d0ff61fd438c8e9924323b3498287790f821f1c9438fc70d2e3fdc87a9293268a11ec89a8e9b1d763b743f4853120563bec6b452878fd64a1c2218cfd1b823f9c2988d011a8611d42724fc7a60a3f1c23d907d20153f1e98291351f8e3a6c68c900b9c823b72923c6310fea0e743f651358fe2139489a924703de02bc7384eef9dde330a854c7ef0fa642a43f687fd0fe2061c37c836d06e60dbc1ce8e63231a1fd48579219058e06648059018a15318c43fa839d0fd942d63e690b50ffa0dbc3e98d82a47f12e42568e350fd14a0643f8d8aa16b0dbc3fe90b50fa61fc44189280a16b42d491f92730ff21fa43fe869706da0dbc93a90971c9243d41ee87ed073a1fd438792931b161f4c66d8f1f250142d693987fd216a1be41b790a90fea1f4c8a587f10fd220c494050a986e20db41b3836f1e4a1fb29a9c5f71ef948fe1b6836f0fde48fc34b90aea47f1fbc3fe836f247e1f4c3f8818710623c9a91fd273216a1be41b6836706e20dbc3f4914b0fea3c943f6514b8c62424638786ee9fcb362c66d4cfb99f6380a85ad0b51fca0dbc3e78d832551447658887f50fe62bec7a5911c9fcb42d41b787fd0fa6360a760cd851fed4a2e86590c49eeb122c7b253479bf611ec752506b8bee41aa99bc47f266d443e887904720994d3e6b38e251f7942d63f687f9216a4d3c9a38f7525160db41b3837106e60dbc8a187fb1d821fbc1b781ed0f9e4d42760c2c71d813dd63e787f0a68f4d3c16387fca69f4d3c3fd83970fd94d3e3f6934f0fe202743f481ed01464d1c3fc8719216a49cc1b6836706e20dcc1b7927522860e743fa93510fde1ee494987770ef23dd43bc8777269e1fc404e87e924ea1fe438c836706da0dc41b9836f22860e743fa934703da4d443f787b92526362c75d927302f61e7c7938fe51e3e051466d909110e649248a58f631f924d14244923e9eeb3dd434d869926a643f47e48d9f1fae37a422b8ee3215249f475a8ef6a6a749d41b3836d06e20dcc1b79143073a1fd43f881ed26a21fbc6c59293013a1fa49398f271e3e051466d909110e649248a58fc9247e4d1277bcef70fe548fe6cf923f1fad4d463f8816f23194d3e3e79346a69b444c9a58d44a3231e148c8534b96ee0be45bc534982fe34c29a3d3470fd945c658887f5160a2c648b852818fe205ec793534786de4d1c3f487d325014d1e1ce87f506de0db4724834d0ffa1fe438c927306e649d485787ef0f7a4a4c6c587d30fe24a040f6817b1ed23c7c3878cda99a31bfc7038d6a9b17339c675934499b7451475e518999ce3af2887cb0f160a3bf458c93391a6a2d6c88751cf96ee2de488991cf1d294a4e6728ce926893a8e2ff8ea2a60b1fe42fe9304a16b1f3485a4d0788ae49f27f2c5f70c163f92682d28923d537e62fb8ea2a16b4c3c1b6836f216a3b3490c5135a26a37e43f950b58fda0dbc1b687fd216a1a5c682930f1fee341c3e987f1013a1fa41ce87f50ff21fec38c930f24e60db41b8836f24ea3c9c10381450fde42443de92491a9e3f246cf8d9325263f5c3ac84572311337e6758ce91d763d8c43991449a0b4c3c7fb83dd0ff94c5652d931514b942d63f6836f06da4c3c85a847b1a0a1ff493987f906ce0dc41b9927522860e743fd87f50e320b1c7fb8cdf0fe23c9c9408207028a1fa43f790910f7a49249a28fc919ce11546cf91892525337e3fd8719261e3fdc85787ef0b2e1ef4758934519be336c6c54cdf99be48b26c5c4531b1648fc6a153458ff641f47ef8e6d0c0a15046a3510f96de4cfc5c18b57221d42d637c90b49a6303847de50b5a16a1fe46988ea31f8e17fc9a287fb19a21fb2917c2c71c9133463fc8719013a1fa404887fd261e0db41b3837106e60dbc1cd8cd10b9a3c9c8b38145212248641e683cf245d4d161cb87eca16b1fe485a86ff0bfe3a8a85ac7f10df21fb41b7836d261e3f1c6988371216a1fe41b3837322861fec38c85cb19a31fcc93991351fa234643f987f925fe33ec6688d4720fa15ec96d53438a8239b2668c7f31f663ff418781510ffa3ecc1808f6d1fee0f346688cc29e67) (q (ReplayFast.packedGroup 6 0x3dec1c483cf26aa2f2c60e87eb03f239ec71f8deb169a43048e18a3122f2472c05580a514724afc6ce5355a6aa4a7a9c2cd8b0fd61fc490b9385271a04243f6538d8fe61fd412987eb0fe205ec0fc91ff251e038490981430fd94e163f587f1270a04243f653858fd61fcc01a87f50fe205ec8ff8f1d19aa023c3e687ed0726459c0a191f726be0e140709385190d4e2e6a992bea5d73d4c01a8f7aa58b1fac0fc8f5d1f4241b496e93551bd60f849364d9d92b2260c6ce50c18ff217fc37a90c10f62168c96292eaa713363c86053878356069a9c2cdeb1da9321e3f9917f190d4e0e0a18fa0990f321c7c451638b2a458a8facb7716f24d3417e82f523e94e0658c8a791bc22c0a9bfcb79169a44027c8c8491f214df63f781711ea303b47a84fb98a821d6c29c85b71f7149be58e90351cba2bec5b18b0322022c645bb8b791e9a1b745928b1d206a397457d87f316c62c0c8808b19222649bc7a651f196c6467c8e78b33207e4ce48238b5b209a2dbc8f8537ba5563b729bcc0e126bd4dde73e8a3aa6eb363c71753739cfa37729b8cb7716f2444c774536f84fa09ec7d04cdf8906337a82dd05725aa416a9b6cb0516313ba636e8ee8a6d748ec5818b7f26d32c645b59367965e4cfc5ab4ccb998e332c7cc5365964a0abc5934ea38f463a8a9b1c5ff25dd4d8683e8e46a6ab335493a93549b171f4c6c5535f8fd607b40849212a08b0e14403516b8fea08d41508e289b171fac6c587ed0fe207b48b581730212081c90b8f68a2d71f4c8b55171a62a355c8fd516b93c646e48138dcb267a255c6ea9295267628fc81787ef148a294c88690310fd61fb488a8d8b22d62e2c3f386f917f61fc453881ed021205ec53e92d11b9e1f3490b8fff205649cc3f491c1229639f44fb8a3b265e4d7453c8f131bc22c148b892771dfa2c7c99f9339206a40f43fc8c1d17b61fec5b18e97179641129aeca450fde255c3f387e912da402c8c991b7201e3d1c518535ba0563da49098cad200936764f191b9204e4cf46ea9295267628fc79d8a7d25a246d458e8dcb205e4b3c81990391cba2d8c3f58d9d1e9a444c9a58b19237e2c0c78b92d6a6b32d8c529910d14fa4b448da8a4f14ca40dc58e8a791666378499c8b03207a4d5e58c8f4ca1b328ec99751f1a3e243629aacccb195a0eac8028ef7a0aa0ec2997ca45241a293c9974eb594f2378293ece7d1476293a7dbc05d1f6d40660398ca0a017255c3f387e912da464c6ef4d8b8f9a1ff28b5d16b1b153e267c487f29b17362c3e687fc9b5f3abc6d74d8b8fa6362a887c23b1f913b561ea83cd1d95405e6488de6997f07ec6b04cc586063eca88ed11d267d362e6c58cc50fce1be43fd87eb0fe244b40f6817b1b261fa47108e71095a3c7c66a830906061fb4411820722ce050c3f787f9197e189c3c185ff0f9a1b9c8a290170bfe05ec3f581ed058e0c6c9098e2501c6038496e8da51dba4924766875b0476486466d8ed51c51405e8658f7b20fa113476e8e251f4532fe3f581ed058e0c6c3f9921301c60384924823b1f923e2476acde719220eec1ea924d22fd3e267c588211f11362e3e987eb0fe204243f64df18e321fe286fd04d23de437c86c4d938e321fe2662ccc51b2637c43e987eb0fe204243f64cc58f9a1ff26f8c7eb0fa644b289ec7f1013a44f280ac7191dc144b63f881ed25a5364e3f387eb24ea1f343e987f103da364c89681090fd944b63fe87d30fe205ec16387e9095a1fd438786310ff63da43f68f1f040e1fbc8a287f9225a1ff43fd85ff0f061c64949875b0f7a40526c9c7fd0fce1fd43f687f30fa61fc40bd87eb03da0b1c3f484ad0e1e1fec93a81091ffe3da4184830301460c140508f1f040e050c3f79213228a389407180e10ff2350438c8d930ff21fec6f88cc51b15364e66d8ce51b261fe43f987fb25261d6c3de8edd19220bbc1c38ed5197d40569368f7c998b1ef49364cbf9a8a32fc7c54c85a6660e5c3f64d8997d63c545f6529196b22dac5a69290a6671f4c9994d7988ae3702862c7f90f624312729ce531a8140ee163831101220c2a749c7090c623a4a664c1ff062e3582930c7af0f56202284dc7f90bfe1e0c3d88ea0a0b341646d0905b1bd33d2c57c52bd87ae4b961e68ff8a6674ccc85487e706e20dbc3f892e50fd61fb41ce91610fea1fa495e8d831e5b0244913914a9b271fec38c907d1b254a2e94587f89cbf415c82d51d78bea471a972c7f1266642a43f3837306de4b940bd91fea5cb4b9476687cd0fe24ccc1b6836f02f64862972c7f1266605ec3f687fb0f8e1f0497287750eda1de43bb87cd266642a43f3836d06ce0dc41b9836f24ea48643f8820f0fd20e743fa870f040e1fbc102838d19aa3c7c8eb83cd079e397c3fc88070dde3a646ad86f50fe63cb415f8e091bd211548d98edd23a614c4357916321353bbe3f8817b23ad4b963e6836d06de4c3c9728ecd2431426e6a1915108ae426c7778dc09df7164c2ca8d42a5cb4b943e387c106e642a43f3836f261e47fc66a8f1f0eea1db43bc87770f9a1fc499987fb06da0d9c1b8927503de4b3477d859d1ce21fa43f792270b26165490c87f9241e4a947c183cd079e17dc3f98f2d24c2350c664903b100e45ec3fa8d5b057e46cc3878fc0a5cb4b945c5837321521f9c1b7930f23fe33543bb87cd183a) (ReplayFast.packedGroup 6 0x475c90b87fca3af1fc40f6817b1ed14bc697891d71a854e3e73e8dd8a4d349a43f34fbb85e23eea887c253221d4e3644586ee9fb3181c2fe8fd89cef39dc6db4f9b9f32206c7cd4dd79bae4cea99fcb31267d40ee1fe903aa2c336bc5325131a6264b9a8ccd1992261405e12190169ba337446ea916112ad4a7e4c280cb130536768ac86eea65f26144c1932f21e5342668486e31a15472e90b87cd1bd9470e7128f82a2f31e0c2ff871922f14e1e10781e6a5171fe43d8928a9ecb3d946a15065a0fe42cc6a34d6590ee35928b5cd55257d36be7a38a46a37f1e0c97dc71925cd403e8078f12a2f31fac9759389a1821ec43fc4e919aae4a82860cfa31c4a3a8298cc7f123fe383c0478d84a00b48447384d598ff61d643028fdea107420c76e51a399da339c67591a2a6ab371c5f1503b8636095481d50eda1da1c1c776500fa6e6403a9c1c109006a07d49c191fea0ef2bec3f987f516223d2c72f52c7964a2c9c96390e89a2b11548dd4cfb99f63f42882c7ed13ee445480851479ba2375486b89569b97278c3f587ed13ee44546e54d358fe23ab478e5221a67e488469a4ea38fe2024478e4db38fa636ca9adcb19220136ce3e68db30fde1fac9ad92751d461fac98987fd242e1fbc3f587f103da05bc7b482070fd93a8e3fe87f102de07b431392170ff21e0c3bd9097059a0b2c9088f69040e1fb2732c4751d85415686c8e7b14c936ce3e987f11b661fac08487eca6b31e0c3fe8deb212e4b9a6c5cb7716f20bd417e88069b671fc46d987eb03da362c738817b25514d5e3fa8b0f1e724d5a6c5c7f92552362c6d9935926b6415491787a30fe202443f386ff0bfe1e0c1638e651d46451c88284751a2a4bc431e8d4d20ee4922917c7fd07ba48ba82ac7eb0fe207b437a92a9244e05ec81587e922961fd41d087eca6b336cc6c593590fd61fc40f692a927171fc40bd8339066e4b129accdb326b6362c37a87eb0fe207b49548f0902f61fa4738922722961fd41d087ec9b67485c954535b8fa61fc43f5935b02121fb2710ca7d25a139963f587f103da05ec7328f691c4233546d9535b8fd61fc40f68d8b0f9a1ff41ee921702f639c46de87eb0fe207b43e687fd1e12485c0bd8f691ce21fa46c587f326b61fb26dec7fd060e028405190731c9141e63f591f520f24d32784c7f1242e05ec8154ef7814636a46634db38fea0e8418d8db2a6b7489c0bd87eb0742050c3fa935f2296038437c87e7011a023c665d0731bd93ba617f8ee8997f0fcc1878cbea35f284c99d4e658fe20ff4163816f03da399405080a320e646bc6634e218fe20ff4163817b0fde1fac0f692751c4239c466a80a1014641cc66587f102f61fac0f68e2119aa0e841488db29997331c070900919964d6c77b83a8998f0284924919920ed36e687e8d30a26f387489b535da6ba3c4a6d9c7f102f60f7412187eb03da0b1c1fe82551c4244b41748c911ce206c464480a31b6644dc6dc80e1043a4d6a8d7c0e1235d4b169248e70a04701b40df516388ee458a89bcdeb226e3502880cb2f267d47de01a91f69b17362c3e687fca65f355495052958f9a1ff2796cda720f94e0653293809b97407c73e538582fe06046a04d8b8fa6362c3f587f1242e4e146e58f2d02121fb2796c7f102f64b3478e87e90dea3cb26e5c7f10fd6372c08487ec9b97362c3f587f3006a2bec3fd87f1242e364c0bd8a7103f22f6c5b189e32372409c99e8dcb17f64b3477791ff1ba22e2c94a87f926761f3474b8a3f183a2f2c81792cf20661fb488a820702861fbc52291f71f4627dc52992ab1c4a038c80f910d1dba39f453e875b169a28ec99792d1239e29e48da8de122014e163fd92171b261fac6c59275270a408c31e92c526261dec3c187f8a58b18f43fd87f11b2605ec3f581f9259a3bbc8ff8f1d011e1f3437a87f90f0617fc97592c502863e8c07092dd251e3b3465b9218a58b1fe43c18cd50c7a49d49628cc704da0eac1d783ad1e1236f41348389196e0f3c90c50238fe21fac81181090fd9408e58887f50ff61fc46c9817b14e21fac0fc8bdb13c646e4813933d1b962fec9668eef23fe3c743f48dd11716489c3e692950c4e1bd43778c1d2676393c38887050ff22f2c51f87c11d2e1e0c2ff902f259e4bac81191151046081c0a187ef148a47dc7d189f714a6389407180e1203e443476e928f1cfa29f43aa823b14764b449018e291b9e09cc57c90cb26b24e2c83e50238fd6189c37a87f102f63c7404792cd0ff21e0c2ff92eb23fe1fec6c992c513ea1fc43f5817b1e3a023c77792cd0fd21f343fc85ff0f061fec74b86f50c4e1f0491386ef0e0a1c447278dd1252a4cec8ff8cd5171625b458887f51b2629c45ed927517f6331c1d583af075a0ec48118dbd20aa4d543fc8e2501c24b7476e8deb1d9a394471f8d5920094d569aa87eb070a1fd47a592cd1ba2278c4fa901f14e246e48138dcb267a4a5499d8a3f205e4b3c3f887eb02f63c740478bcb0ff2307477786f5171647fc58881f916c6484c9ad8cad1cf64c646f58b4d218206bc0d68fbd077a3a449c481a8a183291c8d38a7d25a2373c81c8e5d218228c48bc92fb14f2378493b8b1d1e9a2c645828f13201e377473e8a0b237e05b46d7916aa6330f843fc85ff1daa42ac403908b26323a8483282f50b464e1c176535595f2))) (q (q (ReplayFast.packedGroup 6 0x4f1e3fc87fb1d2e2f6c5c586930ffa1a2c34b909701c638945e58c1d0fea2c3c58e90350ed63b743ad919f16664ce45a691f0a78b4ed43fc53c3a76a1fe287dc7f1012243ea9c1c7eb27061fc28abc7f11ba6455c107896ca6af1fd43f98af91e722c0c599933926ad4f0668191baa3ef47dc3f55253a4a63dea9dfc5ff0c9547363f581f923994ef695f8d531d4d4eee3f883fd03da4e2a9dcc7f516223d2c9ad53b79f6e35029dacc85255143f687e928ea40f0224903536996064da29d9d1fb1aa24c5272bc4831cad48fe37c923f1b214ec637c9090a72b1c4c9ca53ad867e0cf49d653af89123d7a6d7d3291b5e404a9d6c7f12492360a67fd10719fe39ca843c7f51c0e421c22a8e089b6f2dfc6db53a181124e829d5c7890eaa3df26f1c7f1040e378a948d2911b6d44868908efea75349dc58e53a7970236da8b5d16b1d4d394e7558e52a74b0b348f950d18d9643429acc1111a614c4e23d86cb0d7940f658887f5160a40f458c8af91e964402716c7431c59481e9139206a32b350c84092cd8a663a828d1c7f1022a360c41891d6a12312b484852c59d9a1e8c90c5207a40e1bba642cc8525893d463f783e103123d428e3c5f7238d379676687a31ed938f671e8de4a5031fec94091a2a70f1fac3f6911513ee278c9c3900aa2af1fc46ea915721f6255a898cb1d206a1fcc72e926f23e24484994538782f607b46bb9386a3c30f748f08deca7471fa43869394a58b1f4c962520da41a3ad2950c9852542260a7e4c7d3258b4b149cc92171f921faa6d9c34d068e3fda9a4c8631ed93f263f887cd02f607b43f688411ffe042418383091b7a4e2c1a58fc926914b169628db3242e1f349d187eb0fe249d40bd91310fd2022496691952626044c9ac51318f064e6c91384c509823c747619130a74749d43f392b70fd21f343f887eb03da3c24989810f02264d62835c72320d54e860fa8109270d4e7e6e9901e9c1f2c7477bcb3326794b163e992c502f61fc2962c7eb0fda4e6496292171dee0cdc19c87d31c1d3bde3f587ed258a1fcc9cc92171dee1f3c917506f858e41ba707c7f103da472e9248ffe9def42543f881ed1dee3ffa962d399242e1f4c3f892c5239605ec3e987f106720cdc75687eb03ea3ffc3f651cb8fa61fc40bd921727324b143f687d30fe21fac8cb9095011e472a8c5c7f10212462a747c3cf062e4932962c7d30fe2222c6d987eb0fce4adc37c87e9258a1fd46c8922703da3a3c3f64eefa6023c42856c985215a260a972c3d325c941be1ee8ff6a52b04248eb506197964182978caf9207941565188a391bb24152789cb71170540f67889101267e3ce458890569b9f28c480893011a4646da976d2ed038e45fa8f5cce919c647aa7bac4b11ee94cae52d8a5d1e064caa8eacbeb23aa2fb2962d39907421fb29a4c7f103da0ff49a492c4a5c731ac63392e299bf337c3f452e1831a31ac970520198d2319c9005031a062373a967d2cf1b9d40ce81890329bb74b3c8194e3d9c7a376a99cd3392079436699c8b5ca67b4ce45ad4d7b9af64cf2813d02726794b4653f92d0a677285499d531f87ce1fec3de83e90fdd36f641a8dbc9d031bf4740527ba4f61ff276aced50ff943d687a87e6a0d71a3483552bda57a1ff291fd227247d47a68f487faa27744ec98f51c58e121fd4727870d238a39fa771ccd71dc5458e34a9162997f0e1465f5337a66e1fda7f1cfe30ff14b7e96f87fa9cd7165c38f85431cd545868b090d8a5234a443fb4f819f024362748c98513063a4487953998fa64e627dbc0691f6d46de8db8f12a6f34de43f550e9a1d23f629c9ca65265145868b08f809fb337ec83e8fd91a8d37861f090aaa027404c6f04da39b46379a9cccdb30fd61fb49cc939325e24a543f8820703ea042483790d71dde383a94ac7cd0ff94bc697892949ddf1fa4913939aa5e31fec6d987eb0fe24e4c0fa93990fda042486b87e925e23bba9cec7f90f0617fc75052f18fde12343dd84c5244e1304741926b242e4bc47ff8543261e3cd2777cdb30fd64e4c3f690d70fd21fc49cc810927360ff4777539b8dea44b6386938ca7274e4c3f587ed225a1fc41038109242e475a9c9c7cd0ff944b689687fb27261c643fc512d8f9a1ff29c9c7f127260ff46d987ef0fce1fac3f6810924ea07b489691d702f63c7c73892730fd21c349ca87f89fdf1fbc2a185931fdd4e4e3f687f11b661f9c95b87e9041e1fac084921723ad378e3f881ed1bc54e669cc87cd0ff94e669cc87eb0fe21fb408483fd1dde1fec6f89392a1bb1c2486e4eb18fea183c7584cc5861233129c9d3990fe20ff43f587ed02124e4c10391d6a7271f9c9cc87f107fa1fac3f681091b6649d43f781ed225a1fe48eb817b0fd23c7c73892730e1a4e563f4848d0ff61eec8a28f6719ea41f496f8fdf0a82181c75d5399a7321fac9ca87f10fda4e4c1038109030e485c8ff53998f9a1ff29cbc3e122694e569ca8db30fe21f9c3f587ed02124adc3f481ed1e114e563e687fca72312cc25b8d42a7271f343fd8df1272636cc3f787eb0ffa1fb49c890d70fd2123438687f3006a1fc40fa87fb0f7604243e387c102f6475c73887f91e3e050c9138cf524263e849c68e2525561bc476e875b236637ec3615393a42e1ff29c8c7ed0fe236cc3f392b70fd2083c3fe87eb0212) (ReplayFast.packedGroup 6 0x19bc7e14dafa02236ba8dbca47236d3e6e7cd87eaa11b1fdc34a908ca24b282450587ed224a4dba809c7cd0ff943fe3f8924921fe3fca82ac7f50c1e1c4c7e951858fe207bc0b791849cfb375481289ff235e407c73e9055146240448098d232651457e1bf915ea0c341845f84ed3a4fe3a42952d2a50ff14d9685393651da53a263828e88a7ab4cac1558f6e9e330ae478c53d3a0ee41729e8c1730fdd4f3e6cf86571eed4f363fc85fd25f94f2e75d9230a6ff01c4663536585424d929abc7f90f0a1c647a651f19cba40fa919c173246545e623a92309d3b3a7477e4cc987e233226bac7f90a621c7c75053c785420a9c9e34f6f94b62974781931503960ac47b752eda2324b246a34f4d8ff214dc3ad8edc9f0b1fe47c287a91e99435610290d4a78f4f1c9764f4180863d029b2c2351ef13a1e7438cfea07b440481e93651aea4c549804c87a22e4d1c8c351c78e3a471a864d0c90fe542fe3f986ff217e1fca901c69f0d42474a952c7b12549493624687ee9c831fe483e8f83260a3902915d22b1f0534ee3e887fca54b1fe43c792a4a6df056c6a250ad807e39fa898c36106be201a7d2c1591f4938e62eb84ab1c713d363fc91d30eae3e126e8c1211ba14f1e0e881cd1a893bf607481bea7070cc49724fe782fe4252680cf011e0e46ba651c7fb07ba328a7fecffd0fe5400622190011a023f9a854d0a51d3611ec9184ffd9eee0a7c30f86711f8948e691c8bea9be312346fd86070f761b0a8bdd17b1a853e163fc8f850f1a1fe47c287ad1d41321672891d29f3338847074f6d87b2201a6c9c0cf1f3d4cce16e82db1eed3c8e7578d7e9d0f1fcc44686951ad23a1c7914f2d8eaa1d5c7964cd587b24c72937ceaf00863d7a878c7b12329331e3f783df01e63c128d5c7ef07be46aa9cbd3970fdd36ce37a8e870ddd482e51c920b1d693c961bf8f2499930dec6644f01a0363c0499d4dc38bd2370a93cc3fb011249e2971c7fb07ba4b8a7e4c5730ade3a82769ced31f0300fc1538d7e9ba304646a04fbf86360c2a93cc11d041e49e29e1d2170f9e1ff28abca6525a1391e7ef887f1c8d383e8da8e0e9a4f1fe43ad8d271db94ed63fd871925013f3e3f3844509fa3f3a9e4d2750fa64f227f6cfed0fdd4f269e492170ffa1a4c9da53c98fda4f241cb83a10fea455c9e18fbf14e21fac3f6911513c6374480d91af0fde29148dc9027147e294c8868e21278627dc80f8e7d1f023ad493b87f1021207b40bd902b0fd2475c0a18fff1b9240bc81893c9072e0e848ab87f926f23f245e586971b664e2c6634db38d2e05ec5fd8b0f0fea2e2c31886930d161a54913870f183a36cc8788bdd07ba3fdc5a6834117d649ba7dfc7f30ff23f247708697212d4f0e3fe8693278543c63fa90f108ae3efc3208dc0a7934f243fd91570fe233543f9933307f646fc3fc533399aa1fcc3f893c902f61fac0f687fb22ae1fb408491d702864ccc34b86931b263db48df87f89edb0db41b38f6d0ff23e6476687830bfe4b7266ad3c9242e1fc49e4817b0fd607b43f6911513c6451c80d91af0fde29148dc9027147e294c8868dc9205e29c4710903117b61fec8ab810913ee475c8159167203e33540a187f9179639f46428e971f021a5c349868b1d6a30745b192771daa37c47fe90a906ce4e0c3f34ffd97f646fc9738afb25562c0c9c18ffd1dfa2c7c80590351e224ce49e38f4d0dd62e2a9c3c31925314f1e592922504e235826e5cb3326714f263fe869326654e569ca87e8a017255c3f387e912da402c8c99398a78b49cc66f5399a6023d1c6e75333a6664e628abd1572789377e6e78ddf2791455e90b87cd0ff94ed69da87f89ef73ce457d53c58fda1de45fd93c51ef64f1437593c50d261ff434586970fda1fe484b87eb0fe204248eb814326be038c7128bcb26f205ec538911513c6455c80d91af0fde29148dc9027147e294c8868e211b963e0475a9277183a1de45fd8dc9205e40c45c593c707420f746d987f5161e39247658bdd06820cdc5a68ecd17d634d49c3939d22614f1e5c593c50d261ff434586970fda1fe484b87eb0fe204248eb814326be38945e5817b1daa081466a81ed14e244544f19157203646bc3f78a452372409c51f8a53221a38846e58f811d6a49dc60e8b630ef22fec6e4902f20621fec5ed8e97278e0e4c7a59037215a1fe452287ef0fd62c0c5828afb26de1e0c9ce8edd1d9a1ec469d87c70eaa493451888071bba356c90150ad9dfa2c7c99c8f4d22ba1fb43f5911513c6455c80d91af0fde29148dc9027147e294c8868dc9205e29c471090310ef22fec9e286950d22372c7c08eb524ee1fc434987fd0212475c10787e902f64abc913814326be4f1c1c987f90ff63a5c5ed8b8b0d161a5c84b80e31c4a2f2c4b68ed5040a335478f81ed13ee30744468631051e1c3c940876b1dba1d6c66d87e712b23a3c8568c8722f2373c5a68b05163e47c27bdcf7b0dd62e2a7bdca710fd644544f19157203646bc3f78a452372409c51f8a53221a38846e58f811d6a49dc6e4902f20622be45818b1f206a1a4c3fe87f102f630743458b630d2e3dec1d083dd1b6639245e58bdd06822fac9ab4f7b95f21fcc31386930d1630745b1888d0ff62f6c6c987f90f0617fc74b8f7b19e635a468f8bcb1d421a849bf53c99e8e4c02901d2032601)) (q (ReplayFast.packedGroup 6 0x42489e5037a0fa42047365263a4c61fca8b6d16d0fe1388e0848e22990744347104d2d9a5a3b72802c1ed200932ee8d68ff29e5b3cb43fd4f938d161fda70fcecb10ca387a654c25f19514dee2ff86f521ee33fa8e8c7f916ee2de4889934d23a235449bd53238fde01b49918f929f9f0e9466a4c8f8fde01b46478f92a7df4fbc3f550898fce1fe437f85ff21123f3c8678d4698fb1ff470c833918f938666378c690ffa0cdc6f64c7d9c9e35043878c7f18f93ece3f68fb31aed3cbe3f687fb1e5e386465d8c829fcf0ce47f35035a06a40dc98b8b1c9e9f05ec9fe501f9baa407a7e1cfc30cde11147a7541b82f61fc2a0cc9ff235d4a6e3f4929b275e350a960cd69258145e63f386f9096645e280cd0190fdd505e31d8ee29be70fe46f9540b8fea31e463d940aa263061c8c54e27900e389c3ae91310ff539363f38ebb1c995056101820b100d4a8e95187f8a82705bc0f78f6a9fc31fec7ee88951fc149963f9844924c94b8e3fd83a125c5504637c8d90a81f294c5344c97a53e45c26e8c7f504860f746448dd09f5b1e0c7d6535b8fea2c3c79c935aa577489c34592ba991f323c64b82ec9ba30ce48398dd118fb31f47bb51958ff242348ca540d9d563c92799d2c91e65495e6f59256a8170c6c6535409a5aa44028c4cce32311501e9ab8d46a6f71fac889934b26e241c401992131f4238949bd4c8b8ffa41bc1ee87f71fee1be4645938ca31333948c44e7d93ee1fb43f589e31cf9476e3cc91db27b1427e84f87eea80b4514796d07d1c8d34fe69f85051e59500e18f88069e47354c6858de71e455006379938c9cb339643fe4fc18ff21c6483e8d470bf64bba795cff70fee1a5c96053f588aa4fd28d5c68b0fed3eb69f092ab1f5a1fca641c7ef01e6320c8d58cc7191e3caa9f7c03302a63e828e9cfe323a63df49558f9c9d3f3a7c3f74d999b321fb290dd21b27dd33e667c8fc09e6b13542698ea49f67010c3f680ef1b330e846cc4fad9f5a3eca8bec1570b121faa856c7f51bce0e84856917c98ef31ec63b87eb01c641c49af4f8986063e22686c3a51ac5386e955878520f53ece95593e11f654a3693a928c9cfb445473e4ca78fea09546534dd1996e31fc6a04e0d8fda054c7064dc18c763702681d2750f3235fa7a7c8831e9d35f66858d7d1a06351a9bfd37f0fdd440e88187faa3d31fb43fd80f3072e47a40368dd11c35370e3f487131b85441e8838e730dae351a798c7fb072a0cc4798506da0da1faa8d1c7f107f6468a72cc3dd1cb13fc67f88d0d1e694ffe3f484c70e1e342a99ac7f90e32483a7e6c47d1f993bc624386cb0d85451e8138d7b237240944fa914713c142ce3fa907f21663bc499a4fb1811e00b47d84e839e423a0c9734f33a2323ccc89253fd8fa61fc28b6c17b22d9391e72387faa7f71fac08491f6a7f31fec3cc8d589e573cac0758d44a4571fac3fc853b0f0a4fc4790922aa7ef0dfc6fb8f16a7eb19bc70453f397b61d045ee52538fe61bd492953f18ff214ec3c28d32a2fb45f46a252118fe2484478e4f05a7d2467a926c7e91e3e081c9268f5ea25f38ac7f9912e9c0b09547024f919f223c12897cf1f225e1fba9f7cd6723d93f1e3f68d670a823f1c6cc506b8c5e41aa9a4c7fd26923b2a9cbc6ff08921e3c9df4e6da63e0f7471d8e6ca09707b482553d1a7a24e5a9f6c7fd06620fe491752ffa5fe1fca7b6c3d51ed94fae3f386f908ea4f2a78bc10b2285343e68d8d0f1fd5442673d91090fdd35ee6bd8a09204e46e44f189e1108e282a9b2d3650fe93a1e74387f69fab3f543f94daf9b5e39f2800d0010fd546568ca87f8a1c733748714dc59b8a3c5a7d8cc691f614f6e6e293daa07b40f43fa4c87990e1fda8f0d1e10ff94f8e2eb93e29d63335c75853d98f324f627e1cfc30fe54e0e9c187fc9b87370c3f44e399c721fc2792c2571e493e067c087f49d1f07fc74753aba7561fe287bd0f70ff14b9697287fca0df41bc3fe53ad90ca4eb2903c091240d47ae67591ea9deb0b2c77a53cf9c9e4f3a7bac68f1ee94b8663392e09b0336045bb4c7598ea31c489253e998f631dc892506d806a41b27eac7f90f061c643fb86f51ad217fc9b1875b19fd3e767ce87eaa5e34bc43f9534f9f064d3c7ea50178fea405c1218f789fa3159c2b48fd0a15342a43f34ca79bce38a2795cf2b1906329a8eec7ef040e4772714c7f51c52208c7bc53e78f0a39029f2d1530bae3daa9f1d15326a14b7685b92dc9b0336045bc4e0d807e3832871c53f21c53ac63fa87991d61320e7958c831b314f863c287830fd600d43f953df8fea0e8402193d725654f763f5837f23ed43a687487f4a4af495c6a04ca98c7a095c84887f49d931fa40398ec89a5334ac6948d94a243377c89093009c37386c7958c8319514f6e78b8eb4a4772e0491d4efd83823bf28dec3e123794f663fa92751b2e3ddc9ebc85b1f19392e3f985ff0fe61e0c7254ffb8ffa0f748398ffa9deb0cf477a5329a2a607d47e8516182121fb2746c7f103ea3a327d8d1ad1f61340681287ed13ee27fc680510d9472469c52a910c9f6b1f9c0fa8fb4a64335b4990512d895a44b2648c24319214d8e9b187f89e2f375481289ff235e28ec78b91611cf947a63fd823f066647a2989c6ff2625348e3f58153006243029b7c7e920fa3cb422a8d7c9f87) (ReplayFast.packedGroup 6 0x51ba993c2c70d2e4c9aa24d44926014d6e581935aa11b1fcc3fc908d0fee17fc3d886f50f063b0c96693b6a5174a2c3f950838ff21ec4982907d21053d6697187fb0fde3d641038187066e44e49bf8d409bfb44649648dfca0cf2d8c833944516dd52065b1904316de2d34a235445a06a511486c4e5f9cbe51d49b8547f930a147c4c1547d8f064612876d0ed0fe951ee58787f5275251caa3ccde71f3e3512a05c23528154cb699690c0a7732c1458c93b8a6833dec9a0542194ba508452d52bf98f631e495f4ea799c63394753547799d633b4753547598e231cc95f54739dee3deca235185a30a1fca6fecdfd224951c68b18e991a8551be5f58bed2472461c3b18eda9caf16e472b50dfa49e307486f53f786624fda8b2c7830dea4efa9ebc7f51c9e4f5c8b250dda1ba1fd2a36d3e91d2151ae3ab87551db5320e6419372a8d31fec3cc8f3ca1a31ec42ff90cf0dea1a2c86490d12109508e0859422a8cf3b6c7b3544b8fd6278488c944a993332649704ff1a63e3fc2a32d33f16ad3cfe4ff8f3ea8b7291ca2d87eea7cf1fe438c93e6a8c7440486c50f18ff217fc8785461a75245d2a2fd1191dfd511e5819446a8b74ddca2d545da6ee4e3aa23d0e3288d383e7a58e0ea4671fbc03983e124654b363fc87b10d2a35a476192cc9c3f387c7554df79bee0dd29efc7f504860c849ef4f059bba4c0457d87f31cbe3c146d0536186624d843fc500f8fde291c73d900ea2eb3bdc8ba933ca41739ec905545b949e516673d92d6a8af28c4a1a52d59cbe1b7496a5455a7724bc2a29d22922493e7e0a9803f1f3d36be5818daea8a31fc41fe943c9c73155c71c5143823a450a788cb051e21513e78f85e91c55488e34b86931fed3e9e5ab8b591cbe2d3c37a8afa9f571fec7d588631f4d4b6670393bea2171fc4044910a9f6f02540bc8fb6a0f71fac085837f20f54b1e5f5876317d9508e1bf942299230f746484ea79d4e4b1c3f98f4b0fe94afe95f92d9244551366e594452671512e9cf9372a8933ccc9b954479dee4cf4a22d3171631510e7d88d40a8831fd415183191ef150fe349921d1cb14cee3fb8d691d494bfe22692fe9bab375499d89f7203d50f63f8809d041e38aa6c9d0711b263512a1dc9f7273d3b9e7fb87f921323b9aa1cd31f07be3f7a97ec7f90bf64bf2a1bd301224a4dcaa1ad38f25ae3ad4a19ce7b1e01327e3f68043041e327a711d1b927fa40944f0896d12ae07e471154318fd225b48c9901c9e7f46bc7838dd29c234dcc7838ddca28f08ec71453318212378a983d07105e20bdc94c51ed8fda083c8f64cd799ae1fd498393309e833d049374d1b9c42323a8d3cda9234d3f6e7ed86d10d9e351a689cd131a363f2a6d5c0431b5546162ff86f51f893c065229372a06f1fbc5238e7b149e455a6e9cdd3267627dc9cf4c8393c64e7a910d01b26ee48844f05029a052320a816cdd91b5240bc680902ca80b50143fd4f239e461fd266eccdd206d35c69fe8d70a67b2cd499e50d9966a436299ccb35267140d659990d8a4ef49dc81a50e3a4ee2c7a8dad1b5206936be8da8b1ea5a3299c9684eb594ce3ad26bdcd7b147937266bd8dc8a04f409c51e4da9a04e28fa6ecd0271b91460e8c18dd89bbb460c6ee501ba30628ea6eacdd5203540966ea90249ba7374c80d4f579eae36a28f4c07123d132ee65d87f0a00b40143f85107a20e1fda9f5c4c127d537166e28daea00340043f34f2f9e5e1fba76cced90fed50b608c942c9d8f3b1c3fd4d31822234c2711ce230fe14bee3cc92fa9be737cc3fe5413a8261fc2898d1310fe14936107924c9f6309647d84ce199c2438a81ed03d223939d673a87e89c3f1ff41f0818b059a387a758ccd91d61471e34691c6990740bc641502d9c424b3a641cc83259d3b8e31a8ee2a7fb374c8124ee388ae3b8a8dbd1b727f9503e3f78a471cf6503a8dbc7d3236d34063f78a451e8e503a8dbd1b72372409c5388ddb1a0240b47808dd312da1f548c24d3ba04e34066e48a3f205d46de3e991b7204a409c6e48a711bb640bc6808a3ea36f46dc6e9896d1a761f4c8a38e109a7746dc6e9896d13ee35ec69d8e1194e2376c044902d041238428dbc9e102121fb29cccd7b1462372451e902ea05b29143f78dc9205a40bc7a38a31147947d68fa816302ca362a6b2cd65216538c63f881ed1c61404680893989a1b085c1938d0ca7334e648db4fd389da13ac7e9529fa4524a7c79f8efea0071a4c801542f8c7a097c3774d3f9a7e3942797c7ed040e061c08e8f2e9db31ec476c542d81be039c19f8fbc9d8f0f747634ec19d821ff2695c7f1011244fa67cccf91fa547965f58bed0eca479479987eb244344543f653b9a77248848804d259a4a34ac76e53b7a19e33fa6d4cda9276d50ae91384b91c55415e3fe82c724853a4e3458e92a67f440499f931720ad358e1cf8d62a8534c04a13cc75259245c2a00c7032801509638c8ee69f671fb43f8820f1f663912974c7bb25d139863878e60a847097c1fc83749a630cfc6984f2f8fda1fbc3fd83971e5d3dae8a985d51ed5380e6c7805f1c0550862e181c50fdd507e5bb86d516f147b63f6804323d950763f587851b29323e58887f5206a40e46f491b4994345fc6bf51bd81121fbc1048187237a01cc1f08321046a32846478d45018600f4060513d8fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac0fa91310fde38540849163006a3b1c7fd87f90f6217fc3c1871925464e247128f9d04f2443c98c8ead1b0a49427fdce150fa652743f587f102121fdc913808d1f6200d40fa87fb25c60f747fd8243226e3b3474590b704f21fe49f78f9d1c4a3f8c84d8f151d861dcc8664ec78fa61fc47d8949d0fd600d43fb81f502123a3478d910f0ff242dc13c87b10f0647dc7ce8143027e38949518ec6a4a304fc7de4d658fee1f4ca4e87eb0fe2042437a81f5226238543fa870f1aca1a5c166885f058e0b2c928920722963c6c9088f1f098a4c3c88193f520fe4312881cc670fee1f4ca4e87eb0fe207d489887ef1c2a458c3fc87b11d86440a6b2ce150fea1f4ca4e87eb0fe21c3c3fb86f503ea44c43f790d71aca3b348fe9227240e1a447a793f50ff243142ff878308fa465476c845721653d3e3fb87fb07ba3d3c91150b39a3246ea8fec7d3293a1fac3f881091c61440e3fc87830fee17fca4e87eb006a1f4c3f881f502124e249ce8143028204fc71291031f3a09b48fe4d659c2a1fd43e9949d0fd61fc4084870f0fee1bd40fa91310fde435c90c8ff5261e4c7c1ee87fb0f321f1c9fa8d652166120c23e85b91e3e179c9358fef21f649449138d6908ae46ec7048d190a0e18fc33692611f954cd63ab911e9e934c24a44cbfb2911447e6d3936ea9233ab478d4cdb8e1e12b466d4d65a7ea3594843549d91161fdca4e9491242e447aa48d2a50fe5447e3e987f1223e081c0c391ff0212278408d94911bd6047c7a490e117f60f843fb949d293638543e687c10f8e403477387f917964a9484c87990f2a1da474b853b15f61fd45888edd236e3d2c81d875727e640e45c5933519fa17647058f6b1e6e37fc3829227237a1bba99ac7d30fe2527488f8207030e47fc08f83e121c2046ca488deb0f9a3b9c3cc87f520762e2c7a58b110fee4a9457d91b720721da480690990ff214ec76e93f30eae27dc74b879524ea4d5c5e5926d266a1f1c3e0810913c23d245fd949b1c2a4f9c74a941314e21bc437c923712b22d34a0c9311203e39748d390371db61bc43538dff246e1724a2d8fcd090a45daa09d1bd2826393c0f78fff26364d92a09d11f0fa61fc410386ef244e504a8deca710fe21a2c5b191bd169a25b472e8dd321be469c7cc4f499e921fcca4e92a50fed3d26a4e8e150fa6447c3fb91631e9252546a787f1030e081c90b91ff2922046c75692709e93485c3e9911f293a384c3fb8e1522c6499c3e387cd0fe2061c87083e1040e47fca48811f023637ac7738ecb0f3222543ca8ecd0ff24f9c3fa93350a761e1424185b9207617dc76e87c103de45443ab8edb1ffe3f347a48ead0d4e1a7c11d8d9ca23f52743f78e130fee38543e987f10ff24a9438c853b0f621e143f9911f1dba4cd43aa8757216e458c3e39151292a3c849208e412162352424181ef294a04743e083fb22163b6c77a848324823c8470991510e1e527c22b8cf123761f042838da69deb3f343fa86d3073a095c77a8da71b0a4a3ca5384831db6519c7b1870519de382c89454a7867e0dd2a52c7ef0906458c7908e1324ce1f1c3ab8755284a1f0439e873f1db63fac7e686d31b4d4a76386929c9be31c343458df09fd3179c7f44ef18f763bc26b2cd650fdd527e709924122a2527a98ec3a526394c36986948aa6df1d5c3aa946726dd528e3f7907f03de49aaa4ec7cd29395286906947aa93b1f4c3f89217293a1fec70c94a1059a46b41ee928f25c2326c0cf8ff8a94352743fd92171c320f743e987f119323ab48cb531d84224c72a4fc4571b814e6e345939aa93b1f4c0bd87f0a93746e49fe89e121ae25b2a46d48d1ba9519e2419466a9332fec78654978f6248aaa4ace132927499c790917a9ceb2fcc6da4ea38fe20ff47514da78bce17b4404511f8ff21c8c88f548b9b6a522aa29d37328a63842963cbcb222148e691c92c71b4e20242f38e74a917399ca454ce199c2351aa47d3091d2e523a8bdd15122f552463f88117031a47fa70ad2170fa61fa43f8820f011238528bbd3a91606520458c90472202413483391769de3183c3848ef09dbf46b48ff4f399b96513479c8edea91f4134a44548d9e0e5062a42d0532909522e7aa8e3c9d4f2dac75393669ae3374c7838d70a1bf40fc875904721bd52268298bf3290b521471e54879e2645de829924f22ee38f2a42cf0d1ea945de8bb8f54a35f2f3c8d7504f961e1fd481c8f7b2369396e5bf8e5a9b8f371c82754839b8e2f928f7d1ef209d46be8f78be499bb2dc45c2504396de410a817cb6f170937666ec902e9b9337248175053983a414a733cc1d1ccd3d5660e8f54a1a343443f95361a1324d8266cccd919b936e66338db8993332643fe519998ca46628f4c82b23d13dce7b987f8a7eb4fd43fa4f599eb21fb27e1cfc30fe54f5e38793d6a2cb189c8b24e579cae1fba66bccd919ad502ea0587f49f233e443f75331a6621fc2a16c17f2859460e80d91829a6305fc6984fb198ca3ec2a30d46128f5406e6ea901aa2d31e648b44d719ae246ba842d0cf2109511672e9040a81350245ab535b8fe62be49ad4f738bfa1d947b94d418eea4eda686c3db1a1944e63fa87fb0c621e649da8d7d1c114a6e3f4870f25354c9e99387f6a6f71fcc90e937b0fed36ae0378daaa8df1fac0a881f72181369e91c92c71b4e) (q (ReplayFast.packedGroup 6 0x374c88a8a71241a50ec9bb5491867a0cfca48532d8fa629c4a4e87eb222a278c86b896d1ba638543f787f70ff227dc9cf9377241a053c0a9934d0f9a3a5c5c58bcb293636a46808e21205a359484c87f117f64cb4046922720e62f6c3e094730ff23a643cc870f0f8e1ec48b193630f0640543ab875521e2447c679866b22c951ce57d94730e1e1f043cc87c71e7a36443ab87550de2447aa39cb63236a2c0c871944d21be2d34a39532da93a1fac3e987f1021238c27d0c7f70fa652743f587f10212359476d8fb10f9a1fe43d88035213207d47d08fa3265a0e141c18c9b216e37aca4893c9196e32d4a0d87d3293a1fac86b87f70ff200d46b290990f621fc408481f51f623e8c7d083871c4a3e0c70a87ef248a1f1c38787c1233e489c9b78f1f23ad467e3e987f1293a1fac0848e30a8375104a4e87d30fd61fc4084941b23fe3b5486a52458fe204243fd92e3066e524276dd2171aca3b6ca4e87eb248a055c0a78e150fa61fc43fa870f14e2526c4f190d712da374c6d48d011c4240b48278b0f1d422e2c5e587f90fde359484c87f7222a3a5c3e687991f72467c8438afb25e6372c7b0808f011a489c755907327822fec5ed93b51a8e27dc9cf9377241a3bc48bb4f61a93a1fac3e987f1021238c276dc7fb067252743f587d30fe204246b287fb066e3ab47184ef18d163bc2843c7f90fea3a643cc87c70e1e1ec48b19363273a1e0c84387570eaa14cc878848322a2115c3e08edb1ec1491670a87d3293a1fac3f881090fea1c3c86b87f70ff21ec43f780351aca42640fa8fa11f464cb41c38e25193617dc7c192450f8e1e643ab87550f8243b47f6922727824dbc88f908310ee1b4c2838fcc9fdb1fd438787ef0fe207d49358f1d26de4c3c8a88fed0a8638b47e952458fa652743f587f1021235943fd83371d5a38c2750c7d322d9359690b8d64a4cf4b8c6f64d658fa652743f587f103ea44c43f787f7021238546b286270fe6458c31886390c76499c3fa8efb1a9a3ec46f594910476443c3fc90b70f623b0c2998ea10ede491471d92ac9acb1f346b25491a9221fc26b2c7d3293a1fac3f88d6502121fcc78d8fb126f64d3c92891ff207636e46f5503b8fa652743f587f102121fcc0fa925123fe3d2c538949b13c6435c4b68dd3226240b46d48d011c422bec8da8b1125e6372c3fc87f70f6236e47fb83dd17b61fc43f581f51ffe023408491ff0ff21c6474b903b17163c945fd8f4b179600d469a8e1d0476443c5a690b71dee4cb40a78141028647447bb912321bd36e663787eb021236e409f9378a4a31f4c0bd87f0a69f1fe49bd87191c2a1f4ca4e87eb0fe204246b287f303ea44c43f787c71e363ec43fb87b1006a435c387934f02f61fc29a7d1ff1ffe3c7c91387c126de474c85b934f0d2e37ac8c08fad1f0638949289212a69f1fdc3fc87b1293a1fac01a87d30fe207d438c8e1502123ffc91391ff1e3e1c3c86b91310fde1f1c3e0936f23a617f485b808d0f323fdc887931f07ba39b4a218fdf269e4a4ca38865b0ed6342c8dd925d1b814dee3e987f11aca1fcc78d8fb10ff64b8c8f04f1b8fee1fe43d887d3293a1fac3f881091aca1fcc0fa91310fde435c70a87f50e1e3c6c047922726f61c643cc93c11ab21a5c1658deb2632353478f947108ae335c68486052106351c9558fb902ae47da6acce150fa652743f590d70fe207d489887ef02121fd43878f1b244e4dec9e087990ff21c643fb8e991ab21f4c0bd87f09ab347fc7fb8f1f263e0f746ac929320ca44e422b8efaa7831fd422a93c11c114dee3e9949d0fd61fc478d808f0ff64dec1658deb1b0a42529bdc7fb07ba392278dd49d0fd61f4c3f881091c6135963e687f71c2a359478d8697058e1bd43fc908d0f621e0c6a484c526f637ac73092e30fe93c6e6b287d3293a1fac3f881f522621fbc3fb810921ae385478d87f90f6217fc3c18ec7011e458c37a922724a64bac76c87c725161c649518d5326c6430471290711f3a08d47fa8f1b0fee1f4c3f88d651d8e1bd476c928b1aa652743f587f90f6207d408485ff0f064bac38c90c120e208d48c2814f1e324a8c7128f9d28de43dc929808f22621fbc86b8e15263e0f641ea8ef30ff21ec438c93630eae17fc9d587ef22c61e0c9878d8520fe45bc6a7873f21e233cc8df8ea90f8236fa779d1ff2432050c0a08ef3199e4e1c7c64ff59fea4c747608ccf1a9e4c1c878915919de46ec3e0946a9b7f356c6d34ed98fa61fc46b28f1b1d8e023c3fd92e323c13bce3fc86f521961e0c8c292270e1e194c77991bb08fa346476c4ec78ff21e0c3fb85ff0f621f4ca4e87eb0fe207d489887ef021238547468f1d24d64c3c37a90cb25d63b1c3fc87fb07ba090c6df8e8b1ace04fc72b8fa322b63f8a78dcd650fa652743f587f103ea44c43f787f721ae38543fa8f1b0dea1c3c91392070f821f1c3fc87b10bfe1e0c6b592cd0cd6115c8dd8df50e3234fc9b14df58ff60f747244f1b8fa652743f587f1021238c2763d07f25155216820923d208e2f3c8288be117ea52126b2cd650fee1f4ca4e87eb0fe204240fa91310fde38548b180351f6240ec763869710be0b2c6f58f1b1b0a1f043e38d4d25c61fe49138df51b6617fc3c1871921161c14951938926c6167c2d08e511a7e055c7f44ec78fa61fc47d887f7293a) (ReplayFast.packedGroup 6 0x2f2c67f87e912da464c256939b1cfa460ca238e652132521488b90cf1d9a4d241668e81200a45ac7ea8bdca90b31e43f8948502121fb2a42cb8b14e2255c8128a31204e1f9c3fc87f30c4e31e437e87cd29021fdc85f89e31baa44347108af9169a33fc4b687e9232639f4a2384ad27362d8c8658e9521d6493c1ee8e6516062f2c6d08ddb236a39743c185ff1df23e4c5fd8e3123ae3c7c7ea8bdd21be4c245f58bed230e3624a4287651aa651d45b58b571b9a440466d915c9fab42641a483471faa3b349a4921d059a31f49c64fd58fee1fcc313939d26c63f543a08d1f25cd39963f987830fee17fc77c86270dfa4b1491193b71cca422a67fc7f118f207b481581090fd952063e68f9317f61fcc31387e717161fe44ab90251462368457c8a711bb631e43f881ed204e45848158e310fd225b493991931a823cec71091b50fee2d3485f939b1cba278c73e8b032902438c67f9421220a4c049789067249e35bc5e5948e99ff29c44ab90251462409c63c87f103da1fcc3fc87fb22c240ac6a08f3b1c422be45a6896d0fce1fa48c986270fee42fc73e94471c6249cc9cd8b631b42376c8da8e5d0dfa432c74b8bdb0f9a3e4c5fd8b8b1d2a2f2c86f4d418fce1fa48c9896d12ae28e46b887ec9f271fcc31387e70dfa1fe43c18f9306621fdc2ff943f258a35027c9cc790fe204543f986270fce1bf43fc878303da1fec38c8f930eb61fdc85f926326c63b7497f8cff25893e4e3fc87fb0e323a5c5ed87cd0fce31e48d187e92326360c9398f271e3e25b43f881150fe6189c37e8b8b0f06255c8128a311b422be45388ddb03da409c7c98b630fee2d345e590bf0bfe498c86589e31df24bfc74a8dd5221a39f47108b03288e46d4871944d208643ac823924f209a4c245f9948b224e2f3c91e8b6b16ae4d6c7e0836924ca32946a393bd1aa644046e68b1919be2c4267fce2506d23d727e0c7f30c4e1fdc86585ff0e321e0c9628fd5273a3f0467f8d1d1a42400c7f89222a4cb1fcc31386fd24ca36946978e2525fe3d727c9c7e90dfa3e4c89650c38fd21c348614c798ff21fcc3f587e708921fdc37f8e4aa24f1fec5ed8e97224d31c66388c78a85328c44f08a451bba1fbc3f594291b9d38d63f88d771c69423e8a985d7205531e63f78c79211e20fc89a50d785a20b4c3f891ad28a1434698090d11aae3bfaa2ac78722d13bbe4ab896d286238426e6c7ef1cf6291c5188dcd1bba3bbca2a4d4b9a9601c40c881bea9371fc49248cbaa16b42d43f8545f8fde081c0b790a69e531fc46bb913e9c2f385c79454358a864502868ca310fde291c73d90d0a453255c88492291462255c4f08dd514721faca1a945f19d637f277fc9e112ae1f9ca258efea8bf28c44ab89e11baa28e43f587e72212517ca1a50d1a8a64c029e2c7f102124a547188f1f27893e762558f9c9a2b13f468a4f9d8bd2337a64bc1e9192d45de0f681091f45403e12183dd06b9408e1f2816f040e03cc0e19022a29f1f9c256914f1011442651889e11baa28e43f591831b9a4b5c8ce8a31286a4b5c8848dfca8ab28c48809455257e4494807516b96c62be43f98b110fea437c5bb8b79222650cc36e916b25ae45da81ecb111d6a446c81e50fb96d651d49b34e8d94b629747a191fb0b8e366a94ad2950fe141c617382df1d9542163f883fb227d34a66948d46a13705ec6494dab8fd2083c04a8daa9b43409c6ec4ebb9be23aea64bc1f122fd45d677b9175257e51d498a92d6a863255ca1887e6a86750cc3fb54379462444c9a59433286d44865188957203e4dcc89087e6a5a338fc90e93b10fed50cea10927f239d381e7039396a68f4d1c6a3530d97e64c32a47c7fb17b6523a8abd15728664b4276dcedb16ad334666887f2a24344846738c96a9072f44a415341961e1fd49a08da09a4747bc8288e9717b93bfe77f8ddca0b748f491d911320b6417264bca312602325c8084f39a7523ce2907c7f9241e17dc915549da93a1f343fe4edba7724d6a6b2c7cd0ff9527644587d30fe252743f581f51aca485c8984d65a42e1fdc3e9949d0fd6359476d87f30ff21e0c37a90c921321ec42ff87f103ea042469193631e2a426c71292eb1f4642146a990711d1a1f3487d8b8b257e3e741b48bfb1b1243445e5949b13c6435c4b68dd31b5237645388af91bb6340471091b51c2a483458190e3289a528c047808d265a41cc5888bdb22ed528e3f894a3261e3c72746c7f10ff60ce419b82391d5a3a340a1813f1f5543eea4e87eb1aa641c43f787d30fe207d40848e1507fa024487d8ea324d6050c09f930f20fe1fec11c8faa9db71f4c3f8949d0fd607d476d921722613b6e90b8edb0fa61fc47d88ea114e2526ca4e89e30fd6435c4b68dd31b52340471081091aca49147d09491265a2c4490693a91db63d2c3e98a71293652744f187eb21ae25b46e9902d1b52340471087f102123a847d88d65248a3e84a48932d191e372ca1d808d20e62f6c9138b1117f638540a787f90fde055c7dc8e9102a64d343fb87cd1d2e2e2c5e58a45222a447458887eb0fe204247d8949117f6054c0a7934d0ff2491474b8b8b17964e6c5b190df169a45d288ecafb223a45dc81a870d0d164adc82086ef13ee25648238ddf209a3e9ca43543b8fa652743f587f1021238c2906d49d13c61f4c3f590d712da))) (q (q (ReplayFast.packedGroup 6 0x336c3f4515f87f6457aa29d4530ff53bbe77787eca2ef45dc3f5529da53a1fa2708ce110fd9466663391989f3b3e743f452219ae24882767d1870fde4c4c0b987ed0fea39143f487fb0fce3b3c8c387ef262605cc3fd83df0fda0b1c3e987f1040e0ff4a4d4ecf8fa618c43f89217040e3b3c70c92d126fe064c8d68f68a93732649bf8e1929354eee0b987d30fe2485c915c1ed2315461e3e69186a0f31fac83c83831b154e3e6b889f7203a48849c787eca3970b1c1fe83dd19321f4c0bd93491c3206748e5504fa062413a783ce212052413a8c3d1870ff14e3e9c78f072305461e761931302f6461c3f387f71d861fd472287ed26261fec91587d3277636ea915c7f71c8a1fa48c391630f621f9c8a49313095a1fd43878ec3242e1be43fd8c8b213248ac0f687e70ff64c4c3fa87ed1c8a1fa4256870f1d861fdc8c38b4d12ae40944b691931ae236a44fb901d24423cec6ec87d314e23884818904f1cba485c6458b630df234548c594a121bd48ae3f387eb1d6e177c9155187a62639143f487e7095a1fd431887f7230e504416387f70fce1be472287e9095a1fec98987f50fda3b0c3e9918727761fac75b89e10e1e34543458c87232629c465d8b4d12ae40944b68d711b5227dc80e92211e763884a3d8a312052413c79c8f45208218c4a08921717f62c3c5ee8c7926923b345e5928925da47ec80893b916ae3c4c824904d20a638f47aa8f0d17e64c246db905f1e0a0f7470c8a451b7a352a9ddc6310fd212b4a08921702124eec837518792ae4094722896d0fce1fa48c98d711b5227dc80e92211e761f4c5388e21197628c4814904f1e722d34a3d8b0f27524c4c25687f50e1e3b0c3fb92170df234543f68bfb17ba1fec63c8b6307ba322c8218bcb2132437c3f58eb72046461c58293b916ae419c5b59049209a414c71e8f551e1a2fcc984924f252236dc5c58afb1d2a0b1c92185ff0a6e3afa86fd0990ff62f2c98983dd17f639143f48bdd18f21f9c08493c52776461c5c5914b21be1a5c5bc8e9526e249b434f8e1b219d3b0e3e987f09bf3189c15493969b7748143fb868b0df21fac2ef847f0f6236ec3c28df925123b0c8f58efb1a8634dc67050bda17a1f9a6fcc7f70f6237e27a1cf431b3645c2830cbdd17a22f845fa906129154d1e9a387f69c8b39143f64ee79cb23b9a722c7d31c893dfea0e8f7f09a2385c7524e458fe2083c989817b0ff60f7490b87cd1c32391416691ad1e1238ac04c8d7720e64b840cc92189c8b38643f8820f269232646bb8fff1c8a066c8f991aca2bf0cc48af51498fee1ec43489148a6d72bec9b54def9bde46c47b250d192ae278480f8a4714624342989c7cd0ff93c163f387e9232625b458787f512ae4d0488c8f050bfe4c4c70351338fda04240f687e90e2644cc72f8d149c0f18847034cbb94621fb44ab902513ee523451c896d2862515a6ddc7eb0bbe36ea85ec43d217935c66b887eca2bf095c8af5359866a03bc0bb9358a047278451889f70fda4044a1490231bf9352e7ff87f107ca03cc1038d4b19753ce63fa8b0f1e7136ee2ad8dba9ac708441f18d62a8a71eec9a151418a821eec3ad87990e32450277fceff1aae514a6c4d11324794d763f587ed222a27dc4f18a7126624d7263ccc791b121ff40bd87d30fe1362663c87d10fe205ec95451178fd22fac5f691171b121d9466d8f1f1c1937764ab87e70fd225b48c98ddca2c327dc3f687e70fd2464c7775457a8ae4454884530da6124c3272fd27320e931e663c87cd0ff942364f18dce9df31fc4201943ca25712b4895942a9a2b34543f44ecf840e3b3a66ac21119a949a610791ad1c554a465b19290a4ab1c643f3847f0f624d8c92a90c50da649a263cc7f90fe6189c3f38c790fee17fc3c18ef9211931e690b8c78a5234a4472f8db6a6871fec3ad934298f31f4c63c87f122c23e4ca408c7925a64eec91752d38fce1fcc3fb86ff0ff217fc63c91d71e3e38c493987f103da52049698f930f061fec38c8fc318f252049fc8de30fd93f0e3fa87ed0c423f0c8c587ef19a233fc867931f1d9a415a9fcc7f90ff61c643f987f70bfe1fc4a408c791c6202848eb8f930f0607b41638ed527f235543ad8d27219e3b747668e250342324c0d28db119563c2a9fcc7f1290231e471893f916c628c40f692d31a82291452787ef0ff2255c8128af914e2409c79d8e21169a1fdc3f391d71e3e49cc6688b1125e645d44ab90251462368457c8a711bb6409c63c87f103da52049698d411e7638848da8b4d1cba410c7c98bcb149e1fec3f387f30fee1bfc3fc85ff0fd2464c8eb8f1f12da1e0c3138ef9217e432c7e089e31d2a4eb46ee90eb17f640f48248b571cee523a668ccdf19a14fe63f787f90ff61c643fb8c7923ae3c7c3f881ed29024b4c3f487f30f061eec24693f90a82349c7f553f98ff61fbc3dd8c790fe207b4a4092d30ff21c643f391d71e3e38c43f4848d24e61fcc3c186fd0c4e0c2418293f90e1a4a749d190c31c6e351c93a8eaf0bf639fc8318fc499ff1fec3cc93c526893e4e3fc87210fe61e0c3f386fd0c4e1fcc3fb85ff0d261e8c9db53f98fd24fe466d54818fce31e43f986fd0f9a52045a68957204a28c46d08af914e2376c81387f90c4e1fdc85f89e31baa443471091b51cba1e0c2ff8ef91f262fec5c583dd1c32) (ReplayFast.packedGroup 6 0x1f9c25687f10ffa04243fb86f908fe05bc7f9913122a64ca485d8cfb25fe1f9c3fb86f91c8a1fe484190c50f623312920c7ed0fd6490489e87e8a4831bac3fa870f0c6239143cc87cd0fd61fb43fb87c10f8e49043f78eed287a3ac43dd848d1fde51c43fc543d8f9a1ff43f8817b14e227dc4ab89e3203e52348128da90fda1fac88a93771c422d343e692410fde3d1c522927d25ae51ec6ec904f16c639743fb87f50fce1c3c25687f102121be423f943d26ba345476d8b6b205e1fe47528b630f8e1f043f387f70df2391463c87f9179649548248afb25aa3d248e58bdaa5ab2c3c3fa8b4d0fee36dc9d38b7722264b5482e52418fce1fdc25687fd0fe2042437c847f02de3fcc8989153265242ec67d92ff060e1fdc0b787fd0fce1be472283e1218a420c9368cc5a55636b466250b9a1d6493c7a4520f8ff21ec472287190fce177c90793e7094e3d62863c7e70fee11fc5a68e450ff22f2c38c87b1208e3d2492790eb205e2ddc5bc8b6b0dba4d9c7888afb0f06431c85c4e139c8a384c3f386f9272242f492052698fd21fc46d59268a6271ff48398c8a9db72c3c76d505b961e416c3fa4ecfa6ce2c4488d4f498ff22f2c74b8f489c8b39143e987f09c8b1f9c72287e918f23b3c98987f70ff60cc4a1887ef030e3c5c1fd8e010d2e37cc37c8ca9095a0f7c7fc914b271a1fd47278e19059a0e54798824327ae46a41ba8ca3199a3de4a20837b1bce50549914df38ff64c4ca1887ef1d9e0cc40c38df31e2f4c4ca1887ef02e63c5c3f58ecf0ff60cc472287e90fce3cbc71c87ed1e3e47a46634f2f9d9e4c4ca1887fb06623cba78bc7f726261a4c76792170ff60cc472287e918f21f9c1bf86f919523c5c3f6531d9ad24ec2917cf1128ca2daa9ebc7f5071e0a947bc5409a812348a8c3c6dd1a454fde8398ff69eb31f9c2ef90f4a67f518c7bd933ea7db35bc9f64ecf8f9a4c4ca188ecf1eb21f4c3f854318f9a50c271cce390fe136d65f78db4a8631fb4a1893f7230e1fec98983310fa61fc40bd93d69c931f4c3f84f49a09a3d22a18d4310ff14e069798ef721d6412482690531c7a3d5482193091b6e2dac3e9936714e24e02a18cc79230e39143f487e70fee50c495b82551c921fac3c287fb0fda0e849fb931307ba090c97182c7063648bc84b83370fa61fc498e817b24923b5493686f91ffe1a2c2569153192e4a2487a829f1c524d1c75785371a4a44bc08f8d94a863255c81287e71c8a1fa48c9896d1ae236a472489e120361fac3c287f7230e1fec3f68b4d27ee31e47a58dd926262d8c1ee87d30fe229c40bd8e21179640c4a1893f70ff61fdc3f387eb26261fc40bd8e1907ba461c98e92e304860e8472287e918f20954163831b2492455437c8ed524da0ba47ff84ad0dce1bac6c69153192e43d414f8eaf007e49bc8dd8ee9289e3cd4739811f1c8617f47265431971612b437c93d71d6e4264a18888b0df21fa425687eb0f0a1c3c8488ee31a2a1a5490e86911ad249b479085311a6634a476e54319622323ca18914922c6177ca4b543192ae40943f38e450fd2464c4b68d711b52278480d8e210fd62f743fd8cbb204651849d4936d1b964d9c8238d22a7db4144a4452c7a1c63bdc875924f1ade4db49b38b6b247a4b1a724c7ed1c9239143f487e70fee4fb495b4e49a30e1fec3f683a10fee4fdc72287e9262631e43f383dd1c9212b437c87d30fe2042498e94311d6e1e140bd92951c62459c9eb8f1f213237443e987f102f61e1444587c70f821be43f484ad07ba1c3c8488ee31a2a1a5490e86911ad249b479085311dd63b9c76e8d331a5a197466d8e6f23761d848a64dd19ba2393c18c938d243a49b476a9349079e45fc86a9299070635747d7835f1d5e3b749018f7d282e14c4351933aa8631f9c72487d311161fdc37c8b4d28614b1e9aa905120a64b1c71e54319c8a27dca1889570fce1fa48c9896d1ae240946d487ed222a4ddc6ec8a711c4240c44f193db24ee4fdc3fd931307ba461c3f8931d021212b45c58b63074231e47a58bdd02f631dc94a8e3122ce2f2c78f8207148a402c8718ef71b96411c9eb91450fce39143f484ad1716461c3fd87ed07424fdc9898bdd18f21c3c8488d15243a445c9a4904d079e414c83c91d4a28b2c446e8936d1c9e4d9c8a28d22a3ab475471e53d78fce39143f484ad26264b8c3fd8243074231e46f693d7191539263f693eda6261fec3e9938aa3ab43ac92791d49b131fb44fb8d88a58f3d5496394989b1344546e753d780824f5a9fbd21726254d669ac93f6a30f1fdc3fd9313230e0cc43fa8e450fd21f9c6c487fb27da461a6c4c70f095a1be46c4938d243a0f747244d89a6260fec761538b8fe20ff4084817b03da4e2c83751d5a612410c7aa4d2396d6337492793091a46414c71e8f55208652648ea8d89222137166e29011160a3c3a676cce719da37c2a46d025291a1fb279fc7ed27fa3cfaa4ccbf5293136d65fa8db49ccf2fcc733504397e65262871cb0521c5414e5fd9052a0432fec8104dcb9b96410a99cd3392085397672e9042a07f372c81f50d9a67240fa820cdcb20813cee99c9040a037406c79d5377a6ee3cea99fd33f21b1416682c9340a6df4dbc3f45121a242402a91cd2390fd1519ea3387e89d7713f475d51cba3961ff2934d2690fe14886910945699b7)) (q (ReplayFast.packedGroup 6 0x43465c587ed021243428d7cbcb16d641248d74ca78fa61fac761921718f23d2c5388ca70fce45e43f484ad0e1e345472287990ff21c6418d82c70fda4a549e2938b1e3e3cb47f28d9f0cb64c7c87c9214994f2e2c4ab90251e8e28c4813896d0fce1fa48c98d71221a38846d092cf13c639f493b87eb03da1fb46c4810921c63bdc86850ad863645e472287f90e3231e45bb8b792226473c9a686dd1bce42b46538ce5007e367c6818f2ca0f31f9c3f491790fea41e4256870f1a2a1fdc771c7f90f0a391497d87e70e3212b477187990df23a6475b8e8320fa11d47e88edca7032d8c7a691cf217141e63fa87e90fce12b438787d30f9a4fb663c8f47242e1fc43f587ed02121f9c4ab89e3238225b43f4919314e248840f69025146236848138d71221a44548c19157209e2d8c72287f90e321fdc5a693ed16c6255c8128f4714623684813896d0fce1fa48c98d71221a1fb43f5911513c647048c19157209e2d34538922128f639743fb87f1242e4a5410882051e3e05ec08487f91c8a1fd48bc93c51a2a41f43cc8b0f0e323a5c63c8cbf058e4e2c83c8ed5276a3f945e5922523f64c7c9c0926d26c62bea9f6d1d128f62e2c85c5355a49e4d549f650d196c639143fc871918f2474485c541d8a625072844c7d3242e4a528bcd1790f9a1ff28bcc7d322f14bf672283e1058e49b497e9088a2f31fb463c917921a2485c7a850d18fda1fbc8bc87f1040e1fdc8689217252a1faa8bccb4d18f21fdc3f787ed0fe2081c7a39217252a1fac3f491790fea3d2c5388e7b148e28c44f08ddd2602255c4b687e7232635c486992d716224db49b39025204e503c71094611b424b3c93b90e31e761fe472289f722921bfc2568eb70f9a05cc74b83e127a231c45c5939b1bfa2d8c82c8b6b20ba33749d3923b1ade2f2c8f75149a2921f343fe51498fa61fdc3f68c7922921fac6d790d1242e3d463fa87ef0fe2081c0b983e11ea248cc85383211f2a38d46f38253228d38d63f881731c6a4c0c8d68191274943463fc87850fde1fb43f881730fce1be472287190f323a6497d921726421f043e38f212256423c23a90a920673f4476e4daf95f6255c8128f471462409ca078a711c421fbc73d8a47229227846ea90d325ae36bc5a694470ff239143f589f7203e368481991b50fda05cc3f387f70df23a5c63c87e912da464c2568eb721a23c44a328f3b22f21fd458890771e96417c66e93690fde45243f687eb0fee1fa48bc87e7095a1be475b87f1040e0ff49e8536997164adc9278b6326d235bc1f08dc718e237f495394832086408485d87cd1ea94f463f787ed0ff2391463c83e1058e502c85593d11aa24f9a8bcc7e7095a1fe43c286f91c8a1c6474c92fb0f821f1c790917908ea3a6c7e88edca2931fbc3f687f1040e485c94a536996222d8c57d87ef1cf6291c96b936927a72d8c91e923b286e4f4a8d7cdb727e13d1e3e98f46a31f511c85ccbcb288a42e28f5c7f71c8a1f9c3fc90830f6247aa852c7f1031e025471550bd896e42f277fc9f712ae278480f8eff0fd9436658787f521b240fc7bdcf7b22354cfe58787f526da4cfa709d367249e2dac91e91eea2c71f9c2ef87c10a761e1472287190f8e12b437c87b122c6384c75b90a5231d47be8f791af229138be3f484fd08a246ea764cbdb1e913e0e826924f1f05483e3fc8e450fce1be48548edca173411c85c53f18ff22f2c74b91ef1f074c248a4d05320863d5485dc7d51c79519678894649e8f3d1c3f687f12176083c3fb87c10fce177c37c847f1c8a1fe49ab87190f621e1429d91491f064fc49e5920f24e612cc25b8e131d063b243f7520f8ff239143f387f70df21f1c85453cb8fce12b49e550bb8fee3d1c3f385df0fd212b437c90bb241e1f9c7a385df0fd212b43fb86f9217611fc7178f591c8a15ec841c7f90e32420a7a3c7d51e8e391438c87f89e8f1f343fe87eb0fda1fc40848f470fd2083c8eb4f478f9a1ff43f8817b18f23d1c7a593370f9a1ff43fb914b0d2e44f43f392b716c612b48c98b8b13ee255c4f1901f291a40946d487ed0fd644549bb8dd914e2388481887f102121be45a68e4518ee4a540f68ed523a2081c108820f148a25b480593db21c649dc77b903f218e2f6c1ee824326920f3c0cf935f25320c641778c91260d3d1e3fa870f12ae40944fb948d1b5237644f1901f0fda1fac88a937714e2388482793371e8e39143fc8e97179644f43f387f7256e2d8c2568b8b0f9a1ff43f88109169a31e49dd8c77252a07b452291d11e3e083c93e91f119be462480592d7208e431476d947b15f62dac789905b1b6e46bc6e39488a66f1f343fe87ed0fd61fc408487ef040e475a8a5cc790fce12b43fb86f9227a452c3fa8f4b13ee255c4f1901f291a40946d487ed0fd644549bb8dd914e238848188c8f16224adc5b18b8b0f9a1ff45a68e450ff22f2c74b933715f64bcc77b8e5d208e49043f88109040e475a920c7ef148a3d1c93e92d722364d9c5b58cdd249e3d248f78bdb20a64f7c71e900b1eaa41dc821905d247646ba89ec7ed0fd644f43759240a27b44f43f452418f9a1fc43fe817b0fda1fac3e692411fe61f9c3fb86f90ff21ec499b8dad0fee4f243f687f10fd604248b38c7904aa1f343fe82c719aa38c279dcf3b191a4ce2718ced5197e38c48bf8f889fe7) (ReplayFast.packedGroup 6 0x1f042568e450f8e1be45a68719190a42e2777c7e70ff21fdc3e087e9095a39143e386f9169a1c6474b8eef17964d9c8238b6b19ba493c8f7923d190b2ddc5bc941f1d2a1b6487a93cb0bba1aac3568c849ac70c6c3f883fd1c8a31e41d082431ac651049a44c7398f21fd43f68ec31dc631da63dcc7b18e605cc10a83e100e63a727a4cf491c894d2616387f107fa05ec76a83dd1c324d24075906f19320d149248fff2496064c0cc8fa49b47368c73f529f8df21a2c9c64f018f9a3c243fe50138fa6404c3fc8e451e021fb43f38e49041e1fdc954817b0f821e1437c8719253e1a2c90b888b0f8e4a548e38d9724e612cc9c893e5255e14c48038f7e9b2f365c3fb929f11161a2c3f386f90dde393c3fb87e7253e365c95b8e450ff2222c8e387cd2552485c8098f010fda40cc3fa80430d163924107817b0f0a1be438c8c791f9e1b0475284751e424b9c93a91db1a064ccc17182e51bce3b547658f71018e460a94fc957204a3d1c51890270ff2391478089f7291a44345388e212052404c3f687e71c92083c3fb92a902f61e1437c8b4d0e3231e46cb8b8b20661fd45888c8f27be3d2c5ed92170f9a222c94a929f20261fe47228f010fda010c63c8f4b0fce1fdc3c28b4d0e32340c154939715f64bcc77b9380a53f4c84973908f0ab615546b48f4d27024a7c77b946125e6442457d896f22564e3427491f8a8bb5174a2c50338ff239143f687e71c92083c954817b0f821e1437c87190f323a6497d921726421f1c790942b211e11d485490329b2f1fe49548f011c9205ec72287ed0f0a404c38c8c7928a20c7408f9321022e046c97d8d9727b2340c3fa823b1eae379a780d0130fa61fac3f692a90fe204240f68f08a8b351647808eb4a5671fb402192b3069e3662809d2a9202649b43f387e922f64adc3fb517b8fa645ec3fb5013a0261fdc93687e90fce1fac8688bdb256e1f4c3e6938b0fd949b695487f718f243445ed926d0fda0e847589315202e2e2c3e687e70fd2464c7a387f91c8a1f4c5388cbb12ae4094518902712da35c48868e211b424b3c93b8b631e963e049a68b11275240fc724817b1d2e485c4458bcb1dde411ca318b4d21d6384a777c7e90fce12b437c8eb71e8e1f048c987d314e232ec4fb8e4912da28c44ab93b326da3bbc811922b1489460e1e7917ea02f0f74163831b202d49b675887f5262b3b8c3fb4eb19d624aa2a3ad2bf28ea4c52758c7ed21a22f6c75887cd209e0e8463c926d1f024d344ab90251e8e28c4813896d0fce1fa48c98d71221a36844f1918323821fac88a91572062323c5888f4b17162d8c5e58b4d23e2411c3e98e7d9e8e25b44ab87e70fd2464c4f191c114e239f45189183204a409c6b8910d0fd644548ab8b8b1c8a1fe474b8b4d28c243ac92791ef247a2dac83c9366a4db255c8128f471462409c4b687e70fd2464c6b8910d1b42278c8c191c10fd61fb488a9157206243445ed8eb10f9a12b45c583dd16c645e472287f90e323a5c63c870f0c6234543fb8b4d0fa63b0c9d88a7102f607b40849217243a39f48e88bcb278a49b493b91f120fa411c9b18afb288e43ac92791ef247a2dac6c49464a20f1ea4883504f9d860f7490b87d31e8e25b44ab87e70fd2464c4f191c11cfa2f2c3f687eb021207b40bd9025146236848138d71221a460c88a9157209e45e43fa84ad0e1e34543188b0f17162d8c72287f90e323a5c63c93c5252a459c3fb8b4d20fa08449d891d128f647c490e90eb208e3b2c76a926d249e0f3c912936326d647ba758d0d117b61fac3e687ed0fa64e2a868d2a90fa643443f387e91d624adc3fb4eb19d6243443fb917b9c8a4d5ca0ec7e90fce12b437c8eb71c8a45e467687f90fda1c343f883fd02f6351c75d93eb253a43d48dd8f1f22a633dc94a8f690dda047c8e3941d22f53ac686892a90fa61fac3fb87cd1d621f9c3f492b7058e485c63c8cbf22f2123472287f90e321fc40bd8ed50fda4e2c94a84ad1e3e081410893a31e8245fc6814eb1a42e1f9c3f492b722f2123472287bb0ff21c643fa87ed1d621e64307871320d644cc3e487c30bd212ac9168def26de50d2899c7f1278a4e2c8998f2ca1a3434495453b38fce1fe48bc87d314e21f1c9b6911b26022bec9cb93b31aae3a3283cc7e70fd2464c4b68f4712ae36249b650d1a42e1f9c8688f470ff21fdc4ab90251462409c4b687e9232635c48868e450e321f4c5388e21197636849679277169a3b8c588946120f22e2c3c287cd270141e686887d30fda1f343fb907928163b8c856540b9e8e1fe472287ed18f21fdc3f38e4902f60ff4771940b16220b1c4fb87850fd212b45a68f4b16c6255c8128a31204e25b48c98d71221a1c646d08a711c424b3c65d927728c247c48758bcb20921f0444593f11b6e2dac9b3936d22362bec2ff939727664c048b08a4507c24cc497e90ab13c23f245058dcea76745e43e38a5b14ba4ecc2e3867f0d02453a771c7e70fd212b48bc870f1a2a3b8a868c7d320f21fdc5a687cd194e2c443f389570fd640947a38a31204e25b43f491931ae244346d087f114e207b471092cf1cfa323ca30921721a22d8c4ab90251e8e28c4813896d0fce1fa48c98d71221a29c47108da1259e41e43fb8b4d0f9a329c6478b111cfa518472e8c791e9639143f6935d215a4db48759367235d)))) (q (q (ReplayFast.packedGroup 6 0x3af43bc876d1dba38942968f5d1a0e4c72645c7ed0fd631c43fc87cd0fce1fdc37c92a918f2391479287f50f321fa438784ad0e32322c7f2931f24464a1a7f2cd150fd23f949a285e9278931c663887ed25521fbc1f0937d24661f4c1f093511e52064c165833d079531c663887d30fe131c63fb87ef07c21fb463892a90fd231fc3f587e70df212b475b93e321ea517c3fc8c792112387c3f687ef07c24aa43f48c7f0fd61f9c256908927c643d482b4e1f8fea095c1ce8de722f235fc76692c50082387a82bc7e70df212b475b8e4527ce18c4766905725a142263f386f90fd212b475b8e450ff24aa43f793e321ea1e8c9f34c7f840e1f4c7935179a7ce391295acf55247a4ad473a4dc99af63722a03c799276a501a954d2a922f231fc84487ed20261fdc63d8c7920661fd412991c71c0a36ac8d651798fa61fc28e3c7e70ff2391438c90130c7a1fdc63d91c7211231e463f87d320661fd412a87c70faa094c3f6820f0f8205ec34586f922f21eec7d9908f285642a494f8e4f251a367c35f93d91d4a4b6ca12528d9c8e3f746b3928ca1131fac84487ec98f731ec5a687f716c631fc8098957204a3d1c51890271c8a31e40bd91c10fd627843e98dd50fda27dc5389033221a083c80f90291c421fd458893df191e09541298bdb17161f543e68fcf24520b348d68f09216a07c493493e9193e51741c994611b1642e2934cf4718fe1fdc8e087eb0f9a1f5463c90130ff21e1472287d320661fd40bd9229059a1fb412991ad0fce49a412a8b8b27be2f6c4ab89e11baa4094518902714e240a48868e21191e2c444fb901f169a1c64852938098f71f4c3f852298fce3d1c0bd901323821fac3e987ed0fee31fc81987f518f2094c3ea92690f9a09545c593df17b63d2c4ab89e11baa4094518902714e240a48868e21191e2c444fb901f169a2d8c91493e924fe31eca2e8a45275251849b98dcb26024db49b38b6b19ba3d22914cc7f0fee47043f587cd0faa31e48098f470ff21e1472287d320661fd412a8b8b0fda4f7c5ed895713c237548128a31204e29c4814910d1c42323c58889f7203e05ec3f386f9169a1c6491487f91c8a1fb4021832118f2404c129820f0e321f9c9908117235a476c6bb8fb723e601bc11a93e51a8a4c2c7015229a14a4e02934d273095a49a29c0c96f270248a4a3050a5a3821fac3f387f70df23adc63f87c70f9a1f5463c90131e8e1fe43c28e450fa640cc3fa825517161fb49ef8bdb1e96255c4f08dd5204a28c48138a71205244347108c8f162227dc80f820f0f8205ec5a68719214a423c70e90f5241e4e049f38ef728c24b14979945d193a2bec505928d0ac646fa8e0c7ed211331fc107908898ff1fa463f8e058e1a404c8bc87f91c8a31e43f387f70df24adc676868b04aa38143fa845522824d1a63fc9570fce1fa48c9896d1ae240947a38a31204e404c63f87eb0fa629c481487ed13c24704910910d1c4249dc724817b0f9a2d8c63c87f7169a3b8c3fa8b111e9609549d494611716372c3ea8eef17b64e146aa91eea70b2d8c3e68c7f0fd61fdc7718b1118f21fd47a5901304aa2e2c7a387e71c9205ec3fc8e450fda1fa48c989570f0a1f4c538896d13c2470491090251462409c6b8910d1c424ea48149277169a51846e587190faa3bbc5ed938098ff1f4c7a38c79202631fc3fa825904a64e1412a8b8b1e962c443f387f7169a1f345b18957204a28c481387e9232625b46b8910d0c7a39143f88a7103da40a471090390fda04243ea87c12316291473e8cbb22c251849d98e5d26ce2dac66e924f1ade3bbc5ed93f09cfb3d1c63c90131e96255c3f387e9232625b46b890251462409c538902920721fc412a8b8b169a1fdc3e68b631c8a1fe438c8c77179647448f890471cf93bbe3fc87850fee404c31e8e450e323d347774c7f9d8607b43e987e70fee3b0c63c8ee30fda31dc3f484ad0e1e404c90b817b169a1f347ff830918fe413c145828d194e2f6c1ee8c892625413e3f387e9095a1fdc7618c791dc61fb463b870f0f9a413c5ed93eca0274aa43e98e451e8e45e480987f7283a1fc43f68c7918ee51fc81987f50f9a3d2c5388957204a28c481389f7291a44347109029191e2c447a2820f169a49fc9f487e718f64f7ca288a4517b62e2c95b90d312de4b5c9d4946120821f5494a89e122424db49b38f13249e35bc9f8547f94e2255c8128f471462409c3fc8e450fe231e480987ed18ee27dca46910d1c4240a43f387f70f8250741078b4d24fe4fa46aa8e9716c640cc63d87f51622323c9ef8a451e962f6c86992d728c239743e6945117161f5444587c7252a278480f937326024db49639367283e3b4474a8b6b28fe33749aa93d324764e5c82e868720b2453c4b7545180861fc463c901318ee083c0bd8e450ff21c641fe9451013a435c7e793211ffe3b5464b8d02a83b1f4ca0e4f49a49e35bc7a4541d8fda1fa43fb90131aaa31e43f387f118ee50744ab896d0fce1fa48c98d71204a3d1c518902714e240a48868e210fda31e480987f118ee32ec93b87f702f631cc7a58b4d1aaa2d8c7718b1128c239743ea87cd11164d243e687ed18f2404c3f88c770fee3b8c3f387f90f8231cc3f484ad1c8a1f1c37c8d550e32358c5ed8c8528154d265c58eef17b647baa0ed41d256d47be3f387f90fee) (q (ReplayFast.packedGroup 6 0xcc419e833f1d5649248cc92a9023a1f9c1fe817b22563a1c3f48e3321ea322c34586f91bc24d5c7224de19cc637847ba87eea0ab1f9c7228c8b0ff24aa408e87190fea183c34586f90e1a3fdc6f2879919d64c7c82a8cf91d5e341483e87531fbe0e5c7e35423a552047463c87eb23323aaca1153e3a7c6457c7b44e6399161a2c3f386f90ff239147198e6321ea1fbc67693469d0f3a1c954817b0fda04743e98ef89d0f1fb43e9916c9aeb1fcc3fc878f254635d429b8e86a0971fcc31393b6a333028c1fc87eb03da4664017904b02823b12675cce319d54cf677b933d262e3dea6bcc7eb06fe41b27b7d49d1ac94f569ea82ad1edd497e3f8925f1ffd45466a191511af14ede3fb86f5276d4726a3687d11a55497e3fd83971c8a02340478ead24be4722769c96d0fd228c4a2e92d7203a508476953bf8f1e19bc9df53b78ff21fcc2ff93b69f3b4d8c3fb4ceb8fee322c34587e70df21fe46748ceb268d37863fb87f919161f9c6f08d049b871f4c3f84f7599161fa438987e709561fe472287bb1eea34546e18f9d08ae42049a193450c9e3f626b2cd6524e61fb26b2cd650ff21fb48f587f519161c2495487f70d161f9c37c921718f250bc23f8e450c1e3a9436587d30fe242f419891430c621e649558cf9210542f695487ed0fa61fc408e91eb0fea322c3f392171c8a42f496d87192346475c78f8207272a1fba85ec7d319161fdc3f3847f0d161be475286cb23d61fd490b8e450fd6177c85e8cfb20fa37ec90287ed25521fc40bd8e4526a2081c0ca8719227d48163f792052102514a89fcc8b1c8a47ac3fa860f28a61e647c752738fce12e425687e924e64aa4a36913e9f1f4b7ca1c8f8ea56b446c927936726124ad2733d3091ccd457e78f929d0fdd47ae8f5946d1aca322c9548c790fce1dd43b887d30fe21fb48af81ed2346360c94a913124e63c7c3fc93a30fdd47ae3fb92a90ef21db43f387eb0bbe51b46b28c8b0fa61be434587f10fda05ec08e87f923d644ac8004e679cce44446da8de8a56b399c5b592b51c795116a228f13208e493c826930920a6410c6f4cf551c7b51b471e4ea7a2362d8c753549da93a1fb29b6d36d28ca37a49b34ea79d4e33948174e618dea3982764cec90ff54b1e5a692c716f2411c5a694610fee4db49639367230e2dda69acded1c32044c69a4f83971640e4a308e5d21d63e0a9b8cb8b288a3c4c7c150fb96c62d345c59461223639748178f83a08e3e0a817cb63169a1fdc875902f21f64dc29dfc447277d3a9e5a6944722362d343fb90eb205e3a9c74a53b1a73e5172708c08d011e481c90e927aa45f511c875924f261241448298e3d1eaa410ca4c91e5222248f49b9922ea8db485c3e687fca413022491392090fd1512e4b689e1273e512c4b687e926e651b47084dd59e7e37544b793b112b148be980922e9917322c3e687fca1b32c3c9d490d8a57f3b6c9b392bf28ee51d4a244c71a8ea4c0285ec7e70df242f2645d2171915509e96b942728b9322e645817b0fa61fc2645c7f7191631c43fc92a91c8a31e492387f504ae0c843f693df25ea0e748ec87d31b3e08ec11a8f8105460a943f88f29023a083c66a942d067e42d4815921b1a8a07c464b919b278e3db41e68e2724321ee47f052a5a8c23bdca2e92f314624a9457d52db8f323912923c7d30fda1fe43f38c8b25521fc48d1913f023a1fac9138099012a423c75592c50fd639143fc8e990fce1be438c878526ae1f049e692470fd61f9c80092db19f5491e3e38d47248e1f9c23d86f90ff2483c9188d110a6234646b48f3499171fdc6458c710fda501c3fa92a90fa629c44ab90250fce1fa48c9896d1ae236a43fc9163146244347109029191e1be42568eb71c8a31e412b839d1f02392466a8b11023a1c643c28e9717962d8c5a69305067a0cfc1988bdb0f9a339c8bc917126e241f476691f11dba4dd4884946121d641248268e3f058e1a5c6f5938d00824f3c3b88e469c7f2d8c5388957204a35c46d4910d1c42518487589e117b631e495482571e9639143fc8e9717963b5471f8a451dfe27dc980936d26ce2dac6db93091cce38f47aa8e7517de444491e8e5b1716417492490591ffe3efc91a9282a60b4aa43f38e49023a1fd43e990b50ff21f0437c84ad1d6e39149ab839d19aa31e412b87c70e321e14962837527ce4c141bd90f5279617743e69219079a3ae48bf8d5b1afe39447578edd1efa505c29886a30d56477a9bace2503da15dc2bc93750341339e954833f067a1f9c3fc87c10fd2458c72293570df21f1c38c87851c9212b467390f527964fac8a985dd1c66363c9248e2f0e0a394476e8e250a620684a498ecd26a538be3f386f90fd239149ab8ce727961fe43c284ad1c5e4e346b486a30d4a35d2a03c7e70fd212b43878d150fee39143fc87190f0a1f9c25692a90df23adc720940706624b12645cc710fda322c7618b4d13ee1f4c63c87f51e962c443fc8c710fda322c3e692a906622f6c4ab90250fce1fa48c9896d1ae236a44f1901b0fd6445483d8d3b1c8a3a5c5e58b630fe229c49d68c7f18ee38849ed8b8b148a4d34818927728c2377c8f890eb26da411c9279367209a4c32761ce450fd21fe4954833121321fac0858c7906fe1f9c256870f0c621e649da8d150fee3b0c0f687d3275a3c9c9e28f1f20fa) (ReplayFast.packedGroup 6 0x33d48a08dfa9a2b3da48c487f50c621fd41fd87ed023a3a1c64587e702f644aca0887f698ff1fdc3f986f50bfe38649628d750ff546267b492bb24f21fb2685cf1f0bd247fa9ffc7e90e1e4ffc68592271ce1352691384c7232d4b2e3e992caa5771f349acc7f51d0e1fa43878f6907f61fdc3f6817b26b24aec84c8331067a0cfc7558d490fce322c67584ad1d0a183c8c48c7f0fee1a2c37c87e9095a1c3c68a8ced28a64d1a63fc7ef18fe46e43f5915321ea41f43cc8f8f26c250e40c98d6720e23e4295dd3590fda05ec7b4811d0fee1fd43f4870f07f61f4c95d9197259647fc04792270fde3c7c96293f50e3247843e3876d0f82424c9b791c2a7eb1fd47b487f70fda4d643e993f50fe63dbc5a68e9714e20fec08e817b216a2bec95d8e87232e489c96587ef23fe3c7c6ec87e90e1e123494e914121dd37665b1896d27fa28c48138dd91bb62c3c66482110fd248641e6922520722f2c9628a45011e1c3c5c58bdb0f8e1c643cc876d0f824dbc9408edd1efa391c71290b71b3e47349ab92a119b625646b8910d21a638849798ef71b96411c82691cf06e205147de9256a39f473c51893fd204e35c48868e2125e63bdc6ec8ddb2072372c823904d06ee0dfc6c5910921d64ad28e7cdf7285a27dc8e7901d21d6509c95a51899e3e081c92691890fde1954a024d499a923a1c74c817b023a1fa438783fb03de4a3c75690a120ea079c26387ef0f9648b490087f325824c9c2a185cf0f8a3e5c9b78d731cda44ec76552019a9204749008eaf02824a6c73593dca5771fa474387e7256e322a9fac17b0fee1fa41fd87f51d0e189c9fa92bb1d0a465c3f353f58fee17fc37a87e907f6189c3fa870f27ea04740bd8e9919164b148cb92cb23fe384491392071e3e4c7c1ee869519b21fbc3f487f51a86115c70486691afa1c649a14cd9a63e1fbc3f4870f0a8633646878e691f954d663e987ed1ede28c43fa8f691d0e1fa438787f726b227843f58e4503de05ec1fd87fb27060e5c198811d14e242d48cb918d23fe023c9138a4504223f9c637942d212603bc7128e5907ba50fc8f39219258a497c7d483cf032e0b7416a90f3244a296c5bb8e6117ba2e2c5e5896d27fa409c6e9910d1e0e2d345b191f1208e388486992d728f643ac927930920a21fec3fb87f50fd21c3c5878afb22361e14989936713ee3dcc4ac8b6b1e664a9c91e90609fcf1fb47b4817b07f639148cb808f0ff60cc46f653598ff60cc4722817b07f63a1c9ac8fe70fe634d41ee8f2aa1df1eec3458ef121dd46e63e9918c9ed31fdc4fb87ed0fa629c4954949d14623da44f191b9204e3a1c3fa93f70c6237548868e211e0e1fac8db87190f8e1f343e0946d02f607bc5878b8b1ffe4e840849295231644540479227240e25b478f87ef148a1bd436f939f26de1fcc57d945d26e6332c63b92f322362f2ca3491d116c643648238ec9249e43ac99f8c7128c53da63fa8e87236e3a643cc87191d2e4fdc3e387cd0f8251b43e98a71255252740bd81ef146218c45c58785284a4c843f689f70aaa3c84738902b1ed235ec8f1808f240e1fa44b68f1f040e1bd436f86f91e7e1fbc5228afb12b24434783848926de434c7108cf51dba2f2c7a68e250ac615ac74a8a0b13c2512c5a68ed3273e4afc5ed907325c247828dbd46d0fa64aa40bd91b713ee1fd431892a90fa651b43e087cd0f8e4844044922727ee481c3f687fb011e41cc5ee817b25ca081c8ff81171bd94b964f0896d273e2c3c74386f515f629c4954949d146246e48138dd3221a38849798f070df225640bd92e50fd607bc5c587ef148a434ca259427223637b408b92e11ed242d45e5821128ea1bd457d86f10fd21fd47a2848d24722d3495f547596c648645a683cf032e51d49128a5b1e764c0496351b7a32e1fb295fcb0f22364bcca3a92bf288948463fd87cd28da1f4c954817b1c3248447568fe70fd93fde954817b07ba38647fb83391d5a465c3f653f7a43a4fdc3c287830fe61a2c9558afb0fda4aa4a4e8a3113c646e481391b70fd63a1c3e6817b28da3b545b187d314e207bc5878fff27424454084929527f63acc9f7808f12da459c1088bcb02aa4d346658dd3256227dc3fd8bdb221a35849cf8e971c424894a2e8b4d1f054fde90e946d25521a4434a87cd0fa605ec0f787f50fda3ffc04793f7255205eca3681ef0fa61fd434a86910fda3ffc04786e50dd21f1c3e687c119961fec5ed92fb1e424aa4a4e87f51d0e487434587ed252a3c7c0bd81ef231629149d0896d0fd244545a689f716c629c45188b8b13c646e48138dd727263534954909702f607bc7ff93a123164a5475687ef1e3e38643fd92fb26de347c76e5393a21a3c1c5e58d691c424e7c22b945d1a1651ec72e90472172348ca1b8edaa7ef1fac79092fb0ff60f749fb4ccb9fce332aa3ad4471dee51d49c94fd99fb20aa48744e878fa6415682a916d0fd9392e3f984491c9541563f683fd02f641540508c6d18d63194954811d191639143f38e870fd244ac38687d321fe360c71587ef0fd63c7c2468f670fee4d5c75d5055858e1fdc74387e9255204741fe817b0f9a31e437690550ff24aa4722839d28461c6467583fd02f64aa408e87e722561fdc3fc8c8b1c8a3a1c3f487d30f0a3d3473180a31d56379472090f522a64f8a82ac7f520aa))) (q (q (ReplayFast.packedGroup 6 0x44643f6808d011e05eca3687f926b2360c3fc87b527ce1d5c6898fda9b071fec8398d82a24b3e6c836808d141244947cd906d01121fa438692270f9a1ff4743817b111607bca4e93e9141200d409387f70d164e6c95b9181197a01840d38c951f6944963f587ed235a04e409e87f70d16222c7cd906d244e02243f4870d23021f343fe8e87273644943fc94010f9a1ff4743906d1f36222c90487c71412282c2c685911bfe1ea46a992c9011a51b49f392e8a24b4fa489282331f1632e466082a11dae43747d54d83a4ce1ff2836c7cd0ffa05ec3e98f9b28da465c3f654018fa6500483687eb28da360c3e687fca0db1fac08a8f9b06fe41b492d8eac9d0b1a2c3fb5401a80205ec3e687fca80350043f68a09023a51b47cd8e850fa647fc0a18211011a46e43f78de523921fa468581ef28864fa46d1848d1ebe3abc7b391ab141605742c6859119921ddc3e387c1271a34e44048d5f0ff245b4a088257194150063e687fc9d0b3e6ca3687ed03de1f4c7ff4de59d0e1f343fe51b99f3607bca3691b8a3933e6c93c91c90ff93e6e3e68f9b0fd61fb4a3687fd02f61f9c954811d1d0e44ac63c8de504ae391464587f90eea2824505858d0ee21f1c3e987c11d0a47b46b391ab2802394496f8ceb1f653a163fe8e870fce4aa43bb8c8b0fd23a143fb4de58fce4aa464587ed023a51b43fa87cd0ffa05ec743870922564a7c3fb4f9ba22a1fb2695c7cd0ff9426e1e783cd280546466a993cd23223b7476687fd1c4a426a6d1ce4f0e1a1c243f487f5041e0224021839d04ae368a744ca0b14121c44744516d87f6465c3fc944b811a3452a01c319280546e60b791b89d6b3dbc518896d1e7e434c7698eb5222a512a675cceb0fee51b43f6916d0f9a1ff28b6c7d322da34ac7cd4ceb99d61f343fe4ceb99d6391463c87e70fee37943f5946d0fa61fc482a817b0fda04741ce935722561de495b929f0fd2471484790011fb1379692d87d30fe1496e6348c6d0f9a1ff475581151d0e51b463787f724b607b40bd94430eee1dd43e9876d1b0637943fe8c6918da3aac637811506fe1fe46fb8d15073a1fb26f2c7f30dea37ac3fc8de518fe412c372921ca4b707b43f38c8b0fa63c047cdd2b70fd13aa67548f9a98cb319463690fca43b1f4ca3687eb011a023c377921d111e1ff40bd8eab0ff2475c8c487f724b649ec6f290030d2a1a441e783cd263e334ca1f87fb239a1ff43fc87fb0fde1faca3687d323ae3c7c3fb808d231202243f481ef0f0617fc97592a31b0e38941bf8fa31f8a4324656921f1d52356c18c87190ee21f1c3e092ef06d60d9c8d990a3250a3f5a8e6c7f304ae47349ee837f006a35e438c876d195a37dc96e8cc299eb489c2638e70a887489c2e88e70a82307bc68a94110c9a196c32b817b28861c6430587ed19ea1fa46a487cd0f8e1f4c3e08fff011e41a408e92cb0eda3aac8ff87ef24323c7c9b787f71d9a4ffc7af91851dba122479287eb27ce14c4a49506982f63a1c68a94110cae1fb432c94430e3233d43f48d490f9a07bc3e98fff011e1bbc83487c10f8e182c307864d0cb64a543f48719284a4c8479091ff1e3e081c9d752958fd60424898929519961fbc5228f1f26de46ec26b895927c21fa43e98a71293a28c44b693fd204e278c6e9910d1c42434c8148bdb0fd6042488a87cd1a922d8c38c81ef17161dac4fb8ed324ee1fdc5a691851cc231dc57d91d1231d4f863bd8ee125564f847d687f320da42dc3fb8ead1bd6474c6598de499eb05ec04487d3232d510e68a94430fda1fec0bd92e3021233d2a21c7fb1a2a5044326817b0fd61e143f692e30f9a3864a2191850fed5046a0887eca75f4ebc3f754119d0e50443f4870f228237ec64581ef02f634546a486ef0f9a1f1c3e987c11ffe023c903900d20e61fec3cc923f23fe4a5499087eaa01b34540f7817b1ffe023c90387e91a921c3c90c8ecd0fee1bc49338799201a31bc08b93191e3e081c3f7936f1c8e332c97087eb1c4a3b92806c7e9201a47843f78e470eaa4cd291fc7fb1e3e081c91f87eea4cf499c3fd52078e32425c9718deaa82337ec645817b01121fb43e99196a28345043f794110fee37ec64581ef02f6345474387d3205647fc73887e91e3e023c91392070e1e39847558d3d0fe6095c3f6839d06ea1dc43ba87c723524b8c9b78e47264a4b0a8d4ccf50ff648fe9b78e46a28337ec0bd8c8b25961fb2a08c11d0fd937ee68a8dfb282237ec3f7817b03de45048dc87eca8231f9c63c92a90fee1fbc1f0817b1d0e3a14a08923f0fd2489c091812523520c84104807320323a7c7298233190145066fd87ef07c205ec8a0808f1fee0b7c6f591dd0fd93fde0bd87cd0fa63fdc3fd92b903de1e143f591310fd94ae697d92b90fd945060bd87d3232e1fb26fdcdfb255207bc0bd87f725d245043f68ef1023e439c3e98ffe9de34aa477887ed0f321c640bd87090fa650943e691970fd602240479227252a1fa4665924d08aa3cb2873c70901121f4c91387e923fe4934246845521dd4ba63f687fb2552345497192e9023641cc3e691e0a5d305ec67a4dfb82f634546fd87f725d21fec3f6811d25c633d26fdc7e702f637ec91385d1095a1fa487387ec9bf71f9c74394110fed33d63e9928f0f9a3862974c7ed02f61c2493c811d0fd212349748d0b1a92) (ReplayFast.packedGroup 6 0x1eec9598fdca42f3a1c64587f70fce4adc3f4511b8fda1fe43f8817b07f6446a707c7f51622383aa30ce8717161f4c3f892a90ff251845888631242e5042947c7f1022a4a3a707c7f315f6383a7ffc7f30ff21fc40f7817b023a3ffc635808f1d5648643138ecd0fee1bd46ba511ba896465a9dbd2c5276d4b1e3fc8e8717161fd45888f4b258d4bce9798ef716c61fe47438b8b22363a9c9b3924f16d6348c9848ce919c6414474a9296a22b27dc79f87eb13c64452743ce870fa61fc2828d0512932414a88ac7ed13ee44549d84c6d98da31a46378e53067a09746378c6918da33246578cb11a2a0e7493c817b0fa61fc293cc7d30fe243840f783fb24f249ec08e92590fde37dc3f490b523fe0f34685848d19ea09dc13c826f04ea334c7c38f4106320a7a68ac7f918da34543e987f09edf3dbc51889f70fee5084980935719054d8e3fc87190fee1d5c9b15461a2364d9ca309444a6c71ea49b14e5da7522f2c3fb8ef721723974a1b92c6a8fb1fcc313947d0fed35d62ff8d74a4171fbc523920aa08b0e0c8224fbb86263eea857c7ef02e642bc16592bd0fa63b7a95ecc8b25524af40b987d3073a095c3f8935121ca438491387e7256e4a7c3f491c51a1a325a76fc7f1232e081c0468ede9d273a4c3f8817b0fce370c38492a927861fb408e912b253d3a4e6e187e70df23a4a9e1c3fb27861fc2854ce4521521fe266ac3f7074a3352635cc6b18ca1fc2829d0531ea948fe107923ea1df1c24877548da91a3b4a9dbd3b70fe54ace95987f4a1fb43f43f84e4b8df2392a93dc17b24f54af60b987cd257949660bd87cd24b14db69b68eda9a3744348148d1a9a8f4d5c6a34f559eaa38f29ccc9f71ede4e626bdc9f71ede28c46bd4f558f9a3d52665c7cd1995399e3e68e66a4cf1f3493354458f9a5112963c7cd258d3e0e3e68f82a1f71f3487d50538f9a414aa04c7cd2811348e3e68d22a1731f3485c4e198f9a386293dc7cd24f548663e69218a15f1f348574ded8f9a37b2747c3f51d1d5276a4e8d64a5b314dc2b492d89b873a1c6e152998fd60c6418f92991d513a163f687d31d0a05ec3e687fc9d0b3a143fb91250fe61bd495d9099222a1fac9648a0b141245f457c89f71f3652745188d7b1b9251b49f48a71232e376c044808f011a489c3f4896d1d223cfc8868e21236a1f343fe8eab20e61fe45e587fb17b6189c9cd91e524c642fc2b2895928aa442458890fa9d0b3a1c3e687fca5771f347cd946d03de1ff40bd87d31ffe02340478089224a1fcc31391150fd648643fc87f71d9a17fc95d86f51aea499a892d1251f3607bca368a091d0a1f343fe87c70fa61f0478094431ce247fc3f4808f011a32b43fc91891ada1dc43ba8eab1992095c90c83cd0fda48d40a081430422426c8bf8e551cf20a7c3878d9f247d35b67cd91251d0a1f343fe87d303de51b4738808d011e1fe48c491ff1e3e510c78087c10f8e28246b687eb0f0a1fb41038143027e481c3f794271c4a3c5476e87f6a84f3e6c8928e850f9a1ff474387d314e2527451889f71af607bc780896d1e7e443471090291ada27849cf87eb28da47fc3f682070fde2914869942724ee31d496491711ce2023ca00808d0ff246249038f4b17963c7ca218b8b27d24d345b18b4d23e2411c9178b4d0fee1fe43c291e50fa629c451889f71af625b479f910d1c422f2c81487e90f821f1c44593e918ea4d345b18a0b0bfe446437286910d2a3c849738f9d1412282c2c88ecd0f52324ca338dfc9f3b3e749ce909d27e614c47c19151162144663fb85ff0dea4464964938d220e3a22917cafb245e2f6c839900923c13c565048a0b0b224b243f48c751e2a403c3fd875720fa3a24a33500fa0e6403a6b6d1150fd9449674291250fd644543f64e8582f634aa892d1251d0a1f343fe87d311163e6c0f7949d28da4fa450492c91ada1fb47ff8117027602347568deb0fee38643fc87fb0f0a3da484b942504a6340c1508de71e661d648c85125823a1fb2742c11b0fd950063fb94011d0a449470e8c6718d61f343fe8e8702f61f4c3e3888b1f3607bca368a0b14124b2488c85910b1a1fb47ff81170112489c90491ff0dbe37fc78f82070fde1edc3fc87851ed21ea490392e31c821d5c68b8fda9c3b1fac88a87eca24b4494a0087cd0ffa05ec3e98f9b03de51b43f68fff011a38747b487f8a24b3a143f687cd0ffa05eca368f9b0fa644948ff906d011e02347b390730ff61fe4505922701121fa4386924d19ee28240a1814122fa3c7c44593e928223c8c6bf8fd90fed3d9e83692270f9a1ff40bd946d1f361f4c89291ff1e3e02243f4870d040e1fbc2468f671412282c88a87eb0b22050c0a0821122e632b40468e870f821f1c44591ab241234e44048d5f24321fe41e7935928223282892cf9b20da02243f4896d244e02343e687fd1d0e05ec3e98a71293a51b49f48a09224a04a495587eb223235b43f68e91235a045c3fb939b256e2bec4ac9109169a360ca0087d314e23e6ca4e8a3113ee35ec044896d1e7e44347109447205246d404687cd0ffa3a1c6c09099066e4b9c3fc8bcb0ff62f6c95d879923ca4dc47a58ece9b07360c7cd80890f9a023c04690b70ffa37ac88792bb0ff1360e6c18ecd2431360e3e687fd1d0e3e6c445868b24121f1c5048a0b0b1a16446ff80892592)) (q (ReplayFast.packedGroup 6 0x1fe43f8817b28da391463c949d0fda465c046808f28961fcc3fb922701121fa49cd92671d2e42644b687c70f82189c37a90cb28fa4e645388af91bb628c46bd9419221a38848da8bcb0fd6445408491d7199643ec58886510c9a48faa08c7f90fe205eca368e4518f23a1ca4e87ed232e0234047944b0fe61fdc91380890fd24e6c9338e9712da189c37a90cb273229c457c8ddb146235eca0c910d1c4246d45e5941116224edc5ed909f276e2f6c7228c790fe23a1c0bd87ed28da465c04487e90fe6189c3fb86f5244e1bbc38287f9011a5044588808f2896499c84c87c721961e0c92985ff03de4e7c08491d7226215b42bc8f1f0ef63b7483e8f84a73f29c43f88e851c8a31e4a0c8e87293a28c44fb817b0fda51b48cb808912da27849cf945d0fee1fe43f986270dea432c046808f2896489c3f4939b24ce3a5c9cc8af91bb635ec8868e21236a2f2c87d509fa22a43ea83ec73f20fa1cf484f53b78fe205eca368e4518f21fb48cb808f0ff2512c3f987f721320234313878320e64eda933c7ed0ff641cc93350998fda1fe484c871924cd3916a368e44a8331fc40bd8e8513ee1fb4a0c8f3f1c4602244b64e459c8a1fe43f8817b0fda465ca25808f011a1fdc81483a120e638649338ded1996090c1ee91ad0e3203bc7de87eb06ba38943c2875d1db940a65388e87293a28c46bd89f71c8a1fc40bd87ed232e02244b68f3f221a388481487f928963d2c3f4808f011a2d343fb8e8517962e2c3fd8bdb1d2e1c647a28b6319aa49d4905811d21c233247558257216a47fc3f78a451e4a486496283751e3e1fac4f083cd279a0ddc9ab939f1d724a846c5945d24ee47c4823904d28521fe4a2587ed19aa4ac4664940304ae0224047808d0152336c8d0944105aa0b6493d542992b250a48718ef721d6493c733923d16d651949b6936715f62c446e286f50c3e4efc8fd520ba4ea3d145b187f90ff61c6474b8bdb14e23a1ca4e8a311af627dc72287f102f61fb48cb808912da3cfc8868e212052512c7a587e903de2d343fb8e8517962e2c905927721720f841038edf226247fc165825304761fac4f0811f21564d5c3c2939f279a4bec9508b111f024a949d48f83269a372c5bb8efd208e4b1c16b92f31b9e38a457d8df912b142e65388e87293a28c46bd89f71c8a1fc40bd87ed232e02244b68f3f221a3884814920b24ee3d145b187f90ff61c645ed944b1e961fa40468b4d0fee3a145e58b8b148a42e45bb8b7922264d2ca1986d90dba4cbc3fb8e450ff21fc40bd87ed232e512c7a58f4516c6482c85c8b7716f21b6417e8ed121b64d2ca0f9113148a1fbc66a8bdb0ff602240f78a71015a02a472e87f102f61fb48cb80890fd21f1c3fc87191a16179c08f91a525ce1f043ca8da69cbb39740848e8f22ce51e48fa904525f13976743949d146235ec4fb896d1e7e4434710902924ee2d343fb87f917161fac4f09357273e336c5888e5ca65f4cbc4ac901d1cba50dc58890e30c623bdca0886e11b961a848238d23281251946e28afb13c61e0c8b492d9273942e652287ef14e23a1ca4e8a311af627dc3f8817b0fda465c044896d1e7e4434710902924ee1fe43fd87191d2e2f6c3f48b4d17962e2c7c190b91622511c3cc8afb1dc24cf408f8d0aa41739143fc87f11d0e52740bd87ed232e512c7a28cd516c62f6c3fd8a71146235ec4fb808912da3cfc8868e210fd207bc5a687f71d0a2e2c88a920b28ba4d5c3e3939f13c2042474780352262342c52290d31d6a4b5c4ac8a5b14ba467493f943327aa02a43e085c728f23e7c6ab8cdb1a3642e470786271e864e5a93ace450ff21fc4a4e817b0fda465ca258f4519aa2d8c5ed87fb13ee02244b68f3f1e9607bc7428a71146249d41ce839310464c840848e8f006a459c8eb91311b163c7c3f78a4521a64cf4a4692d712b2467493f8f0327aa4cac05494031f76364a990c7ed0ff21fc4743949d02f6465ca25839d24ea1c645388a311af627dc044896d1e7e44347109029011a2d343fb8e8517161fac4f0878526424e7c97391ff28ba156c2aa820724ee35a45228e5d256e2c4299ec7f90ff61c6474b8bdb14e23a1ca4e8a311af627dc3f8817b0fda465c044896d1e7e443471090290fd202345a687f71d0a2f2c5c592771f0642e4588933d288e18c474c93b521c62beca088f6f1dc21a5466d92a11e42256484652b78c6250427a2c7f90ff63a5c5ed8a711d0e52745188d7b13ee39143f8817b0fda465c044896d1e7e4434710902928963d2c3f4808d244e2d343fb8e8517963d1434592b72736256457d91b518da52745188d7b14e227dc72287f102f61fb48cb808912da3cfc814910d1c4246d43fc87fb1d2e2f6ca258f4b011e02340f78b4d179644c45228eb5281a5182636c9e118da407c1ce945d28c131b6743949d146235ec53889f71c8a1fc40bd87ed232e02244b68f3f2052443471092270fee1fa49cd8afb236a4adc4ac870d0d163d143fc87fb1d2e2f6ca258f4b011e02345a68e8517961fac4f09357203e5174a30811d21c2095c63691ff21fa1fbc78f942d091a33b494e8d4721de3c8a722c7f70fe205ec3f687f91d0e1f9c7228c8b25523a4c37c811d0fea44ac1ce8257242e468c842820f008647b481587eb012a02646b391531d564a7c3e08719215e393c9e7870b2152) (ReplayFast.packedGroup 3 0x34ac3e987ed0ff21fc40bd8e450fe631e4a3683fb023a446c1ce9197216a31ac8ff808f1d561e0c31387f70dea17fc9298f5324ce48649628fff079a0f3c95187eb1c4a45dc94c813f028234c47ad928f04763ff2a36ce4518f21fc40bd87ed0fee51b48cb808d011e50447438bdb20e60f749114e878fee3a1ca0886950d2239143f987f102f651b463c949d0fda465c046808f0ff2512c91380890fd24e6c93393631d2e42644b687c70f82189c37a90cb0f064e645388af91bb628c46bd9419221a38848da8e85179627dca3e8f211c964bec803895916224bdc9c7948d21f551f674394110dca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008000000000040000000000000000010009000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008000000000040000000000000000010009000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008000000000040000000000000000010009000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 84, 87, 100, 174, 219, 235, 251] 0x800080008000000000040000000000000000010009000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
