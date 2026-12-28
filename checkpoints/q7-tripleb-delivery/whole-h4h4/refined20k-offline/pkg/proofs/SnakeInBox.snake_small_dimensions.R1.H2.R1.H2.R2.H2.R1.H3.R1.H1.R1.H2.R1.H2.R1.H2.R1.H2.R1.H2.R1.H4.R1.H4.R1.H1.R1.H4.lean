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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14622c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0x109145) (leaf 0x109e0c416)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd8daa248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x141852)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb9d6c236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12263d272)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf05d9256)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14b8e6)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394568a5)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11462126a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe3dc024e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14c691520)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc9d8c240)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13e84c)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfedf625e)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x173ee02a0)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 32 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238440861)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x134838)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xdedb624c)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x145683286)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x129e4c276)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf85e925a)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1696cb29a)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xb1d5c2b6)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11a62d26e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1298a2)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1488e0)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xd1d9c244)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13766727e)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x103e00260)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1816fb2a8)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x20230440841)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10ce12266)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdc5b124a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x141e7c284)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11d88a)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x125e44274)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf45e1258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1656c3298)) (leaf 0x2023f47d8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c6b8c7)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x116e2626c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe65c5388)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x15069928c)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xcdd94242)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1346614c0)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1308b0)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x17a6ed2a4)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 51 6 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 45 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 37 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3344e88d)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11161b434)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe0dba372)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x148689288)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc658523e)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12de54278)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xfbdf025c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14f8ee)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb5d64234)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11e635270)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xecdd2254)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15b6af292)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd55a3246)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13a66d280)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x106e06262)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x188f0a2ac)) (leaf 0xf616c1d81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xea1cc1a833)) (.fork (leaf 0x18628c41803) (leaf 0x2bf))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10ae0e41a)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12589a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13ee76282)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbcd722e2)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a8c4)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf25dd256)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1626bd578)) (leaf 0x1f63cc6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1722dc5a8b3)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11562326a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x128820)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x14d693524)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xcbd9031e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13365f4bc)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xffdf825e)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1776e72a2)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023e440879)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xb613425843) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdfdb836e)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x146685286)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc4581300)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12e8ac)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x16bed029c)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11a804)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11c63126e)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x149862)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x123816)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13866927e)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x105603262)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x1857032aa)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xda1ac2684b)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xb212423809) (leaf 0x10de14266)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdd5b324a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x142e7e284)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc0d7a2f2)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x13b8c6)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12d82a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x14d86a)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c728e3)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11862926c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe75c738c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15369f28e)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x122814)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13f8ce)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x102dfe260)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x17def42a6)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3544e895)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x10914b) (leaf 0x1358ba)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe2dbe24e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x149e8c288)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xc7d8830e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12fe5827a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfcdf23e2)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x150870)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb7d68236)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x139842)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xee5d53a8)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x15e6b5568)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x124818)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x108e0a264)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x18c7112ae)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622b41882d)) (.fork (leaf 0x14624c41803) (leaf 0x2bb))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10a60d418)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd9dac248)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13de74282)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbbd702de)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12363f272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf15db256)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x161ebc296)) (leaf 0x1f63cc758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee39c5b8a7)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x114e2226a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xe45c124e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14ce92522)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xcad8e240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x132e5e27c)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xff5f725e)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x176ee62a2)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xf61cc35863)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdf5b736c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x145e84286)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13c848)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf95eb25a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x14e86c)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb2d5e2ba)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11b62f26e)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1576a7290)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd259d338)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x137e6827e)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x131832)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x15587a)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 9 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xbe15c27847)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdcdb224a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14267d284)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xbfd782ee)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x126e46274)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x10a16f) (leaf 0x165ec4298)) (leaf 0x2023f460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8d3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11762744c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe6dc638a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14785e)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xced96242)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x134e624c2)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1025fd260)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x153876)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be33c4f88f)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x111e1c436)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12789e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x148e8a512)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc758723e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13d8ca)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x16fed829e)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb6d66234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f637270)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xeddd4254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x15deb4294)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd5da4346)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x10760740c)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1578fe)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 54 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xf61cc1d833)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1338b6)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdbdb024a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1428d4)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbdd742e6)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x125643274)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12c8a8)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14c8e8)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3946a8c5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13683c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe5dc4250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1468dc)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x121892)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x133e604be)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1005f93f0)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x152874)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023fc4087f)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110e1a432)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe05b9370)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x144858)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11f80e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12ce52278)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16ced229c)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb4d62234)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1388c0)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd45a1246)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x140850)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x105e04406)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1568fc)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xea1cc2a853)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xb214424809) (leaf 0x10e615266)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x12681c)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1438d6)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x11e80c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x128e4a276)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf75e725a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x168eca29a)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb0d5a2b2)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13783e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe7dc838e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1546a128e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd0d9a244)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x136e6627e)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1035ff260)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x154878)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14227c4e89b)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x113e2026a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe35bf24e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14585a)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x120810)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x130e5a27a)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x12f8ae)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x172ede2a0)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb8d6a236)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12163b272)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12b826)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x10216d) (leaf 0x15eeb656a)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd7da8248)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13be70280)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x10960b414)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x2b3)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 55 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(start h 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7e0ec1782b)) (.fork (leaf 0x18622c41803) (leaf 0x2b9))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10a60d264)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd95ab248)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1418d2)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba56d236)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x122e3e272)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf0dda256)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1616bb296)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3945a8a5)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x114621440)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe3dc037e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14ce9228a)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xca58d240)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13e8cc)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xfedf63ea)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1518f2)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xee1cc33863)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdf5b724c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x145683504)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc357f23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a64d276)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf8dea25a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1696cb594)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb255d2b8)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11ae2e26e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xe95cb252)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x156ea6290)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd1d9c336)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1376674cc)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x103e003fe)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x181efc2a8)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xba15426845)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x141e7c4f6)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbf57723a)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xb615429843) (leaf 0x126645274)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf4de2258)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x10116f) (leaf 0x1656c3584)) (leaf 0x2023f47d8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f63ac6d8cb)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11762726c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xe6dc6250)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x150e9a28c)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xce595242)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x134e6227c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x101dfc260)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x17aeee2a4)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 51 6 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3345688d)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x111e1c268)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12781e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x148e8a288)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc6d8623e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13d84a)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xfbdf03de)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x16f6d729e)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6565234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11ee36270)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xed5d3254)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14a864)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd5da4246)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a66d4d8)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x107607262)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x102a03) (leaf 0x15787e)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13224444809) (leaf 0x63e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x133836)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xdb5af24a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13f677282)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbd5732e4)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x124e42274)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12c828)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x14c868)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da394668c5)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x115623444)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1288a0)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x14685c)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x121812)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x133e6027c)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xffdf83ee)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1776e75cc)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023f44087d)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110e1a268)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x146685508)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc4d82302)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x12c651278)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfadee25c)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x16c6d129c)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb4561234)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x138840)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1498e2)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x123896)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1386694d0)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x105e04262)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x15687c)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c2884f)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xb212422809) (leaf 0x10de14426)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdd5b3364)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x142e7e4fa)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc157b2f4)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x128649276)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12d8aa)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1686c929a)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac738e3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x118e2a26c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x153ea028e)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x122894)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13666527e)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x102dfe3fa)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x17e6f52a6)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2dc4f897)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xda13425845) (leaf 0x11361f26a)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe2dbe37a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x149e8c516)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc8589310)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13065927a)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12f82e)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1508f0)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb8569236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1398c2)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xeedd63aa)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x15eeb6294)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x124898)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13b66f4dc)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10960b264)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x18ff1862e)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 49 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7a0ec1a833)) (.fork (leaf 0x18624c41803) (leaf 0x2bd))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10ae0e264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12581a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e675282)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbc5712e0)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a844)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf1ddc256)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1626bd296)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f63ac5d8ab)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x114e22442)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe45c1380)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x14d69328a)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13365f27c)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xff5f73ec)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x176ee65ca)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c440871)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110619268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x145e84506)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xc3d802fe)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12e82c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x14e8ec)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb355f2bc)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11be3026e)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x157ea8290)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd2d9e33a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x137e684ce)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1318b2)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x184f022aa)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xa213c2684b)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xa212423809) (leaf 0x10d613424)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdcdb2362)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14267d4f8)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc05792f0)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13b846)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xf5de4258)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x10c16f) (leaf 0x165ec4586)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x117e2826c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe75c7250)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1478de)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xcf597242)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13f84e)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1025fd3f8)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1538f6)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e895)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x13583a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe25bd24e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14968b288)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc758730c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f65727a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfcdf225c)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1706d929e)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11b806)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11fe38270)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xee5d5254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15e6b5294)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd65a5348)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1328b4)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x18bf102ae)) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc1c837)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdbdb035e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14167b284)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11d80a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xae15429813) (leaf 0x125643484)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf3de0258)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x164ec2298)) (leaf 0x1f636c5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de39c678c7)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1368bc)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe65c5250)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x14fe9828c)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xcd593242)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13466127c)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x130830)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1528f4)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 45 5 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 37 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2b44e88d)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11161b268)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1448d8)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11f88e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12d653278)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f86e)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb5563234)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11de34270)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15aeae292)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd4da2246)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1408d0)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x106605262)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1887092ac)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xee1cc2b853)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10e615428)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12689c)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x144e82286)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11e88c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12964b276)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf7de825a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x168eca592)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb155b2b4)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1378be)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x129822)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x148860)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd159b244)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x136e664ca)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1035ff3fc)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1548f8)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f636c5d89b)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xda14426845) (leaf 0x113e2043e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe35bf37c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14c69128a)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x120890)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13165b27a)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xfe5f525e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1736df2a0)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb956b236)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121e3c272)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12b8a6)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x14b866)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd85a9248)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13be704de)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x109e0c264)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x2b5)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 55 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(start h 2 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13926dcc147035936de0d6880d034d36d617282e119dd36ce09287a49b63162429d85b09b5f165c2cf87be9b5b188c42786269b571ecc42b87589b5318bc3158cf09b4f129c3cf4da587a61de43d34da38d061a146784da189561e7a6cfc5c10e2a1bc26cec3a91b370a941518cea9b3318943d64d97852e0a4c6754d9585360a646754d9384d609c46774d9197f6302a6a3cd471509363e6a38a829b1b351c5404d8b9a8e29fa6c4cd4714f9344e68989969b0f344c4ca4d859a26264a6c1cd1313213606689898e9a1f343c4c44d7f9a1e261a6becd0f130935ee68789829af3343c4c04d159a2a25aa6bbcd1512d135d668a89669ae734544b24d719a2a258a6b7cd3512b535b668e89029ad734744804d699a3a23fa6b3cd1d11f9359669488e09a47348c4684d639a46233a692cd251185346669288c09a5f22cc6978d191149358669788a09abf1e5c0ff4d5d8f2e035a6adc5d70e0535663d0806b1aaf0c9c0574d55854233aa6a9c4cf09a21efa6a8c7af0b7e1c543794d4f8b7e1c542f34d4d81661e826a5ca97153235262ec82110f59351e53c8cf914f5351632286470f7d350e09187a49a8307543d24d3f8e921e9402187ac98531eac1278c2904ad34f63d18533105e14c269dc7490e1934e646c806111b534de238806f0f4d34564af8cf712c1343e4be897f1a231e9407180e50f4e13e43d84d1f92da1fe44b74d1b9332266c68bc1070f49344e4c58cff1319348624680950f5134ce4a58949123a1fcc48f4d2d926602ac49a4d359a6a251449989351a4e34d46958d1d128a34b44798903122a34d468e8d29128a34b44a3892b125a247448f8911120234cc4784d27920e1fbc4844d2d926a24cc47487e511d534d669a8d2d1a3a241469588f71a4e239c69188d71a42344c68b8d1b1a3e34446878c09180e219a687cd0f10e9344668888829a3f347c4464d1b9a36226a68bcd171155344e68988ba9a4334844644d2d9a3a34ac6948d231a4a246448d89071212240c47988f511d223ac47188d1118634b468c8d151146229444f889319222242696c8b3115a22bc0568d2c9a6b34746958d29125e24c448e891f1a62245448188f51a67238446c87df11b534c648f891d120e1fac4844d2f9a5e223c67988909a5f34544494d2d895e1e8268ec8f919fa23ea695cd291a4e2392694cd291a56347468c8d15116a22dc45788a3114a227c4498c8f112134ae69288c49a53348c4694d279a4e349469088c69a4f348c46a4d25917a33ec45f4d23919633d44664d219a26347445c4d139a2e344c4544d179a36345c44c4d1b9a3e346c4454d1f9a3e34846038c0510c9348668788729a3f34444404d1d9a2634644534d139a2e344c44b4d179a36345c4444d1b9a3634746028c0310c5347668788709a37344443f4d199a26345444a4d139a2e344c4434d179a2e34646018c0110c13466687886e9a2f344443e4d159a26221468a8d1717fe2ff442e4d179a1e21aa68acd1110f1344e6898d1518022ffc42f4d159a1e21b2689c87b1a231e6c43b4d0f8f2e21a2686c009105a002a685c0091056002a684c0091052002a683c009104e002a682c0091042002a681c0091022002a680c0050f9e001a67fc0050f9a001a67ec0050f96001a67dc0050f92001a67cc0010f8e000a67bc0010f8a000a67ac0010f86000a679c0010f82000a678c79d0f321eea677c79b0f2e1ee2676c7990f3a1eda675c7970f361ed2674c00b0f2a0022673c793001533963c8800a99c71dec0054ce18ea6002a66fc751001533763a7800a99b71d340054cd98d9e002a66bc5e5000d33562f1800699a717840034cd18bbe001a667c5dd000d33362ed8006999716cc0014cc98a1a001a663c50b000d331628480069987141c0034cc18a0a001a65fc503000d32f62808006997713fc0034cb989fa001a65bc4fb000d32d62718002996713840014cb188f2001a657c477000d32b623a8006995711cc0034ca988a2001a653c44f000d329622680069947112c0034ca18892001a64fc447000d327622280069937110c0034c998882001a64bc43f000d325620e80029927106c0014c918832000a647c4170005323600384150009322e00384130009322600384110009321e003840f00093216003840d0009320e003840b000932060018409000131fe0018407000131f60018405000131ee0018403000131e60018401000131de00183ff000131d600483fd001531ce1fc800898e30fdc0044c6f87b60022636c3d9001131ae1cd800898d30e640044c6786620022632c32f0011318e10e800498c3086c0024c5f8432001262ec2170009316e0f7800098b307b40004c5783d6000262ac1e70011314e077800498a303b40024c4f81d60012626c0e90009312e07380049893032c0004c4781920002622c0c70001310e0628000988302040024c3f80fe001261ec07d000930ee03d8004987301e40024c3780ee001261ac075000930ce0398004986301c40024c2f80a60002616c04f000930ae02680049853012c0024c2780920012612c0250001308e0028023000d30860028021000d307e002801f000d3076002801d000d306e002801b000d30660028019000d305e00080170005305600080150005304e00080130005304600080110005303e000800f00053036000800d0005) (q (ReplayFast.packedGroup 6 0xd43d584350f4535d66ba8ee312a625544a589491a66349c77189531a6625244a58955098e1e8449a893912463aec4838d211211349e3cf80b50f4224cc49c89231d76348e483849712113b8e7718d23126a24cc6938d2312663bbc7718eed1d7624944858d671d4e34e46b18d191d72358444e87d3113d3bbe69189331dc61e7c48f89231dda3aea693c91d1246349c75d4eed920e02144844eeb85b236d417182df027a05043de4ee9821e1e8a773c231046a33aa75cceb91161348e691893c9d573aac5e94ee59d562f42771cd23127d34e669c88dc9d4f3a9c4764ee18c1e1eaa76fc7ad04260e2472d4edd975e1d2c5d84edb95da09cc5774ed999fa1184348847a9daf28842bc8a229dab2cb43438b2e9da728842bf8a229da31b143d04ecf94be35bc52e4ecd945e28c45108a23142a203c5064ecb95da18c45774ec98aca1e9a763c2530f553b163d582570fa2094a730ce61087a1e82761c28906060ada760c09307d206ba75fc1290f493af63d480fd036e06aa6dfc7a708de36fa697c5130a3233b26b7cd6f1a5e077c3d24d2f8b561e826b7c7a903a607643d385af0f4134b63d481bf1c5134c63d481bf034a34760af815d19d534ae23784b29bf737ec3d94d2981fa38a269ac2630f5935ae679841e9b9303546e487a29adb1eac2f687330c2531266248c5b19d534563d384f50ae615a2687c6570ca633b2689c2e305be1ef268fcaed04fa2bba75bceb71a3e344c6878d7712f634546b68d6b1a6a34a46958d1d12b625244ae89071a6234b448489071296252446c88db013612743cf4d2d91c223d46968909120e252c4a488e911d602a425687a09a5b240c4788901122e24ac69689409ad735ac4888d6f1a66249a6b6cd6f1a6635b449589431a6a257268fcd1b13493ade4dc89b71d6e269c68f89a89d6f35dc4bb8d7f1b0e349668d89a29aef35dc6928d2312863adc6b6892c9a4b2564691893d126624d44ab894b0fea2522691ceb71252249c6988ebb9ad2243275bcd691ad6244a6b4cd691d6e3aec6918d251d7234ba75dcd3911bd3ade75388ee9d733ae475b87a1115a10f44574eb98f5a1e94457804711593ade4568e61115d3ad65358d0314d93ace5528d01154d3ac6559860915693abe75787a116ae0cac5aa4eaf96aa38045ab4ead9d5a1ebc5d3874117493ab63d58ead0f5e2e943a18ba69d5b1e8c5d28379174d3aae3d78bcf1ce22f326b2cbeb1a162fb2754cbf31a1a2fd26b6cd6b122e35b47538d2b11e535ae6b58ea91a723592754cea711e1346e4cc8d1b0f52146c4cd4d4b9532352c3d88215152d3a9e4748d3711d53a964a4894b09be13646784ea395ce2be457d8aed15de2b8440d8ad69d43016402a4e9f851607dc15b4e9d8846128a626c7a5024631340924e9b99e233f46774e99840e08c40f84e978c761efa74ac7ad0c3e18a421c8e9119e218d43df4e918c663a42749c45d0ab53a4631c8cf09d1f1cd43964e8d88fe108c20f4e8b88fa11fc6764e898bda1ccc3964e87850a18c43d54e858f5e1bcc42686f49d070a1c13f8cee9d031eac1bc8c289cab1e9c72a8e7f80ca33ba6aac29d1aa939f60c287a69cf730c461a816e9cf339c43d74e77875e1eca62fc2d518be0b6273ac6dd0dbe33b2739c52f0f45345e68b85170f5139c63af83c10f6532ae3d084b7195639be2608cf09cdb0db41b787bc9cd712a43cf4e698fc205ca733c18b01a605d2732c14900a9398e2fe860319d9398602287a49cbf021c0448cea9cbb0d0419f8cea9cb71eb413182670fb238043d04e598c86192c6784cab8f4212dc65584b29caf1bbc3d74e5582fa06046278e53831a33ba728c4db09ba1efa727c7170e261c4438a8cf109aa135c3df4e4d97161c645c64e4b8d1e1a446784e49907e1a92723c7a903aa39160798db69c8714f429c87be9c8314ec2a087be9c7f17c46764e3d97aa0f5c5eb4e3b8b0215ec3df4e398ff6049a71bc6e50dc633b271ac2a7053e120c70d4e338be61832718c2610f5938be4ea89ea9c5b28840c88a229c5720d425e4e29834a1ea2713c7a51bb61ff46d94e258e0e213c3854cc5998a1e8a711c4e909c938865dc8d071775387e40581a49c3b1ea40e78ddc9c3717ac3524e19965a0b9c5974dd98b2a376270bc28d0759385614683ae9a6f01b469b87a09c272c2c58c4e1196be34145b04e0597b23812707c6d30f5d383619a83a89c1720741d84e098ade1e9a703c7b10ba6332c6fc4de59bca2f8a702cde517c1380e38987110f7d380636683290f5937fe24184a49bfb17d43064dfb876620241d44df98e121ec26fbc7a9034e201c6e74df58b8a1eba65fc7a30a5e32fc2964df19be21e8a662ccc5198214aa65bccb70f4537ce23e84549be3331c661852a9bdf13b46784ded877e37ae0a583ae9bd30efc1d74dd39962374a6f3c68b0f7d37965ee8d0917bd378e6f187a0996f32dc65c852a9bc712cc41e84b49bc315442a78cec9bab37543cf4ddf890e128a6eec7a902b6373a6edc12b0f4937663d485a51baf054c0d24dd5894620f42504d499a921ec26e9ccd119e137460d387a89b9f068c3d44dcd8cc6154424384549b9709943d64dc989e61eba6e3c7a903aa06b26e2c1ad0f51370e1d687b29b83089c1108cea9b7f1e9c3b885649b7b1ea40dc8153035136ee67b84e70a26) (ReplayFast.packedGroup 6 0x1c5c6784fef8f4604c40188f7c9cfb1f8415a4f1d8f4e3c743f38e7c9c731e9471c8db29fdb16f47334feb84163d3a621cc4518863dda7f4c3bf00b20aba6f6cded0f653f9e2d487a69fcb04b40988db49fc70cec19c8cea9e4f3c9c3ff8ee89fc304b40988cee9fbf024c19083009fbb073c0df80f3035d3f6e3d181c501a23ba27ecc5d11ed13f5e18a86b30f553f5670c8b369fa7190c13987aa9fa32c3c5914fcf961e2c7a7e6caf116093f2e7588adc9f932b1c56e4eb3958e2b8a75aceb51d653f1e5138a3c9f8b289c5214e979d7228427c9c9fb1421362e4fd8a169ae335c44f54d1b9a36271a6c4c9ad138d361668d89c09f2326b44e04ecf9a963b3c5794d4b9d62352c56f4eb19d623e446c28d89151d3ac67588ac89f233e446c58f9314a93e467c78f91147d3e3e7278f8f1451393e75c8e4f14253ae675c8e9713f93ae66b88eb913d935c66bc8d7113ad35e668d8d791385346e6c08d1b135d36c62cb8d031b613a6e14386370c7a09fc74d4eab83ca078a6b2c32d04013ab619682389ad30fcc1be4d7f9afe35a2753cd7f12723a9c75689509b0335fc6c08d65127538867108eaa9f3338847cc4f959f2a3e627e1cb87172d3f065c48b949f7f2e1c5ca4fbd96e22df27ddcb7116f53ee65a38d629f6f2cac59d4fb596562ce27d9cb2916713ec65858b1a9f5f2ba457e4fad95d62bf27d5caeb15fd3ea66b98ad29a8f29246a34fa79496351a7d2ca1f14653e8e50e8a329f43287c51a4f9f93e6281a6bbc9f514113ade75b89e29aeb3adc4f04d69927236026bfcd7f1ad2243a6bfc90b124936465f28d909b0f2f945f44f9d9f3a272a692cf9d13913ade7ce8eb71399360e6c189b09f3b3e746928d871afe35d46bb89789f3b360c4da4f9b9b0626ca6c8cbe71b2137965ed8de49d572f2c7554f9997923aaa772cbc71dc93e5e5e28ee49c432e8c7104f95974238826b0cb9f1ac13abe5ce8d609a332e6c68c4d6396a6358a69ccb511a7138465a78e111d5e2d62708ce1116c53b3e56d8d4b9d622b126b9ca951ae535ee5498d7a9afb2a446be4eb3951a3612758cd891d623acc5458d4b15353ace7598aa89d633ac455b4d4794b6351a6c7ca591b1d363652b8d8c9d6b294c6c54d899f26362475a8a511d9e298275aceb514dd3e4e51d8f91944a3e3e5078e4f93f23a5e4f48eb993a635c64df8d799a3626aa6c0c94f1d4d346e7568d1b1b0235e44b8894d1ae1346e68d899c9d5b24dc6b2c90b1241359e44f8d669d5322746b34d919b223aa46b28bf09d533aa45fc4d919b223ab46b28bee9d5b3aa45fb4e219c422edc7568bac9c4338845e04d619ac22ed47568baa9ac338845df4d199a322ecc7568ba89a3338845de4d639ac63abc5ae4d639c222d9a69ccd391d5e2d6a69cce1116c935ce6b98d391a962a8a69cceb3156135ce7588abe9af735ec6b98d4b154135ce7598aae9af73ac455e4d7d9afa35ec6a58a9e9af73acc5564d7d9d622aea6c2cd851afa352c54e4d7d9d662aaa6c2ceb11571351e6a38d851d9e29a26c2ceb514ed363e6c78d851d9e299a6c2ceb514e936366c68d851d9e29926c2ceb514e5362e6c58d851d9e298a6c2ceb514e1360e6c18d851aea25d46be4d839a362682753cea71b0635ec6b989729d4f346c4cf4d679ace3a9c69c8d631a32358475c4e9188623b8c3cf4e019c020cac3d04e958ae21eb42ba85770ae63a542e68cf10872188c7488e969d3b06e40db81bd1d3a1e8a6cec7b3079a3672711c7b307a23672732ccf500ce3992733ccf90bf6174c2da4e9999f23a62734c18b01a639a47334e8d99e63a3267bccf71c45394638887131ca2393a7c6ccf500ae0a3c02a4f8b99ee03fc07080cc9be733d46f94dcd99ea37327c4c7310e8a1cb269dc20b0f62081c1068d3b0f593e1e6b781e09b731ea40dc8db89a9f34046a74ea1811e33d4034828f02a23a827c2cc3d18620b5a7c1c2dd0fc60b5a7c0c79f094a20e46d04f7f8f5238a440181a89a170c1c685836f07c20fd27bec7a302221fdc0894f7b8f660ecc40683ac9ef30ec43d94f7787521eca7bac3530f613dce2b687a69ee315a43d34f6f8ad61e9a7b6c5670f4d3dae68185b09ed333e42da4d079a0e1d527b3c6f10f5d3d9638287b09ec71c343d84f618e0e1ec27afc7030f613d7638587b09eb7187c3d64f599a160fd27abc4a30f3d3d56250879e9ea712943cf4f5199fa11ea7a7ccf903e13d3667d84529a0b34143684f4b8c261eaa7a4c6110f5536b66d687ac9e8f18a43d64f458c421eb27a1ccf701993d0668283329e7f33fc2874f3d99ea015279dc24f0f553ce667980269e6f049c3d24f35849a1eaa799cd01043d3cc61aa87b09e5f0d5c3d84f2d822e1e8a795c1110f453ca667d80509e4f04343d14f25822a1e8a791c17f0f4d3c860c087a69e3f340c0f44f1d83061e9a78dc25f0f593c6612b87aa9e2f09543d54f1584a21eaa789c6f30f5d3c4637a87ae9e1f14ac3d14f0d8a661e8a785c52d0f453c2637b87ae9e0f18343d54f0584ce1eb2781c25d0f593c0637687ae9dff02c43d04efd815e1e8277dc3ab0f653be60d487a89def06ac3d44db79b6e1ea277ac4b90f413bce67a84549de312f43d04eed89661e82777c4bb0f413aee25a87a09a4f12dc3d04d0d9a1a0fea738c7af0e7e39c472b4ee3806e))) (q (ReplayFast.packedGroup 6 0x2bd484e4fb79dba32ec6b38fb6a09f3b748274fb999763ee268ccedd1a31384665d8e10a0a341447cd4eb5a0c63ad282cd05120c641647588ae29afb418c6be4f8fa0a241647c78a429af7418c6bd4fa9a0c63ea2692d0511a49360e8288d829a3741648288d1a9f3b41447ce4d4ba0a2418c82c8d4a9f97416482890631f953a5e82890591d2d393e82890591c9d3b3e82c905120c63b3c5824d85a0b241446c25123a0b241447c78a3c9ae3414482c8d709af3414482c8d789b03414482c8d809aff414482c8d7e9d73414482c8eb9142d3e7e6ba8f9e9aef35d46bb4f959dba3e52710cedd1c413e6676e8f989ac33b746b04eaf9dba3aba7decd671f793eee6b38fba9a7332ec69c4d6399762d246b151219ace2db288fcd6716dd447607f810319d537163d48ef70fe2371288dc109021633aa88cce2d145d445e2c6858b19e144563d88cf11fe217346fc5113a1e23d043de4d49842a352274dcaed1d362bba888ca21033a288a887c2eb05e21ef2886c7ab04e200bc78b510b845208b467551098f5206e47bf4deb8f660f446f551078f5203e469651059296131c4a44ea7961a386475351038daa3fc478851018b7a1be287fc7a9020a43f60e78ef6a1f7170467850f98f46108c87bc59d1e1543d63d481d101063be2879d05920a226f46b850f184da09bc3de50ef886e10846b550ed95b21eb457c8afb21d73b6c57090e995822b2a873c9cf210a14ec3d150e595ea2bdc76d8ac11f91438e7b688491d9143862f485ef19d933862ba84651ee1337666e8ce11eb9437e04581b907d23dfa86ec3eb07e21ecc3c387a89d6f17b439650db8e320d743d84edf9cb63b7c6a4508d8b7a395a6bad0511aea42344dd8ea921b63ada846cd251d6d3aa684289a69acf2da48038b6aa0a325b46e4896e9dbb3b743d890510f49416682c8d671d223aa282cc7a320b2359c846879f08663aa282cc7ab1d5200e46b35063a0c641643d54cbb969a2d2c65d90ab0f3d436e6c18f9ca1b312442358ef2a1af03f41c1836aa1ab1c7438d8cf0a1a70c3418b87bca09b1ea4041904ca1a3380436282dca19f08147c1c2e11f0543364a580b51291432e01e80410f421b1c3d650c9860a0c02863c7a1218b12442498cec9b7733b471b84f71b75329664d8ca51d75430e7eb83050d4932466488c8f1dd9326677a8c991dd93ff63d787ab19e23ff42df8cd71e9543063cf84c1085640d485fc8371ea542f626184c50f7d40d681a879ea1771e8425f84651de132ae3d08cf1087232aa85cc7a1097e119477a4df388d637ca6eac79f0b3a10bc6ea50b78bae1c3a85ac7a9020a07546fb50b38e821eba66fc7b10e8a337c7b14ccf9dc2333c78350b18f5216842ce8dd101e61e8a857c2091e9d42b639987aea1571ae418a87aaa1531e8421c90a4a14f00ac79c50a58f4211bc6f150a3899613243df50a188721e9484fc1d50f4142765838fb7962e2c947db509b8f5636a467885bf1e9541b68368f4aa13309d4677505f8f52073c82f509797062e3a84ac9cf02862742849ca210b06288a848c9bd1f213a9e5888d3396422cca6bfcd7f1a663a9a847c05b1fc142367548ee31acd422e57a908995962b82843c9cf0a6e2742842c9cf026a2742841cb2d05e62cba829d0530f5942065ba8b82a0ff173c678507d9b0e364283dc9f713fd41e60ea8dd0a0ef28842c28a229c972cb47258b2ea0eb0e2c3d25073846608bc6755071829e0544675506f8f5206fc0798dd0a0b32a1c6fa8a8899772d2c18c8b4c9b7f1dc42378dbf19763dba7dbcfb71faa3ee45a18fbb1a724162833c57120cd41b64198f48a0331e9c2b99018a0d7252c4a480c1018633ba834ccf11b46172c34050678aee1efa832cb25166d418e54381fd151141863d481d520bf04146e7505d993e325c75d505b83a23772650cf0b19423c3282ccfbf16de413c82bcb7720ab2e145c850538bae1d247a35051975e0e2c5d8504f9f2a3abc6f28f971b0e38146c8504d8f5206fc723504b8ba216ec36e8f68a09315d467850478aea3d42822c1d70f79410e4ff8a149adb1eac6d48cf10b7e35b2820c4610cf140fe3cf87ab08563b848118ca7106e39aa661ce5719863c2281ec7a91b9e200477c4e73885a3b846548e72a0771eac39990398b8640de7838ca31e9540d621584c11cd540ce3d787330da6407a818c7a1097e119c77a502f8f66054c816c3bf1df540ae3d5842f0e7e3c1a814c79f0d6e10bc813c79f08c616747ab50258f5206d40e68db6a047329c6518f52a0431e7c25f845d1b4d407e3d78ff11ff940763d783710f4613c43a18f109feb3fd43d3501b87a21e9a790c6ab0d6a380a791cf230ff63c8280cc4f51ee53f760ad8fdca02f34dc0348eeca02b170478050138f660f446f650118eb61ecc73c814b1ced3c763d3818b01ba3c72807c79f1ca23fc42148f80a01b1ebc3df8e030e763c4a712ce250f61402e232857d1ed940262138d6aa00f1ba43d9833d0dce1ec2802c6db0da637ec1e687b0a0070344740c0e11e8530a66148e810e861e8a67bc51119ed40063cf845f097e369a7ffccf11b5217347a34ffd8f5e3c2478885bf1ff713bc6784cd39e22334c72b4ff98dae1b646764ff78b763da27fac4650aea382670488451edd3fb636b8fec9fbb022c7ee4ff3826e04f46da4ff18e2a) (q (ReplayFast.packedGroup 6 0x48461b990b30f553d963d88f5f10b23d9284ccaed15de347c84c520f9a0233c2906d0c7241735bc77b5209836e45ca903c6c31c3548160c781890f79480e3d68f050fb234d272ccaed1cb22bba900c7ad0712010c78151ff863645428fec3790f5e1cd43d1513b8f3e44ec4179000a3f71e143d951f9949e431c5264f9d9f3a26f44e2507596060a4458051cda39a41d43d687490f613c063d784f10b863c0442c8e56a02b1ebc3b485750ae63fc480a8cf0a3ef13342698cf0a3eb1e8c77181c51e593f9e6b781af1bee051c7f351f388de32628f8c7b31b2a40b27b3c7af1ece212c78851ef826604bc3de51ed88b23bca8f5cb25170a2cdc8da914ea3d326a46c487a313b2276c84289bb1f21387e3d48e1f1ba1416e82d87a8a3cf16a42408ef49edf35bc0e78f6e9dab2ccc59a8ed5163a3f3a8f2c7a90372397c7144de78d12379a8f1cd491e0547863d0846f23c2394470186bf224d47863d085a709863bc28efcd3f1a85477602f816c9d1b31ec74650fb8f5206e40458e28a27744ec3cf51a9995a46a289dc45f097e39aa881c7af0eb63fc4881913b09da43ea8edc7a10d9642928ecc1730fc205d28ebc139028236d2746cd2f1d19475651081991445474e15a87e1056d47461e18f589f431ea471487ed1ded3e967d28fa11442288c50c8a0d101e282a656cf53195a3d5a6b9c1b902a606ba671ce5719c63c4a7dec7a11266348c6bf4d7d95da2bbc76d86490f55447e37f87a71c063fc4380900a9ac7358c88f4fbb9ac63eea6c6cd8d1af9349669289dc9f3b3e744ef511fa23e3ef2831d11f16f138467088b31168135ee6bd90631ae62b528e7cd7b15a144866bd8ace9c2338448904d39968a34e28d5c097235547361c787a4a39744b424287a09b7744b424b87a0a18f07243d181cb0b4a1e7a8a2d1450f5202346e881d5218d3ffe7ff87aca32317248c84e078f5206e48388ef8a207440c3d75005a00e4012665cccb0ba6381c4228f62a3731adc8dc4d5b9ab61ec2758c3711d61338667087a69b7f36fc3d350b18b2642c2856c1f70f5607e48568f4aa09717cc8254fdd87d23f72801c0f12005367e6cf87ae990332046dd50af867242ba8e4c6371d0618f465d515fa2be1ea2740c3371d013fb63298feca38f460c73c87571ced439e87389d09b1341446c451c59ade16a46db4dcd88b211b46e651c39c0639442cc8da6a1c7438c3d351c18c0e181467651878f4207548c351bf8e6e333a8dec5c30e663c1a8ddc7b31cba3bea8dcc46323713d262158f48a373170c3b48678a36f170c3d551b5968634e28d9d0070dc23bea8d8c1031e73010479c51af86ee3d628d6c1bb03621ef28d5c09919d546a66678cf09f371e8c2118f9aa34f1ecc1f48e76a34b054c0dc8170a34736ec6765179a2f21eba8d0c323060136ee63e8c790a8636ea690c08f012233aa896d12d1a421e7a815c5c320553ee67dc8fba986b2b0c565518fa31e3a1c3de4e619cc21e92618cc31186a05c28cbc5fb0c02465a6afcdf51abd467e599919da2422cfc708519b939e39044e84c3f939e05144e84f239e461e9a61ecc3d188205c261ccc39187e05c28ccc79f1b4e20bc73551978a96152467651958ce219cc72b4cc7998e33c28c9cc21183e252c4a4906b016e1e7c88287a0a30b30e48c24e8795da3a1c57751919ff216dc7b4518f95de2bb413b8283231b1eb476587aaa3172bb440d8aee9d0f3a1c13d87aca3131ef41c081331b6538fe2fb8e3ea30f010c77f5185987e05ba7bcc7b31df6207c7bc514d8f4a04148a6518387da1e3c3d451818f421b1c776517f8f463cb43ea8f24a2fb02d426c879ea037119480d50cda19a123c4848d7f126a24cc8828083123a3602866c79f123e44b448490cc9ab71d246ad517b890e115c2a29164a2f313c439a8e56a2ef1e8c21785a51e1545d66318ceea2e705b461d8172a2e31e9c5058ed722df285451550f78f4610bc87b50ed8f3e247c86650579d5e447c82b4ea39d4643b28b6c6c70f41394e0c58e52a2d70a548b4c3bf0769459e32d865f19d9459632f846d1de5458e5108a231da6161c3df50af853207dc11090aea2c31ebc3ae91029d9b28c47668a0b1429457e77b87e91b9d45767f88f5ca2b71eb469a88151c6145663cf859d22a5455e6758e5f1e714556849907719e1454e3cf86b1085e3d4a88bca21222e288a78ac7a3037e3caa763c7ab1d8e204c78a5151861e1ef28a7d11f16ed45361c38d42a29707ec677514990260aca8a3c35b0e321ec28a2c49b093233b2740c1011d01450e16c881505ad37d60fe8df50f55450615b87dd056144fe19387aca27344e43d7513d80d60b6289dc7af0eb61b5489ccf6710823c2289bc6911fe233ec1778cee9eeb03847ba51358baa3da2899c7a51e6e1f5c75f513181a207140b6512f8be23fda7b9cd6f1ee53bf60358efe98670acc15b805903ee33aa6a6cd4d18663bf2896c085092e1e82895cad70f5a2bd457b8ecb15863f22864c28901160c7c8645129864e01ac16a4e7d851607dc73e8e9e9cdf12fc73751278f42349c41d8eeea24b05b462981709d631e8c3d784f10e863c2a7cdc7a309e21cd47854e61808e39843d650cd9afe360486689329ce31ebc2dd8e70a13b1eac79a88191e2d359e1df82ae997733fc6784edd9dba32ec6b38afb1612) (ReplayFast.packedGroup 6 0x372406980d1244e354474291ab1cf21c5c1038f792512318c6e552bda0763c1c7f884331d0a372479652bb8f4606dc14f831f0f5645fc06980d12356081c7a78c2918c7364c90d839d078a46bc8784c299e321f5478b52b58f161e8c3d480f30f49413e36987aea0ab3efc8a79055209d34ee36987aea5174a2c69d92b50f161e8c3d480f30f494a2e3c287b2a56b1e8c3c590a09d8306dc0a98ec09b3f1b4c74452b788563b82850c7a9036e488269dc79f0f4647343c2878b0f5206dc69d90a101e61e92850c7b30f161ea40a9829f0f42120c3d686c70bfe1ec477b87a51ade073c3d390b90f5e42843d987b10b861ccc36992870e2e1ddc95b4d3b8f661e7c3d687a50f561e2c3d481530f4606dc14f87a109061b1c3d891cd01e63dfc77b82ff05f2026417d80971ade073c09087a722fe42e46e480d301a21ebc67586d31a761ebc3d88d9f256a4a2a69dd289190a34ec3d787ab0f624a1c38b87771d0a486c16e83791852318a95cd0071d121eba95bd1c71e114ad63bb91c698c733bc6318f18a5672e2c86d8b8ca5632c4c5908e1916654abe3d78769206543ce8798ceaa55b0a7c184808b0601392636185ff1c914aae3d785c30e661da472b4fcb9f96352c7e692a99db62b02953c08b1b764a4269dc7b10da63fc469d52a59f923f32951c5b92269366631b8d98a1f71ea40a990faa543150c2a28ceca4d7398c93552978f0a4a5a881d1030f5d3e0621484c11f01369e9438da69e8b10e48118f44997f1e8c2178737197d4a7e8d681aea53b07340d88ef6a5371ec43d1871709da48a465c8d3ca52f4a5c3d981530f161ea294ccd6f22bd4a5e3d9836306ca0efc7bc5295908a4a2a949c5bd1e114a462ff8e058d8e1a926d3d28b2511327e64f8da6a1172b643d687ab15863b6c845527da4fa1ec28f6c46d23d93b060ea8ec09fb316f47ec4ee58f52051c87f4e219c423b94702528fa1064a3467751038e6a440a946cb2d05de2cba940c1572501439656c87ad159a2b84872528b990e322c9415289a17232aa943cc8519124a0a924c7af0b824922666cccd1b314a166458c891cde3bc441a90b8a4b7288492d8a22a5071ec47f88f631c4a173427a8cf0a50303447a1527f853e37ea93ec7751ab549ee27a8e24a05b1ecc14a902ca4f333f467850aba4ba42ac6d35275a4ea1ea293bcfcb1f9938d63638e34a14336a48504d998f5a366441a8f46a4eb06cc0e68ef69be715146f950598c6e33c283ec64d0d861a9269dcd490f6237e44228d3a9c0b3794702907ca1e7366c74c4f979f2e3812691c8531dbb1abc32684831c7b1b143525075a0ea38f476e5257a4ae348c8794fb79c7a3eda827ce3d209d3f3683a8fcca3f3495c69191f920b13e3e69192571f1d3ec683a8fb09c2741d47094d1b9a46346a7e5cd2324ae3f2a74bcd2324ae3a5a727cd2324ae393a6c2cd231b09448e6919257224535c669192571ae135e66918d789aff348c6bf4e2fa4ae38ba75cd2571a463ae27cfd2571f3d35d692b8d7513e628226f2ce3d1bc9381671e8e04a4e741d45835271a4ae27c2937d25713dd49b683a8b08a4d71eb4365843b1eb549a63d887750da6175c7b150498ae64122855d0ab1e753b3e3d084810d9640c46554d4ba4ae41d46918d4b1f9a475c76750d59c5a282a86dd0db19fa4352933ca2d13ee3e4a932d0b31e553f167e28d8c9d0337247404f35902e3cd2931c7ab19de364c0f98f16a4c31cd49154d0d864a343292fcc5b1cbd475e56b918b15b138f671e91d70f622f543bb8bd69c7b38f43d351d797aa0f545eb4d77a4ae27c46bb4ecd94363b327f9cff323ae344a92ecda71062368292dc19d033233ba92cc0f70f49495e4f2925513cd44663d38a0d1432446292ac1550f5215340a687a6a4a72bb47e98aeea4a30a243d983e92025493e8a78b84a49b17ec3008ceca49736d415852498f5e1c547845153a17a166c8a952479f9249167e38eb49d233a4401c87a2a4870c2c7a052418f5e1c5489c523f9b6a0a3415c523d8f520744049903ca25b33b48b38f68a1db348c3d08933220a35e26c0cd231b0243b2691c9071212348c89687a09e1b280450a8f0c9c2b0f4470a523ba2422b9291cd1b520ad48de2f985f919d948d61e8828d077e370c4128deca4671ebc3998f08a463364c0ca90f09b0336046bf9105126948be2378680a45b46ac18f8f72a457214c3964f758f623f8c1078f749f173f8c7c552299bf221447ae52279b92395a694c7a9036e1ea40a98d28a44b02e41408f4099770bbc3478cba9d072bb47418aeea44736345158a40a3932bb48e48aeea19f0a3486752218f52054c1f48fa09d4f3a9c8ce50cf9b6a433c16c806319dd47f60a38dc49b1b47e46c64eb5a3f23ad26c7d1f91b1d3e9e8fc8fa69a8f47e46a34d4ba3f2352a7e5d1f91f953b3e8fc8ece997732ec67750b3a16647f43d5521f8f52073c6e7508f856e0acc0fd908ea43b1ea40a981b91f413d661dd8f5899931ea41f3905e9ecf3d9c6698cc919e1486e16e8c3705a93dce1818289060142863d68dad21423ffa70fc79f0d6e10bc7ab4ea395ce3a8a83dca2f1d9a3b5c83d4dd19ba2387c7b950dba28e436c6775219a4223a1282fc7a921fe1fa482f5217939e14fc4e8521595da18f45774f0d9c5a28aa663cca1198e3c32909c3bd1eb1)))) (q (q (ReplayFast.packedGroup 6 0x4bde3d4915f1b6e022468e52f59d4a3f2a66bc7b10b9a335c7b14d998b9a3662979c7b10e2a17347b14ffb9ff63a1288acc8d190e322c88a5063a0c62e12956c31f04464ab2733cccb1ccd4bc683386c11d293f1e96a8fc6a5df056c70a52e581e600cc0df92e522bd454656187ab0f5a2b6476d92a4a0b32bb4577921520b147d621c9126993f327c7ab4fbd9f7a3604826891c9aef26a43d187a5137a42146bb516b8f52397c696512ba4e6462c8954ccd8f52022c6964eab95c231a27c3d2c71c5a28aa635c78b0f5231ac3d180f30f494ad639987b31b3640149154c6b8f5231ac3d181b7256a38a40a991faa5931eb456b8ecb25914ad68fd92b518d63e1c7558ccd0f520f340a9916aa4ff1ecc1e6927e999b1e8c3d481b70d5a47ec6dd81531f421e8494887ad07121e927c3cc6b256a3e1c3d187a9036e31548fd4cd799ae333262ac7a902a60cec19c8eac9f0f31ac75592b50d5a1e8c3d481b723f6458c0a987a11c5236ec94887ad07121e92681ccff19dd31ae8c191fa9d571e2c7554f859f0a48fa755c7a90f463aac07987a4a5db29146c74eab8f461ea40db92b50f0a1ecc1e6918302a638a496587a30f5206dc3c287b322c6460c0a98ef71c521e8495a87ab1d561e92965c7b305fa025c04c8fe31bf5458e3d4918302a63e827f5c0991aaa3faa755cdbb02a61e8c1c481210f5a3edc94880d10d5e1e7c043808922eb3f8c6ce4e2ba51239bc715528b87ba0c1c945521ba43630b66169174a3d327649374feb812e46ac885d10b1fd535a61dc83b4a59b4b3475a4e17877e385a756d1ab1c51436622d90d898d32bd49394f1580663c5295ad2b50f0a1eca974ccff23ed4a9e3c287b29aa7354c7f84d779f2238ba973c15702b233aa95ac78b256a1e8c3d4918325ce35dc95380f30f494a9e3d48153243a34b43d086ad254d35de3d487a31aee03cc3d24d77a56a1e8c3d5803325ce1ec43d491831a76054c0e2921d22be34b43d092a70f4a048478a8f2d216637248ca52e78f62460c69d87a3256a47349738d770c124ba492c872d0e661eba974c6090f621ea469d81530f46071490e90fb22be34b404487850d5a1ebc39985c325d64ba40908f2d01a2489c8f28e7918b63de2974c7af0e6631cc30491cd25d231a411e8391072a0e4c7568d69046e0dec62d83bd1ef135de3d487a31aee03cc3d24d7795b21eb43d887a91a76054c51c87a3038a2dfc4d48d831f3a49c46bb8b99243a43ec8af8d2d0f423ef459e8dbb0f0a47a42fa86ad0d4a2f0c9378e010d921af43d78b73140a1df472687330b863e946a392eb1d5642143ed81cf02421e9c5058f151e5a26f450c8dc901a603447c8907b1d0a47947178a450e22081c5008d8f22c6372c6bd8243158240ec96592ed1fe13aae3d185f50d5a1ea40a98d2d011248743d787330b864bac8af87b11a764ba43d487a302a634b404490fb243a1e843c287af0b861ccc3d886ad0bea1df46dd86a50d7a1b248af8c731a764734634839107260e5c6b48eab18d61ebc6e480d1244e3a146cd8e791c0637ac6818f8698d731ac3d487a302a6071462a828d07a237b2635cf0706f60ef470a8c6b23e94b9e95a87a30f52460c973915101e61e928a8c7ab0f5a08843d187a902a607148af91e501a245fc09087a4a5cf1e8c3d492e701e61e92973c7a30f5600cc3d687a902a6457c6968c7301121e143d2838124ea048478a8fb706ee03449739150a5db33f484c52eb9dc600cc78352e98f4607147748f2b1fb6489c6358d9b07a2471a973cd9b1b8945463d590f122a14b960908f2aa5c72c445905151a2a230a286cc54521b13cce1358f32a5c3211c39652df89ea1c5c27785731e7d4b760b787f702e14b6e8598e84a5b31e8c8d580d11f6d4b5e7178a0098bf317c72952d59c5e3e4a65dcb2d165e420c65d4fcd84960924795528588ca4a12923d2471f994b4e5668ae099771a4465d52d195ea49cc58852cf95da09d457750e5a1ca49ca919c5c3246531ae63991cd18d54ad63c592b49f6f1e8c0db80f322fd43763d6820304d6372a95ac7a3256a1e943d481b721ba052c07981cf23063bda86ec78b21b9499e92d8d0122a943764d48d831f3a35dc938891d1b0247a49378a051f4a1e9c5058a1920f63e9c3d187a5210a4ad486e8b3d0f3e1abc5cc87a9147206dc0798153148a363c6bd878523063dfc7d091cb0f4243b49488e2f137a280493392cd14823ad46c68acd21ca473c7518ae724e649b47d58fb10f5e2f0c5bf87b1163a39345b98fb6a59b282c3d3891d0f3e1e844998c63220a448c7e38ed713ed31567d08ef722fe31547c352cb963a286483d8a451b1e448450a8a2b1f5a2b945208af91b1a49b45658fb125932b8483a52c79402499a635cc6b18aa0e447c38eab072d4b166808ea4a4cf282c8b88a1524cd39fe16e82d9040639fa961ca411b194b067178a0114294afe10382d498c724743cf87a11266441474b52b58f0a1eca86ed0dd25694af605f87bc985330a43d552b5a56a1e143d952b58f164ad295dc26d23dd37161e283b91ced4a2e0e39212a117422c93952b5a56a4a2c3cf86af0f621e8c3d490a1036e054c69d87a11b8a38a42418d6f18e60bfc17c87a50fb6073c93a81210f4e1ebc95d85f50e66170c3c2869b21724af42e181530f4606dc14f831f22fe) (q (ReplayFast.packedGroup 6 0x315299ac7ad15b23b6c755519188be4642999cead23f541c683891e4a2db020c8b65331a2aa33ec92d4e058d5e3812995c341067e4caa997c46b1dd94cb604d8f40a6033f149808f8ea6571ea48d58d289fff1eb46d48fff087236b269ccb331a7149fe041927ea6530a348174e1d8f5246ac70e51fd8f52073c8fe52b1a56234e2993d1cf15c94c169828e58a1e7397487950418d0a410295ace030f7e1ce47894da58eda36949854fb195b21eb45668fb115c22b0476d8c689ba31bfc6e8513d87a244f28b6cdbb22d93fe66768ff9220f13ac72b530f8f5203f469487ed262d38162418e04a2db45b4352511582a637a2756d2971d5936462de91349bcb37946c852958f624a5488a50cd8f523604866906f12394c260a981b71a424c226f4c28d1bd14c963d086c526353ab63c58eaca2e345c496151f7929647dc4a452cb8f163ab6756931d23064b2c3d14c6ba05a208c9855281869a0d147bb4f4f90463bea965c7a90f0a054c0db87a50ffa3dfc07982fd05fe4b2c62a834b1e9e4a028d0c22323413ab67568c6b23061e1499287a30f5247340a9930f0f42020c90e910724b203ec95a530f8e664c846dd8493092234b473a930ea64b47343cf8d230f421e143d487a3036e458c92c80f901f64ad27ecc6dd1fb149fe0df80f326114c8e6bf8f909fd72be49384ead8f163ab40a987a89d5b1e8c3d2931d1d5a460c7f5833906761e2c9914feb8f461e9475687ab263a460c7f5878724fd445e14f9116a6471ea40db8e47a3563dfa7f5d0030f5206dc7f58f7ea6170a546f44eada63a460c3c587a91d5a4c2c0a9878b0f520cec19c8e5f0f4606fc7bf87a4a6171e2c3d4815323064c7475687a50f161ea43d191092006022498550fd8f5203cc87e4ead8f161ea44298c6b0f461e7c69186af0f423ab43d6907d1b7606dc72387a49b6f0efc02f8170a22f0f347bb521598d249cc90a8fc9222e491287dc0f3262d3b060798ec09fbb2b047d852a7851a344c16c52a38f621dd42eb8f649f0f27dc4ff8d8b1f0d4c7e5938b369f633acc63492731d962b647e44d7b93ee393c92290d5224548c6918819321e13ab698e83890f494a063d481b707d24a04756519199e2368c7a8508f8626423a7bacc13181e3dd2942d2850f413e2e0ae8c131f1531ee63d8c7f23213e9e7d38d7a9a8f351c6bd4fa99f4e3ea26c3cd471f5137966f28d86a4db49b47d84d8da4da2c5a938d26d1629349669292709f3b3e749384d8f948e363a937c9db24dd4b1e1ea87b10eee0f5c3d34e2b9c561e82916c223245941ae83587b299af335c3d652cb8fe24b2a71ac6b11c6936666cc87ac9b8b37143d94e179c2e1eca8f6c65123d93e067c0879e9fb3193c7ec5235a46a1eca70ace150f65479e8f387a09d1b31dc7464ccb99961ec286cc65721b14a2e1bb928a9be7115c6f9525da4ba1e7a914d2290f6133de2a486d909ee33da6aecdc91ab94c4698892c69e1b3c34963506b877e36547bd52fb9296252497d906a9a0b39446828e02a63b1e2c98e4e6580b2399275ac7b109ee49f27edc7a301e23f6a891d1231d694c469888f0c9f1f3e3c6c6531d98d61e8c3d2931d263e4a8c95387a9039e06fc0798fdd209a43ec6db52a78f0a1eca951d2a3254d43ee3d08dbb26414a8e3d88c6b0f461ea498f81bf263a1e94079904d0f424a8c87d4ec98f5e1ccc2e18e56a5471e9c2378775092636ec2488e37238a460c9518f7f09ee495476450fb98d61e8c98f87a5209a1e843d4931d01e64c841f490faa6431ab4850c6c526254c7e98f87a30f4a42843d481cf01e6460c98b531f8f0a1eca850d0a10f624c7c36987aea1431e143d9531f8f524c7c1f48c6b0f4e1e7c3d187a501e647340db90a1262e054c6b78e2923961e84362931b0f5d3dc63d384f70a863dc298fc7a50f5231ac3cf8d230f4207543d180f323064c5a8fec7a9036e47f298ed31d0f0a1eca98ed31d0f461ea43d280f307d243ec3d8904f263d49ae3d685d724d54c7e98e87a907d21e8c3d280f3263e073c98b531f8f3e4c743d483e90f461e940798c6b239a1e9c0db90a10f5e4c5c0a987a11ade38a48e586c526371e8423787b10eea42e477a8c991fe248a47b184f50b9e39ba88fcd6f262d4c7698e87a3223e1ea43d2931b039e03cc0ad918322bd4c763c287b2a23f447c3d28c6b0f521e7c3d180f31a461e840db9162a23f1e143d95319890e1224676531b8f0a1ec4827931b18d61e9c3d187b30f4a4c6482687a108de1b143d580330f5206fc3d8877501e61e043be8153262e38a43d78d6f024236ec64c917f1e564c4c6e490b30d4e3a1438b911f1b461a0264acc9519d94c6e8c187b2a6331e943d48c6b0f3e348c3d081d50f661e8c079931723061eca98bc7a9036e054c77b52a3a46e4a8c67653159c5e362a710c7a903a2056c81e51c3a3861e7a91ec7a907d248f268cd14f16ea2e145c18b91171e3abc68c8e20a47b056c91e531390a61a92699cd331a7149ce57b9272a55b0fa49565311a60228aa987d2592455486e90d82dca61b252c05d8948a1a3434435252e992962524974906aa617460c3c28d9ca61307540d7530782623ca295ec0bd257940667fa901919e14c1667f9098a60742f492e53019dae283297fc73325fb1b4c9154fc79f8e3ad297dcd0123ed4be67968dc91cad) (ReplayFast.packedGroup 6 0x307c84a539783f60b848e94c5f98be061a9cad02120653c9e79387a29fbb3f743d54d0b8376342a9c9c7610eca1efa9c8c5210a463d5a786cf0d0f3d4e3e6c9938d8f5a372c3ed8f04a7171cd46f7538999164e1264accb519294e1e6fa82aea70b1e847378cf108ce3bba9c1c45d1b413d4e0fb82aea46f1e7c67692371d1610946678e6f1ea535b63d58da90bda4adc6b6538199de3f840a18d3ca4d71eb43a4926aa6ff1e7c21785a31ea5309e75f8c271a854df602e937b85ca0aca900c7350e661e8c01987aaa6d31eb41c4804326d248029bcc7a91a3a348483052dd9b264b9402e92dc9cd3051c0db8e68a6ef305c6088d9b07a20b5272dc7ad1c02396c3ed8dcaa3bb06e41df815323b94dd60a983bf22493bee8c187851df54dce2dd9134a6e31e7c35890c09acb35242eb82d69b571ecc2a3876f1b55357e75c92c2a52f062c94b4d5d9aba357c6b280d8a2973f5c6da9149056e01748a5536f9cc23d6a9b6cfe5211d4dae3d385a921c544a61e891289e071eb48e68d3f1e064da640b8f1aa6cf1eac2e18dfd8f561ccc6fe4f7b8f660f347f18f7a9caf401c72b4e99867e3a629b2d0c7037e3d5a9b1c05d187a0ae29b0c0f30f4939163d481bf1c8941ee6758dc11e73447479c5149a2920ac2827d0510f4a26f44e2904ea23327fc88c8a1b20f54c4660f8c1900c636d416c4c3b8f5a1b0c2ff85d71eb531066208c3b0561498668b9260a143120c850500999da43148045233a4661eba75ccd8120a227148f48a011d724c44717535f8f4604c401692f89a4f1e847f88d530872349a7a4c62f1e914c067279300a247283489150758ba63fda79ecc0d1b2a016479e5095939e27443d2909520e94d763c287b2a6b736d48a04fc58f52054488450d585b238047ad4f8f8f5a175c3658f5a9f0f059c0b08fa0a1eb1ea40dc814721e938be6c09051138a47a47c88e2f1f0e27dc7278f8f21aa3f1286bc37121ad39568ea92fa9e033c043d74f558f3e1adc2178f549e3b3c749678e54a6b31af472051e39c02478a7a6c53f1e9931767188c5d1e053a8e6b78ea2a4831ebc2e092409a170f0c6855357808209a29aace6f2331405e80b8f8ca59f09ac96752318f5e1cd43699230a6a7052c50553519c263eca791c14b1e454d3e72992969d8b0db41378ec4a69b1ebc27486d91cad4b96135827125c9347e843921719e148c63d784ed0e2e3a1289cc1dd1a1940363d7900d0ec244e2822c1cd20894b9697292309da3010c76852cf84063c12739ce730f553ec66348fb1259e347c92d92449b231b5c6c85039a0721eaa815c7ab0d6e40ac3d54f018ed23c02659c5bd22f14b2668892289e3311bc3d34def8f5e3fc478892491bdd43e687c8cec9cdb43c47368f18998f331c7884f018f5e1cfc7805075827633ba89cc7af22721c4c8064dfb99de364c01d8268a0db1eac78182690bd618c483687aa9d4734446a152e58336065c677529781ba061a801c1572005413e8488ea923d13c368078e5108be4662756c7af09da1c5c789522788de368c2e787750d013c9673c8e56a1df43bc676500d8f5e403439e87af201a1d9472b4d3b87921ef298ec14b07a2370a6a9c7110e26354a686c3c91a1931ce73080431dd93fe63b48ff8a69335242eb8d34a2df27fc8b792c2a1233624848926e9a5716a46954d7387ce020c6b94f758f620f347ba4e559caa4b2e01d827122b535ce08281d51ae53c1e8c187870f65363e5158d8ea217442c67553338aea3a4a6fccf63108a37e294ac7b10da64a529a0d1cd0f164d02704ce090f4d4d069a091830f66195499953418f4a4d043d48f07070a1ebc9658655079a44529a0c7b30caa4d02783cf070f624d243d48c730f564c741f392ff0f5d4c7663987ab0f523c1c0a987a3036e1ec49a487a501e64c5c090931d0cb2195469d8f2525fe1eba792c36306be3bec3d78f251cf21ccc2e1922698e73c1c8c187a91e0e054c3d181b70f4a42144d48fbd1b1247a43d38a0b1b063e745028a1920f635d47d28a3925da3e9c5bf87b1269203cc4de93171f4249d47c88c7302421ebc5b98e2f1d5a393478686590caa19349618bc3163a473c6e2904f252e2e6497f922b158642cc56592e51efa3a8c5738c631f563acc9368dfb20ea1a7c59e4dfb95da463c1209212a5032be49364f078f66195498e4c63923a1e7c3d0893318c644149a14d77a3964a129a1d2451dae35ea98ed29726394d269a49342a69735ec74b934aa693460c3c287b2a6674ccc3d750cd9d962b0a9a1c7a5252e2e649a190cd268619543d987a50f461ea4079931702424d247db50cda19a1a7c59e50cd94721e8c84289a9219a36248f487a71416360c7ce8a05143241ec9768d771e1a4b0c8e78d751f4a3e9c5608acb15ce3eac32a87b30f52054c5e1864d163a19647838389079a4a046fd8b7317020d0c5c592c89e0f1eac2fa88550f6234ec3d787330b863c1c6498d0f196619b472b534b9dae49129a4c7af0caa1ecc32c90050e3e4d1e3368669244d4d16096917ea6874ccc3d75341a6661eba837c7a9011641ba972c7a325ca1ea2866c7a91afe43340ea8932a5931eb43d58ac11d962b2c57c926d25914cfe65391269e2b3c543d151b7a36e3c1a99ec5c30c294cee3d4815f011e40f299cd09919fa396295cd2b91eed4cde3d483e9036e))) (q (ReplayFast.packedGroup 6 0x3e929fac78b27ea41447ce8d751472361c7d2904f14094fd69fa8d7f12664fdc3c58fbd1b714fde9fa8d7f12661ecc4de8d250f0e36e651c8d870106448c0e88db8a7eb269c07987a49dab34944fb8d7514063e92891ca0b0f4e35d47d18fa51dae27dc5015205879648129a1d0fd0f4d375e3d481b71bad35a61e28d689c9f393c9a14f3d98263cf2898c05f077e055c8985343a686448a7adc4b1095e3d6a7e8cfd11da94fce8e68f1aa7e30a249cb53ef8f66365481753ed8b363daa674cce91c053d0e06780db06823d0a9adc28d26b54e865868fd12741327664e8f5a995b1e7c2178caca28f2e2c5c6871b228e49e43d1912ba10a1e9299ad335225631a29f5cd1101c2037c93e87a6a2bb45743d84fc99b76122c6e74e498c9a3922939cc6924e6475c7e453e9a48a4f9e9cd921724cd3d4e1898f52a1371ecc1df8f7aa7a71aec9e952b78da63a3a917c775245d341e3888d069c371b1c70d4da9866a0f9c8e4c15322d142fe85f8e6a9ccb023c732517d929625248c9917d23914a362c181910f4d45a61469168a68b1e94021914c9a7b1e8c39a8d3ca5532b643d68fab1f5e4aa48904f0986264f028ded1bd0f55437e86f87a89b8f03cc6e34c39a2324bb2719c7330b7638ca9ead3d50f61330633083bf1b8739dc4128dc29ecf1ebc7b38cc118723c229cecdb5273a33ba628c7a318a24d1274bc7b3051a3a5c89bd0131415420e3d78b2d165e420c947913719f64a327d6c38d1a19304660b8c110f660ce46ce512d8baa44b27acc1c107be0ddc7ac4fe985363fa2801c33b20053eae7d58fad23ae2b92867c3cd219d4d4e5179353143141de0a993ac983b07d460e52bf99d6366c95f5377864e01ac10393769f2336047c850938f561ac42f587ab212641dc6d492b7213530766118c1d26b54ede3d785bf0e2a40727a4cf490c5e10ac9db4f47a2ce3d1a9f2c1530f51340e8c9930d1a063a929f1c9c523d14f869768153146d407680e87aea7bf344c8a051a78f660a548d34cbb8f5a30846118cba9e67308c60e8f32a7bb056c87e513987c644e26ffc79f1cde37fa77cc14703723be28dfc7ab085e46fa7bac7b107123dd265fc7ab0bea1e8c3d58737197d4a667599298a5b7171c2db912ca3531abc83e4e73943228ba90ac7b302a61fc46354f7b8f660a347bd4f358e663cd2755c7ad15ae3b2c7555299a532485265fc79f0f561ac42178cbf1ce646a293cd21724f145fe14683bf229132ee18f938ea51b1e8c841928d19763f84018917f1e56372496d4e2f937a1e943d189a91c5d474618891d0a27f1d2489f8f02a7b7401c8e683451ec54f668038d1106923d82805d00b0f4d4f5e85c93d59fe237e2970c7490bfe4b82674cce90992354a799cdb503f63cca9e9c6ab262545a61e691689c1b38343d953d18f660f34705514b851a452a994d3290f654f2e9e587b09aab07dc6aa53cf8e2a1c5c94453a988724ea279ad20121663cd43d553cd8cba19848174f478d62481a9ddd3bb0f45327664e8f46a79713d43d887170da63d829e1c7a500861e9407083891a853cd679a93c2a7931ecc1e78e0aa35f0f0c8d753c7826a14dc3d14c398b7e33c2618cc311872461a7dbcc23183e1e8c0698fe11f6d4f166888ebe9eab09ac7aa53c3a166480479d53c180be0efc7a9501f8f42131435f8ef4a03b3c244218f129e8b3d143d65211a422407480f87aaa77f1ebc25f84c1217a1d8c81951dfa39a477a717d0851c5d4e3e3d68223271d4ef602e8d92984b316c6128ceaa15736d48a44c4b88ba497287bc73f09e243da962d193210e4b1484a4c5198a2312c75f4eb99d7242aa9ddc42f1e1535ae3038d6aa77347343a4915aa6f7016c9bd53b790963b829b6d36d1e554a668eb8c689eab07ec78b4fe58f4a3f9475f4d2b8f421b2c695530f8f520f9c9874e0d879a3832814c79f20521674231883d1ea945e63d786d322f14dae9b5929921c54ed62308f50a767027404d82aea76311a434286809f7b3e746928d8320a226ec7de89a69e7302240148f389d7f1e9475f87db1bb54ebe6978e37245549e6843927921294eb63c587a8a1bf054c86f4df99bf21ec2925cced0ba244b278ac7a301e63c52979c7b10e924bca663c7a30f5e13c439a8cd31a5e331a892d12524954eae02f9374a75318bc6d651b78f561ab48db4cd38f5e13c439a8cd29e331e846b781cf1e323bb29d3c28926f94e96688914ca74711a46f38680a74338645994fd98bfa3f627a7c7b31e9e39da9cfc91f014224727c5c6b7085e1cfc99e4eb99b424974748ce910f5534ee1e28d3a9cff0f4473f510b8f3e1abc22c9354a01338b483b87a6a323322c6418c892321349669289cf1f3a360c4d489a7100a274278ecf1d0f5948de91b87aa9cdb089473652b5a56a1eba71fce3f20114c069808e2e9aab3554885530981e64c22855d0ab0f3d35c66b88eb89e73304479c4d5f9ae2357a739ce730f453ec67d887aca4d731dc9354f3d82b23cf283ac6d720e94dce36b93729e071d247814f499e921eaa967d2cf0f593b161128ec4a63b4c743d94d2b9a561e82965d2cb0f594c2e98587b298d731ac3d95115a22a1eca6f4cde90f65445e88b87b2a6572094995516d811645b2705c7b31c163dda74cc2a31d31303e6078f8aa73b01748a4539b983a306484a53999846) (q (ReplayFast.packedGroup 6 0x4f8a6edcf971bc9346e6bf8ea91a3541567d990651f7241527d1cf9517223e8c6f24d65a63e415e7ca91b520ae37927d1ceaf1f2d415e82b8f96a473419491c8f969f832b5c3d68faf219a4482a16cfeb21d65124a164e11966638428a7d14f1f81362e6c58fa29f4b362c7d24d759aea3e927cacbc31f293e665e18f989f2f2f0c7cb4ef380c23bca8c4d1890f49410682087aaa2673afc89953879d0a4e1a8a1d1431ac944b68968cec9c7338e46ed4c4398861eca870cc7f21c1355660b8d54a7534ea43d64f499e921eaa99ec5f526793a0e74187a4998319746604cbb99761eb2a12d4250f6547f68fe87a89e87055c7a152579b12495a79ccc0d1e7150bea17910e9b1336046c44eb78e923ada66bcc9d19ae33c2a25c5552895346e68d91e89987330c7fe536f9c263ed2755c7ab15823aaa61dcc3b0f59412e8b3904b19d9376e79b8db31a2235bc8715133a266376c8e6936ea49737d49255387a70e3c42654cca91e1d3ae67378eb899d70b0c8a4501799e610ec80b8cea9ff71e7c2458515197d355e0348d56a85b50b48b84eab95963aaa7e3ca0b1f8d49263d7876924923fc47fd50f383ee43caa25cdf522f1483e8439217241d47be1f48f729fab2c747ea4f73863e088c7b94fd59faa475c59252a7963a38647d951d79f56475c6c64c7598ea0f1495353059296137c4a4525394161e9c8728c6924a64d2c6449304a5e34bc43d6510f95ae1eb49939446a1ab364ca118cee9977080c65d4d658f5a359486a5265a4ca4be299acacd15c24cd293bd0cd24ed4db63d1803326d939fe73f910f23dd4a36511928d144130866118c21213139666418c851cb151266458c8d1cb1306660c8c1b2131511e7f590cd282d483e90790949d672b047ee8eb31b1951169ad81fb21294f861739148a60b464c9825353a6024d4c9f05055a36a2f0c82a533d8e661ab499e4d078e8a1cbc6835443a7324beaa1cd439142951063d8874924d141063b485c319861ab4326903920823ff2a1fd0a31de950663d189a7210e506294cd2452531310e6218c0ea87b39846888f36a87749cc58853f9938a4fe265ec7b10bae1d247b18cbd1ab550e66c48ea925ad50de6fa901c9d2741247495407a80a501a9c5c7af0da64e2aa1ac46b1c1139063b98e40a8672b04a0b5431961a3faa749ce9319e150a66348d8c9ff31ebc2e18ff8a70f407473c9386a4a71eb463490e524a650a2a17d32721d53a968438ea4a58b4b1450a54179596505a962d2d7258a3622a16d27925ad50ae96b93149c831dac7204c979936325c78754299d4a4d2aa13c7631e21505e87a9416a4df49bc3d14fdf84560c0c7ef51078ac615847b2526f89e249ba791c7a700d60f447914e758f5e1da432b8d0f1cea441a897d17b225d4da63d6820f064e4da2a12c14b2469468614a8303234143ae7f590eb24e138b67169222a33b27dca004fd19fa246726b3c05f1acd30ee3a48c3aa84704c401d8f28a8430e046d9541f9ce627dc88c509195964242897cced22ce1754897540d8f520fa4a06541d959a3aca9d0cd6f0b52373a7e8cfd127413cbe5888b13254a2c343568ac29e631ec479888231e5d46367eb83030d493d567aa87aa9d070e249ff50798f52020c83c4fef8f4603d41b88feea0b33a447be4e599cb241643d58edb0f59426684c8e832319506e94091d724d9506699192d4a82f3fac93891d7a3ae2b82a0acf3919d535663d0803f1ab1504e86385911c5150463d6826d063a3c12a07c4f10f5d49be3d1873f27753576677802f005a3572748c4331d2136066c0926f137a3e42a06c7a9012607546e7540b9b9208f47935409937a4c8a747cf770f5e401c74754079cf21d7473b5405a58e0f3c7b15403878e0f2c8785401a62a488c9618e2d1fed4ffe3d2804303aa3132734c9a71cd2282a9fecd8327ea41444d38933123a07146e353fb8f4224cc8828d84a7f347a47548d7ea6074c0c3cf4c73a5aa3aa47c94efd8f42076c77e51fd81e647f28f7cfe105d20bb48f753458f4a07549a24ed19da231ca6dcc7b3079a385a6abc0431aad3ef6361865f0d013fde50592d4a1c343847fb4c398f5610bc3588ee09aff35fc93789bd264544ae6c492d72256269a7cfcf9f1871448e6c593011f4a39cc89153d7a7ae1ec268dd3f51a3549c657d92709b1b2bec6c6526d95f649b27d5caf91b19473e8e78faaa1eb473c5735121a2423eaa848d12115cd4b0e51692c2a4d728645184d259a4a280a6bacd251ae93e767ce8a02a6033e745024d8b9f3a35d292bd2571b153e4e92b8f929b13495c5004d819b023622828cd8120a135fe6bf8d889cdb39b43d552dba5b633b26aacc151aa9330666087b298a331443d2524ba49a492a885c491221535c66b893009e8704047a14dc79b8e1ea297ec74925f93be677c87a8a7bb4f743d45139871a44e278cc1d51e313ce61138f389f633ec48454e339c661eaa85fd0bf0f3d370e6e187b29eb30c447ac4f3384063cca63ccc7924d541d62f490749d8b3b143d54d918c9e36429b9c5f10cb64dca6d5c6d51b5530e67d28c38a2474bb46a34c399872351a746c6031d19413e7f08118a7eb35fc8284e8d88763a329d6d3ad0f164fd2739c7a714163b5c73953f5a7ea360c7ce8a391b0e413c89190911afe24cc3c690f4a7ef3e74827cd75140a) (ReplayFast.packedGroup 6 0x81c8685015a8b61e9c6408e6d1b7a1e2c3d487af1e021b4c27887690e6a1eac8468e8522f21c443898df521b21e0486294571a5e468c6f7901519e611940dc8ec5020a1df41f3907921463a6423291a31a5e320486286c71ad610ec64891270efa132c7874e99a76a1eb43468387044a3a647878d1d23ca438423290a3287e3bc435e8c8f1b5e3ac2870c34106d53b163d3846521b234bc64091c10f021c4c38892b70efa1bec37e90a31eda4ed43468f0ea3e71b148f9536b8f4e11bc3ba936aa44f1b1432692269ed7169c7b553b18eea4ec26b5cc81234643146b54e6d8f0a460c1468e6d07a237b2736c78523060efc3c587a91cda3b143d592ad167a3b6c79c8b730f5e4384a31828d28b64324a22833f068234747c68e76a88b1eaca228b0d15864eb456c8faf1c2639341468e1914722e649e081530f514f067a78b7f137a4f8c9808e7325da48ec7f58fb51f723efc7ca923900be4522762c3bf0f1639b43d7945b0e6a518c80393b716e6438456c8dbd0f4e432476b8a0b1b160a345868a391d8a4f045608d871d0e305460b8c5706720cfc60e8b7f173249e497489bd27c638fc70991830f1628e486493011ce64bb491d828d2282516c7268e19161a1ea473b9073058a2cf458e8fb3256a3ee40418fbf12663e5491c942d1b0a4e7c6b34e878f163b143d494631d0e04141f3834123c93a1e8c18ec50f161ea43d7877d0e6a13c46de945b0f4e1e046409463200e0a3473b8e87163a4dcc8628e590106021c72f911d28a235bc6714e598f161ea40dc8f7e9d0f0a347628f4f16fe39dc1e283c9258e516c3d7878b0f5226f45cc90c90f4e3b5c5058d8b14724f045608d870e6a518c80393b71c9a2dcc8708ad91c322c346de92b50116020c72f8b3d126651449fc8d6f039a4c0473992ed255248ec7098fb31f723efc7ca8de51f2e3abc5c8924f236a41947f58e871cb2434c80c944b1acd4ad63c59108a7830a3418993c11d8a39b4a31828d0f161ea495a83411f1a370a95ad18328b61ebc3c587a91cda26f45cc828d06264dec9568b3d288a3b6c762877d0e6a13c47268b7321c22b646de878128c6401c73b8f4f16fe3e3407f8c4528a235bc0ea8933256a36ec3f48ce3163a0c4c1468e19161a1e2c8648a3927c64c048918e731f5e4bb47098fb31f723efc7ca8de51f2e3abc5c8924f236a4194a17917125ae4c8c9cb8d67134e091c122904ea56b1e2c7629108a47339dc6f282c52471338e96393b70f4e1b1423782c51dea4dac64c914119e237d426484cb19c64ad27c6c3131cbe50547c6805705860aca762c78b02a61ea271fcad91f5e4aa4a2492ed24f239cc9f19300a1c31e2c3d48e6d0f4e518c803828d28b61d243d79465230643848af81d7039a38fc19f83411cbe3dfc0e18ec50f161ea4a2d87af2306518c19f83411cbe3dfc3a4900728ca504c8b58335252a0e1c1b3915f03aa35bc39a84f11b7a1b1c3c08c81051a1df48d88e5f282a33d47c68057202e39c467551b1a3621ebc36387811dc6029405393871a4e431483a86971c6546c68d88e5d19ea3e3480b8d370ba639c42dd9075194a37e46e18ce31d5a33c43888d2705960b3c85186971d7639848364ec58f5650547c6805719d639e41db91791bea3b1271fc78b0f5239b4a2d874928c6401c3d79465230643848af81d51ade1cd46de86c70f4e1e0497e8e3f0efa14643d58f391d2a36ec0438d271fc640746fc8ccb0c3a4ebc23591809d2b1e2c8c190e1221133ae6758dc2a1c31e2c0a987a89c7f1ebc39a93b725fa14643a4877d09e21b1c3d38781190238fc8709049275e43142358c989cdb516ca3190070f161ea43d687490f5e51948c18e6d1d2a0cfc1a091e49d2b1e2c3d4945b0f5a1d243d79463200e51942ff91831cda457c6b78dbd0d8e1e9c3c0873525fa1df428c8e95286a1e2c3d4945b0f5a1d243d79463200e51948c18e6d22be07543be8d6f1b7a1b1c3d387810ba642746dd8089010e349c7f18df8a13b1e2c8845435a75e4a84a1a50178d8e431480b8cec9cdb1e2c0a987a89c7f1ebc3be87a70f021cd4278874919024bf428c90e11c7e50d49d750e18d8e1ebc2e985bb21c23c4c34e8d26a8c71e14a314ffd858a3ff2762c7ab21e20c4c7628e6d213a5184689831d01463d027fecffd228151960829260a8c7460c3c593290f51349e3898711287e349aa2fc7a71fea06e48e2545ba8b61ec43c587a928be0cec19c8e5f28c60e9488454638f62516c1e691831bd1518668990d30569517e3c2945b1b721ec26b5c43b1ad551769e38db2a6431934990545b8f16054c3d45239963a48e2a22c28d06264dec9cd9399288943266c193f5134e413449951e9a3d23602a1fc465287d41ce83990c8a8b32e647575457990251568e08d2f21dd4dae3d384f51a2a49549b5545397223582666c7a907d2333278bd4031e2d3c3e2d385ad0f7d42363d786dd2119376e6b08ddaa0bb2dcc8404e3f8a8a150c9508d2f087638fa6edcf991bb53296652905d1e1d51369278e4d289943be86290eea8a31ea407f815d22bd32a66ca8f4ea0af4c9c56592a715c23ee46348fbf1faa415a9d8c5d70d864ec261acfab23ae3b2c61a4ca3994632a26dec78b0f421ea40ea80830f1a36f287cd17b21f1513e17a82f70f7951367df8fa29ffb37d489651e99d52))))) (q (q (q (ReplayFast.packedGroup 6 0x3164a08878b1cda1e8c82692f90f5e00cc76590070ed21ea407981bf1e723cb479583791b923c446de87a7286e1e04363877d1ffe36ec6938d6f262d3ffe3c587a91cda1e8c0798dd6a8235044736878b0f461ea407993e522be371482254378f5203cc3d88f7506723a3a862d1831d96431473687a3286e04d40968dbd0f161ea43d686c7147243244d4904d126635fc9808e7325da448c7e08ad71b5a2cf45b987af0f4e3b2c80392f9210a39343c2874925be3a6c7ff8ac324764a048518089010e36ec72e8fe3267e2e645bf929519e226f499192d722e24ec482b50a39cda1e8c3c587a901e6375a862c7b1067639b43d1878b0f5203cc76587b10672397c6eb53b18c9a4ec27ffc7af0f5a3fb43a487810d8e1da486c92331d921ccc7ff87130e2213ac7fc8465218a10ec3be90a31ddd502ea058ec8a86f36f43c58e6d0f461ea407987ad0d8e413497c87af0ed21e9c0198ecb200e06fc7958f2d24ca0de46e48c450b7a3c44a1b87810e921c4c388877d25e238246dd933f1a4e5144924883b0d1a132c9da4e098f5a1b1c3d387a9037e47146968d2724aa431470484f71ba23d6aa1bc78b1cda1e8c3d480f31d961ec419c8e5f1bad36b63c590de9cff04c40968133025e39fa765d1831d954b8e7ee92e29b3b3dd46ce4e8f9d1e1ea299fc7ad08724cfc6d64ecb8f0a1e2c99487a8a5f31e2c3d48e6d0f4606fc079828d25f218247659007286e0f941ef839f0bea17fc3d587ad00660c4c9b68f5526f60de41ba8fe11e5a372462290250342397c62b93b327be314c86a502586260a343d490251a263c9474f907aa86f1e1473687a325f21e2c3d485f51d9603cca1b8dd69d97460c3c28ecaa5f31e148c192f9278a50dc6de90150f160a343d48e6d0f4603cc9e287ab037e4f743d38781200e1ebc18980331eb241348128e451a5a47140eb925502ba057c1d083a31fea4db48598375211e344c9ef87671d3e37d411d8d3120f640748ab87ad1aa6398486587491d7630ec69b5437877e1e2c3d4828d1cda1e8c07987ab1b7606fc1898f5926da4dec1ba9437265a021c04487ab0f4600cc0df819f1a3a312462b910d18a2498a996d15f24ea39dc69d831d03ae0c4c68993df056608fc99654378f161ea43d6877d286e0f2488a54379b7a1e2c14687a91cda1e8c07987ab0d8e06fc9b68375216641349ee90150f4e1e0480387af1eb2054c8af92751ade4f7c69394369a6f34dc8a14ecb8f164ca43d452f9a3061e2c99487a89f47493c5cc8fa2a78b1e148c183bf202a4f14803878b0f524be404380890f5e1ccc9db8e4d16e63f8c5bf8e5d1732022c59e8a39219239b44d487a3209a24cc6bf9301037e4f7473992ed2246386458680f3210a36f47659015278a401c3c587a925f2021c04487af0e664edc7268b731fc62dfc72e8b9901162cf46dd8a39219239b44d487a3209a24cc6bf9301037e4f7473992ed22461e9c9d4828d1c322c340798dbd0d8e1d243be90770e921b1c3d38781051a1ea40df944125461c443898d271a2251446b78fe50c5a1aa497b90ad228141de58e907722be49d473b8d6f03ae33249638da715824a1c48f912123ee362478f4ecb95b24aa47098ecb15b2022c59e87a714160a3470c8b0d1afe4dac4de91f726464b5c8b8942f1f6a3ee47df8f951bca3e5c7578b91249e46d498f8b1121ca4d2c48f939f013e054c91c82b29d972c7482a942f22e24b5c4de93229e3f384c8b8941720a9314e6298f1ea5f31e2c73687a30f5203cc6eb53a9a78a401c80a878b0f5239b43d181bf01e641346de87ad0d8e1d249d4918327ba4be43d38089010e36ec3c08fe30f5e1df47658e79074240cc8af84651ade46046938ff508764ab46fc4ecba02a1eb43a4878b1cda1e8c3d481bf278a460c9ee87a725f2021c0448fe30f5e4a545b98e5d17322b5c0458b3d1b7636f436393a9222a1e2c73687a30f5206fc80a93c523064f743d390491c9a2dfc5868ecb147243244d4904d126635fc8918faf1c264c0473992ed200e0a3407990851b7a4b1c1d183c9250e4a0c8af927523ee11946b78cc91c5646047b78f71137a2b0448f843b0a8a3ff46af9056a55b174c95052f98f1639b43d187a901e6375a9e2d1830f0a1e2c99487a899c333f46708fe1278951467878d26a02b460c3d8878b0f5239b43d180f3202a514497c4e8f9cbe34c2a28c3a706760ce48b552f98f6245a43c581530f51423e3d1828d0f5203cc0df936d06ea00cc7ac90251c8a075c9ef8d131bea423c97c50158f161ea43d883cd2229332614687a3037e03cc7ac936d048a0dd49ef545b8d8e120c9444f258626344c02b82b5056637d47924e6d90a639b4a2d8cc923064052664cf010f5540563c587a928b640540e7815b22be041c1e88cc9020651446cd87851d1e1d243d692ad1cda388c8e691c722f23b6433886691df238040dc8f7f24be3c7277cd0150f161ea40e786a51b763be276cced90f56516c7808e6c9db3516c6de878b202a39b486c8ed928ae33e43d4815b039e460c8af94510206397c7034ed9a3061e2c80a945b190239b46de90d923821e043c287a902b633241e881cf22be514408381031b363a3c73b874910b61d1473c87af27161eb48bc84f10e6a11942ba92ad0b7a3a143be81b9218a1c4c8518f7f276a3b6472f866f0cca) (q (ReplayFast.packedGroup 6 0x37d43d28f7f05f20b148e94df1867e0d041b48df0a8cb32fc86383bf0f521ebc3d886d30f0a1e8c3cf94650f561ebc3cf87a3085e37f42df8df5167a32fc2d18ac1123a41444fb92f51f3a269c6c091191f5228e49769121161a384c1df87b11c9a2dfc3c289ff1a8a1eac3d7879f0f4610bc6fe85bf1f9e1ea43c2879f077e1ebc7228de91c2a0a3416292c7059a1e9c84c8e6b194e1e9481193cb1cde33c426c91869a8b2c7470a8e191a8a282c50a92671582247482889f725ea3e744d38d8122323ea451c92ed22422c347098e191f661e141df8e1514161e9c3cf87a31f9e1ebc3d88e4d16fe1eac61c8b730f4224cc8768fb9220a1e048c98f931f7e3b4c56594171fb9499e5cc89bd1f22499ca0b8b7320a951963d687a50e920a34a328e7719ae3bdc96387a11ade073c3638da70f4d3f7692290651fba46d4753924f16ea2e4484b8ddaa04719fc33e9312997f1eac3cf86b10f0a1e8c3d58cad0f3e10bc3d787b10da61cfc6fe8fcf197e16fc8118cf1196e1c8c8ae92c71bd1424e7dd944ca3af2b0475991d7248a424c7d84c3998721e9284bc7b116fe393484b53e993ee269c5058f930f4e1e8c9f48d7a9be346ac6ec505b8f52348482d4c398f521e7c3d586b10f5e1e8c39f842f020a0e1c02181d519ae3f2465685f51872333c8118cf109da37c465b8cc528ba3cfa9e7c7110e263c3c9e74cd7a18e16547d04eb78e6e3ada731c91d12664fec6394cbd997a3ad47318cd6a53b4a743d44ea58f52348485a4d979b2e0c0c1805193923a35e48c989f7123a269c6c089ff0f4650047528c8b241d3a964fb891d134e36044ff87a30f3e35e475294009aef1ea407990fb1bae35bc6bb51f5898247d26a5c1b11a9534d63d68209044234d27e7c7ab0bea1cdc61c4dc79b8e1ea2888c20f079a0d627fdc79f0f4616547fd50a781e6088c0208099214d454e3cf848322a61efa6bcc9f7134e36044ff87a324ae35e4911911124cf27dca0092232012483a955cb1d1c32247482889f725ea2b046c38f9d134e360488c92ed25522c347098fb30f5a2b6491d893324ae4aac8328fbb1f7e1e8c3d38a0b1f263ec49338b111f9e4ac45908e111a31499e56087ab15b21eb4952939b2732421c90b92672672491a952c93315b21eb463192a49f632b6496190891f613516146805d05ca0ac2769ca2114463b4c8aa85871a89371e0db8dc6a1f743ec3d4506f851a4e72722c2d3059239da77fc7a907ce42d28c2c2d1058e39da73dce7b230a3bfa661c15322e5355e3d081d5011e355a8d6c381235935660488d58a5eb3e747d2544982a631aa84ccdf500c219d41584caf8f3e39bc6788caf1cd54a964fb891d0f3e4a9484c944919fe475497a52eba44e39ba6a5c1bb21e1468604991a0a13327dc9528c211832426492d8d4aa5573fac8758c211832496c9114ecb923a1e7c3d089331d95352e8c98d4aa7f724749fd879ea1d34a04a0d8edb21d14d7e9119416a89b1ec45bf944ca18b39447a85335a66a2c427efc28907de3f7a765d1051a9548961859224a4ef2b5c3d692771a953aae8228c4c9cdb39b43c287b2a66b4cd475553c383aa4f0a97cc7850f65513e4e789d1187e425409f944e9cdb214c3c587a91cda1e8c0df92f923064f7297cd18325f21e2c73687a31d9643143d587af0e661ab481c90070ed2170c3d481bf01e64d7c91990db255637249758f2d198633f47f08e450f0a41bc59e8c211e4e0d845cc92b320822dcc86489a9209a24cc6bf93011f4a28e45608d871ce64bb48908dbd28122b2c87a941b28be022404392651fc62b645bf9056a8bf1ea4a2f92551a5939163d487b106760ce41028e5f1c8a048408e8f30a0df39b43d18cfd1fc21e9c3c587a9037e03cc6de83e9011641bc66691c50242047492a8ff50f62081479850c58f161ea473687a3037e43148c193dca18b460c862878b0f523ce46d68a39219239b44d487a3209a24cc6bf93011ce64bb40798ecb286e3cac747926515b2502499390c51db61e2c51c90c91cda26a43d1904d126635fc89193011ce64bb43d480f31b5a3ce476594371e563a3c93292a9250230d40438fe316fe36ec56c8b991b7a04b43d787a7026a4b7c97d8131251e4be43c28e4d167a1da45b98a0b210a422c3d187a901e63ce4098812d0f5e50dc0199007037e48cc764940b26421c646e48f27048a090c124934122b6047c1468f3322be4bdc7f083a1074631647c2508b9586422c82b8fab0d8a19346918fb50d4a26f448f8fb926963efc7978d64986b1e2c73687a30f5203cc6eb54099cda26a43c587a3209a24cc6bf9085147245c4a0492d69d1f0cfc1a08e8ea4cb1e2c51c8e6d0f4642144d4904d126635fc6de87a725f204d43d789bd26464b5c8b88749025a4b7c97d8131251e1e147268b3d16e643249808e7325da3b5c8918ecb200e1ea40798b9924ca021c6dd8fe316fe4a543be8c350f5e3fb43a486c70f021da486c92330e66367c38987111ff25144649862d267930d65618c350d8e1df43a4878124d241f438987110d4e514261acb1d22422b2c87a941b20aa30d494c87a712663a5c88f891ea4cb39b43d1878b0f5203cc6eb511fa23e516a795d2f90f1639b43d187a901e63b2c8628f390f0a1ebc3b48033200e06fc7958f2d24ca0ddc1ba8c451bea366c747934118b6) (ReplayFast.packedGroup 6 0x1b4c7fd93b7230648dc3d081d521f548de3d387b10eea1eac9b9879f22f61ccc35890a1090611bc9b8867d0cf641249e58f711cde48dc67888371ea135063d28e19163a1ea476092350f624d846a08b0d16fe28e47fd87810efa2cf456c87ad2306362c0ea90fa9b171ebc7268b731582282c48e90510f4e3b5c6c58d8717321eac3cf87a1126644142418d1b260239cc97691212476384c82a94171fd645c46be91b91b1135063d787ab0e661e043be88530f3e1ac48c18ffb237a170c81d84251cea48cc2418fc91a821e8291ad18324693b063d28ec11ff61ea43d5879f0f5e43dc083940d0f421ac47194ec18f5e3b047fd879f0f561ccc35886a30d4240fc63587a5243f1ec43698733276e48f43d0879f052a1ea49b087810efa1a8c3589183243e43f417c90c7204240cc7f88cf11086471c3b1901d270e4b1c0308f572606182c6838cb919b93b063d493611d8250343d24ec18f3e1e84882893314722b04505891d20a23fec3d38ed71b16361c3d5869f0e661ac435186a1207e1e043be8c6b0f621b4c56c87ad17321ea48c18b73276e41243d289bd1d82421468d9171142a4c045658ae124662c3493589330f421eb448e879f18d2494c6be91b8a4d749ac6c790f51d662c4489090e91f6a4c7c7dd944d1a661dd42378f71225e109485f8ee11cde12fc9df84f519b645728dcc9a9277e4562919c6d30f3e118c3b4923323724abc34691c29d671e8450587a70f5649c47598b0d18c640a44d44c6ba30631aa69ccb731a721eba760c7a5210a247482889bd23d24b5c76093faa443404c7394d33963a386469950359a2e5032906d20d204138ce3d187ab0f3e375487b526f8f561e8c217859d24de38cc6974ddf8f3e115c6ef50f7a1ee1e8a9e4cfe3279137563d5879f085e375471984571a5d3fee8c18ffa9b73401c36d86d31b721ec298fce19263d3ed670c8fb4a12717547b24d39a0ca34e4849527b8f621c5c93d4ffb8f163fec3d493611ff61ea40db903524421e7c3d093171ade375c04c809723961e143d783bf2616485414a91bb258e1ec48d992f326164b1c51c87a924a21ebc3d88717251a2e645b9891d20a227dc97a8ac11b0e3e7465f8ecd25da44843cf87a1220a1eac3d38a0b09ea285471292230f4a26f456c8acb210a398c91d941b1f624a9c3d787b10e2e1e9c27a879f0f423d743a38745191232143d5873308de407c7b68e3b19ca3d9a953cb1d254e3f5470c8fbb289a17d495852f3a5e640d43d4878524a23fec6eb87850f5240d490a82950132025c1df91bb26164b1c5b98a39036e488498b8d6f0f4e282ca008ffb0f5206dc81a92210f4e1ebc6eb8785242a1ec414a83bf23664c5c98592c70f3e35bc6f154019c322c744fb8cbf142a2e643d891b3123a414497a8ac11b0e3e7476692ed22421e7c3d091050f561ebc2fa902315b248ec3d289bd210a4fec73194011f622b2c8748fd51f663eec958944ca5e71eb43d292f321fa516c3d352b19a724ac459092a5162226a48158b0c9bc71e8423791cb0f561ccc35885f505fe0bec81186c523e64c948188de319e2473473085bf1c623f4c7a551d79aee4a0a811c7a125e6516a81ac785206a48d61df828d1e9d40d63d787b1206a1c5c946891d20a227dc97a8ac11472361c7ce8ffb0f5206dc3d587330da64d847d08cbf1d9a4bb4890879f0f4244146eb91cb1c9a2dfc3c2923517321ac459e8de91c320a3480992c70f4e282c9e584f5142a408c7129223163a1e944de8ad91596398c91d941b23ae2dcc82a50359ff61ea40db87ab0f5e1ccc3d893611f421e843cf8dd723960efc358878526522dcc48e905113ee4bd45608a391b0e3e7465f8ecd25da448488293171ade24cc7268b7f246a2e642fa8b3d1bd238641469013206a1e9c50591bf258e1e843d586b10e664284362903120460b348c290a50cf635b47f88cf127b639846a786431e3546fe50a8b1d237e2c3481589a91f2638bc56590f52836475c82a51bf96e6247482889f725ea2b046c391210f5e39348df8e1320124d7a8dfc7af0da61eac399879f19e234048df8ccf1aa23a446e48f2d22e63f843d2535fa6be415265fc79f0f424414499891d13fe346c3d252358f521e1491a8335265148d63c28ffb0f521ebc0db87b1246a32fc3d88c89190a1b4c6f492c70e4a457291ac79f0f5e1eac7fd87a9036e4c3c6948ebd1ade1ec4369878523961e8407e85f50d621ccc1df932906ce0d8c1b08de9051a48d481a92c70f4e1e047748cf128b6406c85c90bb1c021af47308c5d23c639846788cfd0f3e39bc3d787b10f4a3f8479b943d27b2402c7b68e03195e4dfc82c4ee98f5617d435891bf1aa2333c6e48e911dd140d63d587af19f640d481c903700c237d489250318f421b148184cbf89ea1e9477287a69ff7460c7fd8785077e0a347a74ffb9ff61ebc3cf87ab197e1adc3d1842f26cd32fe3d7879f197e472c3d587a30e7e10bc3588489090e38cc6978ced09d245dc7bf87a4997f1eac3cf86b1197e431c1df87a90f0a1e8c3cf9465052a40b46f88dfd0f0a32fc8639465052a35126fece150f4e2e6498592c714721ea43d787b10da639345bf87ab0f3e1e8c2178dfd1bea16fc3d289bd1efe024c17c87a116e60abc88292ab00c21d2473592871cdd351698587af0f561e7c3d1842f1bfa))) (q (ReplayFast.packedGroup 6 0x47265bf8fa2a66f4cdc8e451f98f3e120c8ac8f490f5e47e497f4ffb9ff6488aa13c7af1e921e7c3578f0d1d09466e8da914ea1cf1ebc2788f490f3e439c8cd8f21284d44e6a148b3d1a462c3482e4e8b9f723a2a8fccf490e8e1d143cf877d277d4e563cf86b11e924dc49ca5447a88e4a863c287b2a88f1e9c14683d10f0a1e346f6514f8f5e2dcc726914f249e3e547d98f970f1a3792a0ed41d288d4d563cf848326a9389e1e6820f0f4a0e240ea8043064e389a6eec7a50f524f740e08ddc9d1741948da8fa299673d24640879f0f5e48c4369876919663a2c95091f919a5377618f87a50f52073c07983e9053e0f446ee9139012e39fc75f817901be4afa813cf4919021e7c3579319204e468a766c4f11a794f463d98fe327a14cd656b9334996732cc3d74fa38f5e2dcc7268fa2a8b30fa417e8099012e3f8c7bb51f98f3e16747c0505da5a2417498f91f8a87750a48669272a88f43d4a23905d1f723efc7ca8de51f2e3ecc92791b5263e4b44866943a99a716742788cd2a873346ca1c4d61971e358282ece1926dd3f0e3c587a8a3f33ee48fc4fa39f7e3e8a8fccfbf23f1418e87a8feb20ca46d46b192d325a22c848cf90631f863e5482e8de4a11b1e8c39a879f090643643b484f121193a4e3d289bd1d2541767cb905d28b1489e3c587a89d2742146bd4cd399a63a4a88bc3e9222931563d483e901e6054c0db8c55222d47e67ca91b51bca493c7d98f969ae335c47278acd23f132366438c8d244d46be18881c7235d4f0e3d280ff278547a682891e90f494fe63d293f527f151665c994589ac32e4c6b04f9997223e627d9cb9128b143d656690f49f2b2e647ca5281a5023eca936d26d1f6536266c48ecca5af4b5c7665273a4e63632634cc6916253f2e7e59276a79f4f3c3d04d279a4e1e82a1fd43f0f4134d669a87aca5d713049754e479c8e1eca895d12b2339516ea2d87a0a1af0f9c86b4e639cc61e928d0c3e9234147ce8f987a098e731cc3d2512b9a3644aa7a4c7851e9147f632a87a907d21e8423786cb0ee242a487d8d7723fa41a46b78dbf23b610ec6f053159a3626f46c2912b262a1e926aad1ab1fc63552723c29f07d20f34621878b02a63d3c608816b1c8d495e1f49448a47b3e9c7e04fe7a5da3e7c7e04f499e923f9c0a9923ca62b4c547549256a47b3f9c3d883cd230637a27a4c78b0f5148d63c587a89b47368c159521b85363d3a713d3ff1c4e486c1344d218f4a0754857911d1b9e4f0c6904d4183aa0efc7a78299223a37dc7c38c0f1a4149be1e68de8998f3a8484d5001a5ca4b7406981729ccb0a6c7325027a04e1e7a86bc33521ad34d63d2838904e200ec6138d3522394fc69f8939c9fcf1e143d950a98f4a03cc0db87a10d9642a47f391f4a11b1e8c3cf859d211a46548008cc6a06727dc3d2891d20a226f48f489ff12664fec8ce4f9b8f4616747cd50278846409a68dcd1b0f49435e11290d6a38f282c9064f9b8a323e6a780cf01161942de27a87750e2e1d2436990b69bbf169c2d68de6a59b1e8c3d29085137a26a451c91fd2599411e23290469ab335643d050f7963a38648324e0d9c1a1e143d981530f161ea2906c9bd0f4a1e7c3d091051cc546768ce90851af13f9e8e58fe69c1b38343c287b29ff7362450a509f8906427c7e44dab8f661d746d551f5a3ea1e82823c45d097e411a706c78b0f0a38347fd87ab0f3e48343d7872b21ed3836906930f1c1934360eb8d0c9c1b3fec3d587a10f3e120c9b886b1241a460c1468e0d0f62377c1e891c72066408486390ff0f49377e3cf87ab0d621e842418ffb26e2483414691831c1a1c8439387b1276e1ea488a8ebd258e35bc80c85530aaa4e52906d20d0f3e3fec3d586b10f4610bc2ce8ddf24de1eba81ad0350f4948369068d410f5648d42f687a923063fec3cf87af0d621df43c08f49247a1eac91a85ed0f3e1ebc3588f490f021df49068d410f52460c7fd87a501e607547d08fc9218e312c3d287a9230648340ea903d01224cec6ea4c4b8f6251047288c4b1fe148f63d3923d1c42472c048808f051a481c9e4865f0f621d242eb86d325fe501c9b0845d1f424d94863842524ba412c7288cb5245148367fd87ab0f421e7c24193710f021df43588d41246a1ea48c187af0e660a349069183051a0efc7a7520d8f621d242eb937325fa4d8490687b10e921e84241917b28824a8c64a91e0a41b1e9c90694078f5e1b4c8198ff1280d483690690309a8335043d4918326c206dc7d04dd59fc64f426a0c7a5158224748288ffb0f421e7c3d586b10f5e350436992350e923a246ea89a91b024c047d28e350bda460c9108fa914724bb489091051266362470c8e4d16e64ae45bf8483163a2e6473a9085123a1e7c3d0910512663fec3d586b10f5e1b4c91a87491d1237544d48d89090643043c0877d173228e48c18ac10d3e487c91987a7141645c45868acb282e384c4de8fb326964b8c69c4e75967a386c73a8b0d1c264154a0b901322e14ae63a4879f0f42120c35890c11c6a1b1c7a783cd1cf24ae481992592042431c77b8d6f21724d0c3d24d41a3061ea43d883cd222939d63d587af0e661ac48de85c3084a39d291acffb246a1e7c3d586b10f4616742178ddf24de1eba91ad23523060efc70a52358f4a48d43d88d410f523b043d587af0e66) (q (ReplayFast.packedGroup 6 0x1d2456b859d0f02120c70c8b1d1dae28e448e90510f5e2dcc65986d30e6a1df495b9261161a26f4642878d23d24c047d2922125da48f49a88e470f1a4c5c3d94e47934e391c7c88b3d1f7249bc5bf9295229e46d487b942f244644dc4e890871a3e14749c1526f8f521ecc0a9926ea3a7511c7a487af1b561e343d187a519aa1ea40ea90faa22f4d448878fb9233743dc8cd4cd58f5e1e7c66a94470f42436488b8f490da645ec64091c10d8a4be42418e0d051a474c70687a9288e445c3cf8cd51e9232043d7878d0f424be41468c791db6247449991050f4a26f49fd92d720a2346c9808fa514724bb47d3917b1ee61ebc7a493731a5e47e27b9cac322421e147268b731dae42147b994470f423d243c08cd50f5e1cd4369879f0b3a1df464284f1222e45ec64091c109063834181869920423fc478893870ec601848cc8f57217a14947c44f739ee60f3488a4f73a26e2dfc7b9922315b24c9c8449138a3a73e6c8d19167225a17548c68df5245e0b9c8e95137a26e4b0263cd2f90f3e1df43c2917b238231e41e6911498f31e84362879f22f63d243ba84830f5a31e48298cbd0bae38dc66f90311bbe411a631c9a90f4628e46318a0b1bda05dc98b4cd58f3e1e848829447222e1ebc4de8933123a28e44d487a30f4a42146af878d0f0a3d247268b7320a2346c9808d891f4a4bb47d392f91c1a33548578edb1dea511c88b879f1e924be43d787850f1a1e8436987a30d8a1dd424187490f4a47d46aa4ef595b24aa49938ef507a20f345058b7f18c64b4c89c4ef58f1a1e1488a87a8a15f3d24369879f0f421e8c362877509061eb43d2874923ea355266ac77d10a61e3488b94470f5e1e147a486d31c1a1ea497c87a31eb21e8423786c50eea1e043cf84830d321a7c66a8223215e1e940798ea91dea1e8c3c692f91ade43ea77ad3251dea3b448e68745217a456c6868e391a124aea66ac7850f421b147a492f90f3e120c70687ad0f4a414c2eb91f5216e48bc66a8cd919e24a249e790211ade510462190b09d533d2436987750f421e7c3a485d723ea5104941922f0d124f3a88bcf49288e445c6d587aea22f1e3488b52d7a0a2346c98092d71d52362286cc79f0b3a1df427887351e921b4c3c084830d5e1da486c90272276403c88051179c1a445c76d828d1c322c7448e905112661e7c3d091051a364c047d28f49288e3b5c51c87a90f5e2dcc369878524424bb47d3908d051a247482889330f3e1e848828d1b26021e149108fa514724bb47d38f490f5e1b4c5b98e0d222e3b6c70c8b1d288e1e042418ed70f523d6497f859d0e6a13c43be94270f4a26f49b08b0d27f650e43c287a9079a4452a1ccb7f1ee62b649549351202644540a98dc5253a282c96383c921e250e4911932721d643dc7dd914f236a34cc59e92d104460c7c844938d158635249db86b1085e4f2c6ff508d934e42348768b0d0f4a26f46ee8b7f282e511c3d08f490f021ebc36987a30e6a1e7c2ce877d190a120c3d487490d8e44549638da72506169c41d84bf20423c84777861d1ec5505e56c92a926a20efc8098a0b2872488ca1790f71f76453c8da8d33167a4b441818cbb274e4b4c84a8c62a62b3d244de8b731c322c743cf87a109064414499891d262a488c8e793511f72453c8da90f71fd6505c87a8ac31c9e1ac46568d1e9bbb0f3488a50a7937a4fec3d2908516e6383476d891d12661e7c3d091051a3628e43d48f492856488c99390eb21ee3eec8a791b51a662cf496890a725a637748e39244990b1ebc278879f0b3a120c7a48c85190e10a42608dff1b421aac7eb8061270e1c443898e031e1e419c72193ec9ee71cd43cf859d0f42120ca238f490e921b1c8fa92fd252a149428f92df19e24e0e7379382a5ff0a3448e905112661e7c3d091051a364c043c292211f4a28e49768fa71e921ebc3698e0d222e3b6c70c8b1d09061ea44d492ff15b24aa47b98b7f0f4a03cc84289bd1abe4c9c94092cd0e664edc9b89013222a4c5c9638d6f203215542a99394a59b2b645b98f4915864224a1490f71f76453c8da8d33167a4b346344f738f0a1ea41e69114a15f0f348578f73245a0574a2c52ff9e921ebc36991170f3e1e8424194470f5238343a486c723ea1e9407992ff220e1ea43c292c72229441e6d392831ade20ec25f8eef0c3a3d8c7af91070e32157c7998ce0a5ff1e143d483cd22294b369669150a22f445c59e879f0f42120ca2387ad0d8e47d47a487490f4a386458e891d20a224cc8828d1b26023e943c08a390f5e2dcc36992ff0f46269c846859d0f0a1cd46c48b0d0efa26f4976923d26a23ee487387850f524b1c88a50e7a1ce1e143d483cd2229439e5bf9283229e40848da86ab21ee439c6af910ea5ff3d243d786d30f3e1e8424194470f5a1b1c8fa87490f4a1e146aa87a9258e44526aac7a9222a35dc1e69282a22f1e7c3d08483288e1eb436391f50f4a445c723c79f0f461e142ff8483288e1ea43d786990d3e37cc7238f490da61d243cf859d256e34bc81085d327a9445e7a487af0da61e7c3d094470f4a120c3d686c723ea1e143a491d70f0a1ea496391169887026404b828d079a310c6aa5035a06a4ada8b0c7a1098210dc8934cbd8f5a175c3a48c790eea38dc65e87aca6671ebc7a4879f0a8e1d749999160a3af1ea41f4944923ad) (ReplayFast.packedGroup 6 0x485c68f8cdf1bde18fc3b09152a5b32cf48e98ed38f3e1ebc9f2878b14721e049699089248a2b0c7c5910f1a023b4a904ce0d19760c7c66a8153077e4f947a487af0da61e7c7ac90fb25ba35bc9c68d49040e48b4068920919de33ec01d93b927ad47be3d0878519aa0efc3cf91051266247496993e92306385269fc78b20921e8c99a8ad90f3e24744d48cd512661e848828a391c5e41444fb8f9d1a364464976932725ea351c9548e0d0f523d640a9828d077e3b6c7a491830f0a39dc1e492dd1a7e33541df91830f46383418f91ef0f4a32ec9c6820725b134fe59e91d31d264b4a96cd22d25b203449048fe0a66b1e2c3cf93e50f42120c36391f51e921d2414683bf0f5e1b4c3d481530f0a460c73b92c71aaa1e92887d3e50f02288451193310b0e18fc3209152a75f1e7c3d0848327ca1b1c8fa93aea413054c9045049963a24748288cd513ee3e74499879f0f42441468d911927ca3d243d78e0d0f5a2b5c3a4904909061b1c3c587851f8647d48c18a3902a640cc9768fe7264e4ebc5868e19077e0a348098cf9221e41947a78a0b252a48348aa9245266a34cc8d153af8f5e1cd47a492fd0f3e1b4c2418e8d0e921abc7f6913b275e3fc422c93911d094cde3d480f3266d41267a487ad0e921e943d093e50f5e1b4c3cf87a32306120c363878b0f0a47d43d4911526d34b1c6aa4ecda58e1dbc6f453379aee4cdc9414d3d89d234f289ac78b230643ea9f2d3e50f0a1eca67ccb1d1c32433476d9280a347358c8a753e5877e1e9c0a5878523063852a23d3911d094e263c2878d0f660f4488a4c8399064e2266ac78b19a94c1e1388031260d4a86a178e8b96e64dbc7454cd599aa1eba6e7c7a902be023c6e74cd599aa1ea43d281d51e924a843cf944722f61dd49f287a31f361674640873509e2468c3be91c122ce33e42ea8c7b226a3b347068f490e924da43d24ecda7961c8c7668ca1209233c422e84691a7e3a8488e4d3f9e9234fc3a38745239a1b4c3cf91df1b66344429d8f611bce431289ac79f288e4a848bd8f4927ca1e8c64091c11f36459c8d18c7b0da644d42ea859d0efa13c439a8cd50f521e940ea877524c21e343c08c970f0a49ba64bd3cb1ec63d943888e510dd6344464b8ebf194633c48248cd308ba11a42af8f511b62379a64bcf490f461e7c8bd8f9b234617543ba8f651a221b4c6409167238244d47b186eb0b3a1df47288711279613c439a87850f4a07543d68c3b0d86325c91e913319a64e8c2af8db099471e8c6518c9708523d329f2c7a519aa1ea40ea92f90f1a43ea7d2c6af0d622c345618feb21124172950d2a11e923e9436987ae9f4b3e9448e89bd23d24f943d48e0f196628e4a238ed7244645f449a8cd50f3e1e1496283bf0f4a355c02181d5064e0a3403583d126ee4c7477e8d591c2e4afc88e8c2b188e3afa962ca0b258a24744de91e90f4a010c3d481d5064e38347ac90fb26c242146e383e5258236144a58949017a02fc0548c7523114b164d38f9125893e963d7891d20a226f48f4930119aa1ea43d281d50f0a383c65989351c1a3e9466a87a90f4a07543c690fa9f4b269c7d28e0f19aa45f47a487a500861ea40ea879f0b3a1df4278873502a60efc1468e0d0e9249843c6878122c64a747d6909f284e05a40dd91491fe650846894fa5a6d22dfc7d28e731ab24c327d2cad916e6247482889bd23d24c047d287a51c1a1ea466a8e0f23422cf476d917d1c322c7451c8f4925da3e9c8e793272502474c7dc908923363c04561519b9e92383456c9369285e2dfc8cd4e0f9e92383c3d4815319aa3a841df87a503aa1eb43c2828d196624d4a238ed7147224743c68d411bd643ec50589a70f5e4c147fd8a39123a41444de91e926023d248be87ad0f0a0a343c6922125da2b5c9938cd5196624d43d487a503aa43ec4d383bf1bd6448c7e08a0b222a0f2475081531a822dfc6e287810efa17fc3a4879f0b3a511c706873509e24984982903522c6427c94e8b3d02d206ec8c791d3284e4b4c8a4934b05ca513a8bed17d1e92511c6d587aea61b054c750832720a236049808e731b120744035930d07a2385e1468e17257e311c62f51d396e6386458e928123a54c164a5879f129213649828f490e921b4c94a93d52506340c6a492c71f0545f63d187a519aa1ea40ea878d21f53f0656b87ad123a41446c093011c1a3f047d792ed22fa362288bcb731c322c7488c8fe725da445a866cad70f5a49b494090cd211150ee56b87ad25a650ea8e9cfb92852466a659ce0d19663b6c3cf91d30b3a3d24a2387810906386458e8cd514721ea448e90510f5e2dcc95086d30e6a13c486c877d051a46843d289bd190a2c3459e91e926664c047d29159288e474c3d784f10f3e167439a8f490f024a8414686d30efa321499984830f521d2474692fd0f1a377494a9049247a117425f90211b421a5428e8df31ed6468c7908e66a2b32b649b48b7f22b2247482889bd23d24c043d2804303aa0a341938ed70f3e4d4c9769221283e0f941ef806b07a24ddc894913d1cca4a5c7758d4905ce44746d990471c8d45666a392a926a23ee48a791b521ee3fac91d8ac30d62456421793b71bfe4efc29a92de9c8f47349ea523d9e921d243699283258e4452659cf4923a61eb43c287b3051a33543d494470f4a07543cf8e8d0bfe)))) (q (q (ReplayFast.packedGroup 6 0xc9c9dc92611c4e48945bf93e51f86335470c891d0f5e3d244de91e920a227dc7ce8a391f3e4464976942b239e38348d08b3d1db61e148fd92950f1a4e2458691551d16282c7f592d5219d48969658dcb07021e343c28e2d222a4a740dd82bf244a34ea867d24521e94e7648e9447137a3fdc4d38f9126ba4b84193939ca1bb1abc3269312a73b2474a2389bd273a38349ae8ff7134e3e4497087a5008643749ae94470f4a26f448e8ff7134e3e4497080430f3e3f0c0ea90cf2396120c6a650cf8f0a1e349ce90cf1c1a3f0c3d293bd0f021df48678e0d26ba1e7ca238fc319aa1ebc7a489bd123a3fdc4d38f9125c246843d2804302a60efc0ea87350da6348c73d8c311b92431ca1350dda1ba33ba867c91d0f5e3d24a2389bd1c1a4d743cf93e51f863fdc4d38f9125c21e940218153077e1b4c1468ea1064e36d4867939d21ba33bc8378cfd2622018c3be83c507920b6c6a48207223a1e343c08e2d213e335c6a5900f277237e29ced35d288e1ebc7a489bd123a3fdc4d38f9125c20c9c14687a500863f0c0a983bf03aa1b4c70687490f0a47ec930878d1c5a4e747d68dc504d6080c9cb8269061646b2970ccd50f3e3f0c0a9891d20a227dc7ce87af1e9226f48f491190f4a075439a86d31c9a1eb456b87490bfe1e1497092fd24c240d43c68a390a32144c59e8df71b9e427c9768fe7012242ac9cd8c1928564c9c96191670d864c4c9e88b7f251542ae3cf8fc302a61ebc7a486d30f5a1d2493087a50f1a427c39a92fd0a26146497085ff206a0efc70690ab23f6459c361914b262542ae7e18cd51e921ebc36987350f5a4b843d281d50e9249843c68df70122373c0a985ff206a2cf47168a390f0a0efc48e89bd23d241444fb8f9d1c1a47ec14690ab1ef64bbc586816316fe445c505916ea5873f0c66a8f490f5e1b4c39a87ad25c21e940ea874924c21e346fb80911b9e054c2ff9035167a28e43c283bf123a26f48f4905113ee3e748fd8f7b161a2dfc88b516f944245ba7fbc78b26ba1e947e181b701e638b2a23c78b0f461ea40db935d0f4a03cc716c78522c61ecaa15d42b1c5947ee3d78f490f4a1e7c7e181d523f6054c3be87350d5e1b4c3a48fed25fa460c93087811a5e3f2466b84591e1a511a716ce2d1fee4b0a97acfc302a6460c746535da6ba1e143d950499842306492d535da6ba2dfc3c29049079a054c8c18de8a0931e2c3d4535da6ba1e2c82453499b264d22824d18320924bd48f987850f3e1e8469187a50f52054c7068e8d277b1eb488a82c505a20b348bf93bd27193a361df87a10d8a1e7c24187af0e6a4f947a48e8d25fa1df428991671d520a347a751f38f52054c97a90490f420fa43c291f3077e51248d38e0d06060efc3d78f490f4a4f949d382c505a20b348bf938f00c21d2485b92950d324d528f9cf4924624bae3d0879f09061abc89d8f4927ca32343d787a50d8a1ea41f4815319e24bac88591f31f02449c6b790c7193643ec77b86a1020e364469e90eea5eb4d743c59183123a414466a89f71f3a24cc3cf87a1220a346c88c8a3925da4bd46a38e2f239e383482487a30f523d640a98fd90d8a120c1df93e51e921ebc369878525ba1e7c3d086c509064f947a487750f5e1b4c3a491f51aaa1e9296ec7ad15b24c9c96e8e0d1db6054c59e83bf1e921ebc726879f1e9e0a4494590a0a5bb1e9487d81d71e3235bc96e8e6127724c92945cb731f493f663c587851c1a3f643d6904919aa1e8c94583bf0f52054c1f491a70f4a43ec0eb92dd0f5a0c7c168938c9fb3412414a83bf0f3e1e843d193e508de3d243ba87af0da61d2485b86cb0f4a3f6499b91d70b5212046958ecf23ce39842638d011e921d247068303274e4fc47f08031260e3ca42ff8d98a3af1e943d491d707d242a299bc7870f3e4f943d28f490e921dd43d786d30f520fa485493369fb31e7c9f287a51e92175c3a487af0da6460c7ec878b18a93f667ec87a50f0e47f262ac7a91aee315485493d4a09341243c287b2a0932c7448e905119aa27dc7ce89330f3e1e848828d1b22323d2497a8e0d20923b6c70c8fc30f1626f451c92ed1a8e40cc8e7918327121e1469f8b0d1f762cf49048fbb167a34fc5868cd50f3e1e843c29183123a41444fb8f9d1266441468d91191e921e2c51c92ed20664bd46a391cf1c322c7499a8ad9254148269f490f51fd63a2a7ddc91d20a233544fb8f9d12661e7c3d091051a3644643d78f4927ca41243c58a3925da40cc97a8d47239e2c7470c8d3f161a4d441468785077e3f0c0a991831cee0f24706938914163d3c4de87a51db60c0c9f8869b272e4e6c138803b16e64ee47dd879f0f42120c99a92089f77269c9f490f51fd643dc7dd8fa31a664b449698d7115b24a549984d3f99aa27dc48e8f491a7e1e8482489bd27f624cc3cf91051c1a3f0c9c48a0b18e61e14429877d20a23e7468d91190f1628e4976903325ea351c8e78edb275e2b6499392d9123a414466a89f71f3a24cc3cf87a1220a346c88c87af1e921b4c69f90490f1628e4976903325ea351c8e78e19163a383476d93af15b24c9c94084830d5e44ec1468785077e3f0c0a991831cee0f24963938914163d3c429877d137a1e943c08735063e32ec34d8b732412269c9f492d3285243dc7dd8fa31a6631a48a88f8b04e6443c9c68fcb1a92) (q (ReplayFast.packedGroup 6 0x47549f287af1c1a348c3c292270c9a088c92b877d1d521eb2690c91d20a233544fb8f9d0f3e1e8488289331a3644648ea8e0d163a1e1469089a71f861e2c87687a5137a054c51c912b1f3e4bb48e783bf1c320a349d78b0d26a21e348098f4f27d22dfc831891d20a233544fb8f9d0f3e1e8488289331a3644648ea87af1a421e8c7a4878b14724bb43d289a7051a1e143c693e51f86054c1df8f4f16fe37a49638f9f275e2c3493884830da638343a486c7252a49ec9308da723ea455474d8d6f27423bdc17f90c7167a4c52831c7ad15b23b6c1118b3d20c54ebe1468cd5077e24743cf87a1220a24cc68d905113ee3e748ea8d210f463d243c58a391f3e1e944d390ed2256446497691cf1f86054c4de87851c1a4ebc3d68ad91db6088c99391ef167a1e347a78b7f23a534863c58d21161a335470691d526d21eb4113822125ce088c59e8edb15b20a3470c83bf0f0a2c7448e905113ee3e743cf87a1220a24cc68d91191e9228e47cf92ed1f5e1e347a78b7f1d1640cca174d218f16335470691d526d21eb4113822125ce088c59e8edb15b20a341df8785123a41444fb8f9d0f3e1e8488289331a3644643048f490f5228e47cf92ed1f5e1e343be93891e9e282c5bf8d21206648349938ed323a5348666a8e0d23aa4da43d6822704424b9c1df8785051a1e943c68f4f16fe3b6c56c891d0f3e1e8488289331a3641444fb8f9d14723e7c7d7911925da088c59e8f49135243b4895932723a63a4c96953698f161e7c9f287a109061b1c8fa8f490e921e943c287af0da61ea40a9878d26d237a28ead1d50f0a1eca8eac78b23a9486e3d4921b1a4147568ea92031af61e9466a87a91c1a3edc96189f7123a1ebc7a489bd23d24e6451c81d50f1a43ec4d38f91285640d43c281530da60a341938de91b8a3eb4168913f271a49846a58e2ca3ab38346bd87a924061e9466a8fb7258627dc48e87af1e9226f48f49399147207543c690fb134e3e44a15903523422cf48288f9d1f3e446497691cf0f0a1cd40a991d50da639343cf874925fa47ec93085190a262c34741909f1e8e2dfc5618b73283a306c7e35035947224748288cd513ee3e743d78f49137a47a47cf911925da473c42987850f1a1cd43d481d502a61b4c726879f0f5a2b5c3a492fd23f6498481a85190a262c3484f8e2d253a37dc59e8f47285e06ec0488ac3198e42241468de91b8a2dfc5b983c9231e4172961ca39123a414466a89f71f3a3d243d48e0d1f6e26f48f4911925da3e7c0ea815323aa4e6460d8ea11416410c91191cf25863b6c8d08b3d0f1a1e1469090fb16e62dfc4d38f9125aa491487a8cf923a63ee49698fa315b246d48fd943121ed35ee66a920314721ea43d78f491c1a1e947db89bd1af61e7c3d091052066054c3c2923524e21e347468ad925a61eb476d891d20a227dc7ce89331a36446497690f51f3e473c1df8e4d051a37a46e28f4f059a0b441e482c516fe4e348bf806100b244e470687a91a9609bc3cf848306061a647618e7d233208fc88e84c723a24a74889513996e644e2938cb0d147224748288cd513ee3e74499879f0f42441468d911925da3d243d48e0d206626f46bd90f51f3e473c0a983bf23aa4e6467c828d24e20a347068a39123a414466a89f71f3a24cc3cf87a1220a346c88c92ed0f5e3d243d49033137a35ec87a8f9f239e33e45868153077e475467f93e50da61e343c28de921f63d3c9638d6f16fe408c3d68ad9214d49c64d3878d0f0a37a46e290131e9e0f245058b7f1ae249c487b91a3147224748288cd513ee3e74499879f0f42441468d911925da1ebc7a487a91c1a3edc81989bd1af643d49cc91d51ae249c487b8b7f1bd24b1c7cf91cf19f233fc9f286d30e92408c9308d6f253a3bdc0dd918f25a234cc6b1914ea3471eb476d92d11a66468a91ac7a91c1a480c3d28fb70f4233fc3cf923525d61e7c66a87af1c1a480c7db877d0d5e3d2439a84830f02054c6118c1f19fe1b4c0698fe101e606dc7ac937523b2018415682ab189e46649aa8ebf0986131467485c103ae4b9461485f51f16387c320852727261be2975c9a725d6383491a8edb147224748288cd513ee3e74499879f0f42441468d911925da3d2481987a9137a35ec87a8f9f239e054c1df91d5273233e414693af15b24b4ca1490f70f1a1e149c48f4f14162dfc7e58c691a66358c8a752eba5d6348a91ace0d0f5a1e9491a93af1f6d306e6118c1b02964d3a6bdc79f0f42441449991d5273227dc48e92451af639a4731534f83b60f44035934ea2d33f8c8b45203a4061e2c9ae9447137a24747fb89a71f224b841938e271e921ebc9f2935d288e1e944de891d1fee269c7c892e1008638349ce82710f3e3f0c951878527861e043be878d0eea33ec8d081530e6a1b4c6e58e311a9247346fc93d51ebe49849158e5108d213dc84f851922ce4f4c701857d23224ef2901c7850f654f0e70682710f4a07547a483892786480c1a38351069e34d4606906aa5474f947a4879f1f86054c3d787a503aa1cd43698e0d0e9217fc3c292fd0d8649843c68e2d0a32144c6e78d21213e4a740dd916725464634688828d064e3eb488a8dc5184e3afc16283811856444a713c91d0f5e3d24a2389bd1fee269c7c8939d273638349ae92e104e233ec7e187a50086054c3698b1d051a) (ReplayFast.packedGroup 6 0xe1c67e8e0d044a3a843cf87a120621b148108d6f19123f5c7308f551b6631349c04ca18f3e3484390872b0f46167497c940f19421c9439391831e921e2c3c287af1fe24b2469087210e4e383497c878b0f521e943cf87a30b3a1caca078ca11e921ebc7f8901d1bea054c8c18105213e4a741c38f0b1d224eec39482251d421b147638ea10d8a348439087271c1a4be43c587a90f4a3d243d78ff1203a37d40a9879f2306041484f929d0f0a1ca4112836106de48449e68e0b231a3c5a763cec71e760dac188918d066a3da466094030f4d4b263d0921b8f520efc0a98ea11a42383490d92c9268948463cf8ea10f4e45ec7a4877508de1b148c18d21020a427c7f89211203a15542ac85571a2a3dc47b78cf11dee173c2db8cd119da48bc34a8e9c99133a843cf8c8919053e667cc90811ac23e5c6f2d1831bc939b673687a4a23731943de50f382160424879911a9c371ab470d51c9a3921ec298cd319235131ce73687a4a8874c8ca154f4f8f660efc0a98f4ea307460c3c287b29c7b020c6dd8e3d0f41506649989a72646506449987a125aa510c6394d81a7f2360449a8e05123d33be09c8ceea0b734841f3814720b60f447054ebd8f163af27b4c79f0f4616742418ea10d8a45ec7a48775200e34841b08f9b190233b48b391c10baa3da49178c7b279637d46e98eb89d433a843c287b2a64f2b5c99390cca09341249224ea1a3063a840a98fc2a7cf488c9f3942a9d431e2c3d28ea11a421ea485a8091011e39743c2932899ab401c36a902e9d433a843d28cd51a423f0c8fa92cb0f4a1e7c7508cd51f8634848fa87ad070e34347068225020a3d243d087810f5e1b4c24186af0f1644ec3be929d051a36a4755833f06820d843c290d9245a37148ea87610cda19dc9899199217a1d149ea8edf1a9647448784eab851a3f0c3c2902ea5974b2c1b08785051a37146f48d21077e1eb41c38e0d044a041475587ad1a1a01648bf82bb057e3c146a5878b190d3aae8dd80411d554b2e14683bf1c1a34843d68225070e4b2c6868105205e0dac6b4878706da0dbc94e90f10f7a344c8ad831d061601049678f42990f474494e90f09d570efc96587ad1a1a456c136826f04d6352c83791d11d553d0e6198f4320dd43666908341067e1e7c3d7877d0f4243647a492310d5e1e0436987351f86120c6438f8126aa442c863859b1bb201848d591610d7a380c7428dc909d205b4a2a8e79252545863cf86af0f423d249188c8726aa1ebc39a848322c24c4c68786670cd64d328facd210f3e3f0c0828f490f421e043d786d309061b1c3a491f5051a36a494a91af06c63b3493d8da7250639bc2d391271cc23a8c7128f651e42185c9aa877d196234128d7c3bf1df53a863c587af19aa1e9475087851bd20f241468dc51c1a1e8c8d78e19077e35dc3d68edb15b234841b18367066a2dfc48e90510f3e1e8488289331a364c044d48d8901ea42141b88fef27ee3d247268b73163a1ea451c929d26563af46948fb7036e4bb48788b3d137a36d47d3915b18c6357c9548041023e43d49698e5d1efa33e4a148c2f1f7243dc7df91b5249e3e646f28f9728a62e3c840919f164231a48a88fcd048e0ae26bbcf490f421ebc3c28d21066a401c3d1879f09061b1c3a48d77258e37a2750c785077e3de26bbd1f50f42369c94185a91aed33563d38d210f0a509289ac1cf0f163af28ead38b1e91416e19f834106d2416a6bacd251ae9348669087850f653486690878b0f5132a61df90031951348669087a51c1a475489a822119aa3a8488e4cd5a3aa33543d791fb1e921e2c51c891d20a227dc7ce89bd23d244649768f9f0da6489c69087a503aa44d40218e0d0f1a373c6e093eb25522b648b181bb0f3e054c7e4929d077e1e1490d8b7f23422cf440b8edb258639341938e151f5a0a346f48dc516e6282c16882c520863c6c8bf838100c2058c69d8a2106163d0491192bd264e3e948cc53eb8f4a096c9f58d42a26b247466a91fb137a47a469087a503aa1e2c51c922713ee44d481a89a71f2250ac9cc92e0a3f71e8c0db8d210f4a03cc3c59162a58734848ea8e0d25861e948fd87ad04423644750911c9b2338343d78f492586475430487350f16054c69083bf244e47ec3d691a10f0a1e7c3698d910f1a486c3c087a503aa1df435793e50eea335c7e48f0d21ba3d847008d491e064adc69784592722509a961cd210f4606dc3c592c30f493d866fc8f611a22477a961c0f322c5489e913878b0f51489e14683bf1a424754706891d02a63a8491387a3134e1e2c3d289bd258607547c892e1102e08841938dc1008644743c687851df638b47d68dc51bee4a7462381bb1d7e350c7f9825907020b6c3de80a92485489e0db8d210f4a03cc3c591629a4333543d78f491a4226f49138b0d123a41444fb8f9d0f3e1e8488289331a3644643c58a3925da4bd456c8d79285e38343d68edb1f3e3ebc3d487850f1a4754113822125ce088c59e83bf1c9a0a349c48f4f27d22dfc9698b7320b9348670692f50f5a1e7c3d0878b0f0a1e348ea822704424b9c40b8d210d8a4f9423784831e921ebc36987a521f635bc76883bf051a37a47a782cd05a24fcc98d52f58f42348436293e51e921dd43cf84830f5e1b4c3a491f50f4a1e343c2878b25ea35543d152278f423484362879f0906))) (q (q (ReplayFast.packedGroup 6 0x48043d187ab1fb64d847a9916aa7631ec43c28f4ea16f42dc69081b902a64ec408390690f163dfa9d8cd2127621e943a486d302a61b0c3c592b70f0a44243d18083011236ec87d87a120063c6421c93d4a0d31b0c041878b1b761e848af8f1908de10e483451a9a352054c36183bf00be36a414687b119aa1dd43d2927b1ae604143d0846f245e4bbc93e82e71932430c6d151a998ca1b0c3cf8e0d1e921dd48d48c7d18ee31fc243846d26321a9434086ab0d6a37341df8da9051a0cfc1a093e10f4a3a949e79440a3531e7c0a991a91b76163c24187a120c21e928d4cf491dee3834112879f02a6319436191a90d4a3f5c1df8da9051a43cc9be939719aa1e941c38dfb056e37d49ff8eb5225947963c591e50f0a30429ffccf30f0a46ea6fdc7a505ce0b0415e922f1bf64ffc3d04ef798ca1eb47f683e71dee4f5c3cf8e0d1e923a843d286c30bae054c082909f284a1dd49269007067e0d0472e93091d4a33cc3d18cf722ce465c8d486a50f123f5c6f483bf051a0b149f0924b056d49361f387852651465e3619197249a47b48b2846d00c21a04173917e9b9b11b49e6932905ce37346f08ef322fd50963c28fed284a1e9a9ebcfed1dee35cc3d252ef9ade16a48af527d9b761254884505f8f16417a77bc7851dee1e92834c7750c9a4ec48344ef79fda1c943938f8f1fda1e2c0a983e72212022472e9328a1ff1e2c87f4f8f8f5a1e842ff8f491d423e3c21c8e610f3e0f9c7ef81051dee49f41df83e725dd49f63d38da9265249f41b18ea29def0efc1f38ef70bae1e843638da927ad3bde97787a69fdb460c3c28fed0f620a347a74fed8f4a1eb43a486d31fda2c3463287810f0a1df48c1878b147234847368153037227dc7bf8083011236ec3d089330d8e4fd47ce89bd27f23bdc6908e6d02a606e47bf80831266319404489bd27f227dc9fa8f9d0f5a1e843638dbb161a28e459e913121f643f48428ca91cbe36548f88d6f0f4e282c5bf8c571a4e410c6b39441273e488c88b4ef78f46269c93093231dee35bc0e787a71416349c82193e71baa1eb459e8b7f2882445a7f6c9bd0f4a1e2c51c8d211cda27dc7f689a91b063e7463287ad22ea17fc6c0911925da3f9c3d18f770da61e043c2877d2306054c0dc8ad7167a3dfc93f80f321f643f484280891b7645b44998d6f0f4e282c35686932646349c3d58ac328564b548018fb7247642245b9944121062c749938fb9239246d4832943b209250a27f6c7ad1eee3fb43a486d322ea1e043be91830f1634847368153037217fc39a92b724c21e942898e291f423bdc8a2916d1ade073c34987a71a4e3a146e491dc9eef0a343d8878523061e2c6908153079a30447bb833b1cbe44243d25175852245d439a87330f5619348598ac30f4a348473689f71352360c7ce87a318ca1e140a991831b8a1e2c51c81b915ae2cf47bf927f210a03cc87d8f15011224cc93a81d70266400c6bf91ff137a1ec45bf91191fce484c99192ed231e50ac91d908923a545d68c18d21052240149a35003a00645d29a3ce6d268e47729b3c7ab085e4d9a916d22d21be1e92632d22d0f16437c3d2522d8f4a48b43d68c650552025c6098c0d0f0a348408281531c1a08ac3d78ea11e920fa46858d21020a1e7c1f48153213e48b43d6878518ca0aa404b8c1518261ebc7508f4920fe1e8435786d3205a0cd489a87a10d961dd49d0927b2762323465551358f4e44d470e8f450f45342e1df83031a16369466a9449234e3cf46cb8c331fd231c461b81fb06fe33bc61d943d1ab548b61f48c65182a304c9168e0c98cb1e1469081531c1a08ac1f48295077e0c0c8d391bb01320c041668ea09fbf34840828153213e1e7a83fd07f1a423f7c706507f8f4a1e2c86f529b8f5e3d247f88ea10f3e3d8c94d907e98e331c46328c6d208a4a7a6c2ce6d25f1488e49987a113ee50ac9118d85251b4a3472a4cef828233ba88dcc6d18e2446a9f0cf491d421dd42eb879f0916383432f854b08da3bcc9f08fbc9e8b1e7c3d7877f0b2a3d243a48ea10bae1b4c24086cb0f063d1489d8f0d2716501480851cb8f161ea297cd2f923961e9297cd18325f21e947cc940f0f5a3a843618d211e921e7c85a81b702a61e2c87d930f21fe35bc78c87a10f4e11bc21d877522f6438c27a84f728b647048b38ced18f61eba85ac78b0f513e667cc87a523971e7c24584830f42472c690918321693e668c192f90f463e647728f49281e1eb43d78fed1d421e7c8bd90269dcb1e9c690878b0f4a3b940b28f990f3e1abc23187a30b3a327c3d787691e924e2c3cf86af22763c8c3d04f998f5e1e2c3d28f990f46503c3d68ea10d863d242eb879f0bfe1d243698f9b193a32047cc87851a5132063d3917b0f0a320485b92db19e20efc0a98d21020a503c3d68ea11c1a1e7c994828d1bd20b1419f834122923a940b4920b250934a61df92eea1af0b148bf4f998f161ea2927d24f1f314e16750879f0f421b149c2540fa81e460c97c8ea11a4238343cf87270e4a1e2c3d487a521ae06dc9878d2921f64f748e58d6f0f5e4c943d3540f8f3e3484390872b0f46167497c940f1e163a449dd8ca10e4a460c7508f490f161e143d487a502a604143d7909f2042416c7c38eff03aa024402187a7011e39749f793a50eea320487c8c0f2125408669087a5020a) (ReplayFast.packedGroup 6 0x46944d38d83245a31cc4fb8f9d077e2cf469087a923ba06e40a98c6114722c348c187a5137a3dfc9f180870112020c88c8f9f1dee24cc97693232856473c7a98d210f52460c0a981b90f4a3dfc04483bf1baa305c14c93ef1cee315c16291409bab34848c187a50f52054c0dc8f7f23ba397c62293289ea72c7470c828d26523d4c3c28dd49ea731143d88b7f1ea650cc74551a5987a5054690878b0f52054c3d7805f077e46949ad802d038a44c43d280f3230643ec7bf916b24ea41c40eb808905323bdc9f78e7718ae31bc6b393b321a609e4a11535ba30630f4a0a8d210f161ea40a98e6d077e071489887a501e63dfc8b5808927de315c9ad51eba3d63e5291dd23b239e42248e94e499d4239243d481530f3e472c3618d211e0e1e94082909f21b939268e5879f0d5e3922783c3e71e0e1ea2838cc1320e21ea2736c1b91cda4eaa639cc7325f143fe0a390fea6cf1abc9b353ef8f0a4fba84dc78521353d3e3c28f4ea6531e1499451158f0a44528d2ce6d234940be3c2902ea0270a343c29012a3bb39b48ee522da45a1ea27cacfbf1f2a3ecc7cb8de49b0b26f46c28ed49a4b26f46c289f71a4939b673692f8987f3d2472687ae9f2f1e147cb524f8f0a493a6cec7851b393e563c28f94a3a71e148e94e8b8f0a3a2a6e1c7851b8546ee3c291ba9ef31e147bc4e778f0a39daa0ace6d25f1472e63291ca9ea7017c7a9941498c31e943c58c6102a61e143d94c6198c22cf461f92c70f561ab46069007210a1e8c4e889cf278e2b044de90951cda27dc6928d7523064e6451c91091b0e020c04480871b761e8449992fb27f2446497691210f0a1ecc72e8fe30f5e1ec45bf85f526424f5c8de902b2672147448f8eb71af22b64848908923a5318663287850f6530fe84a805f161a30344e889cf278e04fc61f9085258e2b044de8e6d13ee34946ba81b923064e646308c650f0a1eca630cb3d0f161e1451c87b31b0e054c8ee8db7077e3dfc62280830112021c6128e5f0f4224cc6ca8e5d1fc6316462b92fb27f239dc63087af16e62dfc1588c412232319c18b939f228e30b49769205223635e49f4938d22425072606c78523064ca2963d095258e30343c287b30f1606e48c18e29010e02243d793d722be35bc6f48e2d0efa1e049cc939b139e345c3d187350f4a073c090811d1eea1e9c86d8dc9242e3c447898e791bea48fa86dd0950f0a1ecc73691dca47f017c189923ea42f273c4e88541242e1e849cd90db22221ec43898ff126b250fa888cfe32221345e84287a4a58f303496387a3210a1e92606c15318794b1e9638c0d0f0a1ecc3c58853212a06e473691832732273c90b8d170f4a3dfc07f811b010e397c6cd8f0918221ebc3d887351fda401495b8221277209ac6c992790e2a33f2963c1050f49303608187a49e13365478450958f0a42543d187a523061ecc0a9879f1a420414632909f181a3d2475087af0e4e273c4e8853b0e4a1e043c5877d258e418404780911cba4f349e98e0324354b1e84a87a30f66054c63287a523061e7c6908105213e1df4963872b0e4a383460682250f5e1cd41c38f491d421c9c90b93992536460c84a87a3242e421c3cf8e0d1a423a843d287b318ca054c082909f0e521e8476e83bf27324e6c73093851a0241ba94dd29b0f6636a4690529ba5364d24750879f1ebe4a6c7519030a58f3a84690879f258e390466093d2981b34843d787a50e4e460c39287850f663bdc6068c13182a1e2c9bc8f8ea12b42143d24c3d8f0a1eca630c3bf00be359c1598c61187a425267eccfd2482440c7428e790f6637246614e419d423d244e88e41139d4d664e889cf0d924d6282fc0871ded4d2667e9348a0e3303460a90709bd336ec2c78e289ae706e40a987a50f0a1e2c7bf80891ae639749944d7382a6319477b8d730c321e9430d8de920be1e8493e878503721e2c7bf80890d4a1df43c085cd0ba6175c30e918b20061e8436992b724c234bc8af8d6f039e4cba801c7a327ba43ec80187a7141635bc69391271dda127c48f87a10f1628e473689f7126626a46bf90430f4642143c289bd24463b344fb93f51f3a35fc88c92ed1f3e473c4de8b7f0da62cf493d8e2523ee15747498a2321ea35c48e9505f82a6020c3c591089bd31ec41e681530f0a37a26b9cd730f494cbe99787a69ae735cc3d086c720be4ec475081b902a63bdc93e87850f021e2c3be8f7f01123dd49948fe30f621d249be915f21f649843d1537d8f6235bc0e7937d0f4d36766ce87b09eeb1b4c8028f751b3535ce9d88ea102a6020c3d2878b2211417e82f87a71ae6430c9d88ea10372054c77b8c650f163e848af8e290f4235bc0448dbb22da1b1c70d8e5d19ce1eac11287a5070e0dac39287270f0247947ba8d271bf23a0490c51e5a3ca1ec49becd271bf1417e9d881531d42417c3d24d73820a1e92861d0c3020a1e92861d3b11d42430c6b987a4a1870a349d88ea11cda47740dc93ab00be0efc0a98ef70f421b1c3d2927d2186359c9be82b318c236d401d8ee706823bea773c1531dce357419f8efa9abb35748ab53b1a7624e243d353b1851a4ec43d291a90e92054c6dc828d1a42017c1df90b725fa46a40a98db90e921dd46908c650d86041c3c59109243a457c0448dbb1c7a35bc8b48ce70f02349c7b152fd8f164bf495b8e892166)) (q (ReplayFast.packedGroup 5 0x39749944c6598ca1ebc3d481532306348470687a52212022482f87ab234a401c399934698cb1ebc3d48153230634847068c65282a1e9488480870112417c3d591a51b76020c3d093211fc6393458e89330bea361451c8ac11b0e27dc69293e322324bb40dc8c6116e626f459e8d7315b2426c5bf908521362dfc6908e0d0f5231940a987a52306442404187a10f5617d48d286ad1b761a9435e87af010e35cc56c808920be3f8c803878120761ccc8db85c303724c8c079931727ba14942948d6f0e5a3a147f8900ca64728e43d48c611a4238349f18c65282a27dc4de81530f4a460c88480831266269c991942b234a1ebc3d585f50d5a40ec043808920be36ec3d093211fc648c47259367123e393458e8d851582361c692911925da2dcc59e912120265062842c9a9210a4c8c91d8db71c32308460c8e529fe31bf47f886fb2015426e3d481532306348470687a522120224043909a9fc71e943d88fe31b39401e3d287af200e1b4c6ce53e38f52054c63089bd0f4a4f8c9fc93fd010624ca690c7a91a420f9c3d28f391d421e7c6328ef71826305402c8ea50f42348c86b4ef78f5234841f38ef7077e054c3d2911500820a348dd5115851a1ea477b8d21222a3d644d3827104d6496c1f387a51e723f7c0a98105253a3b6c1df902f1b863d3c8dd833f068233cc75290ff0f521e9461f8a0b02f6453287fc7a721fe06eca014f5987ce50541df81530f4a3d640db8ebd03ae400261fcb7f187e2dcc6328b3d1d421e7c3d08d23147250544fb8d25137a24748f4911925da3e7c3d48c6127f650ac8e78b0d25aa491487a8feb26de3ee47df910512661ebc7a486d31ae24b4498f91b5249e3f447658fcb15862b6475a8f46a22b3ce43d48d211d423bdc11287a5070e0f9c1df8153051a445416882cd26ae46ea86bd0d7222945360e7914c9e733bdc69087a50f5204141f383bf02a63ce4838828d2375348677b87a902a61e9469091a503723de48ee91831efd47763d28f3923ba31146ca90071b920c4c73681b918ca50541df81530f5e36ec0438c251cbe020c62b8c590f424d8c79a8d93232a4a44334866d1cad4a469488e5b26253de61df87a902a6460c7bc4ef78f521e943d78ef71f8a1ebc3d48ef7053601643d683bf02a64a346e18ea11c920b148a44fc59a42417c8c18fc4a51b1e943d787a902a60f9c82f9108a10b26f49fc87a313524212632cc650f161ea2a0cca0b13ee506494650858f4a26f48429442a51b24cc3d09245251a4fa2729ce5322434484848908924e649b48f5536f961a38649b751a5a34a1eba8f5cfb923d5394e4fb925b1ca63f1a8d2cc3d0f16) (ReplayFast.packedGroup 0 0x187a1e2c3d48c6507ce34843d28e0d020a41c40a991090112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000800000000004000000000000000001000a000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000800000000004000000000000000001000a000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000800000000004000000000000000001000a000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 85, 87, 100, 174, 219, 235, 251] 0x80008000800000000004000000000000000001000a000000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
