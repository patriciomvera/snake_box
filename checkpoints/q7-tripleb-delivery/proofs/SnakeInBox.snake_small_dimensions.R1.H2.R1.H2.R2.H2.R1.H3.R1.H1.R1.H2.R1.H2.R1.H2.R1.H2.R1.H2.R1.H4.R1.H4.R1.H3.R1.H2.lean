import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c63897)) (.fork (leaf 0x1021842f859) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e27c4b817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10960b414)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x105139) (leaf 0xc8589310)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12f82e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe2dbe37a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ee35c5b897)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x113e2026a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235464859)) (.fork (leaf 0xde1a433827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x6604c)) (.fork (leaf 0x19a2444688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12d8aa)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdd5b3364)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10e615266)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x122894)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1035ff260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e638c59873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe7dc8250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63cc758e3)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13783e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe619c31843) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbd5732e4)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x85)) (.fork (leaf 0x15226444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12c828)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c437851) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10813f) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee19c2b847)) (.fork (leaf 0x1722844c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1338b6)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2582b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121812)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1005f93f0)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4d82302)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfadee25c)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ea1d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b924c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3345688d)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a432)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x140850))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x123896)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744a815) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x105e04406)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb4561234)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c63897)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x18628c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf0dda256)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x108a0f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd95ab248)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10a60d418)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xca58d240)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba1340e80d)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f725e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3945686d)) (.fork (leaf 0x106a0b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2dc578a7)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x114e2226a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1bc33847) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x73066)) (.fork (leaf 0x15a2744888d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdf5b724c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f44087d)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x131832)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x104a07) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xe95cb252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xb255d2b8)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11b62f26e)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe61ac31823) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbf57723a)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x4f01e)) (.fork (leaf 0x13623445883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2744d893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xce595242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xbe15c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1025fd260)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6d8cb)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11762744c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc6d8623e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4888f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfbdf03de)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x148689288))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e895)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x111e1c436)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1bc35867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10760740c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f879) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xed5d3254)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021842e851) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14624c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12b8a6)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd85a9248)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf61cc1d833)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x109e0c416)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10a139) (leaf 0x120890)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15222414809)) (.fork (leaf 0x19e2bc4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0xee19c2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da394568a5)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11462126a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646a859)) (.fork (leaf 0xde19c31847) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x6a054)) (.fork (leaf 0x19a2744688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12689c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c440871)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x134838)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd159b244)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x103e00260)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x129822)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb155b2b4)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11a62d26e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1c61cc33863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d80a)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x87)) (.fork (leaf 0x1922a444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x10ce12266)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1308b0)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe65c5250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c678c7)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x116e2626c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c6985b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f88e)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfb5ef3dc)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21dc39857) (leaf 0x144858))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe0dba24c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be33c4f88f)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd4da2246)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x106e06262)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12a8a4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xb5563234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd619c31843) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbc5712e0)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0x15224444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021c43786d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12581a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xbe15c27847)) (.fork (leaf 0x1722644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e41a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xda1341680d)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf825e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe45c1380)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac578ab)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11562326a)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc3d802fe)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e82c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d439835) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdfdb824c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2b44e88d)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619430)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd2d9e33a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x105603262)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb355f2bc)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11c63126e)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1a433863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5b036)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d239464869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xdcdb2362)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c2c857)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10de14266)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcf597242)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13625449883) (leaf 0x152874))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x102dfe260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0xf61cc3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe75c7250)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11862926c)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f636c6989b)) (.fork (leaf 0x1d21c434867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc758730c)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfcdf225c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc33857) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x17e2dc4f897)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1358ba)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x108e0a264)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2022043f841) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d5254)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11b806)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x139842)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c63857)) (.fork (leaf 0x1021842f821) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x18622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b826)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c2782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13225c4a889) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x109e0c264)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x108139) (leaf 0x120810)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfe5f525e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe35bf24e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c4e89b)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x113e2043e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1bc33863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x6704e)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf75e725a)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12681c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43582d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd0d9a244)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2744a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1035ff3fc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe7dc838e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1378be)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe619c31823) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbdd742e6)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7)) (.fork (leaf 0x19226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12c8a8)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437831) (leaf 0x142854))) (.fork (.fork (leaf 0x10a13f) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x121892)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba1540e815)) (.fork (leaf 0x16228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x130830)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac5786f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe5dc4250)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1368bc)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f80e)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef25c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x146685508))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b9370)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2bc4f88f)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023846c8d1)) (.fork (leaf 0x10716d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd45a1246)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x106605262)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12a824)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xb4d62234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11de34270)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe61ac33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x13224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf15db256)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10c16f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd9dac248)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10ae0e264)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61b43582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcad8e240)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xff5f73ec)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e43a869) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe45c124e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc568ab)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xee1bc33827) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x79072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf95eb25a)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdf5b736c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023fc4087f)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110619268)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd259d338)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1318b2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10114b) (leaf 0xe9dcc252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb2d5e2ba)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11be3026e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1a433863) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbfd782ee)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x5602c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f23a472869)) (.fork (leaf 0xea1cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xced96242)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1025fd3f8)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x117e2826c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a433829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758723e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfc5f13e0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3545a895)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13583a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1328b4)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2022043f861) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeddd4254)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0x10218428821) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf05d9256)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd8daa248)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10a60d264)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc9d8c240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19222424809)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3946686d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3945a8a5)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x114621440)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c31827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x72064)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf85e925a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdedb624c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e440879)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1348b8)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c244)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x103e003fe)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x102a03) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1298a2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe61ac31843) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d88a)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x4e01c)) (.fork (leaf 0x11e23445883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf45e1258)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c428831) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12422)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3546689d)) (.fork (leaf 0xd618c2582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x101dfc260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c668cb)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762726c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6585b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc658523e)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfbdf025c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf21dc39837) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe0dba372)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5788f)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c268)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x107607262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023e4748d9)) (.fork (leaf 0x2022043f87d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xecdd2254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11ee36270)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd619c31823) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbcd722e2)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5)) (.fork (leaf 0x19224444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf25dd256)) (leaf 0x3783f0600bd1742d05603c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021c437869) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10613f) (leaf 0x12589a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x133836)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcbd9031e)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xffdf83ee)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x128820)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63ac5d8ab)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x115623444)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4581300)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12e8ac)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdfdb836e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3344e88d)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110e1a268)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x123816)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x105e04262)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11a804)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xd219c31847) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5d03a)) (.fork (leaf 0x15a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12d82a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14426)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x122814)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16626c49883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x102dfe3fa)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe75c738c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728e3)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102139) (leaf 0xc7d8830e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x18620c21803)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfcdf23e2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4f897)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11361f26a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1de1bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10960b264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63cc758db)) (.fork (leaf 0x12622c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee5d53a8)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb7d68236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1398c2)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d3e7708b0a9e9b3b845844f4b9dc22c1a773cee715e13d267738aee9e8f3b9c5764f459dce2baa7a1cee715d13d067838ae09e7f3bbc5444f3d9dde2a1a79dceef15093ce67778a829e6f3bec5334ef59dea295a79acef514a93bde77b8a489dd73bdc5234f0194723c047758a2a9e673c045134f31922a1d4a797c91302ad3cb6489809a9e57244c0294f298e92249a793c919012a0fd40804f258d2a26dc3494f2386c23af2790c92308f63c7e160831c9e3b1a64317867e9e37184c30a89369beb37d475e4f199d8e159c3ed85609e2f041448c4f1597fa3b2c5ff4f138dbe1b8437186e51d861f1c3e489369b8b24640808dc5020d3c4603c80709b9b248417e8dcd06093c3e48d867f135a19f2786ca5f14c23c2e2b8808312493c262c0809912393b9e5728ec915cd3b865818b051dc718fc48e815512513bc6579896d15e93bb658f8b211dd305d432c891a9dcb2c447688b129de716ac068891e9e0b2b445678aa312ce2a9277fcab901e22aea783cf0715962ae455d8ef91e0e3bf47778acb1dfe29e45448a9b1e0e3bbc77d8acb1dfe2b345588ab315462a9454b8a871e0a29da77cca8d12c62a3a77fcabb157229bc4ad8a709e0f3c1c77f8eef15163bf453e8ef914da3bd452e8ef31dca3ba47768ef11dc63b846cc8d9713d93b8677089fa9dc73b8c5044ef19de2284a776ceed14413ba67748a309dcb3b945204ef39de6293a77fceef1dfa3bec77a8ef7153e2a845468a8f151229e453d8a6f14e229a452b8a491dfe3bac7738a291456289450c8e5d142d3bfe51c8a33146a03e477f4f079dde3bf477d8ab5156e2a8c5528f0315362a2453d8f0594ce297c4aa8a609e072a945518a8d12be2a3a780cf01142a3b1450b4f019dce286277fc5eb12313bbe53f8ecf15013bf677d8ef914d53bee77d8efd1dde3bac7738a3b147a28d45148a2b144a286472d8a169dfb3bdc5254efb9dea296277ccef91dee3bcc5264ef99dea296a77bca431d9a291277aca511d8e294a779cee51dde28fa772cee91dca28ba774ceed1dd2287a776cef11dda2842778cef11de6365c6ca89ea9de73b844fc4ef19dc6281a777cee51dd628b2772cee91dca2872774ceed1dd2283a776ceed1dde36546c989e89ddf3b844fb4eed9dc62812775cee51dce286a772cee91dca2832774cee91dd6364c6c889e69dd73b844fa4ee99dc6280a773cee514163b9c7748d8f1b1a278a774cee113e13b9e77189fe9dcb3b947738d911b1e2792773cee113e53b965008ee3922627f2770c90f13dd3b7e00489ab00153b7600489a900153b6e00489a700153b6600489a500153b5e004899f00153b56004898900153b4e0028947000d3b460028945000d3b3e0028943000d3b360028941000d3b2e000893f00053b26000893d00053b1e000893b00053b16000893900053b0e48a891112653b06489890f12613afe4888915125d3af6487891312593aee47b800a9d7323d40054eb791ae002a75ac87300153ace3b380069d631d940034eaf8ec6001a756c761000d3aae3af80069d531d740034ea78eb6001a752c759000d3a8e3ab80069d431cd40014e9f8e66000a74ec73100053a6e39780029d331cac0054e978c9a001a74ac64b000d3a4e32480069d23191c0034e8f8c8a001a746c643000d3a2e32080069d1316540034e878b26001a742c591000d3a0e2c780069d0316340034e7f8b16001a73ec589000d39ee2c380069cf316140034e778b06001a73ac55f000539ce2ae80029ce3156c0014e6f8aae001a736c555000d39ae2a980069cd315440034e678a9e001a732c54d000d398e2a580069cc315240034e5f8a8e001a72ec5190005396e28b80029cb3001c28a80049caf001c28980049cab001c28880049ca7001c28780049ca3001c28680049c9f001c28580049c9b000c28480009c97000c28380009c93000c28280009c8f000c28180009c8b000c28080009c87000c27f80009c83002427e800a9c7f002427d800a9c7b002427c800a9c77002427b800a9c7313cc0044e3789e2002271ac4ef001138ce27680089c6313340044e2f89960022716c497001138ae24a80089c53124c0044e2789220022712c48f0011388e24680089c43101c0044e1f880a002270ec4030011386e20080089c330b340024e178596001270ac2c90009384e16380049c230b140024e0f85520002706c2a70001382e15280009c130a8c0004e0785420002702c29d0011380e14d80089c030a640044dff82c600126fec161000937ee0af80049bf305740024df782b600126fac13b000137ce09c80009be304dc0004def826a00026f6c133000137ae05880049bd302bc0024de7815a00126f2c0ab0009378e05480049bc3029c0024ddf814a00126eec0a30009376e05080049bb301bc0004dd780da00026eac06b0001374e03480009ba301940024dcf80c600126e6c0610009372e02f80049b9301740024dc780b600126e2c0590009370e02b80049b8300c40004dbf805e00026dec02d000136ee01580009b7300a40004db7804e00026dac025000136ce0028023000d36c60028021000d36be002801f000d36b6002801d000d36ae002801b000d36a60028019000d369e00080170005369600080150005368e00080130005368600080110005367e000800f00053676000800d0005) (ReplayFast.packedGroup 6 0x149c3c850c58cb6198475f50c38e3e247c141828b123a1c9448c50c1923e099480750bf923e09941268f0183ca078c75e4f418afe17d27f2cfe512553bfe0b9900e9e070eec40b89249ddf15042a18efd8646248a77dc43112513c1e241906a9e7b3b1428d4f3f8cd2198c75f4fa1828e3e8448d4ee792421dac45f87989dc31f6c3eb8ebe9dcb0ea41d289349de331c41a18c72a17742ec7788ee51dc23d245808ee71e7e3cf47838efb1dfa3bbc5708acf15c62a347818eff151e2a345688acf14be298406d85b7122d3bfe5338a7b1dfe2a3c5468ad1159e29bc53880ef0bba246277fca8914ee2a1c54e8ab11dfe2b1a79ecf3d152e3d047828aac9e7f3d047828f3f15622b247838ae29de33bb459550bb967e2cf485d8b2d1de22cba85dcf4915fa3d447ac8ef79dda2ca27a4cf491dee3bd456490bb1e7e2aca77bcadf1dea2b0c55c8abb15ba2b444b48ace9deb42ec5578aad1e0642f679d8a92a1773cec79e8a989e773cec85d90bd1dea3bdc85c8f00a17b3c3453250bba14629d285cd0b9123228d42a18a32a17328cc8158a34a16f2fbc76a8bf0a16b30a47698c2aa16730dc3c28c38a16342c448c8ce307f63382858cce11fda338a857d0af124e35044638d3ea15f248485789271a7e23246a050af923634fc2378d40a15b249c6af90631ab93cde6bd8edd1af942ae6c18edf1b093cfe79e8a9d1e7e428c77e8a789e7b3cf48558f0d1e6d42ae8518a769e1b297c786891701022982776cb1f1dda247c3378b20a153307449482c31835429e109891ca14b2e9411d8ba6a14729bc7848a70a1432b3c56886210c3e3b0a84fcc6b18fa31fc6388c7318ca265462d509d80f601c284dc9210eea214c2928790a133248429588531f89425e7618ecf1d8142563a187f8a12714a43405091823e3b02847c73f0f3142362b486d0a11721d4844c8c11171421e2cd85230a35421649389230e8622447538eb10f55420e3b59081917e22e283fc3490f76248283ecd25087a349a737c68f1d1a39bc761507b924e22344e9888ea0f3246473e8e870bed41de3f789249d1b1a2c746868ea0eb0d2c1a28ec0a07b24740a5903ca0e732d465b9005104a2492791c35d1e4541c68318926a0df128c495506d92463d9476080491f4d41ae160842ca0d321dc43c8ebea0cf19ec48d506592460fd4025831c9dd33ba432f891ea0c7239c258892aa0c324642fc8e7920bf18147614e119c223b0282ec46108ca24d282dc5d7122d416611081450415415e7bb8ec1007a03b282ac91f03b205fc272827f0495414e0a88212a0a3071c038504f8ef21dfc75f504d817e030c75e504b8832105c75e504992460c8c193894f1fda2462823c7c50f963b0a822c9250e8a212c3ec88e32081410e49287f513a61fda73cc9190bf239e42fa50418fe2249281fc889124d40f61108218a077084c10b8df72073088c76050379042209c76150358d5224da819c91f050a05a47c650318cea067c4ba8198a05f0b04491502d886e25c4218502b80a215144914fc789823f1a814c76f1d7d409e37686e9126d406623d9018a04b1a4c4d98690a0470d9c1af859f200d40863b88790a03f0c84491501d96b22dba80dcba5044e2e9a80cc2c10651405e4da85fea02b042448c50138c56249a808c7f91249403e126891ea01b353c76c8d50a017260c1265009923e09f47dc50078ed22112802ccb5075a32da801c10b12313ede3818fb69e2f1c843918f16a0030d3c2504fff869e128a7fec65711713c2604b8f0912313fee6478ca09ff333b476b8cee9fdf35a47f74ff7881612727fac99709493fce36e891c9fe33e1c3cb4fc39f8635ca7f7cfc31ae13fb643883f712453fae2cf85d29fd31dcc3c84fe78e421c743948fb912393f96253898109393f867f085fa9fc7247c127897f1f513f864d985fc9fbf1d1c4934fdd90e215047df4fdb924611ec1914fd98b3215827ebc4af1fab07242514fd3895e128a7e8c48902b13f3e34d86929f9b278445c4fcb8d361a7c49b4fc98f6626dc3d84fc7839212a27e2c9210f22275c3c74fc39ada3b6c6b74fbf9f7e24627dec9190a823ef27e0c9d10dfd3efe2fa89c30bed3ef648c871d0b3a17d27d8cfb1122d3eee2d285d09f73247c0ee8fa89f6f247c3868fb583a209327d9c68b13961a327d8c5d11386173a7d7c91b0cf2272c33b4fad9d663b0a7d5c24f123d3df67be89249f53092c48f4fa792463e944c783209f4b0c944914fa39db6133a7d0c637124d3e7e48f828504a93e7612a891e9f37246c381865d1f2d3e66250892a9f2f246c29588c30cf13e5616a82cf1d793e4e23e847f0d153e4648f826103a209427c7c1c304a93e3612a8985049d3e2e1d583a71d813e2648b807f04c2039a7c3c7b90f6e3b0a7c2c5d5122d3e0e2058f81897e12727bdc8111ef53dfe1b4836b1d793df675587f51ef720547614f798bb2245a7bbc10f02223b027bac91d0982024c1094f73898212727b8c49d1edf0d941b18ebc9edb247410d8973042d3dae3d789229d5724943f88eab0fe93da648b83df00f2038a7b3c35b06b23af27b2c32b06623b027b1cd8b1b353c5678a8c089ec33c546034f5f9e2a30127aecf1518053d6e78a8c009dcb3b9458e4f599dca2c6a7abcee516313d567728b169ea73b9458a4ee19dc22c3a7a8cee11619)) (q (ReplayFast.packedGroup 6 0x35dc7b14fc39ad63f0a856cd5b215943fe6ac90fea01b34f480651f99a764032799cd391e6542c669b8f329dd7337c7754f3599ba3cd27fcccdb1ff242c46734ff99ff233ca872cc5f215342cc6244f4598323d127a6cc171e993d3e60a8f4ea16b30447ab50b39eb642cc85a8c0f2152307a85ad0b5185942ce8598c3a9e2b2f7c78a4f6197ba3d827afcbdb1ebd42de5eb8f5c9eb747dc7ad90b717aa43945f250b7a16e2fca8fbcbbf23eb2ea48f9cb9323e32df48f7cb6d21732d5c7a1cb431e973bb45984f5395aa428a776d0af1dda3d4c7a58af715a63d0a776ceed164542be55e8f3795222a9a79cca251e7142ae5118f389ec73d8c8558f371b0142ae8558d889ec73d8c8578f371afd42be8558d86a01b40346a690af1a8940368068d549e673ccc6a590af1a853cce8068d529dd73bac8588cea9dd73fe467b4f359e6a42c46744f359ff233d2786cf0d21623392786cff919e13d167a28f0d2152309a786d0b518693d168598c429e9b3d347a290a918493d1685a8c329e9b42cc6204f4f9e9e3d348548c229e9b42d46184f4fa16630fa7abcf571e9e42a46104f4fa16a30ba7abd0b318793c5678a8f5721ca2fb27abd0b717f53d867b08f5721ca2faa7abd0b717f13d7e7af8f5721ca2fa27abd0b717ed3d767ae8f5721ca2f9a7abd0b717e93d567aa8f571e8e2bec7a74f559dda2c9a851d0a31eaa3d347a28af8a1473bb45924f399e72428c7868f351dd63ccc85c51ed8a5a43f448b4e1199ae33547088cd507c2335a708c85112493fb67f683fb123137367658921060a373470882aaa06b204c40790351ef540ee81d891c9ee324ac25e8f70a3d724ac2608f70a1bf32d465b907321bd47a648f8173218143ce1e990f2a3cf0f4c49288e321e5479649288192129478e763807700e1478649484bd21b5424e48d869d2125477e76380b5011e01c2843cec5210d477649488d311a240bc21b51db9d8e024c03850519d8e41428eccec700f20d4403851d79d9205dc0a7813c9fb33b1c7ec4fdd9fba246278ecf1d12354756861828ca3a724ac1b38f729f1f247c1308f8e9f073e0c49551d18d4e06cc5688acf0c22182c8738123122d473e1ce8991073d47361d089590735472e48b85d313723de28e4c91f201e25dc12851c7923606744b5819ea38b24ac252899b09413f267e489229f833f0448f51c39d9e02ca8e0c4a5125546fe24e892aa37b129c49551bb885a24a28dcc6db123946de36c891ca36b1b5c48e51b39daa1cb28d8c681123546be1bc8924a35b3b2c39b51ab9db223628d4c88b124d3b6e76d88f8a34f1ea44914edd9dba13aa8d2c0e7122d468e2e88916a343173c48b519f8ba6245a8cececf0b2d466e3fb8924a3331fcc4924f2f9dc63cba796cf091e59465e76582aaa32b1fd449251939d9a15628c8c7991241463e3cb8920a31b1ecc491518b8f5a248a8c4cec90279461e1bd8924a30b0df449251839dae10228c0ced10c9d45fe7638070a2fb038448b517b81d6245a8bcc0e3122d45de0728916a2eb03a448b517385fa24828b8cec5006545be17d8920a2db10bc494516b886e24a28b4c4351251459e2198928a2cb3b440b251639db212628b0c1a31235457e0ce891aa2bb3b34033515b8332246a8acc1a11235455e7648622a2ab085448e5153842e24728a8ced5053d453e10c891ca29b0c7c491514b860a24828a4c3031241451e17f8920a28b22344935143911e249a8a0c67d123544fe33b891aa27b19fc48d513b8f1e248289cc679123544de4488926a26b1e4449051338f2a2482898c327124544be18e8922a25b221c493512b82062462894c1011231449e24f892aa24b094448f512384a6247a7c6cf8d123d44862fd8918a23f3b1c2b0511d8bfe246288dc5f5123144662fe8918a22f17dc48c51138dfe247a88ac5f912313b7e76f84f4a17b10e421f89349df318f448e5063924e2314831903ea1fb011402189210a62246a7a3cf4721fa2b6456d8ad1159e3c1477c90fd15b23c145678ad115b6182c48c8abb157e2aa485e8a8d1de62a3a77cc917022e246455c8abf155242f477aca8d0b6a2a3a87ed0fd1dea2aec55c8ef91dea2ae488a90fd222642f45558a911e72428c7868f351dd642e47998a231296289288acef5157243f448b8aa51552444c85e4ef995462aa477c90bca2272a3405e8a8ea223070c887c27f04ad44360cd891a9e0f24a4262892902a63c1a885c0cd01923af2884cb530d422d52883cedf09b213d2882c1071231440e762876d0a7e146a880c81b104624da85cd0b9146d3bd677a8ac2a15b42b46b150ffa15a358287ecef515893c367868a62a147428c53950fb924a1d1442c87f0a1f31e4c490509d81a6073c84e50f79a8e35242428928a1eb120423b8934a1e724941eb83db12421d143fc50f198e20ccc639509d9d8e0d5c84e50ef974a1b9c5d350ed996a205c65b50eb974a1bac5d350e990d22462873c6af03763b0c7698ec0a1cb2f8c8618be0a1c72ecc5da8ba5174e2e644c38b90a1c331c43dd8c72a1bf207449b50dd8602248286dc2c1086d4366490830512920c02847cf87211e3b0a86bc0cf09c2095a86ac92305a20fc483650d39026203c49b4f819f0224aa868c56f0ae6433e48b80eb1292039a866c4c5214d432e48f817304be094a864c777218f) (ReplayFast.packedGroup 6 0x4db60b8891aa6d70af48cb5369a6d221741f08920a6d3216c4925367807245c29b2c9190afe3efa983c087260d4d8e307860d126d4c468519310a6c31a6431d8694a6bf1a6431d8f24a62b24847c39314a6bb322c97ccc9f195a4be2742c3391d814c0648f827d260139ee73d8e85222d4d6e34c8ec2a6b31a6c347535785b60b5c99050a39cfe39dc88b4f05974a1bbc5d34f519ea23c148515355a1fa14ac8bc535385de0bc48865351a15643f479c534f98f24d366278c64a6972d4c3598b54a693349444f8d269b9746946e59178a68f2d4c0d78b54a68b32d41dc8cb6a68713141608397133a0e8a8b4c9291df6263c8b453419a12346299fc6f11d854cf67ac8f62a6772d4c3578b54a6732dec5c153379eaa2d245ae8b5f16a62d547ae818723a242ac7a85335923a18ec3498e931fe54cce48e863b23723a4c3495317a18a4c5a998cba50de22e9a997ccb5206e32da740ce7d1cee4652744ce891d024652996c1251d814cae8088e8320814ca64938875264f1d1445f92daa64b09a4132891b11863c72991c2e305be3af2990c1d903b63af298fc1cd039e3af27b5c923231627547b5531d96a61a9c5aa531b98163f7c606531999aa49a466b53178c4a455a97cd21b24ba4874666921f1e6a4be2985c6df26154c56761908f0e7e26c48c753138a822462988d07923294c3e5688acf024604a4760530da0d2420a985c6e5126d4c266568cbea60f01cc8bf5305997e3332731ce531c9e398c737530398164ac4606530182f63ea297fce8f0d254bf613f8fb8a31b248c7c38ec30e9e463297dd1391cce44f297cd2231a024bcc97bcd0b25eb34746964f039e063b02979d1f921623f0c87f8f591fde3d8a978c91f04ca40ca977c6e31d854bb6371919ca5d709fc48c52e985c60b7c78052e78ca2195475f52e597062e62971c9230a7223448c54ee792423e1c76187411dcd4b862b687faa5bf246443789190afe150488d52dd8ac6447a96dd03f1d2244da96cc91f1f5225d489252d7923a18ec37091b8a5ab44744df9114a5a7248445f92d18e8a4b3e89a8e6923214b3648c86030aee4482965c92b03a24b262579126a58f24943a288ef20814b16490852b118a44d2961c91710ae14ac960c9170ade1c248d152bf8cae19ac860891aa57b247c12e827722494aee48c80cf04fe44a295cc7870f1a44da95bd29f072d4ad649288ef21f54ace260891ca5633ca41598924a55f2484233804122e54ab68aa896f22a54aae784809122354aa649584c11fc94a9e096812b12693f5e49584c11fad4a96471892b20e2072483752a38aea180c30052a18a4a3cf294fcf09012a446a94ec7390e9646b294dc3ed01760f2a94cc8cd0d3e1a3a94bc27d04ad4a568d3918b1d4639ba949c5271e794a4643f892b082a24a2947c8751fca12f4494528d8286053c8c4528b86c203049375289923a088c0469154a50f24942b388ef250b24943a2925aa507245c2b586031f094a06493913722861d043198ec29d5b450c756903ea4ff1cec8d6508fa11e2482785cf0b122d49f601f91c6a4f70afc8cb4def9be237bc8df5279925612bc0eb906e9faf3f5c4955277925613048df81e103be3af293ac91704da01dc8bc52738826104475e5271819e0fb41e5502da05a24a2937c09300ee4142936c91b04da050c886526b8b5a447a934c3e310b22492933c2e505ce3af2932c87b10fa3afa931c75123594986930885107c22492930c8551241497e428884b109e248448b84670082451a92eccbf198240146548c931931496e492884b208149663e292578666248292ac91722f6254c8bb5253925213140a891baa4a3341c68d524f9a0e345a786ccfd19b23c32926ccb91991492e64b8caaa493325c653524798ea3222922d0b318c1490e6258c60a16b312c63350b7a16e42d2920cbab178148fe5d58bc6a47b42e45ca51ef96fe2e528fbcb7f17353d0e7a18b6e9ddb3bb45a54f5b96662d2a7abceed16893d765998b44a1cb42a48728c76a15342cc8548c62a16742cc7ae8f571eb6304a859d0b318993d768fa8f5d23ee2f628fad1f323ea2f0a8f9d1f123e62eb28f8d0b923e22e5a85cd0b923de2e0285ccf4321722dc27a1cf4b1e862d6a7a5ceed1e962d1a788cec71b463d9c7884eed9ea63bb459a523b9b3e3674762804b1f2a00ca91ccec7017e01e40ed8070a12f0d2c3de87bf068a425a873c6a70366439a91bc90d0d7148d648587cea4670a5c14a523187fe04c2917c3ff013d48b62448472a45712240e050ad8992090279bc4c9013942be27480549e77139c11f4f519ea23cea851cf51157e428c8578ad69ea73d447a98f371581403680690aca3f347e485652299a4634ca913cd211a6548966918d30a447348469852219a06344290fcd031a1d48766688eeaa43732cc66252199962331290bccb3198548566588cc2a427323c651521199223282907cc6d190148366378c80a41731bc64152099e8a315a78acbcd1e29481e5e78f14a40b2e8c5db520397422eda900cba3177147fe5bb8b8a9e932de45c650bba1762d9a7a3d0bb16c93cee55f8f529ea33d4479d8a949ea32a445554f639aea3d8a7accd751af147f68fe8b4e9def47f45a650bba3fa42ec5a84f559eaa2cda8fed1fd1dee3d647a88f471e922bfa8fecf55167547ee7aa8b389ec7))) (q (q (ReplayFast.packedGroup 6 0x4aca96ec6bf0afa4b72a53c91904fe4412a46c5a50ac61afca4654a582da05c475e4de58406379410454a3923a2e3c87794a197322ebaa0bc917154a505aa4fd0b125ef503497b509fa13e4f12a4ec86b12314e069c08924a073088481c5467a79a519aa4dc917008209b48be549986aa525e25784a8a92b249c318903ea9271a6431d8692a923232c46790d2a38b24ac25f81c92389523e3ef87e11d7d52363f0857d223d43ae5d28ba721d61bcc49b548b86b20abc167936aa90706046ce82dd006e520a85ec113022a42f47bb50e3976a438c5c78b98a913448c4ae8fa8a90f248c77e898d203d3f867f08918a90b107420f8396a9073af48269170a90314fca3fc6550a463cf2a3ecf0526623b0aa3dc4431269440e32a9102a8f319548435477923a13148295475818e51c29fbcba527ee2e9a7d1c3b71f4551ce0da81b9126951c6048917ea8df02d405b8ebca8db0f7449a546b997e34b46668d1d1e6a51a6a068d0aa08b01fc822546788c24174a0f83dd07d2460aa32c98b2309518e9d0892928c305448b4545f8ad63b0aa2ec4451251516e03f8f0b24b551667d0912ca8af159439e8ebe9fbf0e744c6839aa5634ac47ef8920a8ab053485354539dae24daa28c09507393c2e0408f0aa89f246c2339448a89b4e847668ec0a8973b341da8ec0a89301048865447829e46eaa22c8211d85510e01e91749bff24a40a491891bfe3beaa20c91d229e255c8aa543f828609b4101543d867e24d2a1dc03d1d8145460899150a87302f42da8918a86f316c4918c7918f643846239242a86b2484020846b22e550c68c892cf286150ce4908745117e464496994319d5e3b0aa17d1791bc645da9acc71726b150b649581dd1ee550ae1a680c507d64e52a14cb5316aa06cc0dd8ec0a84f0fd404a8396a0bf180c82f4dfba21a37ec8af5425923244544de91189bfb080c6fe8206a8473b8c77d54218a824452a0fc113022a24d2a0ec1410292462270cce191d81506e48d8635118244e2a0cc9170b423e12a0bcf511ea64e5c55c535d924e1cec83150ab895e46ba7a1ced11d854bce492937f233143de87b8d1f24524f5c9794f578b3a444a9a8cf391682245c9a88aa51eae40749d78f429c2343dc70890ab18fe323463c935ca5f343dc70890ab25f142ce87b92f2a43b384490e4f0da15638447864ff99c223fe28fdcf3923f542de98190b6a6373ce4981931b2166319a7a7d3031e9d47ce79c931b23e62f1a7a6d3031e99482698192089def3ce477b4f559e723d52776d31b1e723bb28fecf3923f942a679c9303263642a2922d31b1e724c0c922523d9e724c6c91e51f19e724c6c8f850e5a6363ce498190e51911505698d8f391ead47d679c931b23e9504e98d8f3923e62f02a08cf3926363d0a7a5cf3926363d2a7a9cf3926363d4a7a8cf3926363d4285ccf39263642e45cd51ff9e8e47fa7a4cf471e9147e687b91f8a01b43dc8064f33a1ee3cca858d0f7216148868559220a43f42ac90f4f359c223cd2775ce1119a63baaa07d0ab19fd50368558d00a817245c088803b22f550260a89188a80f0afc1cb540582ee05e475e5403923e448c4b28f9ca803166c33492a0a7ff05fc0c08ebca7fb406c5d953fb917622f449b53f99232394c29a9060a7d7246c84985290d3a4faa9fbc6f70dea3b0a9facfed10d621a449182c1072d4fce3bd8922a7e34f348c18934a7df0b0c49453ed9c2a3b028d8c91b23624fae4e29066a7d331c484b8c72a703213c9c053e7a1861c848a953e5974a08e45d353e385ae0b6c75e53e1923e09848e44fd5925613047ea53df923e05b486053dd95a2182c56753db923e05ec9ecc27d22454f5e6978d151a314f5669293a11a4d4f4e48f827f017244929e8d31b1e723d2c884901ca79f49841eb8844a79b0cb41978934a79701fc0409040a2eb245c8bb895122e94f26299851f1e794f1e03e822304154f1662e892318fa31fc9e1d0f118ca311462753c198f231ec8788c4524854efe062826109c2472285dc44712514ee67f6886b225d4ef639e903e9e8f3ce47a393bd16824c649dc90baa77b3bdc85d5319a68e2cb2855ccf9252233ea79ccaf31f422bd287bd0f7124623446a4531ba6363ce48f690aaa637246c98d8f3926a2245c29790aaa637248485580471e714c0e981931b1241384666b8cd52776384498c8920a7774da448b53b99eaa47f29dbc5af0af2447a9dac173276711ec22f53b1924621ac9bc52938b6214ec94953afa2122cba9d6c92905824eae23d91baa71705c49c553a9924a15b49d3c82720ed4e961b7836d22f14e8e62e8c64a743227c44e8ec2a5e3247c05c92f0a73f3c242bf839aa73b3afc79f9398a7373fb443483a0a73316c429d8f3ca72f2b4408b8acea72b0f4c1e55393924e18cc39d903e9ce739cc72e8ebea7230b041f583a0a71f16bc2d88ebea71b246c75f90c50c524bea9c5c03522e14e2672e8e5b22354e1e8908e6122354a0649389211d864a043a08eb123214e163038609126d4e0e48c86030aea4472794c9251e524e062b79040a6ff26e4808537d9d5e3aa48cc537b92323b0c29b9060a6f3248c46885411e7e4a529bbc9190c0615d4890537588fa117a8c7c921231e4644297937322193f662bc8fd8a6e7231c49353719236231431a8faea6df248c4688541234d) (ReplayFast.packedGroup 6 0x24926eccead1d2e3b0a6eacdd51bb20e5a6f0c3a11bc20e5aad3cf231d7a499c93d55a587a20d341e552f784be4a5a908cc4f18d6427c9058c8d2422327490a8cad243a32fc91194f725ee42ca84fcc6b213d568e7268e490a8254c2a70c87929c156860eb83650122478aacfd0ed19494ce65d990e321de4ce2acece830fd61fa4a185333a8ba42ec76054d98a72536299ac91d266a270499954e98efa53a2acdcb530d6a2d52acccc710f7e31caacbd01b175d56566828d08a89b42eca2652dfa5be1c8448c5593895a3b7277cd0c31f563be479255918fda1fac896558f8fda1fac81f558d88d24dcc490558b90d25622742cc7118e63bc47425589a71e3afc3ba8844ab0f430c34a5585a186446aac1c84b2add560629c869d0d1d55fe930884b255d517ea2f8924a15f42bc06c557d9da63b0aabdd35b0c6a3c3aa26d45d289955e603e80ec9bef247413f91531bee429a9d5c929275611ecabbcdf922d555d605c8918aae715ec88d545fa8be3df2a8fc9251022547aab8c27f214d4eae9d58928a98f0224a63556f90ce401aab6c225043e24d2804c91f02fa4022882c089220955ae3358657123e480412f891aa8832474110814b288155a64919131129e3bf2ab3d0c322495596638904718e5558e31786e10d324602ab0c9230906013c897555fa1861c647c8555d922e0984aadc917021e533aaacc3e528d9555e97592d8aaab11bc49388c11235545e48b9517135a4a0aaa9c09507da0e5aaa8c8ff1255553e0b8923aa3fb2f4ca5e8bd0a44348848fe954d169147f68fe8b60aa9b2d4c5aa897d1681552e6438c8506a61f74492553b8e321c84a9d891eaa93097c06781732221551e7358ec2aa8b184430b8ec2aa87071420794089b87240448f4dc79b8e370c8b05541922e0984a17553f8afe4e1aa9ec3cb07b20f3c49a4f1192563d9c964546fa8de3c4288fc565223d54ee06789189df7368c6cf892924e612fc0a88efa9bc7378ca6494d1238554e664e8d2d2a6f32b468e8cbf29ee51a2a9acb2f1eb6246c5ae8b5f268e2d047ae4faba18609fc989868ea017247c8058faaaa6724944289194a5fb4bf448f4ee5869e3b941cf55319e7e1a2a94bc1c3252d54bea07952d997632f48768ca5249154ae48f8261209a403aa94c6570d2d549e48d86990c6244f2815c54320562462a89cf3d2542544aa92c9190e2a181c88e552380fe080aa90c3530fb22492a8fc74325e5421e7239086aa3b0f5449a551b923e0984062900eaa2f545c48b55198fca40faa8bc56b0c06416a9b2c91910de4d92843d0c5210d54565d28235174d544e0238920a403247c807896122453b6e4758edaa40b48149008ba5174e2e745c88987171d544626f904b237d467e8cf8e7f23453d160ee93d29f833f04a57892a9d7340fc75c9144a38b41c447191c49e9f0fac1cb540d92322ae477a8f50a56f130495b4eeb9dd6503290fceeb243d3d7e7af8f4e9def3bdc5b05221a3fa2d8aa06d40d24414c0ea068d0c9e9b3d349818f4518b1543e7a68c54aa1b3d346294f35999e3cd2a73c0d329cd542e8028925265e1ab435490deaa0f541c4945509a872168448c5507890a23544915505a87216d448c54bd84e2246c13a870d122d53be83494eea9db3694a764e4b9c9652f299bc91f04c24c7c8924f399dea3ce499b528fa5224a3a7abc91f0e3a3d5a949c65525254fe672893f8a6fb24a44688923058212148dd536d8e02247c385870926da3eaa95fc665257d49ae361856724d54a360b3928ca19343244904f89922e0f4c7c44f119b3a3c42a00c7772801522e208948aa8f314eca3c537f8f7a41d43df8f42a207149c881547b9a4a349c83e947aa913522448f538b81864e2a757c1db01a60d848ed4ea99d522494757937f26f9540ea57907111b641ba7add1fb1eb53db67b6891caa031e0c3c08ebea257246480a89612255389e7138934a9ff10342078ebca9fb24ac8259126a9f7102c49454f98e8a2482a7bcccd1e6953d68278922a9e715043455171809a45c2a78c46d1db953be75f8f3f0c7a1af4a7054eda4e64daaa75c921118614ac89a54e98a7e4a52a73c0d51d79539629591ed22e5538e06280eca837246c291941aa9c318b48ab54018a765002a6fd3cd22954bfe4938633207e46a44508e9525fd536e49194db26dd537649584e120dd536e3a89378a9b31a743484f6d84fe3db2a6bd0c325b153561308206a9a70fc41e54ef3818e032c75e5439a8723bcc48b52c58e8a4b1290ed21d243d41fe6238c4ea97752ec83f8934a0073d2ca08901d268e2d02882c919220a253c80154d19bb6377c10354cf922e01f48674ff99976503ea078ccb1ff15306a078ff92982332aa66c8971a4d532e1c98ca4a55b4ab448e54c99bce37ac1034de39bc637a410354c79b6236a448e827f2075531648b8f85135a416a9adc69d26b5530e6d88daf15a22b3c987811b122e4f7448c5305995a4c1479a54c19976492ca5fc34f192541fe638907f18e552f6834873d235952ee6398c71067a0d1ca5cc92321c22482786cc71132a31ca83fd07f0682248a926d24d1e1952de1c78ca4a96b1f741a78924a0531dd481454b39256449c4cc91c0a963248c435918b8a82462aa57c4e31212247aa56c91910d6446aa55c91b22c225348ac54a9822e187c48b52b38aea)) (q (ReplayFast.packedGroup 6 0x498ab2ec73d24c5590e2b79642ad0f215c3a291349baf375c48c80cf123e2404b43835f1255370e785820a9baf375c6e1844d08aa113c494847b1246150448088b72cba0734b3190cb1dc6430c7c94dc39202247a6ebd68706be24aab2fd65f12455a2e7599136ad0f113422789292d0e5a2c6eb8dc301aa0734ad3568b889e11344949687116e5a2c067968912315a2e480891eaccb59943455689889e1154226892908f6248c23e96872a0e1504b4480d301aa5a2c06a80d30a821c743458ee32cc6569ab45d0cb21861a2c77196632b4d5a26480891ead0f24ac25e8fe4ad0b4d147609683996a0ed465b568183aa598ab3fd01d275e3bd29e0cc5d1246314463293c0acfb4b34761567b923e0744865537ba6ee4dea99ecc5b18a2427c6329645286e327499e5679a6563e1aa25ccb5196e4d14a25932eacef15947ec56758e8a4102b39d51f28bd4e9e2b593a6ace31cf4820566f8a6a3b0ab36c6a70d5e3b0a7bcc1432a85439648c871d21c957e6afc8f79124159ae72b8e5520be44744da9376acd32e94b088ba6accf417c9fc8535137e447299eccad2c9632fc64c933cacbf413cb2f56659dc6598e0a191889cbf0d7c7f2505bacc2416c72f8e670d1d59867308e6b0d1d4b26495835525914da67678ec2abf3472cafc9368acbf248c2a0886f1cf2536a9b4cf7926d23e12b2ec0d501a61134ad34e899d563a24761565b9eca0c2c6f0564dac9a247ab2cc91f04b609dc8915657a48a491a8d5c6ad2355408e4359022acab1f74a84884510d60d8c7798918aca71dcc33495c0aca332d41d98cb6a5bb169496e564f900e5832b26c25b04f2448a801c9db20ed43de39e9380a4231ef47614e278fa2219c4224fef916e56b299ecca929ee32eca34940f1a3a34246968d19201a34a47e18f33267a43fe87f8feeac2f2764b0b4e1fa2e6437470f8e26ac2f213c3e8859f2be321a4422560bac1657c2aa5d54b2c2e4842acad6172606565487b4ef5ac163bd48014f15aa96585c78a531bac2e43da708d54b2c2e38429a8cef52c164d429e8d60b1dea4f4297cd61725f142ceb0b90b2a48f552c92351fdac163bd48fe931aa3e73bd4b0591f2a427552c9094ffbaa963fea776cef51dd9491677a960b248948f677a960b247947c677a960b23e1505677a9414a3eb3bd4b0591f4a8273bd4b059412a8233bd4b0594109e973bd47a54f519dea3d4280ed60b203942e6b058ef5217147feb0591fe9e8f582c7a38b7717193f0eb0b8fc29fdf585c7f7564baa96322ab24d60b16e9591eb058b72ac8b552c646564390ae4b1a80bd0172241469e491886f0a7a469a977c6e125dd48ee01c923aa6d34da48b9564190de4dba872c9190b3a21bc966937aa55f24841eb92aea153582caa58ef52152491cb0c90e4ac7f406c5c7563da6663b3c9d0563b92563f940ea8f6ea2fb01048be56399daa24d2a2ccfa12352277ca2c563797622dec8f7515fa6e6457aa24c8bf12424dcc4609449123558d6471807f124958ce2a096319cf24a52b17c231126958966f59624ac5b1504468868eac5748fc7af56299dc61a2ab13c99322dd58967f688690731588e46095ceac4324644359420ac3f0fcc76f561d8e8a575ab0dc149027e4622b0ccc5b1e1a3172b0bc9291aca131c6b34f49ac162dd47a45615973e438a7bccf85135e3de2b09c6e704562472b08c239046a3b02b07c4bd1251583649287d1109e4652b05cb692c122daa9fec91d17222e749fe560983a6247c36581cb12394966638925918e53cf688a85c51e79581e9348920ab73346465d95b8ac0b56dca865603a8d234727fec8c31ff9580648f827f1de64492affc6572b9d57f692195fba48242daafcd1ed008e246a91cc09306a248e2afbc91f04fe3bcc96c55f59d7a41347b791daabe73c2ca3a54818b4e1df4a404f8b9f160d3c1bf55f19dea442448d94292986400aa1ccba504522e9a8d6c91f04fe033c96c548f9d7e523c8d654f5a9ea3daaa0bcef512322ae49ee8f4a9ea73bd47a994169deb2a345478ef528722462af7cb851732565aaf6c54110de1ed2af5d2d912353ffe2608ffeaae30254ab855e9aa1a31a2af3c92510ae15bc83b55e58ee21ddc75f55e39d7a57860498396abbf249c45f9136abbb1b043618ebeabb73d9411793ccabb3249483b89dd23313d4e7a98f5127ba2aeaaebc92510964042949c77525255756a7383eb2b49574ea0f92a722295746785807f2331573e4ec88b8a8af249497994572085546e270951aab9b24a493982c1288d572e93991d6ab9319b48ab55c79f4240faae2c91f04be247c0e88efeaa3b0f34a8e55c39dc654c27a1c3b510423d0aae0c53f2543169c950542785821314a13507598e241d463955bf9ebe2ebc5e255bd98e24dfc63955bb923e07442709200ab73503c684541d923637eca0e80391d793d864278f60aa73070ca014f618ade1fea7afd1fd1ebd3c568fe9205173e3c545d992091792483c7b08ffb2a1a4854634921d18fa488c6469539216542de8fe90b6ab6f47f47b05207a3fa481aadad1fd1e2942a68fe90a8a48b47f492250e5a3fa43927e4c2c11f915556a3b81d912393d0e7a18ec0a6e74dccaaa8920ab67031448b55b1923e09f47d455af92520b048f08df9237556b6491886b252956ae48f81d104c24802ad4c3530fba) (q (ReplayFast.packedGroup 6 0xedc1d99472adef02441cb56f598ca2f147af8c4eade7273c45c56f1a21651c2b77c4ab076e410c785856f2ddb08144b58206add740745c2560597925812b74d01d23dd5b9e6928e10adcb51ac5d7901d27ca50a2b71ccb5196e4d147a1566b8aea59aaafed5fd248d5b8692195bd248d5b7e6288c649e87209c7a156dd8ad6209c8215629ac524552b6dcca922b331e4b258c989c53388c7149158adb331c419c8c72adaf324c78a567591c659d2b6ac9190c063a0488e56d39236097c0b494aaada3248c15c832b1f495b3eb348ed328f9528e5978f5524423d24b248f532a6a591c5c492052b6a2e14b0a8bc92b6e3d3462e8ca5123a2e3ca5191ef178a5b3c7af90b72a1e31449e08c69213e592c90596451ff64be2b67cb2f2482504c8758b530d622d52b66cb5316aa50a4767966cad97480489194ab1c064752b64c4c11a0a3f5c6498c471242355c652892318ba43c49078c691ff631f4708964518ca5b146278da91b5a3d7ca148bc5203a57ba78acb2f1eaa4884b248f532a6a591c5c49615179256dca868c691e924814ada9209241e3fec652891b1e2a38449a2968318ca50a462790b92b7d58de6528b9d26722f24adb950d17322ebc9068c69178a31f47af9645189e484c6328e10ad8b355c65296c4a8d72e14a5156c5a0de341425792f91926592c64e934f195a3d7c90d8bc5243a5b14911968528d642ca919d2330915528e5c794a3173258dab63cbc51ebd5b166d78db32a2a50a45d796c3a03a2e145cc56c180ea45fa70cc3a11bc23862b2dc92103160514b2d90dcad7f248401f833121b95af604a8df6ad772a8c48b891915724f7491e56b9a6e6573ab59d6b312413cae8158f2aad6f12d4255906ead6b37847b2551d92420b44a8e54df84de564aa8ed51d2b26537ab59d14b129a4522b58c4ab279947d68fa90b6a5eb488ca3492f52165435e12f81d121ad56ee48f825f2b755a869488dfba106249ab18c9052c615ab6692963d1a4d450634c8631228158c62299375122e58c448d892908fa113cb56845508f6248422490d9123e55fc02082651bf65a84ad58918ad43248c3bd8455089e541c2a094b12d42425c45b8fe71d1958c6b56963126ea113c48b84552b555abe29c868eac6324a4b56847d0cae11ec491877b26ea245c22a844f2a0e2464435891f124656ac13081d11232448c807854121865414b1856ad91fe24aa996c11f26595aae1af83d7018a0f2ab54c27307ca564a888c0b904c24442935c57b24d55a9e4938745117e23bc81f5245a48a42a49239573a1e23112b2fc9191246597c2a0886f2ae55a9625b96a389564702b50c0c52a0a5a42b4fcf6f1fc9536e3198892a3db490c923527186be0f5c938568b8d7a1afc75f4dd792420f5c8b95613974a584c5d35375a6ea16a49ba9509089e375c48d845511fe24ac7db844d0892114c48f8fe303a238dc807825904c60984a59892720e212ac25788c1109e16942d386572d364fac834883d124e5a2c2b59195250a3a1c70f91ed23415a2e76187432d164042b4ec923123215044e1886f2d3a1664a6d569d8aee445aafcc08b02320ec48e1537591fe4dd2ab8d57112394cf62948605239548a62f394e58bca1a3a94dc35f07ae4a6a8abc63d22ad5a6e48d86571182549a7b9c35f1ee55a5e13c825922455a563a29076a23f1b1c88f5375a6ea24ac0e88905123d4dd64958dd71236113422793752d2a1f748df84bd12515a5622a8703089e52f49008919109e24a4495844d089e11ec25e89231fca0d7cb485375924e24ac226844f26ea1f74b4a91bea6eb24ac227844d296612bc6498d05095612b44828bbd1bae2cb47aa92211e9259249ba8b411692246c8848b5d2c8e2e2490295b52d2e5a6c5c78b9d26722f24adb8f4d0cae2304b4c9527265e539448f884f1aae112422984551252345423d8479097a248c62d8fe506be331c42296911c4e23ec47e886112322aec65292011ea207e412c81eb1eba2deca5d8ba5203a2e0c90791f723de3fec5d79241247e485485b8f5f243a3144a87909f2c8a32746568cbf29ee51a468e9229267a349469393d5112e226c2b589370c3a57e29bac44d0892114c22a844f26ea24a2a72c77b12461154227844d08a611249d98928abf3247c2ed95f929ca098406e900ead3724ac0e4844f089a52cc8e98905123e213c495845525520d7c1b1892908f6248cb48891925fa480477981f52a855a6648d869d0a52419ab4bc91d120a24ac48f81dd089e11348e9884f08aa4aa41af8363125211ec491969112324bf44b0809528ee3bca6ebc8ff1bad3d8649388ef0e865a2c7b04dd79bae24ac22789052b8959ee2d4859f25fa24626ebcdd712561f74226844f1fca5a5625e89289baf54244958dd7109e113cb4a8923120a5a4448f891912c259eab4ac453089a11242278455276624a26e1c92b123e0744a5984ab095a12bc838825f22465964106820f2cc647ac6da8e1f117e1d14b2192852b8e370ab3fcb412cfd5a4e77190a6ad231decb46c86b10893e167328f849baf375cb46844f12025714aa8568fa6de3a8c830534f98ba248c4908c4721e24d3a971ce6325c55a366eb844f12562414ae254e18cc618f4a7056899e0246faad3d66d0d19447e2be911ea1af0a1486b567fa82a59fa7c9cf7b0ad6410a931c73d10ee) (ReplayFast.packedGroup 6 0x41c47f283652002248448d825f201e448cb698e372a0a249c4279691108a515c4918fed058211dcb6581431ee23e5401c8e1f1c06471aa39d6651e322294a398cbf29ee51a498d8d09281e32ec6548c992c964d3c7af8bc528d65c447ca8dc2acb32d0448e8b9127fa3d74b2c8bc92b6e5434772901b123e24ac25e927d198e311c5de8b2f1eaa48847a4964917124814ada92092a0a07446ab8921123634d420d8413082234948268d051a2a245c55193dd109e3bd4b488b8512463174b6490f1297e3c52772cfe523825a94b888f6f095a00e46df8e1ea4fb24ac1e280d301aa49cc7f25473923651cc93e96849e33248c9ee8b2f12363bd44278c93097a2ef448f95071a6a573c8348d150af2159478c8ee520822deca51969f9106349aaa5c91b008249b4826522b923e24a448d950726e648acaa588ff125548ae48c922b0cd605c40b688ff2b9e24ac94884bd295e5a7a915c91b123e097cb2a88ff1255595648f94af03a24802b8dc0d51e465c6aaa5c91b1242249c9b9891f1252541ca57954b2caa552ca57891b124e4dcc48f9507245605c40b68f6f251e573a915c91f03a252bc48d825f124224a48918e372456311c5de8b2f1eaa48847a496491236247c12f81d1295e4804a0695352c8e2e2490295b52412448c71b90c31572403caa58929097a2484682892708da388c9b995071a6a331c47f89d911f623f4a8295cf1aae5b4c948928f168247048008d1506c641c42558c932cca41a4a5593732a0e573c66390c3097a2484682892708da2ef448f8c471a6a213cb488845124631747f6886321e21594b3b86bf1dca41047558b7b171e220c5c18d272c6e51f48758e63235552ae2bc8f19122e2a945bd904d0286598cb8894ab1dc61084701868b0d26349449a854123a23b5c9a894a2acab2474b2a817102da3dbc94795ceacab247c0e894af124e11b49b9825f2a0e403c8918e292cb238dc47f89d92a0a573c948928f2d4a5c448f58dbf018636e448b884f2caa21144918fed05823aee9e68fa4accb3b1429d96651ee1552e48f81d1295e246c12f89290cd6403caa5891d11fe3aec48d8929124219acaa5891d1c5223fc6ab94af123e097c0e8900f2a0a448c13e8b41198e596480d9201281a54d4b238e37157222d425e8d0508da2ef46238b2f1a6a4f744279691108a248c62e8fed058243c46ea971f05aa030c6dc8aa31f4a3bd419693cd170a51ec2558d151ffe5b5a75dc917017e030c939971123d5552e48f81d11236097ca57866b224638dc49089292456311c5de8b2f1eaa48847a496491236247c12f81d1295e19ac900940d2a6a591c5c492052b6a48248918e371572403c49484bd124234142368ca51a6a331c47f8d572da62d047ae954b1236247c12f81d1295e19ac900940d165e24a4490900f224623fcb698b411eba198c3348d572a0a23f447d8cc7188e2ef47aa92211e925924a9a964717124814ada92091c6e2ae445a88b1097a3414493846d1c464dcc6528d3527ba213cb488845124631747f68863058243c46ea920f2e563f948e0900106c641c42558c9328ae3fecb658fa1028606440fe81ef20f63ab4ac7970b1f2a41345a98b7b174a3aec7728db915465c645c191f11f4a51acb0a923f279a2f2c7af8ed52b6e543c627893718d2319444b8d152dcd552e48b8aa5017e030c9398f712002050cb31961b2e22324ca55842128e62e3c68a8d25173a4ce45e495b72a1a552c7af8bc528d64074b828ef4a45738a48eb8f379246120c1f58f36ad97403c6ea9123240252ac701893507660e6410896cb05220a4c915922f1e5a36a46d78ecf1bbe376c0df820b1ec259b2b95c9230582104425e891b123e097c0e8900f1baa248449190f118ba355c6238bbd165e3d549108f492c924804a0695352c8e2e2490295b524122ae420d841324e634948268f951a2a36e455196d11f4a3bd41988b852cd258dc78a8b8f19260d3c7eb56d3aa0a074448d8483034a248cb6996910286213c48b80bf018649cc7b857299a4a4ccc6934f4387723d0aa6fc4d307aa537ab93c4bd084a5bdc9395725870a32d26ebc9210082375aa03c4bd1d7a3dbca035723ad9a48f4920572196ba591ab81d70322e55c7e93997112e155c7699d947ca46707c48aa4e29923e13841af81c304be402c06980d524e65c44b8d51d7923e13841af81d1123a246c12f95072806403c71b80d301aa49cc8eb891f03a2246c12f94031c6e120c18c8f36a3af5c6c0a191d71c525b2c9198486ae37034ca7393e324f55c665518917165e246c80e8ef5263a4282af1cf232bc55c5e98f9662ae173e54b855715895612a2b7bc3652ded5c4e04583b907313cde48f81d1097a0b0448d825f06be138416894032b760e5c6f0900f0422375406a8f2d2e163cdc0a1828f2d955c460a19408a00312bc800570fa1ce2d52b86d4e7201d57861b295e0addf53bc9dbc567276d3b960e8848108ee0b0413b820d04223b941cc90432dde0ecc87a570b9ede53b475e570998f2592ab83ced12a895c168e88b54ae070c248b750d986220c5c86c56f5975e5bd2b80cf5d20395bfe0ea81d71d795bf66ef8deb1fbd5bee87e804122694b1e493874510964b1c47786cf2b1e575aa36c921279a51b4b5956f9ad9a0cac86e53b78d7e4eda78cc6bf1e3151ce65a8cb72d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x24844918c5d21e247b2acccc7118e656649084f859f0a468aa06d40d1ea64bc45514f49923e41348605437ac963c34a1b56a5923e0314860566598ca5c227bac90511fe3dd2b69cad1025a2b3a7bacf75123a246c49496d32a0e5994495891b123e097c48e84c50cd65a941af84e1258e3f92b52c91b0cd624ac48e891f0386097c69a8cc710961dcca5788b1114e595480591231232541471b89272d2221143a289231fda11dcb52841108263d24a9593dd122d3d2648e901b165e3d549108f491722480c5de95b52c925034a9a964717124ff45e495b71e9a131449182c11236247c12f900b1baa31740e191231a0a528c55c8d5712563294213841b0822104c93992891a4a3454a958dbf1b722a8c77a95ef178a3d7ca878c6924164f14b22921325f2592c70893c1189e42dc62292412da250a4b5d56a592460b0449581c31236097c2628fe529665c44b529071095a3dbcae38db4accb24ac48f81c304be13143b994af124e22fc45c9291251e4004a59836506c641c4a5292852caa402c89197111232430c13e904d2cca245c916c56520d15c8e13d931f04ad50cea35901b175d3dd648296d31236541c48f8f75286619ac0b8816d2e46249aad1c63d2b455c8e45f96d910ea573ab6cc8bf12563dbc94795ce9de332d465b925987660edc49a5433923e3dd448d825f2866403c0e895509c233294597891b18ba4f0463290b71c22496477896d92cd25c8aa19c9272aa224a47ba94332da648b472f88e3123e031448b88570e8a22fc25e81d129320d7c714967525e64ca42b2959d2bca1e14764927b29cd397e49584bd1cbd48b63a288bf1236247c12f8cc710961dccaa89505097a074447f88452402448c6ab8fe52382400447d88fd1fda246455c8e3729460d8c6829071095a12ac942961d2d22218c491848308ee48b40a195c71ee254ac4588ec5122e2a8c78c522d92460b04aa883651236247c12f81d12246480425e877310961d1445f8db51ede5c44916920112321dcc3a288bf0aca5004834903f2bbe5b2c748959ca45b245cb7d910d22c2380c49a91d507660a441498399245a48bc2388f2d07ba37749f84db5924636d46df8db9018644348b08fa5122e380c17b918f067a24d2a19cf75125250cc48d891f04be4b1caa854a3835a2d02963c91f03a2104c208970ca8673dd4b698929124e1dcc4258cc71a2a106c6928423084a4a4448d891f04be2ef45978d35117e5544b2a88ff11f623f40e884130822246455c940d1aae403c891952b1a0a54d4a828e37122e2a8cb2388452d224f747f688631246317477a8dd5090611dc5c29273168236fc6dc8fa528660d3c24d8c93258e2deca51901b041a08441048207073205146f38e851eca3c52a19c91f2aa2074447f8745117e1dcc425891b04be41bcb5b9503095e12b4b0e903f2b8e4cacaef96cb1d2250ca78acc451e293dd6a5795509c6b09ec7ce56d3920a24a448d891f2da605c40b68e3511fe24740e184c5125652bc7b78f7120de109c9398f750126092491990509c6b246c48f96d302d22d040b68171177a311c4948d3511fe24ac6ab84bd295e07447b78f7120de5adc20d841124e612bc2568d051a4a34546498e351252247c48d96d302e223fc495816d03a252bc7b892730836109c2128f6f2d6e12f44ec81690cd648ac12f95070e425074208891f2e4e3bcc07f92d8a83b507441c884324fa4b64b2d85411cf24aac7a795acacb738dc25e8921124611dc16883eb2a3a596cb5f83971bc2380c70091651d824aac81596d0a83b331c48d891f2da605a439088ff125652bc0e88929097a05c40b68f6f20de12bc6498f711a2a106c6928d0524e6104491589272a0e19aca0e88bb2a06355c47e88fb13b22d045de8c47165e3d5491096491e9234d455c940d1e723d74b238b89240a56d490491d7017e478c99b960510d643642a092ab1e6e56b2b02c211171e2e74b028921008224ac25e906f095e324c25696b712463174878970318d2483463e83dd1ff6591487a96c51c063814b5f8331062a45728ebccc7188e2484597891b1a6a245c551884f0b3e4f74b4888451dea248c62e8863170a43c48eb541daaa2573ca578f6f251d38d648c8abb2e4e3bcca3a8f511c6a0fb41fa92d92b4207c40ff9535198e316c13d80f515462e945bd964729762b3c5c18f14ac0b4ce4b025659979256da79bc82d2621475e8758f149c53246c48f825f03a238a489191d71c6e3cdab69d22b1236247c12f8bbd188e24844948b2f1eaa4884b2488ff125612f4a5781d12caa403c89189191572503471b95352c8e2e2493e96d32cb2311c5de8b2f1eaa48847a496491236247c12f88ff12565954a0695352c8e2e2490295b5241252bc0e891231c6e430c807950515722464494922b124e12f46ab88fd11f627644908ca52a0e34d466396d316825074490891f1256246c12f81d1201e448cb698b41198e541469a841308223414826891727ba213cb4888451fda5caaa0ecfe5238240041b283631a0a41c42568c93283a552c48b8aa327ba213c77a9691108a2e144918c5d1fda218cb0a90f11792483cadb8ffb2a1a31a463e9645193a32b490d921d28e6248448f88ff125652bc48d825f03a2403c25e8fe506c6552c48b96551232276445888a70cd2198c49584bd123e07448e084ab095a) (ReplayFast.packedGroup 6 0x3d6449090f116822d2455c8f511eba591c5c18b9f21c65b2c24084772716585c9a88ed72b6e543490696c7189e427cb228aa510d2276466390ed1a6a317463297091dca485cb44950501864f3c8909595254e4844a4d967700fa46aca14946d279a43d418983af23055cc648e8b91097e3e04b64901b23de4704afd8997216a324cb849649242e5a2405f80c31f2a5654a3691ab215157ce93192df2b464e3ab44c905123e0744132900f27be05c47964ef9923e074423b84812d96099449080410172507c7c893df04f651b487a8f9507ba01dc0765033920a247c47f89d911fa23ec7ba9507125252bc48d89172c2e213c48c90331eea245cb0b8919120a24a448d96d71242241448f9617123248ec12f81d12caa05b479650339246498c4338e272a0a169c2d290691d7e3b2412f81d12caa40cc8928f3f02e2430c77c95cf25c622ecb4489a124e63dbca8192792ce61a8c86995f32c195a26482891f03a23cb2acacd57193632bc65f94f71dd65654a078cbb2496324c25e834f29165a22b97c04107ae45e2b96c4af00fe081a7b0c4ab283d5ace48f80c512420f5cb594f39abf642d29c5cad1254e2b3ab59c2d12d660c3418783cb27163ce2b51c4b32d45376e215970cae0b247c12f81d10cd65b1480790c304fa5424331965eab9321e436286270c725722b73c4bd237d4d9648c85410e424d9276ac91f1682528c91fc1692d89435e0b490d6adaf24a4208891f1242246c91d8f01242558de6229636a56b41c492d552fa49654ba92ad17b22ee495478592b4ae3f01248ae4ed796f62e0c8fb9432a3a332bc65f51ab96a606dc5aa5637a16a5c24b2590e118ba490ab3bcb7b23e257ecb1f9412a957212caeb89bb2335576eaed822d2799388e044903aa8bf3954727945ea23f168c88f562f974a2e9c852962ea97f2cbc48d95fb28264cc4b87d70f16a55b260b68dc29f1b52947c656b98e4217b4749c5af271e18f4a98551d9a4a51346934dd796a659b45aa521391fe24a449384110826108c948848308ee12047ba95071242247c48d921305a21384a7392d92186375c48b825f258e19ac0b894a52b9e3dfc23788bb117a41bc93c90710956547ca8e827704f6247448c857f10d2167c890905f0c761a4c74991b511e223cc9c24dd79bae4afcb5c52139252249c2088413084611dc4c784811eea248448f891b295e484c48c923b1de649cc96c827b2b42247c48b884f1ede41bc93c84ab095a24d41f4947501223c2c1d188172085484ea5789290822104c21192911eea541c490891f1236585c48b82652d9601047a49233209a449433581712b9e11bcb8183dd00ee433c70290f509563dbc8374f4d8a6a1a3ab86c91f04be1384b40970ca6d70da49b555cd9b46367cae6566bacd62462ae5c1e31b46572aa37cda31b4a51baa8dc91f03a2546aa41cda11b3e520a903d2071e9956d6ada8f4ca413481c9044f59ab6a48227e1cfc31eb15916b2292129dcb591464f5649ac8a327277bcef72c9148869109648ab6f2f2cadb564796be591aa33c46528cd575616895d4abeb4c84afa54e9a9d2248a93ec96524f949c62709270a047214c8115511aa2224aa9ced5012739370e0e29710aceb59d449256b7ad6e24aa800d00112553c6678c891ea67b4cf448b5141a282246ab2ec7d32cb959eea82967aac83590449155c18eea57027ffcfff1255552627295489e8b3d1448f50879c86421a725ce471c953eae13e8faaa69f52f4387546b8f0a0ba29dbc7db276d537e23694dea9c31af4a705643ac862492a2cd459124d4a863ba92a0ab4302d4ad0565bacb651aaa76c91f03a2097c807968129da539a85bc91f03a2097c8df927d06d60da49e054ed878a53b291dc1712475490692090b6a21f0774887527b8e3249ea98dc1d700ee080a8efc07723bd36d65688acf1b6a4c3a70fcfa128e53d7e83890fb124d5b0604296c0a5ef05a497b5413a82642da8a7d0a71bbe453aaf7cbaf2c55596eb2d95eeaccf24647299666a3e747cc7af4f198d763c62a39c927117e1d1481f521b9096552e4348f4eaa73247c12f9538ae5716942d38ebead8b247c12f81d1224543660e191acac0b40748fb51d790a20f7c8214f3986d60da485fd4a5217d459648f827f03ba4b6296ed2dd29dd490691e901b24815afe48f84e12d7d3806434938f1e9d5afe0ee91ac9e9f276442256398af63f82b28d6512c72437a9a1c3eb268554d6a9a9646ac9731ecb2552f989c24be2887d4a5221d596e7148baeae4f19acae74f31a7de3cc2a0ecebd264250229b3d3e326cd5ad616096b49fbb3c247ee522b924621ac9b755a38e42568a828c3971e12167ca56539fa39a0e849cf8fed1f7d48ce48f8411082652947a44f159e124fd26f3cad1023a2b3ab83cad1159e5c1c987518fa62220b473c4ddd9e7e22e2796d4af11fe3dc2917c3f52ded3a463c1878129dd5b2e490804107ca11b4b81570ba94a4802aa7c91f01720104aa7970b03c64f7a91dc0cb24753c66380927b939e444a730ce6b1cc21a32aceced11d0938a68778b90ac17582c85b4db59da65512b5dd1611f4240fab68c91f29123e340618f00a78352948075597ab2e2472708d3031a394be61f582d12d554f1612d8256a3471ef41a290b72d9a582eb749240ae332a8c5979719203a3b4cb055211988e)) (q (ReplayFast.packedGroup 6 0x3f4e1a78fd2ac7712f4b1d8f70a06724148194ff39fe6270496b554595a2551456752b58d461a9449b5033a06622fca8389291eea52bc48d891f256a2474b93956f018a09943b992a0aadf246c95a891d295e3dd449490332e4e245c42b891f03ba12fc3a288bf2a0e097c3b9956f258e403c6e191c5293249e4a739041237e3b2c2b28f3f1f994a86805956f923e0774335816d11723f3493c92911f015c9e48f81dd2a0e23fc4ec97271096247c0ee84bf0e8a22fca8391652a0a02e406580c72ade3d3c48b927312463fb48df91c120e2265c979925b0ffa1594725825f2d923cfcb0095cf1c1a41a429292a1213652fc3cd57279232585cb938916a97f40ac1998fa6a56b4ad40e8891ea56b4ad4a5f9033125252bc48d96a50cd622fca8387731f9a22e494896e6a56b52fc81989291eea52bc95a891aa5934b244d090b2a9db268489352b5922e247c3a288bf2a0e23fc42081d1256a097ca76891f04be57cc0b492c72e3557ce48f825f123222fca8395f32802248c4c782d12b824b1c85b936b1bb553b684d94ed124657cc4b891c902d20f141e4927d258e10a48cb970ca9db247c12f9507131e53b4335816d2b82573c9918ec720d153b648f825f258e403c85b80d5079210aca7655c1923e19ac0b695cf24f24a4483491971d8e529295ac8ff0e8a22fca8392b5107223fc48f80cf25b20a1413d8e372186215c3a288bf2a0e537c12f95bb0cd605b4ae7927925223f9489392cb2d4610a483890412656159483492a12b8253a481582d107e23aea95ad09b123e1d1445f825f2b7619ac0b695cf24f24a4483492cb224e159495a54bfa0663dd4a5788ff297e246c48f950703a25c9c48c80b92b564f7c33581712db15c9e45f921b2a0a16c42d790c120d25c9aa5fd507297d46d631d86e9236952fe48b9617123223fc48f891b04be5954335816d02e25b62782d5fb1e0a4f94a5f8ad1159e428408e8ed32cd140ce48290329c43388449a565d90ee59727abc7011ead438e7a88f5ca067248481990e307ae246c02095071eea52bc48f96b32c82438c819891f124239ec0f281e327c649c273dc91b2066438ca57891f04ca031449083d7008224a4b5293df25b249e40b88e7b24e6031403b91e301e6538a73dd033295e24a447f96e6ac830744491891910de247c13280c52d4a4b648e4866b21861dec97185412c823a3494a874f1ef6428c73c8e7b0aee5a748ce954522ed484e63494f598fa5922871c90521c6074448f50e3922e438ca7a9213125240cc7ba94af1236241448e8923123221bca83891f2e0a097c9ec85412866104420994e725b2430c7df85770ef64a52a19c91d123e097cb64927911fe3e0293cc91f06d20daca7393c0a9eb3dd4871891724264d9449156e786be5b9a76ad4e723915afe7bf8f80ae374a3448f825f2e364722871d21320663dd449494af1236438cb5f8d350822104c20d8d251a0a34544d08c47124224148858c5b165e2a8c7a98f5b122e541c7aa92211e8e246c48f8bbd235a4b6476a95bb21ae2e3c71b827b1eba19ac0b894a52c8e3dfc5c49205173a3d6499c96592a1a31a490588ff21863b1ca7a950329be316c49190ed1aae49e48378c932a3e12ac7fd94bb18fa592490b943316f65384827926325ba20e4417945f29d15afe48e89052d7d42ce1aa8fd2a867547ca3e8c93171e2e0c5cc94332d8e313c6329709193232bc65f921f244642cc6968d1d28d23cd465d882f249659cc923931d2c16490aa7ac9230a72398c345863d29e950cea1996e5175e4074769971ca1c723fca5790331cbe24a2909c929206652bc47f89052426397a819c9291eea52bc482891f2066438c77c81d1120a247c2098411209a248c43389d924c6246c1328921008248cc8e491251d8e430cad089192c2e4ec42a08f690aee428c40a94ad105a410a77cc905123e07447ba94af125240cc8718ef91232248c433891b120a247c13288ff13b2448c4ec95072be6241448f891b27c24a340618f2ca24724747c096410a820d941b1880d294a430489195052b094f6648f816927b157ceaf989189df3246c482891f03a2241448f8265017248049ef81711e595b5e9e79176a9e312b41f294f0a1c7241448f90e303a2484a871c929206652bc8718905123e07447ba89d912525b5c77c89190afe2414490961710d211dc240891b20665b2c48f88ff295e427cb5189190e4202fca8280c3279e448488d92a70a76526cb7781ff1d96470475e94a52d01427e48d8905123e099480793df02e23cb2871c91d1236241448f81dd2d92241448f90e301863cb2871c905123e099480793df02e23cb2aa7d38f25bd5a062159680adaf24144948921123640cc48f94af2dae0794aa756d7920a52bc819891b123e248449496d7247602e49ef8f2ca6a32aecb0b8aa49df32cbc7aa892909062d045a4892121e2241423b8481123640ccb658bbd123e23fc6638c471eea43b469a94af24423d1c5bd81d1170e484c90296a31eb24e2c77c89191572585c7a88aa526a23d74b238b831dae2e7c87195b72d8e5434627920d213e5914b98891b295e24a44829033123e074447f92132d463be448c848313b2541c7ba95f31252120c48d94af120a40cc48f81d111fe484cb518ef912321c847ba857f188e2ef45978f5524423d1c5bd8b87240a) (ReplayFast.packedGroup 6 0x25495d8dbd11fe24aca1692fd1c1e37d2711c9051b4a368c6ce83c7123e4c8471188ff23d5388e9488e2327de3b1c3c28927107e22fc93f8f3f2b9e24a4468902e9c47247c7578f0b1b4a3674990809307820f0c47f892b0982249c41f9503074653741b892849b9344c46e4912eae875104ba1891d1c464352bb6d2b1055e249482081d1224d58deb1b8920a4af1c0c92b51afa35e2492bb5c60329895ad6b5a8922aed318c478756b5ad6a0b04898570191d223b449b567facfe5c02a2ac91d04fa515288cc9190c0639dc88c5767a97a1c0c89257659e123efabb1c92922d625cc8b34f03996e4d1478157619232417c7618577223146be15791aea62f18e498b5133935e44ca6fbc27f26423ea278ccf19123d384e46088bf1236010449055619246120c027974d2ac1371688d81170c01514648d87030ca64faa92bc91b0ca6549a7d6c78505a65a344915495a92a3eb489b50479c9e39448239256aaa7246406783ed06be247413f955328a202546e28e131bee3b02bafc1730cce247ab80cb4112362cb48849700aaef55dc8dd552384c212bc0e895229bfb07442578dfca8c324a425f9460ab17391c7218e452b155d769309758aeb724a416093aaaeb3245c01e811122ed5d5e85c96c6a03f32f4a075569aad2407c024804b1d820ad475e5755a88241b2ba9cf0b1bf95d461369522a8df0244a37574fa20257627c5c2b11f155d364c9914c9e2724843a28fe9924222fc7f4573dae7a1f047894f8d923e413496c81e51f1945f64278851109645f449051879d7a3e548b8d40522e151964929465230d4ce65c193fd173e4ce27c6c91f04ca3e328bec91704ca45f2b11cee92c45552e2cf954a9e4340ac2a08f20ae972464390859f2e931504a56565b8582378285ccf5323f62d24b908b852172596c80e574787a6534aba2c85907a64dd2b28d651196938a68f88e28a8272e44a09562b92322aec9cb9414ac7f4a44a395287924a1f6c94353bb87b64eea8f9c92523c645fc48b8f0b109e410aa14d4292212246a9e9c91f04c2070c9e94ed7954a245c48c8abb272e59da80ecf5323f62d24b908f5d203a3b5c5bd91f123e658fcb1553b588ce4ed2ba1cda91b5636b486a5741a7fe4442af2d5e51c963afab9fd5151b695cf698587c31e255cee49088c529f15ce648b88570a564682b9bc07722f5433648e81532199419e2959066ac5f58bc19a90a4ae6b3c2c8cd52fb924e4bec83d52aba5564762b99c91704da5cbaae9d5d3230556561959594a8db07245c7543d9ff64852788c56529895aa626896a8a13f0cac198909eadff5bfc78850a5974a2e9c852966904620ceca1e55db902a410a84fd09f2bb543a602790e8ab2b0ae48985029a0524dd2b44c7d111d2204cb0e5731a6923e4c9ea563d95a2186456752d1a5a22482962c92110ae4b1449052fba5f658f26f1d0391bc63b027e2c8570a563f12b40c121024e3b02b6dd40f2db632ea970c7d125c15bbe2b69198a13f08dc1198ec0ad97412c22f558588165a8a946c1d5251956be49484bd2b5d3cb629491cb1cd646c2a66d4cd1a49448e0eb91e2a22701f48bd5609ac12074488950c9a19241a26f1c07d1bc54f269e48ebe9ed324a425e93aca18f0e441c7912ea05324844ee87db1dc240a4863523387020e0c897561f8976587a77cd02b009e446ab8ec91d097e054c85356e5909640a442254a197065284b6356a988ca5aa2b79cf5b22125c82ae6c929097a5732882c919021e441274fc3eb07953a867508e9f2de5491e5d795b6ac231bbcabe9610a11b1b8c8465213aa1a484a78cc59d1e3144d67a99134a5bb01041eb9176abcf276caf3526398fa5912a19d5fb21de59dab4ed677247a5a72b82d0e1188d5a7687795faa26b3d6cb9054f9a9f244d273dc7450f35590648f81e5018e4b62b59d3312db34f94b874ebb85b24a6aa74c9210e8a215c49088bf117244d429290689bf74a446fd5651996e0edcb28570d9d0a3b3cab251979c9e4cbab50d6a1237d376e48f84e104be4b1aa9dd0c32a764b6285bc92318ba43c4b325081abca4202ae0cf7b0d5a434a9b5c2df26d55b06b608ebcae374c7ca9555f3923e097c98f9200a6274c4ca56549d817252727eec34d06e60e848e68fdd07355c6648c8abb2e3151f6a3e8ecd2cd14676308919ca97f213cb3d8e269f9b213cb4652dfaa0a02e496f545186be5142a4cc419082e5262714d62b1c5247ca782c5411cf1526648f94e72b8951461f69450a6eb4caca189010accf3944b3356f185ca5bc49334f3599763cd2965c34f259554e648f827d2a71534e05d94d29ed7543c634559dab3a55927f9c91d0c761b847f954719ede51c2970c81525c146364918f87231a14e47b55631923e05cca8d5033a06624a27b0c4ad1ec140ce48d94af206658c4425937508f6248c3b48905123e57140629498a6eb40cc9ba8916ae332e3c48e8b7b16822cbc5518f531eba5c6448b4f7982de3de27e3c4af069e3f1ab8cd71923de3c12a28c4c128a15266ae2956f293b5414a4e52a18c5a40faab7c91f02e657144b096c4ad1b167cb465727a0e2238ca5952d7aa0a3bcca4ed49d10893d8e0e88fd2ac6358c481952af92420b649575127a0e2238c8934fc39f863d8a97bd4e725ed468e62389212e12592c6388c732346490aaf0c4c12bc1))) (q (q (ReplayFast.packedGroup 6 0x4662b14c1dd27b14ab69569628a73f05fc0c0845b23d55e961d0839b2f4a47349cf8918af4b3fb494f891caf47245c6e291a4a08b3c2c8224feb922e417c7f557a184ee0a0449a579f837a1a8448d579d83860984892579b924a1f4480855cd9252120cae654a791a2520483493209c8f391c48c8721273a21a4a53548f8e9a1ce4a475799909e389a8c9c69d23255e5e5ce8bb2a75747849d58dc91c315e5644a8899126d419e4619066af27379cb675791923e24a449584bd295e3d8a707c7170e4e24da6eac923058212f46ea8e0eac4f22fcb1355638c76558ab32c92318b64384b32578f92560774bbc4f4192321c847a0578daa0a1f44ac14ddf9bbe37ac1ce4e0f882649cc7078db99b7244ba994c8e326515e2e5a98b550d561ac449b578991a253ca9b4d59b26d13f1e8258fc6a8cb24941a784af28c956a649596e72f0612f449291bf109e56a47a75571923a1304ab8578787e624d2bc2c8491e9d525e25e94969fef3fdc4955783925612f47fa503fa56240fa965d2cb12555e067b9892aaeff1dd49cc577da212246ab13ce1326e6589c4905463a8c65162bbdd37308ce573aa63d4c712395dce2e285bd2085589eb139772a27f246c295913eaef324ac25f8ff4ad7f5afc4955257a4ae246abbbd35b0d055dd67b282bb1df9387e103820b20e2387ab43d6871241577e19595deaee74dcc7099172a35f249403f84af235d5dc646588bb2b9d448648c860910ca44828a2d137138e4512bb7d37322e54b5696a89189c1f383c6df8ebca2731e2c3c49138a83315bca0c50d5918a44b285ed0bd08761104a0f561396aa2d4c5d28ba72c261bdc8734e6d9cf244547368ec2a2af4b9c8ab502fabf64fdeb0993f6abbf0ac48a45333a666577a93fd079214641da710d32b2022207c76151e1925211ec20591e0abd757ac48d556f923e137cab74ff7897a3fdaa1cc9190b6621ac73c57399232150483c50cd84fa43327e2cfc512414b0e48b92c30e1215bc4e19738ae77149cb9d5371923614ac9b853f7a1de4fdc48e8ecd28723b02848c84b1c0150369108ef71eaa47ec5a0940d165945c6061803722e137466e88e17212238829b4d34b26d250a271fc905123d4efe0e893beac3f135cb0f4e419c8238fc87a961e9c4338ac7104edd84ce3b726dec8d12b013f9e23382d3276537f603f8dfca5fb24ac78094eca20f0fe48834f258d423c92b2fc921109653e27e4d3ef1f913e26493863511823ab28ccd19925e63c2c8bc55b3ab663e228aacf090afe4552711c91f294a43028d8d28b27d141468028cbaa3430d349ca54a78afe4e22ba3c4dd05c25d1ab2ec7792cb953b649594ed20dd5bc655280dd1545551e16083f50745467e42b852b118a39ea8e5d1cb233e551aaf1c4c52bc55d1e1aa9746ae9324ac20584dd1cbd44ce490913323213bd649482c124a559fe7a9967ea7a34f4477a891a9bef0b046fb4df59cae39549cb9545123142e680d933112394c5e48c859f10d23f82894c40b12514bae815854125d644a2804d4bd0e02403a980d30120113bde77b8b5324423d545978b2d12f62d5280ec9172a12035aba2c3d72e8940a68148924aad355a44914e299c524072796cf2d12355c8e12c97229c93392498b5411a82242e28b8cda122e15d5ea089756ae635cc449250c993be4322b1dd63b125549e64cd9278ad571384b5555ff91a257faacad59512455616ac2892aa5bb4b7448b4dfb881637ea7abcf57123d53c613994f0ae5f5cbc48b50b3a16624aa964d2c912553d8e7b1892a9fa73f4c49556a3ad4624aab73d6e7125552664d19498a93b0314a4e5587920a247aa2fce5728bd3d7e2578f5eac3b587449255358826077ca044ff592563fd48df530786ca079405f9306ad135a2449256118de258428efc1c723bd4dae208936aa23f1f5488f526b8faa49aaae5cd9f2b953c0e7818cb4ade75bcca9a518ba316248a7d8cdad1b5250a2945cdb31b5e50a26fbc4c50731415677181a70d214c8632b9088abd701049365009923e402413e95eaa4ef43f48bc52bba0e22394b1a943ea6af4d5c48192bb05ce0b9493b932105b22484170892307820f1c1e183c90f0a415495d82e10f0a48ac42192bb05c2248c2a08929098a0f241e382e705ca49dc990930105b224841e083c327de37dc228845702fe060c0b993ff2376578c48d8eaf1dc61d3c785928b122e214c29594c51f62180cbb3935b2b0d37de9f7886b0a824c846fb8fa9218637d4ba450559232415404a96f11bee46b4b0094a71e16060c48d94bd01be245c429852b234252a4828891b0f6e4d6c8d88926a0a343e44628926a95752ac4925357a5760b9c172927726420f1c1e18f83125149de95d891f05ce0f1c1e182e508b2240493b52bba576241448f52bba5762484168892311a20b5c16d83c1078e0f0c1e4878526ae23fc495942d09824a444939051218609fc13e89192456150443593ef1c46248c2a086630cd6199495f89170b3e597a711d5ad108639e2828c8d12bd619ac3328fa8abd722e448288c12bd5597e4918df71f5256c4861965f20a14aee95d8905123e388c1e083c707860f243c288ff108620e4495942d0982370497e8fe7125249cc171892324561504ba493ef1beb4a7c40683969b83383c6e08df4a577241448f8e2307820f1c1e183c91232) (ReplayFast.packedGroup 6 0x5d7c48d567590ae59d2acccd251136349abefc4672fbd596e25e965aaacb5594acc892121e2248a742ce8520ea52e2c1cd2632c325912c1bcf532f862cbac1ac0fd225d60ce88490e32dd160065a09800a6d34da4b745831a9ea5924b0cd61918c960be7ca92731de960b68b88ebc9e4f24640258f26b05705cc12f8256b05324849e690dcb04f430c38e8fa8b04b0124194508f92460cb41f39130a1f31f64a5a8ff6ae6f245c13097369f0f24847c390f9211d3d4e7a997212c8e55347ae5089a37e249c9489088b04741c4472906eb0434f9c956581fabf650a4b74581dac0a56fcb63981ba03660229f6d1851b964fb2c0ccf551c7e47ec5968ab9154609b47cf581792322ae49ee9414b02b5c8498c8f50b0275ba498c91eeaa7305a4a9c5811809e1a2ab9dd73b12413be6838961ca45f12f4160922eab83204c95a95c0afd70d3cbf5505383be414a874d0e91df1400649584bd2001603eb2c97d0b01b44049ad57eb897e0724bf553718e124dc2c05cf5d2dd146463a2884b232146364918867231960265c796e8b00f430c9895805923a2e4480d8b99248d3d467a897212c8e5534871580391de41a4a3958019c7e2d24b2397c3165e438aaf3d5e7124944d648d8b2d221244d2b21cf5b2dd6442459755e78e8a23bcaf39642af8347fcbe056f3a3ee5b0490297fb2de55ffe8fb96c1240a4ff4b7957fdadce24a2776ce3f1dd9592663f96489dcb31fc772564598fe5912905cc7d1dc9543ea87920a9c93543c635550daa1a482a714d50d18d556de5d895b6ad8f2ec4b634ef79dee2e1a720cef717113d1e77b8f46a44348845c356c1a4422e228fbd2211e8d4f469e891f6a3df4f448f74f5ba7a22e127a9cf531eb547ee7a991fa9ea33d447ad576d9c0e3824bb6510ba2165b02a47d48f1d7d5ed62cf97b4af7f5efc48f5157ad16455a9e0d3c1123d38ee71d8e409c4338844925411a82238a2796cf2d122d4b5ea7392d6ad2b5a54492506ba0d624a2951c59f25455f6e17097da9edb247404a8f6ca9a70b44a694f9f9f3e247a7b9cf73125558a6b14891ea20f0a24883517185aa45c2726ce4d1c91405e80b8918a04340844904f8fa1863c2407d911c9f333e64495540d8a6a4b5275dc4dd1d7552c649188d129615f0690297c0ade75964ada57c1af8256d2be2c8d1210538fe7a891faa52f501494b579daf3a38fabcbc91d1722406cbcb579d920a5e72bfdc91d171e43bcbcb579daf3a3d549108bbd1eb25fecbe296f31ea22ae448393d2af3b2414bce57fb9e8e2e24902579daf3a47ec9108f47165a09945978bbd1eb25f149028b892f86070c48393d8af3b5e747a88ab92ff62414a068f8eaff723fc4954f8f977a3d6405c97c504fe3e3abcecf51157202e4596816916823bdc4828bbd1eb25f1413f89072f393c6648f871b1e315f165c7891d1e8e480c90290ef16f62e1a7dac91f04be3ed2b8ac4b52e2950ce8f89432a8272b4430d8aceac0f245c8679607234950fe03f84af03aa50faa19d43328255d46ba8826d028a3b047bb97c4aa5b492ca9657f991c6249abfbc7d923a53b7e2618edea20b246405c827f22095fd638391b2afe74ffca44569591de5a52957d2b10e8a4aba835c4bd20d55fc680d95faa0a33254492924b20a146364918769231950de5a98b551f621abcb5650b7a16e50dcb845521a5b64dd2b60cf232d8152d6a5a952112555fbea8285a91f515fb6495835f29b9455e75f862922ad5fae2579243a95e102c254574189be5d02b25d7092c96586492154d387ae534abf4c3fd09023b7a8d7d1af12495f9eafd97e59f62566cb6757e3923216bc2bc93129b8f246c12f816d0286371a7a0c91910d23d028c3cebd0072461abc2c85f2f095f8647294eca00f21ac80357df85b2137422f57dd8816137ca4b5639ac7224627b4cee329f753ec7b4549783a2525abedc4e52855506648b86070e0a5062a6cd58113925362adecad1159e530ca5495bcafb3541c81587a71e3d5f5e377822712395f5665a881d196d525e1a79496afa7246c4608f0eafa33174491920b241e55cca8657cfa68a5a0c83657cd83e24ab2be5d3ef27e5414e48e84bf20a546be1ef91aeaf930444024810caf8f24ac48f81d12b424f04bdc89289e3f248c1f58f1eaf8b00ec07653bfa77e247a8f1d31f23c53e7e0b48f9eaaf3043cabc4f8b8cd21e0c9cc52a38e42150443592a2a4574fbc15c93f3a7e648aa751c9230ef63a8a6d6cdad1f155f0e5a091092f595f0699c96589bb3376483d5021917e1cec8104e959d2a3a3c34853c184be4f02bdfd4052b613e6683789a31f315ef613d93c4af7711d423c89349f5b0b647d6567facfe47ba87cc52121f1589648e808d2c4a454a6efc91d011a377c8a951cb909e472a6dcc92b2f72104c6dc57b99b4e368449584111ee136e67f68ebd10d636fe6df8db89b933724760520d9cb23954b36528d88264a32905d20b241a58646345421a8422462bdbc1d12b0d51b65d9946d17393d767a98f5caf6b248c2a0872110d61dec9519294af6724947709642af633b848195597ab2e5b1abd7c1d1123d3a8e491922b11a23a8ca5857ad96925c82bd5d65903a22eea8a2d145124d3c4648b884f0b4a3c42b5ed6bd12395ea62cf8aa4a10f1e0c8434f7389ba3dcabd3c7171f9d4666492901110a2)) (q (ReplayFast.packedGroup 6 0x602e48d8b2d2212602a730ce611d85535e5bd9309240632d465b93451952209cb8794d71931622ec458c98a9af612485b54d991a2195ca6c576192323b0cbb085772a12535c7df58958c12181cbca50a18aca5b5286cd0d9123d468e55d891916f65c248d1986130ca5b3a6f3cabb12322a8c48b9309240632a464c90b71bce50ca8d8cc4718b6248c5a091b0aa87247c13f81c32a853f164908745118a3f12bb5c9052ed556f692395b726625c3cb7451a398b6311cc1b8b83173256fc6278c6512462d04b8491a32b7a505283ac91d20362e445bd8aa3122e6124afd931d23de41d472b90a0ac0b2deca1b93d52dd242e4afd576b91fe24a448f892b03a22494257834f295e53b289fd3212782246a8d8d0a9263a46c2aa1d2011fc63bccaa1815103ce08726efc91b22122cb45a08aa3122e595c6ef90a1188e18c434c88c5227d5aceb59976b2c0a4ebc9e8565798b6248cb2b90a8ac67248cb198918b12734549135119922e24642a0859f10d64462c48d7b51575623eb6795fa9dff247c12f8efeaed76104b5951199232245c88c976aadc33fe480f93452dc24922bc9cb7b2bf65e4ca1956b3971e2e6448e95bf2d666072c1bd1fb306d3b7e1f784db1dbd431686288ff125562369979308b11742dcb3255b1923e0764ad85889ad5a4852c43d5cd1ee16216b018e3ba42e3fe490e8d09244e34646978e3ab1073a1ca12587d9a6a61f29e4c721262537c6435859f26f554fe434953e9db36184b719214adb76184b6d543b9a4e4852a67d175299e50ea862c8ff120a247ca5790c512525ee476c8365280a12f4a9595cb1be207f48e04ed9a18a24a4a5797b9097a241448f8def209a4f8290dc7d124353bc67788ed921bd431648281d1123d4c6698c8f52a01b3fdc80690b19a6a42c2a80d501218a4f229dec92710ee4ef2799cf33201961fe6829340a01b4034c3f4e4d9c9a3b0ac40d729024e51ea9e4d38f279141fe1eb93e30795527e7b58c4f2c32319490e970924464974a4f5271a7c649c2c1cd2633072438483f5319a6325eb271dd1f91c7561fe87f8fc2a5eb32a4c3291589ddb3d4498c8eeca42b4854984921d25e961f68fc8d2d1c7738ec7e1549fa3f253dca4f8fc29c7742c487f549fa93e43fa723cd091c8d489662d8923241e5c14a8656479692591a927d24f1a554c0e9818d1ea8d351a49124e47a8d2347a902ccaf198148666569218a40732b46604f479e8e480a8ffd1ff240547de8fb92049c8b3d1c90251f99aae47e2806cd57201943fe6ab90feae2f367cb8b4def9bde24aaa38cd9d28e15bfeb7f892aab83203cae05875b0ea249aba6c86b2e9939ee3b98e7aabfb57f448c50aba1562492b3ad6751249390e7218e451c8d38f671e8e3aae43241448f5539aa72247a829d05312394f467ad93d0a2e336748b85853b0a65eaa7adcf531eb5419e833891a9ddb3bb4b90587ba5b64a02c3ccffb242d4fa6222889d21764fa2c3bd3bb07ae5ceab32c921188a5992c3ac743113a44b2c39c8b32a41514ea66959928a651eac38d47b023e54729b1cfa12a693c6ea6695991e364d8a909cc451242248c62d90e124254da69b495faaccb313cb32514b9a4a349c9a484471b695f564908927250e24943a288ef109622fc83492a12a41582e5c7960aaafb2a94b4e559baf2a417a9a5d34b2b3655f2905cb2d1eb94976652925cab4b0fac16895a4a4bb49749058cacac33329490c9215195a40146499830a417482cb0c8ee4a0e741ccbea914ab0df5334acc8936b0db104cb0d5707ae0e4902c35c2652891379e5688acf1bce1884b71514ba56a542abd5cc5b12463dacbd55097a12e452ab5dcb991eb6617cb75515fa2be5aea85bcc5118ca42dab2bd7052cad5c1ec3198672e0d61a65d397d71749619e6d98db11d0961967278e512ac9618e72b8e592ac961866d48dab1d094ee6a1996deaf5753d4b829830a3234644490557daafa50a2a36d6c128da5eaa9b1cd251a4e53349ea889b26c54bd6a7b8d5725e939ee45f884b1cf55d364918fed2e9a4ee2c2fd28b1b6961765528f5d2dd25fc2befc47d08165f7ac2dd29110ea3fd2befc16b2fbd4d9e9b392729bdf37bcae55859832254d2b02d6053081615eb258c98b02b2d24c0a58439722610c48e4fc189c23f02c2ad80521de491ac02d6eb30094fdeb848ee4a7d34fa49fb58539ed64f0ac18cc4f3061610eb759842b0a35bacb0258319c9260c2c27d0f124254a8649388ef0fb63b8483492a0a37b24ac25e840b2379558649182c107ea5582c26c9051779612e49484bd24e645aa8d8d1ef2bf6311c49091ed236242a2afec71d28415b5675596d51d854fde9fb95fcb09324745c8901b2c15611e7108fcaa78753d49e19648b08b406ca5058439732610680d95bea81f2decc0e552daa5a503ac1fc4b9096624d2b1bd0b72c6d444e48b810f222545ee8768ca5195142ae03f90aaa19f245c867917b2c0e43f4a7c583daff62dec99c4e29989e38a2c08d02b3021435686a8926b0770e644cc839e9bbf3d74b7495fb18b6248c8f695bd2151554e48e81dd1232554c13f83ed1bbd42d662890b4a0a31f743ec91beaa5b54b48285167925245b44d09166a48712cc2559242abbf577c49054b9838e476a83ad1ef2dd2530cb8757e1a0e25f827cec91f1f3a25e4892575f9dd2) (q (ReplayFast.packedGroup 6 0x3e7c48f577592465dd4760581d96f62cb47a98b8312364f447a595bf27ca2decc0e95bf269742e49a5563796f65c24b1b986728526122b46cca5188a248462e8923242a32d465b93452a2a209cace95bf293d554e654986122b13e7e12f8f9ea47f48fc48f51559f2a4552793c0cb1e4d4aa691091f6a97f40ac34a5807a6b61a3a6e7cdcf22b545560258fa6b04f15dc7f04effb01657eab85d70b2249400613193cca1532dec8f6986730c23a14b3490a8b0172d04c05589b9546626c48b50a9a98642a2c0bcaa3302e245aa54c36327815c2e13d93ccb03f5294b625515a00a5454492568396f64d14b419515303d3f567ea8fff296a3f3449251cba396245aa8ad8692a2a512abb5c8ff125652bc48288ff2ed6248c48b89272e1652a448c9365123a167c80089292c2e24ac48f81d1097e102c8e08f831232150493e836b06d23bfc9ff88d11236402cc1381eb262645547d95001922e24644919365123a24ac48f961727e624a425f927d122e24642cf892b123e0744800880d300e4b628aacee322a952a6a5488ff1256248c493970b297e24a4482956f1236247cbb5891729b2219c3e8884f1256102c48d81d11fee5f74bdc97272b520d94b39950527fe3edcb4d4f93ad363e4c76154bf920a23fca54976b2e16248c48b877b109e52fcba48928a97f247449594bf08b64aa2a54d70b124e241447f976b2952248c49488d11256247c0e889172aa612f4bdc825f2d1a3d8c900866b02da05c4a528ef31ede4bf4b209471251e41c48618f0b109e219c3e8877b2b9e5dc4b27960d25c622f447e90d3100a46d4b3954a9ae16249c48288ff1256247cbb58923122e2474b46955392560744800568da1b2219cc42570b924e241447f892b123e0744bb58923122e5c2cb4690012aa652a448c555392465dac47f892b120a247c0e889272aa65a348008c5b154647ec5bd9221306e4ce45de965917062d045968f5d12364424c0e8f6b2f824894c1c89171f8a331cb858d05194a2344a6c86572f6a2aec49484bd2f723fdc20597dd06ca52cc64993ff2f56550c90092191bce2e3ca5e81eb243a53dcb74969b174a5e4c99790b7193232a47fc8d092606624c68a8d191a5e3ccc694924f1a4a349c926889d1bbe4922800c9171236520449588d10ef64c844949291097a4004909568d91fe24ac482968d122e5c2cab789192953248c46888b72f695a36bb589172aa6213cb85892311a21decb4689232aa61dec4688905123e097c663970b122e23fc4938d05194a2a8c8fd8b7b244260dc5de97c126725964912892b03a2316c5c18b41240219ac0b681712f6a3dbcb5b928f2642420c5978921188e3d74af494a93072313cb0c8c65243a24a425e97b929da3d8ca5295f7095a324cb208b8f2e320a2413d91a32976497464c91ed29ee32a4924901f1a124c0cc4993d720195a3648c95a32f6a5a343348ee0aaa723fc493955311fe24ac482891f03a2454ca4c97fca2a7248c468970b120a23fc495891722a6241449388ff12560d7c947892311a21dec48f81d12ed60fb406795bb25b219ac0b6817121860a2413d95cf21064dcc41c883f12424b8ca6f8929097a397cbdc92c924e6442c04896f723e6473ca4284251f9249647a1882726fe06e48b1515392325ed4494866b1bb6397aaa9c91b2aa65d24494555392560d7c491928f118257fab85c8ff120a247c495891d09823d8cb85891b122e248cbb589272aa6520442781d111a21dec90992a9081624a2aa1c0952a854aa6495891d0982247c0e894b323a64aa4b46836306ca24649ff809504fe48040f59152a427246c32b8917109e4c84844929120d221e43ee97270aca3c44a2b90411d563a1c442935b2fa55c2ebb589172aa6213c48e88ff1256241448f81d112461decb8592132ade05ccae284170832432c48c967b25ae21ac86185410fae1f6c9bc5213922e248c47f8905123a554cbb5884f0ef65c2c9488cc7123e24ac2608f631926316c55191fb16f64884c1b9339177a59645c18b911732406cadf8f6b2f824894c1c89271a0a074469a921316822a8c49389232aa61dec468891711fe241448e976b109e5c2c9489321165e3d746528c5b23f62dec910983726722ef4b2c8b8317222e6480d95bf1ed65f049129839123e24ac2608f6319265eac90c8d05198e48740e894d729ee24a4bdc84132bee599448c8ab909364f747e6886b0b3e41d447d88fd0fae1f6c85b8f3f312e5dc484196331a1246c438b93032492437cc49924d201a494469752139242484cbe296531a2619ac33197b908263ed477092d6a6f339e49bc570b923e097c49581d123a64aa4b46836306ca5c2c48c555391fe241448f892b123a249caa9891b1246074446897812522230432b95cf2e9224a2aa9c92312562474260891f06be554c2a081d111a25fb4bc089292f72104c6ed94e70cd6529496c80932972430cbe658858fa2213cb0b8f4f123254148b25665909e24ac48f81d11faa57dc3ee968d1231484e9098c4518b657a4652892312424384b328c4f293e497464c8d251a4e4d24a7b8ca92176512cc42589db0ce618cb6651f5a85247d2c4dc91915724f74b3f581ba48e606cadb5899a1be41cc466868ea9532aec48c981d2d662b4456794c329525c3ac4bcca5193232a47fc901f268a5a0c92494292cad) (ReplayFast.packedGroup 6 0x124c088ec10d224bec8618ed30ce25fbc8e554059fee42227f1c905123e0a14b4c81d1125212f4a5788ff2f723f8c1b294052caa3ea40658ef324e6572c0fa94b29fc75ee448f828529da37bc77991c91fc607dca3a9404a4f749eca84890511fe246c48f825f2d32074449494af2caa5ee40b494a5245e5daa7cfc40b27695426b4c94af24f6249c48d89252d3224a448b8905123e54240e888ff1f3e3ed43e897b92ed605b40b894a51ede47ce048987b102e47ca93dd699295e49ea87bc92511de1f5c87b527b92525a6425e891b21b249ec0e8825f120a48040b681711ede23fc7f294ed24e607fca3a527b922e247c35d87010b5249eaa22c925109e57649d39444a84f0254491942707ea37ac6fb50d9ad3252bc86c891d120a247c13f8929012a5554b4c81dd097e5af47b692a9122e531ca13877b11fe5ee4b0081ed03d64334bf6906f1faa3c9c7b754279246509c91783f51eca45547b750d9ad3252bc86c51adaa3a393cb9850d9920a5a64494891d097e247c0ee8927124a09fc48b90d9124655ac8d696170fa2213ca20891b2c8210442098ef32ece4facb4d96732a8e4a92b20d1ad1252247447f89252d3212fc482891f21b2245cb0b89231fca551e1c39546a88323fc48b8925235a213c3e8891d2d32241448f81dd21b2248cab58929097e510495494c71eca249c13f92d92c826214b62923b294a49cc7f6816d059e47047f297551f4e55a48388e071da6555a8d6c91d2d32241448f81dd21b255ac493827f125212fc49292a9122e46b4067974312363b4c3e8884f2ece4fac7c950d9924e245c492891d120a5a6448f81dd21b2246c460827f2a124494a5e8fb91dd259749f5969b1ef6404c48b8929124a24744829699123e077486c892704fe542489294bd2d36246c7dc8ee927d612fc47f884f0fa259cc83897eca0271f44427877b20865e642dc972b20263ebaaabd45f2a0e40cc81580f926b641548535509819e54243bd9798a1b34364aab4f1d8e12213c78e5547923a09fc25f80952a8e3c9c8c355578ef6555cbcc543b910650ea8c3d5551edd5a6647f892a9e3b24942b78f1d2d323df2757ceaf168156c648f94a52b62461a811d85330623174be28c46a837246c384941aa08f14d4823582585825c4c7b298251d815efe29192c0b01b1a6c34f980ca7d33494693934927d13bb67769836abc70b041f595e2a76b0b4c9da50cd923a5dac0e190cc9fd7245c6928d2726924f5444e8fea9d5f472448f84c502a609f475797be9fd714a47f5541b8cc2506a79cd603265e4c12aa1d3451ff14bb62ba92ec9e4f3c9c48c5193a0e6437c3898692a00b32948029308a5534aa447f892b03a2241448f51ef9546245c48c8ab927ba47ba954d2a911fe24aab3ed4bd1236403cbb38ee921864504b33967ca08f18148239192b13b47ec7a996c11eb65854b2c983129ea6274bab559797222a8c55c8f5b2b2d505e7ad8b98acef3d347bd5557923e54242cf9556a8035004a7752ed8ad2180c97652a991fe4aa2c3dc4bd0122551a967d2cf30f560e6afd961324814aa649492a9295e60e2954c9d9122e4aa4b3b4fc5a5862cba9c9d39329dd5d867278e572ec14aa64908853124e2494bea85251e25565e5cc9596a78b5e849e28934a6e34dc448d4fbb922e158c7dd5873a4e65de2b3bd4af2ced3b6680291d0a74f4e9c492533fafae4cfab3ac9250fb259d2b3bc9052ced527ea4f986519262494652949f30623b62b3bc91f2cee61cc95488ff12524b2448b8921124a215c493874504be05b493c94ed20e222fc9478773107e5482c39c8ff255259dc4948ddb1cbd4aa648b9677124223fc494983919262a8c8fd8b7b255231145de8f592442249c3b98925258a2cbc7a993392cb254347fd88bf0e8a61cc69a8cc7097a34147e289191572505c9ee859f243646d49e898312a864a4479c934925b641c4a7690231a2a5a3279cc917124e59dc490885311fe24a4c1c891f177a2a8c8fd8b7b24421dcc49292c5165e3d4c99c9659188a324c7e28ab912324f74a0b91b53062313c2cf921b194a3414bdc92a91eb254347fd92d330e634d4663932f261253dc79c94a50cd63b1ca748d1511a24854b018c5d2d5a38ec63295529e73331c5de8aa323f62dec9108917124e24843b9967710a623fc4949839124a4b145978f53267259646228c931f8a2ae448c93dd282e46d4c18859f24363294969932f261253dc6278d0525523d64a868ffb30e634d4b6290c31a2a4854b018d251a4e4f54b568e3b113a3b3cc308ca919323ce4b848df12745550e49088bf124a1d1484d877310a65c9c8289521245a4a127e2c92911fe5ee425e891f1242249c45f89172cee214cc1c89250e8a426c3b9825f240205a4a52976b1d8e48bc1b290690fa2540ca905839895e0d3ca76587392421dcc48b8853124e22fc48f88ff1252102c96589250e8a43e4b939872a36b2cbc7ad8b7b2d654b3648c8869259959dea5789271242246c48b852b2cee249442b8f12acef24a447f84af069e53b29a5d3e526955f9e5bd8b2d171e47bc48e891b2fce59dab1bd4bd0e064802c0bcaa31572605cc094f39923a406c5c88b7b1e9647bc79c96369d5f3abc04981e904395a5eb4b891eacd7167438d966aa51324742629288a00309648004efd92460af41678efc9f3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x537c0e88ddb247e3ed4ab0964d2d46430c14394e7279a43a477e587f9c22489c8fc987f1f8561ee48b8e4d1232167cb4c95cd12520b0424192a91ee261ecad452a38e8620849795093a95e5a62b6ccf4b27a2606cb6c9246a37b580c90c587fa1fe61fc858537b920a247a9dcd3b922b1590e5bd9643303961ee026974c9e333c64c3d89292d324dec257834f23793c66a579698b0f72494494969926f6102c4918e4d1232245cc3d89292e924deac3dc86b0b3e213cc3d8f4f296a12f47f2587bad32137cc3d537b922e393448c9699125212f49bd8f19212652bc7b15093924e245c9bd89250ade393448c969911de424c4928e4d1232245c9bd8f192d3207444828929124612f42a088d10e424aa412f92a31c9a246448b937b1e325a640e88929124612f446893b1125637bc48f53b186be13848df8ddb0cd65ed2951c86b0b3e4edc951877b109e43dc42293b1294e52bca778f3f296a05a4947906f2a265dec0fe910ca127246ca0d86570c6a230438494af21264ef4a77968b1fb2423436887dd251e37629bdd37b12525a6425e8905123e52bc7b1537b924e5dac4949699122e39344919365097a246439092a9124a4dec49289171c9a249c494969912460d7c74e96992ed624a448292c69d3b246c4608e9d1236230432b892306be24642a088d10e421674b35925728a21c0c7618fc12c124a3ca76907110d6421274ec91f09c24a3caff537b920a21ac2cf987b1d461decba597e327e6213c422962127f24dec0e894a7295e52c478493ef1d3a3cc4a5a86090c0e23ec47e950329da5adc48d928f247e0e6c1cb8f3f0eaa5e5495c84ad035206b413c82871c365dc491a9167126a38ac3e652c7923e13840b481d104be4b1cb735615a4464c248fc94f71f86580c90c90feaa8732a490294f72c06624c8fc8fc321fe4864858951d2a864d028fed411286631448fe50478a52411a76fc48105023b7ab8bcda702da5c5a98cd1fb263260dac0ad8011c7e6052858cd2f2161486669690b09c93314472451f99a6a47e2931d26324315916b2292189ff73fec90c5217ac8a485a7adcf5b2c295baeb759614ac97592c7725657ac96326a93bd277122d52fe86181ab297d49169229656ac87590cb59536788264d9a883d107123d61cec39892aa36b46d448d547189ae51c271ace35123d3e7e26f8f9eaa771c64a9d5817b02e626aab5c6652ad54f269e48918aa7f54fc48c5813b02659fab35d66b1231590e77696429dab0724482891f295e097c9ec4def83a2138425e835f2f7237bc83781f91da94b9e9039224a71b5964be09224aac31dec48c859f2f3252bc0b48ddb2dcd61ee482891e9c9b23fc7265471851238f2bc1c34f2f0653b4209927328e20dc4c3d4e4dad323934ab0938d125212f47b1527b897a0d3ca024e4d920a247a9c6d4af2d3138d612d8e34a91b523449287d1109e246c384856f11de506c46096712a3e41a4a2f968b1d7e4e3472657bfaf7e245ab38c92511de59c2ab0c9272ac249ec49492a912460b04b4c92e72522102c48289d9123e07448f982d520ca48eca83970aa3e7104c9398f6f23e54b9eab092e724f624a49549699097a249448b948103a2213c828890511fe2764b93945f2a3e55ac8e08fe52f7212b41b28ef3220e3b2448d935b2fa618c4b3993eb2c6e4ffc6f9937d264221dc442972b25e61ffcad455f3897a3f94bdc8365294a2414af95561924e24a4b4c927b124648bc95482c12ac24a44208840b082649cc7ca9065120a2764a83891f220e5c2aab0c9292d3249ec491922f25ce2a8c8fd92a92ac260dcb608b41097a436449289172902074448288ff11f623f44ec90512e4e5ee45de956b2382341488384ad12362cb48848f5d2dd65854b2c8ef32b2a503ca0d8fbaab2b3b24649927b154647ec49492a92ac260dcb608b41165a3d7448d91092dd658548fb92072fa23fec49188c12dce331c49297272d3212f48288917109e329416083f518ba3454c29959505a6264c69a95772a0e11dc240932128765c4c800949f242a311cb28852b233e45043e4932ea87732dca1d92f2aaef246c49496e7198e248c16083f5097a34548359577229a37cc02496372d0a4facc445595a4f6248c49495952a0e11dc240847b24f631746499853194a249468a89171a6a4c84be78ed11b5636bcb94949f242a311cb28932f0f92467abe7cca524f6248c49482c107ea5a6425e8d152552245cbe792151a4a349c222888320da5c4c9795595922e2494427927b12524aa449182c107ea5a6425e9577225e5654c12902b28ae169ca3f570ba642246a800cd272a3a220c9954ef3ad465ee449182c107ea3e54b1d8ef3009641947d3848120025c2a883c25f294a5952a40c905123d47ce49287d1018e47ca973d4af2d313eee48b8925109e246c2b787090c6a43dcb4586d10dc23a2429493eb1f764b9a93dd27b124d3f8e32b863129261a64a9d97d2a4f7245cb4c892524f6241448f94af1fc6195c46890d929b223040e88929255212f43bd948111fe5ee4a0287dd06ca441c48b8925109e195c48f81d1252221e4834972728ae15947888e871d5641049ad8ec3110a524cbe990c3303d441eaff840b2ade4ffcac294b32c6e5954b4d825903f207ac0fb976b07ea47847b4847b2b5e0b4c883845f2002417480c95f92056) (ReplayFast.packedGroup 6 0x47ec9ee8ab91dda5b042bc85ef210e41a446095cf2a0e24145de97c12d224ce4b2c97d1255224a4160974d18ba0d94b2681d12f72331c8848ca5192643c468a92731b7201346dd93c116824d847db8b2d1e5a6074997943321415efeb938fcaa14350f4c3f4fcb922e23ec4928f19212637847268919109e545c32b89292d3212f4390987b26fa4d8477186950d3a4d6c7e587431c41549678c90931c9a24643908de121d2195c49289172fb2213cb4c97730fba3d3cb2681d12a4a195c78c90931bc2393448c8721124a245c948987b2e4e428429d85e51e2241a2850c925109e2464843911d26c241a430290a0aa4b549487b97beaa4b2a8c8fd89171c9a24649ee8ab91dda5b045bd93391e32424c3908de121d2195c49297d9109e5a64bb987dd1e9e21b47f6969106ca24a4160964d03a25ee46828cc72a2e23046528c931a2a4aa4bb895cf2a0e2414ba68bbd20565964be09525223a5f4430288fb27aa437ca1e921d244647e47e190ff2432580ca7b930920466074b2193c1282a3754c3d8b40af7f4edcbdf9156aee7249448b8f192126378487496991c9a24a425e82c112321c8432b97d92c9a074442788c1251e53b4bb895cf20e2233cbb98f0927ea3d3c83d853b0bc23b84a62862b2a3141ee47d88c11232421ca128ee1270a18ac756907b11324182bb9c91711f6195c46095cf119e541cbb889251c9a246442795170e424aa4bb988fb0cae2304ae788cf2ee220cc48c8fe11f7e4e1429d8ee10c563ab483d889920bd5dce7a7886327365d3481590872a4a447449b8825232a4bccbb994570b7e1d0c3159776afb3230449482c12d3212f472692a9122e0b441af83eb251e0e5cae78f092fb220e47df4de19c9a24642cf8916a1d343a448b8925109e5a646f087dd1e9e3fb472689192d220d941b189291e320b04b26891b21264aa40e8968329c223bc87b8905276e3ca475f93c11eea3b146ea974d1ede4074c3d8dc7215e3caab41c9292126245cb4c8e4d124a3c6416090e92c9a341448d825f03a2213c48c8de10fba5a4462e8f4f1fda331c55191fb27ba2ae477696c1165e3d6c7a58ca519264aa487891f71a2a2decb418f090aea60ecb6c92072fa224145de91b530a63fec90e9543268a4564984934d29ee311cb01922723f23f0c87f92192a3a53241dc8ef8ad072a8c59789171c9a24649ee8ab916f6424cb4c89251e3243a4b268d051236097c4278de10fba5a4462e8f4f10c621b41b18365294a331c8fd8eed2d823d6c7a58ca519264aa48788d15120a2ef4b629659236a5f04be898531ff6487447d9683154647ec48b8e4d12324f7455c8eed2d823d6cb2c886310da249442789291e320b0465287211926424c95490f11a2a395472793310ad64e0c9979043205661fc411974d2bf65e2ca5191f0ad074d1498494f72c06489c8fc8fc321fe48649ea986f0a6a54929a2cb2f1e962ef48da8ca523f63bb4b608f5b2cb2614caa191592dbe2dec48d93452d065c3c5c796291681378648b96991c9a249449484bd1e320b04b26884f165e24643909093251e3f940e88d0529da41c46f090ef29c215bc87b8905276e07fc75f939d28023cfc5de8ec50a761474623977124e64e0cbd293891e124fd48bf9425283223ec47e86090b864e1498588252bb21d0c76186332f2a1b443698edaa7132a8c8fd89171c9a24649ee8ab91dda5b047ad965923ee4824a8687210a764e0c28e93d512525a6425e8ca51926249484992a91e3243c468a974b2712549462e886d27ea024caf48b8f11f653d4931941721be5bd26f0d0931252245cb4c8e4d124a12f478c90e92c9a0744a7690711a0a4a3c4278cc7154647ec48c93dd15723bb4b608b2f1eb63d2c48d8ca50e42324c95490f123ee34545bd8de11e1215e42ba93f52db24fe47a7920727aa1f5c79f8f392ee22a8c8fd89171c9a24649ee8ab91dda5b045978f5b23ee481c6638f4b194a345448296212f8a2ef43038c4711f623f48da90df2a1a408cb0a4f3998ba5f444828bbd236a408c7fd921d2a86488c8ac91f9269a3f0c62390ff117e1d1490c92db1e7137865518b2f122e393448c93dd15722dec84989292d32249425e8f19058243a4b2681d11a0a246c12f8fe5109e331c8fd8eed2d823d6c7a58ca519264aa48788d152e9631746f0969921264a3c41990e9124a1f6c3eb8f3f2ee2393448b974b18ba2dec8498d05198e2a8c8fd891927ba2ae477696c1165e3d6c7a5891b194a1c8464991f71a2a4fe47f0937727aa181cb6c92072fa224145de91b530a63fec90e922323f23f0c87f921911f64c126f0cf4f1fda4e6c6f08905177a59648da97c12fa2614c7fd921d2dba5c3c5a084831baa4722a22c9251d861d0ca225615a87a5852b6ed6dd12495c3e8fd8eed2d822cbc7ad965930a6246cb8793b92a854c1647e960321be4c12b0ad21d2c295936482891ea1d324a4b4c84bd1e320b041af83eb072e3c2495482d1122e393448c8721124a424c72f8413082243a4a738e9f2e9620fcb26902b10723efa874c905123d593678f8fa705e63dd2b7ad5e929ea4c2490f922323f23f0c87f92192c063cd4654890522b22ef4b7a587da44e61f2c3fce4929ea4c24a7b8eeb2dbe45646548ff930fd558648b8e4d12324dec0b4859f2c2e15fc78c89290906424cb4c92a9251a)) (q (ReplayFast.packedGroup 6 0x57fc96a9699124e0d7c94788c121d224740e48929097e4aa449182d107d6573cbec9507218640f4b5a51ef92525a64874891d097e3f4c64989251a0a249c48d88c11c9a246448b859f23de57fc43592912b5147be48d89171c9a24642cf884f2a2e331c55191fb27ba2ae477696c121d24ff48fb8b9116f64b9448e901b248e481c59691ef2bde543c7a59109124e4b546528d152552248c62e90f11ed6614c931921d2a8624148ac8bbd30925b7a96ad2d5124d3f168748b91123a245c726891927ba2ae4551934d2dbe311c7e29838a5ab4b54874891d1c9a2464b4c8929122e522c2a0886f223223fc85989252cba592c3328f3f123e15ec0ee84e12d7e3efab25d48b21662494b2e964b11de245c2b788d11c9a246443785412c363d5c48b96991c9a2464b25948b295e43a448e81c9216624942b788ff223221bc2a092d512525afc7df884f100e44f27abc91f1eae1c742ce8fbd24d61b04aee904f234e3cf4404880123295afe48e89192186549c06980d524e63e04b5f839320a5586e7268919122e522c2a0886f255224a4b4c90e925aa446447f964b2166579cb0d8fbf0af63c2448e89252cba15bca0d8e4d1232245ca45854110de4aa4494969921d24b5488c88ff2c9642ccaf3961b1f7e3c2449288ef0ade2344b8e8e8d2c1a3784b33541b923e3d5c2ce86c12bba413c79e835f268644f64059042ac1b24947bd960cac37430c38e961aa16723fc96a90e92d3224a4a57891d039212fc8595527a1861c7496c571d923a077413e971caec33954bb05119a9164b5488c92d52d32245c726964b2916549c270913caa4f246c32b87091182549ca0d88d11232247c7ab90e50d821b0caee904f20d23a8494e513d922e5a64874891d1c9a592c89e8928ac2747ec77696c127fa2e447a59417300a584c923561b923e138448e81dd05a212fc96c80d301aa49ccb5f8f8102a205b4b0d9409077a453ca018f65032a064c8a3548b920a24a4b4c90e9123a4b5449188ff122e592ca459721124a1f44477884f1e52517c2b78eab2af612fc0ee977926d6138496c90c312525a64874891d097e0774bbc84e1122e5834726891910d24aa41af942d2c9e4d0c7df8093205652949b3577989c20f1406a80d324e646faabdc91b1182195cabd548bad3223fc874891d2e42077496a892909c2248c954948b2ef2104caea533d922e1c2499e52d59c9a246448b9617124a23fc4829790a27b246c31a86570e12230489e869f11f65a6c48c972103ba21a42cf84bf30b6573c46786890d0e4b54830938511d63e22b25c9052d3252bc48b8e4d123243a448e88ff2d32249c494964b1fd6150446895391fd65a64874891d039223fc49484bf2c9642cc88c8926aa73247c12f9539039212fc85989251232167c93e884f0fa24b647da90c30cd605b4b338e8d24f24a94b3951199236195c460892521d2247472689191252245c42787d10ef657fc88c94a72522159478891c51d561814b824febad3243a448e81c911fe24a425f964b216624948768c931a0a2a8c8fd89171c9a24649ee8ab91dda5b049fe91f717222dec972901b248e481c5de95bf2a1e249c68a92a912463174878985330f23faca9c967f2bf65b7c8ac91d1243e247c12f81c9097e42cc49290ed1926341448c859f24fa213c3e892d91f6a430c0b681712cce49e4b5f9731254a4a44911967323f24c9c7e1921121fe492c8de4feb9546245c726891927ba2ae477690e917222dec972891d20362ef4adf9699039223fc49484bf2c9642cc6498c5d2552248c878891b165a44247a598492dbe456455191fb122e393448c93dd15723bb4b6090e927fa47dc5c88b7b25ca247480d9247240e2ef4adf950f2d32072447f8929097e592c859892521da324cc2998791a0a474490f891b2212249c4608b2d123e34542cf927d109e545c7f5922323f23f0c87f92192c063cd492592452f723aba7f5c91910d2245c2cf891b1a4a349c7f5889d135a59f2b25c8ff122e393448c96172f222492b82c91b11825da29fbd3f72e0a592ac3eceeb30f9593692595b8a37b3cd48de568f9246234448c85412d1e462abb4c91b26b65da476152a3a5462492874c8ff21d224a4b4c964d2fba249c492937b122e213c87496991e323da4494909308164aa4b2693b51236393448c87210b3e0b4c0e88e5f2e4e43e47a786571fda21b44318f211f961a2a9bdd0e921263c6449496990816241448f81d130f54486482891ea1d343a484989292d3212f47b18905123d43a64938de121d14d96c28981aa1d3393448c8917124a43a4b0b969906be43a49b289171c9a246439096670afe448446089250cae585c84996991252213c9bd87d1259a4c5c72188fd03a2181ca76911f20e223eca8f96732f2a4d6c31d863123023c3c813956111963f8a9b2cde126c9447e492911f20d253b483896732b923afca2b873d10264fec96d53659c9a43a47a0902b1e32424c7268919122e2494874961726ca4dec3e892a905a22494b4c8929097a0b041af83eb1e3e3e9481982f324fa3a7a874cf192126378487488c1124a245c32b96991c9a2464390884f2fb259340e897730fba3d3c43688632a4a15e42f7908720d2573cbdf8917124a3c648498de121d2213c72689190e42195cbec96992ee61f747a795250bc653142b78b7b1546) (ReplayFast.packedGroup 6 0x15bc4948e4d1232167cb4c90e9123a072447f97b9097e23bca0c905b119e584cb4c8365120a4f02b09d1bf2c264a447c488c10c6a4cf447d94c52a2e450cc4a8ec2ac273b7c55191fb122e393448c93dd15723bb4b6090e927fa47dc8f78b2f2c26481cbe8905b2d3224740e4941929ce248c62e88ff120a24a4b4c90e9123a2a8c7268ab9122e24649ee8b2f2c26549c64992d505824aa487897212f7232945de92d92b2e09f47b593c316823fec9fc8fed2bc24f029fcc9171a2a393448c92d51a0a324c87493dd2b2e331c90e88a115462ae4b09884f0b3e32945c8891d1e9e4fe429d868925422d543f19241196e61fa9fcc9171c9a24642cf93f921d24f74acb88ef192615bc96a8ca512525a6448e84bf17222ae468a8aa32f4a39e4aa1944522b24c7491e8fc4a0b7393448c89172d3243a448e81c92832549c42791ef0ade3b7c491859f11fe24a482d88c12582531433995cf252256a4c3d94e4a0b7393448c89172d3243a448e81c92832549c8f794e711de324c427856f12523b7c49182c12e42167c47f97b925522cbc82d94b506ca3ca47a794a520665d34804902b1f0a5b5474689052b61416e82d89051779416e48b969921d224747268919039223fc49484bf1a0a539c66392d5194a3b7c55191fb27ba2ae477696c127fa47dc8f79613240e5f44954892321e231748df92912b9e22fc62395e929ea3fec90e9527109e15bcb90859f17223454acb8905269a4b648ac827d2a862d0482d8e55265e6272a0cd1ef11de324c48b94e7109e15bc76f8e4d1232167c47f969921d224740e48929097e5064a5e95071196233c6df91bf2522613459788c10c6a23eca628f8922861824acd584dad32393448c90e9123a245c2cf9721109e36fca0c984d27ba565c96a8ca521d22a8c48b8e4d12324f7455c8eed23f6248cc2697ff2d824ff4b2c97d118ba3dac9e18ffb255243c42cf8cc712525a6448e84bf172234548df8dd51a0a3fb490e88fb21be61fc98494f72c06489c8fc8fc321fe4864a1b8f1b24823f846fd8b40a97b245c42791ef0ade3b7c4918e4d1232167c47f969921d224740e48929297a230496094c50ce6573c94895a930f648a2a5ed1ef11de324c48b94e7109e24a476f89230582393448c859f11fe5a64874891d03922cbca5e94b506ca3ca47a790331fda36e477a93d8a97b4b546528edf21d22a8c48b8e4d12324f7455c8eed23f6248cc2697ff2d824ff4b2c97d118ba47bcacb8f6b27863feca73884f2832241495490f10b3e331c47f9699123a072449484bf172234548df92911a0a573cbb8921d117a22fc62388fd269a437c8ac989d2a862d04a5e92829b7f24a449182c1296a0d947a78fed1b7236fc904cef51edd37ee784971ca7b336fc7b854bda97a4f6276fc8ff120a3b7c47f89051bf65e446494dfbad32234449489171c9a2464a73859f21d224740e488ff25aa21acad48dfb188e2a8c8fd93dd15723bb4b6093fd252224145de9659124e573c460891b165e565c71491f72412543445d88fd11f634146638ca517223454980969921d23b5448e53019682627483990df0e2e58b276fd7911249539ea739720b13b50f4c4e921d261253dcb01922723f23f0c87f9219216250dc9a0924124f73fe46f0d0b530ae32a2a73c9172d3243a448e8e4d1232072447f892925aa0d7ca7690712dce104c49397b923de12fc95494e71bc25a6449488ff122e43a448e8e4d12320724b7384132f72539c94889272552234493d90e92d3224740e4892911fe2344b739291124e3b7cb4c892911fe245c874891d1c9a24640e492d52dce104cbdc94e706be53b425f92a92a4e4c04ad297cb1fb94c0672689192d3224a447f891721d224740e496e708265ee4a73952723de15bc468854106be53b48389291124e167c9ab89050ef621ac980929f2c6620fc9a195331d3d3b7e48d88c12b9d49ee49295a50ef649ec48d95270b3e241443593012c6537864918de105820b441f58edf2722578caea8e9f1c6224941e6926107aa15bc7ea97a126da4a0c7c294452d3605c49e24fd5924611dc1979130adb753dcb01922723f23f0c87f921921625ab4b6d9340a3df5a64874891d039224a48f788ff2f7260e47ea96e708264bdc482891ea5ef4b54b4c835f1c9a24642a090e9123a24a4a7392f72a4e5dac6f082c107d621ac95b4fd5922e5a64874891d1c9a24640e491ef11fe60e4468854125aa24a425f8fd3192624946828aa323f64f7455c8eed2d824ff48fb8b9116f64b9480d9247240e249c6528d152552331c76a89050b3e213c3bd886b2ed659fc5de96911faa23ecad490f1058257bcafd87db296a12b49488dfb2a1e408ca539771188e3fec85a921d22b2550c72a8e4f0c0639e49418fe121861c5c9a78f092d8a429c71e87111fbe4f9c1cb9055246e386cab681bd0d6d60e65bd8927307224a496a892305825a64874891d2f725ad4b7383eb08265784a73890527815ad612f92a9124643c48748b911546245c726891927ba2ae477692e523f65b049fe891d2036491c8fb92072fa2317496a89292d3212fc7e98c93124a34146528d15198e241477692e5177a4f64adf967f30a657ec7fd96df30fe48748ac96b5196960e6482891ead6b32dcbecc8272a8547be493891b11825a64874891d039223fc8f7835f251e))) (q (q (ReplayFast.packedGroup 6 0x579cb4488ef10961d148c892e10fa25e6cb7d973d250a47bcaf8880f24aa18cc31d92b523025e543898ff30d9a46cc08b8619123160f6c188de09ee724ac25781d129d95ece48288ff2f21426e49088bf0ee623bcab14de1a61253dcb01922723f23f0c87f9219216250dc6f093409f9f248449388bf218a3f3c319909b11fe565cbd98928a1372494477884b0e8a3c4c896c92512421dccbea96a7225a19a472d88ab1d293f3e6528c45218a2d0448e90ef171e3d1c4828bbd1eb2249ca7088fd11f623fc49088bf0ee655f4597891b2b2e3f3c4928c9311de212c3a28f1325a24dd49978833107a3b8484d8e5b154a60dc7b98f5d307a5964a86943d1f0e05cc68a8d052aca02e4be35565924a4b4499789210e8a324cacb8c452ac93e1e7e789251242212c3b98927117e4b449978ca5192631148628b41123a43bc5c78f47120a2ef47ac874529c223bc9ba8ee121362a947b99837307a5964a86943d2afa2cbc7ae8f131cb63b1441e8833123623f447d88ff04ca565c68a8f8711fe24ac49484bd107a20cca5a8921124a1d1442588ef117e1dcc48e9597116643e478082bf259e4ea42b691cd31065a527c3cd051f0e02e4ab24f8792565edc807556592325aeca1287211e3649fcab28f872de93f3e47f892b2b2e24a425e8f629bc33fe4b748de0aac724844258745259d4c963909574aafb565c4908773120a23fc32b892b2afa4c94ab18f4512324a4cbea956311fe24acacb8929097e3d8aab1d0c52afa23fc495865711fa23ec4908773124e231431a891d0c76558ca70889f12523f3c47f89292b2e5eca7e7c925250e23bc42591912e763b84af2963f2c3a4fbc75a97951f9e541c25e916aaf6724ac25e8f62af1f52c448c557d91fe248449386352b2e55f4bc797b311fe55f4acb89291256077425f8fd2af675a9c492578f92421dcc948887912525e3cbd9557d9242249c3b988ff123a5384bd989291256565c25e8f62adb74d3481193092db54dc65c7891d16822cb49b8957caf672484462892511de212c3a29028afe7430cbf950db925211ec86d52e191de212c3a292e0a4f750cc93d54198e424d7aacbd4af11fe24aab60d0e326a23d72776d5a1220d4f76c1b98013123624455251ef924250c4a554fcf8e263f3a817d159205e42d2c09d8011682246c596910921c65b0a8bdd1d122f64812af8c0b92a0a57c448c585fa82a617ab5dcab91ea25aec48c585f95722464b74985f30255896c0a8f53157638be7e68aa4ab5f4a4c75f4de1abf637829b4d88b22b2618ec33986330fa4da2bf2d5bf2fca6022722cef71c893f567208e449ee74c647204e47b02a3902af9c8ff2caa24aac04d851301147ceaa881d123e657cac04d84130125b1ac3ed86730c259a28cbcc93311632a490291971c2353dc708987ca32f324c8cb56f598ba5bd29fbcc5b12465b7c9fb5469a8d2391c7b954a1a2b252849a650a1a4463eb6a7b8faca5cf248c62d92e721c242827d6d6031ee747e490c96e1a1fe59164838fc2a16b42d4c2b5217a42e567cb2257759f2a5dd28cbd1971caa5b82726c92b24e656a2bf5d78b1046375ac45cc5b3115465e64989251ff2465cb70cc5b2dc2248a6edd2732dcd43a67e18ff921fe4d04858569992525a64874891d1bb65fac726502fb0ce618c8174e4d9c9a241448f4e4d922e393448c92a91bb65a644928929081643a448e81dd11fe137c7c087dd1ee6213c7d6859f097e4704b488f4f12463fb4bdc836508f647841608fd527fe117cad78e2f2262423c2328f652f4258927b9c9292d3243a448e8ddb0816077447f8f729bb75a64a5789292d32376c874891d23de199448f88ff097e3d8a96acee11f99587e240961e9bb743a448e969923de199448f81dd0cae246c33586630cd224a425f8e4d1232245c49288ff1bb6249cb4c94af19264b5465290e91546245c726891927ba2ae477691fb23de19945de97ff2d824ff4b2c8657165e246cacb950f2832249433186691dc2167c427969118ba614c7fd92a9124643c4bd98c47269a45646549203198e53dc7758f4f12520b044778f291eea5a6448e8fed2bc223fc48f81dd097e3454bdc96dd1b7e4f02b6ecca507423414b6e95429bb7376c2cf8ee1109e5a44a5798389bb7247c1af84e11bb646faa0cc8ff21d22474b4c91ef0cca247c0ee8657123619ac49484bf06be13846ed91bea3df5a64a5789172d3243a448e8e4d1232072449484bf23de23fc2cf941912361c2476f8ff5069e249c9489823118218d4b4d95cf1f123c3c343868920be447478a90609dbf3b7c55191fb122e393448c93dd15723bb4b6090e927fa47dca0c891b22122cb47a59805240e5f44954892321e23174a738cc711fe47bc96a8ca5124a324c9618c472bd253d47fd9283120a2ef2941cc93255243c455191fb122e393448c93dd15723bb4b6090e927fa246c8848b2d1e96601449292c3188e57a4a7a859f0e12213c94192d5194a3454c21934d22b232a490194f71dd6249c6829542a83323fcb4c90e9123a5064492834f1fad587e140961e9fff2414bc8541992524b5476f8923058247bc726891929ce245c2cf88ff2d3243a448e81c9097e4aa442794191fea0d3c7ff837506e60ddc493841327363f7c7a780930fce61cc7ca8ec500724a8445f976ea833249c48b884f23de) (ReplayFast.packedGroup 6 0x4e5cabe918b21e244248778bbd1682505ca46923b23e5505e55294172b7e543c8748abb01724e5c5de969d2f8e2cb2874cd05218a345449288ef0fa243b405c8c932afa331c72494f530f248748748d15124a1f448768c93198e1deca6c88d1261a5bbc62393b329ed43a662e96df22b24744a7b9603244e47e47e190ff243242c46928d272682517485d8ff9249648447bb928504c24342a29c1112e3d48be917959727a548be49589271252462c91788c10c6a24944779453171e4ef4acb90c5125253848778bbd2b7e02e4884892b2afa2d048748abb276e4e74a778523154a60dcbd796c32f72388c90550e99256604cbd797b9217d514eacb93d32b2e514c62e8ca5017255f48c590f12f66431432b8c93124a2ef46638b41124e23bc31a88c11a2a43a4623884b0e8a4a1c68293bd29de149cbbf8abb1c7e600472396f32ff6483cb2c98531ff638bcbe393709c5f48746499853124a23bcb6f987f22b232d49d49542a1d35ecc86289271a2a24ac8c58929245e514c62e8ca5017255f48788c93124a2ef46638b412f3a4d349079159195234140e897b91c462cb47aa97c31c825fecb2c98531ff6481490e94f72a86580c72a8e4f244e4cbc8fc90e8a8a7565cbd990c5231643bc4928bbd125624a491794532b7e38bc9e98b8e9c5f24ac25e877b11a245048848b4103a256acbdc9051294a2cb4c0996251c5d514e9e98d15125624a425e918b245e4314bd9877b11a24504a3894d9194a02e449288fb0cae324c5de957d198e2d0449388fd1a0a4c34623979d04c20744ad58f912d465ee4a599051294a430c13d84ad03fe2cb49af9625265e3904bfd96592a1e60c4a1e9309243a53dcb01922723f23f0c87f921920fa4f54b5694532ab21b8c6e5869b0c3a5fd2986c635124a23bc468865710961d1494390d5261a440c293853f107a39ec74a96789bc3324c49290b51bc247d4aa150bf817248ec85f515d807a0cc4024811122ba3c5c792518ba18a195c49289230ef623448c595973121462e48c87212b464fcc751886b0a8250648c58e6d2b5a428c83c938f0fae3a6c416919ab1234f4cacb9890aaa732946498cc730a64d347fd9203214348748505891a18a24a45c780b921de6244bd989230ef6234449491410172554c62394ab1ff9554e4958929097a2494aa990ed19262ef48628b4121de2e3c7a397b30cae4f7472097fb2cb256d49128c5b30a661e43e8892310ce1dec468914101724424abe8cc7124e34140e8932110ee4874a0294b32f720d947118b2d291a2a94817923d0e4215042bf96b904c207fc9e797a2addf24944938d05264223bcb01922723f23f0c87f92191a4e4d249ea88831ef65bba817cc5b269a34544948923205e4744a7b9603244e47e47e190ff243242c49f4964caaa74314bd989230ef623444949141171e02e48779891177a43145a097b30cae4f7472097fb2cb224a405c892311a21decaa98c4729563ff2aa9d57d2f3a48944958929097a329468a80b92f66431449188d129b21dec62d8c93124a331cc29934d1ff6480ca7b8eeb124e34140e8932111de580c828922723f23f0c87f92191a4e4f54b568883007a04449c0932b04c2554a8a0d2912642249ac48c92b097a195c9ee892311a21dec8848bbd168256fcbd796c3280a5ee41b293c1165a604cc488f5ca957249442588c3125612f4862892311a253643bd8657124e074447794e10c6a1d149438877280a5ee482890d5265652ac75f83651d66149c71191411d854f7649188d127b9554e9309176a407329464989252612480caa996e2af6724acbd984170832137c22d81d12a555c7e01e83312e3d3c7649287d11e394ece85a91d0acef1c84a499676a47b246455d9397247943e649189190a8223443bd90f92b5938beb618abb1c5e3d72bd9d7912afa5ecc49593b31256137c8f0818102fe58ec49453b392363e7c49451e1a18a55f449584df2f6624a48f089270c6a0b4c9d9958d124a23bcc3a94fb1bf23b8c16086571fb607444954fdba912430c7ed94892186431432b88d123a653ccaba4fdb915a0b4c3498fb326b640ac7678f651fb543e64358541231d5ece49584df25965ecc48d817304ca2494491892b09be43143bd88d11252074487c91e924025224a4e9505218622dc7eb57b3924624ac26f90c5125212f43bd865711a207447fb97b906ca4ffca4490c323a602e4a828fd72f65474e130900e9faf20a4b19500b924623445968b412dd2602cc4890e2a3eb39549975867a2b2615cc3391f4a3bb4a448ee52f5992660c49a68c93124a4c2490192f5265d3f3eb4e90b4afab24843b989251096249cb9d97d49b93438cc0453af9b8a45da9b8c91b2212246455d939726e13d6eb758f5b25164eba70bce171b914ebe98e8db4a82f2aecc008b412c56505c9d796c2ad775aec98e96c2aafb249cabe8fcf2016565c7e788ff12560d3c7eb500b924224944258f130e8a23bc47f892b03ba241445f87731236565c86289292f72402c05f80c3209a5294939953523a63e848969374a01724ac0ee97b9098224844928745109623bc1328f45123222fc3b9900b27be549c71181711ee23dbc049929127ea5f54ab1853b24fd5ece05f80c3293a52d4a884f05923221ac7824fcfaafa246c1328927124224743b988bf11f623f47e797b3124a)) (q (ReplayFast.packedGroup 6 0x203c4098dd72eae23ecaa2553fa332576405f9505018641342b69273294a54fca3195349fab249c4929479218a5ecc97393b71d2224ac917891b247634545de8b41165e3d54b6096471faa3904b0b8aa515723d6cb2c95b504ca55f402094e12a0231743e893f321e215fc43490ed11fa324ca8798532dd65414af8921b1fc221346238f1b1a0a462ab75c92528f248bc973892b1236249c91d82652afa01049db8e4329de23bcb75518ba69a462aaa2d63d2a8a5e549fd94daa477431449282652afa01043e8961727e64edc05c923b273a3b2c78090d101ee565c96c50d1924a43448bb92612ce14e762bf88690e425384700938f273a53bc9308e5b275d54062bf88692c2e1c843e885412cba4b7ca8052e7ab2e4b9ab95d72b2f314b9e917891b12324b9c49456eb924a1f443c08e4b0e7a200c8cc5479ab2e43144939479245e2cbc8778bbd12562d04b75892323ba2ae4c0090e3228a56fcbdb8929097a0b04bdc90f7171e246c9c180bf0186413493996c8a7075edc753891aa1ef24949db872129c223bcb6196bb263a4cec55290f7109e15bc2cf939d29de396c2e393832daa5094a2294b5273545168628b4123ba2ae47239801245e2cbc7aa891b21de2ef44958929228a5964a3697fb2f72505a8a2d57d124a48bc49390c52f665384b7589231252341468a88fd11f62d048ee8ab930023f548788c5d28f24edc6528b2f1236324c5de892b198e56d4be898531ff6451473290c52f66249cb758c5d2afa248c87888fb11fa3454492922f12520b046828bbd1682477455c98011faa56d48a28ca519265f44c298ffb125612f4b689479276e3a4439088ef123601045978cc71d961f5c87b8e4b10ee1cf455292ff1d4a02fc061904d294a49cc7808dff289636d4c3f969d2d922e3a752c265177a24ac8cc8ea52fb25514b4e8b8f03a23a9a732d39d29de3b147328fb528022a94b4e8b8f03ba5ee475380bf2e21505e75380bf01865c4682694a524e65c42a00c925276e53bca70939d1cb64e3c39094010a3a311ca0b95529f6b324cc3f97d9196d3996649892515a22b3c8a58e6502525b8c8504ea7a78249be1b2926ea28b3294649892516aa50dc83990a0afb348746499853124a5b7cc3f91592fb232d2b68d7b3218a2d048ee8ab930023f549178b2f21c6391cabe96eb124643c462e8927124a51e49db8e91194a5384477891b04ca324c5de892b198e19ac33488b1114e3cfc7708ecb21ee392c39e96d1154a4fbc7ad96592b6a5f44c298ffb1252345425e8d05277a451496d8fa11d4e55147da80bf0186413412392731bfe54d4a258b8f214261fca1b969c9f6b3ed449551dda45e246c9738928add74314493892528f24edc39088ef245e2cbc48d90ef177a24ac5a088d110d6150449496eb1572600487191dd27422d0455c90e31c8e600449293b70e425fec7ad8aa521ee3efc36a9530a74359649d095bf2f6e5ee479b948d017e5414061904d294a52b4b108e4d2cc22a944538f3f2d764ef49b18b8ea91b24acbdb92bf29194e86bd9922f124e4314a709479124a4edc74891dd11fa23ec5a096eb157260047ea8d151252150443588d10e4223bcabe891b008209945de95b52a1e4e8405f9505018652b473c96211e365984335866911623cfc96a8ee10e7a4a745c7915f0daa569a96ac0c32a0a21ac597891b19262494495866b0cd222c44538f3f1dc24b547658e4b0e7a1d2cb728aa51e0241346eb8c4730da60c468292db289636d47e796f2a74348bc49394792dd624a4a46892b245e246c3358fb49e6f3cdc78256619e1224a44959273058212f42a088d10e42246cbc48e8d2cc23b8ca118ec323764e843a1831928b2501c0f1816d2311523686287212c5a150443588d12afa246c0208265125607447da97b91c4605c41b2930725fa4a3c89181fd2ef63c248ad974b222e439c3089736a3bb4314b75922f28f2249c49293b71d2252c4751854110d6234439094e111de55f448d804104ca24ac756866b0cd222c479f8ee10e7a463c8af966d0d1a18ec73695051f693ab6b1992951e6f20f479b56eb925248bc48d92e792560744ad097b9220d51e6acb8929123202e4917891b28f224aa6f0cc932cb25eac492988b2a863954727932f1bc24b9c623547983a25684bdc93c0ab473dc4bdc81711e914286663920f30a642829f9c57f10d21c8449193f311a2568c2a092df0ea25406700938f24c24eba850cffb261242828c5d1592de53eb69848faca45f24949178919276e249c47786351182462c72193bd29dd462ebd990c5124e34544948925245e24649db8e91118218d4a7088ef16822ae472398010e4255f48c590f111f6195c8848c93177a24ac6638ca5097a0b0468293bd271e54049ce94ef28f22464390865711a258b4bc48f0522824d6cc3a9422a8f34a4ca3c8e5b18ba311c5529361282e5e74997920f287a487491191f92c8a43fc90c960329ee4c24a7a95e92cb25bac8719415165a55143398ead30ea4774347541792324f542ba8e79223a21b478d56f3998e61e48e890a0a45f48bcacb93d2a45f565c49388c10c6a538449288ef245e1f4405c96f30e424edcb0b88690afe4ef4700938f273a53bc93090fd1cb637141309176ade72e3c8628bbd16822aec71f98011c8e5bccbfd96592f6643144938929245e) (q (ReplayFast.packedGroup 6 0x48bc06289230ef6434c86288d12f5609940f181e527c641fc94d8fed12321c842a08ea32f6a4a5496e90a325c5459686990c512462344bd5922f018a45940ee8919257e549c3bd886b108658ca8c9d1931392464c839863b0d1e14e499750d391fe24aabd5d7ab123648bc49490d3247261cc97c942b2faa246aa15c4bd245e0d7c062942b25d20b8c49394e10c6a23fcc2d94ed1bb65e0c9ae8ec72b5e2462c39c8ff125548e6bd5922f12424be4aa850d392365eac494891d21a623fc91c5357a6ae50aa91cd22f12560d7c0ee8927285a5f8431a963f124a50ac91c82e330e5434ebd5922f12424be447f892aa22f445c7bd861321a55eaebd581d1245e248cbd5835f0ef624a425e88d11236195c47f9404af5723fc4955225992659649039225287a5eac98494f71dd65ba4afd8d051bc1480e0ee8f809fe324942b6881520ed496e492892110961f6492d83bf265640047f853119232150478288312621615e48c860b2bf95c1e55c8919172224748ac970730ad48be47f922ea5eb4bd47289202a08f411c552575981720984bac573992323c6cc1393d4a0033c2c2e49276aa9f553c48c50079096401abaed7292eba4002977c4df2b5656849ff522f920a48baa41c04b290560ce48d8b2d306560be16a982ea5c7248c2a088d10e424b8c94a92ef0aea5ce48ce55678cae524c1309566a45f565c4958929245e0d3c7b94f4d8d3a3d32917c92b218a2ef4492922f28f25ecc6e19617154a60dcc21891d2b2e077449497b9282d610e5a0891b165a4424b609842af6724acbd9922f28f2370c48e81dd177a55f48628b410982604c495922f28f224745de957d218a2d04c208ab93002565c97390c52afa5ecc917891d1256249ca3c8dc32b2e34145de8b4130822ae4723980127fa596471f97ff0082329449288ef03ba324c66391090c6a2304c019843125234547568c472f72248c62e97d12bd243c4a7a8ffb243a3eb4a0a8f29082641347534f29924a2a944278929058224ac26081dd20a2568c79493df02da54d492996f1032e5c0a973cb2f21c6610c5a9892912560774bdc92e71d4e41340c49858b027246c596981322123d5455c97ad308624a4ab896bd1eba3db40a88aa5284e167c3bd88d110d652bc8a095a89f5b32946638ad1159e452c094861724465b8c7d64dc3977a431448c8abb3082604aa3cc92528f243b46498bbd1b862cb47aa922f218a2d0448d91092f5a5ffc72093fd2f665b045c896c330aa543cc108c5d30a661e4abe892321e2563c49388ef0cae230478e8aa5123a24ac49484bf1a2a07746638d05250e4874623934d22b24744b7994f71a4a349c8a5960328ba489c8fc964521fe42c49a08ff9249648449208ab9017209fc04a83f52f9240eac10d7b31b86246cac788d10cae1504a3c922f125624740ee8929097e565c3bd9141237e47041c981f33041563e917891d12562464acb82611e89370e495922f123a565c49481dd2f723e3475380bf0186092482692731b854a1e49287d111de22fc42592872b16587494290691006563c31695e4a8f3249449388ef245e324cbd98bbd2afa331c8628b41194a51e4b70891b165a442447d863511823d54bd68d151c824ff4bff96592a1e565c47e89d91a0a600c9de8c4730623fec90e8fab1246317487892049f57345446086571256247426081dd198e23442a095ff21124d6443c94b5271e5a44423986f244647e4b2290ff2432580ca7b9309196a41cc1c28fab2d264092b70c92b245e24742608ca5124a249c47781dd1722324cbd98bbd2afa331c8628b4130822ae471f98011c8e4ff4bff96592a1e3414acb96e1165e56244918c5d21e2614c7b58ffb243a24a468a97b9058240fc6fa892b03ba5ee47c689252d4e24ac0ee92912b4605b46e156a7ad4e3e8481982491d4d37d6623934d22b2550c72a8e4f1bea4cbcaa9989d2db6349c5529291110641449c05033aa6a3d2281fc9292b2e077433586690cc622c44538f491dc2104ca9a92531f4240fc8195589a18a2d0449597b3245e249cc208ab911fa23ecacb8d05177a38fcc0097ff1c8e4ff4b2c950f28f224742608ca5124a23bc0ee8c93198e2344435854112523454bdc95892b2e48bc495891d03ba19ac7a484131b855626ac48c4730623fec90e8f8d21863eacbc48f3720e63b8c98494f72c06489c8fc964521fe4864944951c9f1b52240b68f8cab1321ac468892510964a1cbe296a110ee21e4a5a9588adc3565c6828bbd218a24acbd9922f124e610455c8e3f30025ffc5a08e4727fa5964a879479194a2494477891d192655f4663863511823454756892318ba43c4c298ffb243a600c6239205a69a45646549543240a395472794f7265e580c7fc9227268247e485896e0b00718d449292872526600a756d5971256077449497b90cae2764260892511a221ac2a09089228252d41b295a3294a52248618fab1d5a463ca30987526b54b9e49581dd2f723a9c05f904d294a57aaa3cd22f123a2464acb93d2b083247405c959722c9429ea448df3214d604e5c8891d30266102917c925177a24acabe90c5168243bc917891b165e09940208f55124e23bca70947911fa1f44b60964725ce1c849db96171d222a949f9923b1572390ca779069291e3b2c494873d1faa56fcb5d8b8f097e54fc4778b41102a) (ReplayFast.packedGroup 6 0x50fc93393951fce1384b4c80c506aa5aacaa8943f24ce4e547f6807f07a612bc48c96310b3a415c0e882612626615c78494e3213a00d448094fc9fcf0fac49155ad89c224941af969903a256b48938fe71efe246c95796ab123258c42ce884f2fbe3b0c9478e7ca4cf0d5448c905705c2499c49191230a8221acbb24e7d924a5a6406284e1109e0744893891b255e5aac48c96310b3a415c4948e7d0b92170480b89251e124bcc40888211d66473c89b83eb1fda22a4b4752f3a5e61f647fb5017a02e248c7cf8fe89cfb249482087d91fed5f7e492856b2fbe39f483b55ad881624a2befc9190c064cac41a8fe09fcf0d7c7bf891b1252249420584e12d32397c0e891271caa4abc0b996ab1232031482b92bf251e4ca496d89211152228c7f397df2b593dfe1af84e1125207447fb89032d32546c0bf81811efe58c427096ab1232031482b8929081646e4bee8f771cbe12f449288e30fb25da4492884f1232167c951951f1d564e442e097aaaed32304bb45057a1861c747c8533f844e4cfc48e4f77924a15acb5589190c065a6406284e106be3ddc82b967512460b841f592f907962484962883b1ebd59d61af89250ad65aac48c86032d32074482b892325f2167c4908fe12cea4acca6e4f77ad5624647bb969925f220dc9624f7790d6248a82bc9190b3e5082b55d699019e554413081d106be249cb5589252fc212bca9183d300fe37f495891851f42532470a975120ae3ddc48d89212b6623043b994eb1f3644cc2e6951b1dd244e2b55c35f03a25aacb4d90d70c763aec48e8929097e540a75dc92107ae033c1308ebb124e13841af94d328e6384cabc88c11236277c9b98ed10c763a2c747891d125246a488891df221e4ac40b8816d27c649cc6e650d789c2033c75d81d1257e0d7cb4d892129a6248c49388d1227e435ca3988c11236384c9b98e591caa1a4cb369031238e37b4ad09270a27f430c37d8f90a8e7248c3bd88d103a24afc94788b8a1af435c493569b86be13840e88929265253b449384e120e24a3c99350d7a77e435c37c969aa6534ca449356ab9d76033c0e884e1124e0d7cad083ed251e5aac75d835f124e1384aa8928f019e074495f8773117e1d14be2884b124624a4a6984bd2a0651cc7d09523107e4dd2b55c92129a65aac16b89230f0a2414468913e9d770d7c0e884e11d7644a47fb89289d773aec49089272f7a23141af955104c22494bf084af07a65d1c03f8dfd2562461449190991c2a3ddc8d251299d7624843b987d9124e238c75d892122521d14bde88c506be074413080cf258a516c93483cf07a60f64c3b9745277643cc87d94f927964cac768863111be238493295912226433ca2689291d8e39c47478e9702263ddc92191b72f765d02a2dc9210e8a2314a2d5741ae820adcbb157bd92525ef448d582b89c212b41ec8edcaf7b5ef417089230f0a1384aa881d1019e60ac8619549123a58c475d8921124e0984ba4931f2fba2374364904502864aec492820b255e5f5c92d57bd881613840e880cf30560a240b997bd06be0fb4b8a953d08ea118c22f51b98cd6194ca8d57d7923a18ecbeb91b8ab3b2494ace8e85102a4cac8cd90712ea5516ea2d93552cbd4d2e4908773288d444e87e85c922255cfea8285b31f395b2e0bf8d9f1b46137cb6551a19236119caf550a59dc61a52907c921188e43c4bce920eac5f58bc19b90a4a9ff247ca7f91c89b933d445a091091b914c8e99191a0a7774eec1e995211249511e492884b2a4161c6767812130e153fe494847d2d3202fc061904d29fe511ac34cab912322decc0495bf282a61a4b9f5315b0d242e498a524796f6491c9a5981aaa43249c49087452a414c7e17382e5263e499c791807728e94d965bd8e3f2442600499c8b4112362cb488490e326c9373e48d826d0076373c8ba52e19032206c6eb51a581760f4c8d24ddb83a252bc48193e09d271c84749582dab9a60b2bf0c92507a642aac19cb4130655a967ae983caf57588449152f5aaa2241448f5005a00a4bd2917cca521da4746c3c91d1243a53dc911960323f2486487f8fc3ab2e3f0a869d78b2d9a211c8f252f5a69a329497a515184f64542ab9d6df216a55cc8ac5551ab2e2414aa881d121a6554491792f91242249c45f835f0ee60facbd58265018a5a948928171218624a416084bd2fc2376c76392e121a6554491792f906be24a416083eb2f56099406293572bce5782970c91d25c220bcb7b922f2aa20d7c869892725f224843b9892925c220bcbf088bf1fe23b1caa890d3245e4be41af80c5125212f416097ab04ca0f4c8ec946f00f2390c784838b123253bc9cd8843105e40847f085c724ed3fc649287451fe15bdeb7b83a1072e24649d48f091ba60f4c1d6884310724aac9c3853b272653bc940902125da49da6edc8ff1bb53fc67f892cea5c34a4443a96e6abcf248449288ff124e579c47787d125c24a144948f0b24065cbc948909aa727249c45f906927254ea64928927117e1d149d492ceaa174cbca8596aea1a72414869922f22ca19aca8d5165a1a648bc1af90d303a24592ad6c9230a8256b28b2d1651246248491780c511fe434c46897ab23d25a8425e8928a2cb48bc0629165123a5eac94d93df2f5648bc06289230ef6431494d953b21a6234441c88432c660fb4ad0907ea537))))) (q (q (q (ReplayFast.packedGroup 6 0x3414808969f23a1491662d8f6b171e2474b4c939712362304596955112464efc66397e72dbe4fdc90b9245188e4384ac1834f194a324cc3f524598b63dac9fb96df2d324e5c43c88772aa207441308b7b277e248c3bd8cc7248a36a46d59861022242a4b2b924b2e5632941a78d051f69492e62d8f6b27ee45ec491877b2d32331c867807f1926492cc3f8ff9194a3844b9395832eba2482922d6cf2d5a4914b2b917b29823842c3ecc932cb2316c912987d30fd5f6e491891910d65f6aaf7cc5b269a57a4af7936923a159269df8cc712461decb4c955116f62414acb88fb11fe23f4c35891b165a02e4a828ddd293a20a4423884b1242311c4278aa52fc224a4061927303a2430ca4481771ee15f8662d8bbd1eaa488455c8f5126725964af4938d12323454b4c89231682372446886572f22150488490e3269a5f8464993592c921c84c37921730925c1c8cb8d05245d61ae49488ff2b2e2414b4c81d104c2248c3bd97b9220e388c7c694a5209a2464a8290c3251a050c209971710d65f84c358ee3139a195c75185411e0a5704346966d22c15f6e491877b12324e3cbf056ab925223fcacb8905124659deb4c81d10ef612f4bdc91bf08264134711891b11a245026eec8ff2b2e2414b4c81d1296a3774460891b125212f4bdc91bf294a104ca954ddda96a565c94787d70fb6248c3bd88d11bb9570687e80412cbd57bec1895ef29e9617e55c985eabdf61f4af75491a9225704b3b53bf920a4efc493506792364d6c83353bfad3203140e884e1277e4afc7c890c32d562464bed88bf12424be449188d10ef621ac4219632afb75f6cc49891b2d3209840e880c509c24f7c93c928f21164afc6fe907712464be449088572fb6624c48d969904c2074406284e127be49e4801928f21164b2495f8dfd0e8a5f143b9892325f224a4b4384bd0b924e44a8193a7264e50c283bc8d10ef622e2a18d43120ed400e80184e12d565a6406281d1277e3e44861908b3126246c13093df24f25d846fe884f2a364dcc45f8e13305624841eb82d12c4e0f2c8a387d11c72538c78580772eda5292a71d6992aa2427c1eb81d104c2538ca6a8e052d61400e27096ab2d3203140e893bf1f22430c8459893123609849ef92792ec237f442792c925f24a3c49087450ee65a1c49485c9097a540c8019520aec32464491886f257e246449188d10a821decbb09294b1275f6c270969906be4a3c460908b1bfa213caff892325f23c4e490852b1e25422e1af908aa43f50f46829309243e53dcc498928a8332d048718dc92212456485a934d309250cc62e94191b69422e493908b12424b240e884e11bfa22fc47f892929da41c4b7389210ee6212c948883f2a41618e8ac98632ae5624eb01989323f23f0c87f9219216250dc8a5927b2681422eb4c80c503a213847c8951b04c20f5c84583cb1c72373cb9792dd29be49d44938e5f1c0a38748ad88ff29da24a26e7c9271cbe246a8adc07d008212ac0fd893508d6456c6e781b11c5a3b0415683069cbf138494797db11825a64aff92f91245422eb4c83d72fb603140e884e1257e546c3c282d105ae248c46892751236249c494908b2282397a93ac04124ea5292964c4e103a224a447f92c8afc3248c46896329bfb5a64aa881d104c203144928355095e548c1e9807f1bfa5f847d091852562532470a8ec11b963e6cb4c955104c224946fe81d1095e0d541e9807f230a5324bf08e151d8203146e596ab1232182ca9184e10b3e2414a8d8f911bda430cb10892307d64c8c8918f0910723f827cdd4e3007a00ec490891b1f36546c7748f970b9a1dcca7557dbad3255440e88261018a5f6cad996991bb6248cbfc92f9124156ce4928355095e0f4cb96807f1bfa56ccbf08de927d95fe61af8929124e376c49197f92d32031427093ab12524ca4ba453aba756479c3ec97491251479e17097491ef6479c74f53ab9bb6248c494847b08160b8425e83eb05824eaa6edc9271bb65fe427096ab1efe0d7c0e89635224e24a4a4b8ff70fb24c44b18892110963b9ab18c9271bb65fe427096ab2d323dfc1af81d12c6a449c49494971fee1f649888ec312324be47515311923221ac9885635881624a26edd6ab1232376c2a08f7f2c6a5a6427081d1018a4afab1ac8d11d195746ae890712c6a47026edc4e12d3203141af81d11252376c7fb57f9ad325fe448293beaff35fe4b4c80c509c2074495f57f9ad56246429a8f7f2ff2246c34e8f4d0d2a24a4771840b097a4df2bfcd6ab123214d47bf97f92c621a5477194faac635a64b188e512d56246429a8f7f1cd616cc88a57f9ad3258c472896ab12465fe473586fd2bf95fe6b5589191efe58b2728d7db2d32074406284e11ca20d7c41589290816525c7fb8927124a5fe43ec92af27965ccc49096ab123214d47bf8927117e4b4c3a288af1cc61a3c733913a9ca33dfcb558919123624a420585350d3a1a547718f4d097a4df27bfd699018a5aac48c84e120ad5f6eb4c80c52d56246427097db124621ac82b89271efe5aac48c97db124614dc7298e512d32499c83057db924e5aac48c8f7f0c0a5a6406284e120ae14d4933911525f25f6c415883725a62492933c5bb0b3a546cb18975f27d53dfe7bf8926ab5b01dc98d820b09564cfc11e4f7fad32554406296ab09c23dfc48d95ad06aa) (ReplayFast.packedGroup 6 0x48069b7826103a247240619887b10e24a2ab5d69903a202e4ab5890527c155aeb4c80b929b209840e8936f11fe2344ab5890524023e44144827b25964a446e090772642583c84193731c26246c9e083631c1241bcb5b9828a5975a649df94d911a20744ab5890527a62e3c48e80b91f222ef489f88fb11fa55445bd8b411dee23fc13094b3259641c44928c931a0a392ca54928f2b0234541b196b901ee3f34b48962d220e401c552960720e624846239837301601f40f8979d26724b94adb96c72eba2e94a8698312bf642d4b795581a77e536446881d12ad624145de8f832d3255445bd8b411dee2aecc0093392cb25f0447f8d052596324c49294b3095612b483880b91f2209ec14493d3171e247489f88fb11fa4dbc1fa8ca5198e277c94789291a2a26641b182c1220e246c59695672b023724871950b2a1e50f490e915d1dc6508c83590bd06220c6c87a912b070a460c93083dd262a3114c1e515d91a256046498925120a4f4c5c7891d177a23ec47e8cc70d261a2c3cf919122ba5b3cc1e8c4710964794b0e54a9a642583c48d94a9237d47968f2980ca9b35364bee969904c207449b793bf120a4804a44900f1232430ca82949d200e24847b495cd2fee24a27b4c2d310d63da42a088d10f6a3ecc199925f123553660e8817f03023dbc49488ff1fed5f7649297dd12513e0eb4c8f83123a074413094d927b623fc482939f201d4f6e7c1891d04c20744a6c93db277e4dbc05c80c320963f1c492978d124224642a081d111a223fc8f5817f23425f8c7d98ee329f553667c1891d09824efc43381d129b22494b2e96250172030c48295052be2246447e88472cee0e4c7b790a728aa430c12494211e0a4c4c46885412bda15ec79f962d1cde24a475b8e990e863ac4a9a970128b159de47f89052cee24a2b12cf83123a536449284c103a24dbcb12965d123a130443381d126de43f4709965f2b8200dc4a4891b125249ccb0f95ff11fe2414b5191bf10f252cc89f93d3257a0e1c1c78393241212b448c92eb062243d423b938f2ba55896b128f83123a5364492965d21da324c80d8b912aa22dec8ff826109824efc43381d126de3c341b1838f07264a5c5a088d1257e4bac77b8905227e23fc47e88fb1d1a1ed49569797177a388c9e98e630442088cb2c891b165a246455c8db5240e2304aff91091f9a61746e48d1510f22a94724950f271e42448fe94f51a0a5ce462398672de55896947962526e622fc46089211236241447f8f91257a4f7c9e0906f285a5adc1408f951c1260a2b12c90520ed60a62569828a0ef0984807866b20ed536626088ff1ec53e0e7c1834f125223fc7b94f839f06557e492965d21da324cb4c955116f609840e893bf198e24a468a955f12525a649b795cd29b205e493988ff2c7553660e897f6aabf2d0496f88d11dee557c95f890511fe2ef480797b9294a341448d8b2d264244249af94d922825894b6088791ef65c9c99c97c130a25f94923972b2a9e5874a878aa527a624846238b8f2ab65d74c18980b23a242d4afd8ed72d9e00f4a804f83ad3224a4205826103a24b7c7c1817f030223fcb1d57f7920a54ac47f97b89f072414807536fad322414b5551e5924a1d0c8f29846ad573774b55826103a202e426f900f27fe23fca7fd7b9125155be6ee96ab12362414ab756ab91fe5aaabf1d0c30e3a5222b55c9052d563774b4c826103a2137c49497e31b4e12f4a7f93ef12462464435877b26dd5f8eb558ddd03a2137cb4c93e1018624a42058f70ad575aac4928ddd09be248cb4c81d12fc624a42058f832fee3de46ee84df2d320744bf18929097e102c8e090712d562494bfb8f83123243e46ee84df2d320744bf18929097e102c8e090712d5624949df97f71f06098448c89231caa50e4861871d0e4240f4a44973f27fe1deca589691118211742258e07116621444259097269550e61308919124615044358e7928725414807817f03023dc287cd0f903a2248c2a084df21861c74a44975f27fe234475184551c164d6c82a91baa1f322dc87c4f79923605cc7bc877b120a47a47a4949d1c0e3834abf57e39bba24a40e884df120a248c48c891d0e425f8cb4c82610a8221acbdc93ff2a56403c7649505209e39e44688feead573774bee8928a7b724149ed4dddab2e23fc6ee892512520d3c7b94ddd9bba4efc47e88ff11f6565c4828bbd2d3255440e8826116f6248c3bd8cc71a2a5aacc35891b165a23047aa922123ee3ba4c358b2d123624a46ee93bf11fa23fc47d9597120a5a64aa88b7b12461dec66380b92a0a527448c884b1052211c4278921188e2a94bf0964911a252c475185411e0a4c4c736935b1e125c7431d95289dd344fc7c893e1201e2d04be18ee911a257fc8849339271a36f48a0887710f25964bed8f45123a2e3c9af92e520164cbcb6392452d3255445bd8f552f864b94b6389231b7a4d7c99788c12bfe21dc43c97db24424ce4b2c938d168209843bd8cc7271e03dc7e6962d2d22581c552869b1096211c03f8f5d30de311c6498d052bdd491655d90e3248a4cbc49188c12bfe21e443b91090ef6331c427972b294e32942b2834f2e4e48947448ba6a48b2a9476b9245105a5b7ca9193a506b237b46db96feadbf316cb6f96591ed64fdc90b932f2d3255445bd8c93311661f465297271ef6)) (q (ReplayFast.packedGroup 6 0x4a2c7d8968519262ef4aa6955116f63bdcaf98ab9302a5f0499c965913b23e0cbe8943d243a31741b196ab21e250dcaf494f5261253dca3489291ff249cca0e8ca9171e528299dc92526762d545a9920d2d320984aa894292d9a01f46f28743041641c46f490d322fa3882701d69916a62d540de977d1bba23fc495890504c2565c80780bf2156249cb5594891c06554478294d12936596c4944f05ab2e5a64bbe8ddd11fe24ac1308905201e030c05f8927251e2d545a986ab22121ac4b559489218657cc48c982d11f623f4aa8928b2852439c7b2922b1e0a443445386690cc61a1473c88291066218cbc59523124e3e840a18eb92a563e5495891af2f624122a91d523124a4404b8090431d0239fc88e510dad325df46ee88ff04c22414af98919285248acacb910d028654acbdc8928a21b42acacb96992efa377447f892b04c2241480780c3017e249c94796b7221201045a98b55037a5aaca448e0325163ec4886846d2ef65e1ca838929309612f470c577d9bba5df4855969904c25544acb928b1f622d4c47f892b120a442448d9347235605b40c28f6f26765adca7f88ff2d32442448d816d2b2e4134bdc8928a9ff3e44a7f80772b424c1c8ed820b123250a448e8ed324565844ad691d5048638dc71c8e331fa238647979166a9ff5df447f9109123605b4acb8ebd2f7224a26eec1d121595df60b8977ca1575a64130955111fe24ac0e890ab1bba5a64aa8826129fe23fc49581d129924efc6638905177a27647d8928b1e0655345bd8ef72b2e2d545a98f671b46369c884891b165e249cab7920d27be05b4a1f8143220e3d54b608d05286e43c4af88c9326a6246455c9647109e311c6da93392f822a94b2c91b52a1a60c47c18c5d269a456468a91d09ecf3d9c6ee96992aa20984a7f88ff12560744a6488fb120a23f4acb928b1f622d545a991ab037a48343588041206a442499d93cf1b3a369405f80772e364cdc49381850312548c105820320e212b4255961d23324ac43a18ec3267e3b3ca35899322de21441ee91d72ab259ccbd08e7f05125cdc918823ca8d73b3c47f892b2d320984aa881d100ee36746d2933b277e4a2ca3582eb1e7657d4ad64f67a212246a855c92507be0d3c8555231825e48c412253cf9f2a55bc4934ddda9fe23fc49593bf198e5a64130955103a253248848d051f624a2c7818905177a2decaa68ef71bba02e455c981526725964be089192a0a030c4ec8869279e246c7b3921b188e543405f89272ade585caef8c93165e438c98e8db5154a46d4c1890f1286e565c7c18c5d269a456468a91d09ecf2494855943f1ecd46be4928f67235d3776a7f88ff1256074448288fd2d320984aa8959716aa2d4c807910926764c7435886ab123601040c281892a4624947bd87d11bba23fc49596992aa207441309597120a403c5a9910912360614a918925031201045aa979f1f22380c4ec931b124e41c4255961d23324ac43a190dd22e65b34aac832b068a0a24bc74ddd924e3774b7c90712e02274c10188472e695be64929109123658748cc92b10e865be2a7fc905221257ac48d95972b8a23fc49555eb923605ccb4c84672bd653fc82654c98fa252d449283df215542b647f892aa3ab475411e90ad051d5346a6894c91fbe12f4494549b895a12acbc355df808201fc1ef972d2bbe526c6f49428a5c34b84bf550ab924a12bc03f90ab230a3854a649428a27f02fc9b7578787ce5e1a992d597264a44fac31cb7b30c553fe47f892b2b2e0744a7f571b9b3a3694b8d54fbaa0a16cc807582daa0a1bf48074f83a6de3e0c3d187a503a224a4c1694fb1dc65fcc49481d102f65734bfb57f391fe22dc48297b92fe61a2ac16c929097a09849b78f830f461e943d081d1305a5f8c49481d12b9a05a4bfb57e391fe5ee47e994a5124a24148079489220e3d24a8290c32fc6104c0a194211cf21cf443b929d2e2e5c9ca2492db1dc63982c16c91b118224a425e936f1f061e740e888ff2f723f4c4929191305a4dbc7c1879d277e246c4608929097a074447f8fd3124a46443d18657120a2ef48a094b3095a41c46498d0511f623f4b519321251e21e443b955116f62cb47aa92211a2a1e943d093ef1e1a331c5a097c326725f04b2c935907ea02e4a3893d3227e3e4448e8b8f1b7a3ecc94c868f04f6557ca1192e51dc6464c3508ca5217a41acb8f831b08ee43d4b67955927e20eccadf83852c3a543c80a8c47287a3f3490e8aa52d494d669df8905177a55445bd8b2d1eaa488448d97c326725964be08b41125212f40e88fd31926249468a8cc712322ae49c78fcd26b237244229007154a543c4238c4730de60c488d8929097a07447e98c932aa22dec5968f552442246cbe193392cb23724c1897c12a1e3414bdc8d15277e331c8618721227e40f4826941928ee5c948e8511ba23662644068ca5243d3e0e0e8936f1e1a4efc6638f83194a5a64aa88b7b29b255ac48c8ab910d638fc91091c91682600447f88d10a824ce44948d15097a5ee47e98d05124a324c72589051f9a2ef455297c12cb25f8c48d8b2d2642195c9ac8dc910f223f447d950f271e401c6238e293062498c90f921d31321c847d557e3923207449e094a51e925414bf184132d92446cb8b891d0af2570a8e4d69904c2074447f89052392030c90092731251) (q (ReplayFast.packedGroup 6 0x483c8b88927277e241448f84bd25ea565c7f2836526de43c4160969913b2561c7e9892520a23e0c62e94b3095a5c9cb518b7b165a3d549108d1519263414bdc8bbd194a331cbe193392cb257a4a7a8ffb1f3a46ec9c59057264a02e448e8b91308a2ae480d8fa0a71743c4acb93bf25ea12f4ac38fd3192624145de8b7b1eaa4884be193392cb257a4a7a8b41124e230432b89251a0a247c98d88fd11f62764b4c8ca5198e541c23b848111723d349c592231a4e5334b5693d5110659449958851109e5d645528ab927a24c64b8d5223a77e331c4928c931ff6487465292f516f6488caa99603308a53dca49988ca37724145de92f516f62cb47aa92212f864ce4b2c8927123e565c7f2836526de43c4b4c89d91fa624948288f8318ba098498d8ca5237636bc9df8cc7243a249c48f936f21e2324c5de92f516f62cb47aa92212f864ce4b2c95e929ea2d0468a95971f2a60bc6f9891d171e595455c8dc921c660cc7da97e52bf642e4aa14daf9b5e4efc663921d19263174af494f516822cb468a8ca5124e4bd45bd983523762ae46e490e3269a40147da915929ee6124aa19603041e393c9118b8f2c0936be6d794891be64132adcd5e929ea329449393bf198e4d34802915929ee32a4aa196031caa393c913932f2b7145c68b898869f433e847da4f9d8582247c1309597115a3e7486d93ad2eb611ec16990c31dc63ecc8158f211dde3d9491983f3071a374403e909f238554566528927277e331ca8a4ed9923e07445de92f516f64f94a5795bf2a564b9420996c9171d545685c95152a3a54daa88cf6f2a2145ee8bd8ed912495f965bd92e52fca618a877cd251a4e5ca4a3d8445217609ac09294cea3f331748e84f53965a3d4c48d8f5d23f243bcadf91092d8547e65bd8daca1634d049134e179c2e44c29dfd3bf120a247a913d227216247e26e4cdc9123561a65bd980930c560d607f9834a2432cb47aa97ad26364482831c2011302082ac3cd83130f147469a6915930a647429a8d0ff30024d44c1b4fa1b06657ea6d7d597120a4492acfcb4121fe2cb4b608abb30022decc0489051779561e0e89586addb5ca4a3d807d045e5bb27fdcffb2b3e61e2bf4c28909ae12e4bf4581da72e2ef4a0a92f13039582e03f83df01d9611648e8b91308936b6596891b1ea63d746d6503996f659a481c960aa78f070c9e38daf1f42418a87fd0ad120a565c492891f12520d3c7b9571bb062487aa9bd5372445478e6d294a4a2db49bc9b750a5a14a45b27b2c92305a63d92783cf07123936b697297e4a43f249c90f9698ab47247c0e888ff2b4536ce6d98dac9b4b02fc6d291e2a823504448b4da39b465c6c48f51f9a3f243fa81bcf7b206e0e628b7c851109645bc490899322e5590e17a9642a99f533c48b5319a63261a2a23d447124160bec178928b0bf617cc0b5275a4ea245a7cecf9d123d4bbe977891e9f1b3e3448f5881b1025a62a21d443122d3c4e4278f12a283102c8a055f1818a57c2993d327124d54460e89510a51f4a3c6f1515184c245427b9c8ff1ee53d8e47f8f62a297452cb4c5219923e49bc7c15819957603dc55c5551923e55445bd92211dee60645a0580fa6725f04c07564385ee427c13995929b932cb46e4541596825054b215223a44647e490c90ffa1fe3f0aaa8d5512d3143fe47f90fea43f23fc90f588791fe621a8e8c8ff23a160f647f983cade723fcb794fb591fe3ed2b6dc8ff2db5428647f90a0aaa723fcaa9520391fe480a8fcc8ff23f1550e47f95429fff23fc7ff508991fe4222be3c8ff2f8d3e6647f8f98af7323fcbdc579191fe5e42a76c8ff29d93fde47f8ff6ab0b23fcac24fd391fe3f4ab51c8ff2d4558ee47f963aad6f23fcb5b551191fe5442a59c8ff29653e0647f8f809fcb23fc7f24f7191fe3dc28e0c8ff2381378e43a892aa697249c49088bf269553c626a94f0a823098403b80bf22f13d967b29486a4df02fc93752f5a5ea5a62c13c91910d2609a7cecf9d291205fc8265095924a204484a54438222510abd4c91b22122d0459697a9177a16cc2d4891915762a949cb9410af53246c8848b2d1eaa5f0c5a08dc930122aecbd48f5cb0c74d34c314daf9b5236bc6d88de2a637241498d4e83a0e212bc9428e832c394c6e49388ff12564c6c855977d12421dcc9488ddd263a565c7ff892510961d149ba94b5251d4c6ebbe88bf124142aebbe892111fe24ac85584af124a1d1498d913703a2442448d96992b2e1dcc47e88fb26964644419883d1d62375c97095d9125239fc73b97b91dda3f82855d31b11fe24ac0e8910912362d545a986ab0d625df4490969904c2554445f88fd11f642ac49287452b8e080c6f28f0b2e9e439a98dc8ff12560744884891b16a65a6413095512b2e41c46ee89290822104c7a4818526365292855c8ff1ffd377683888ff12560744acb94b2aefb5df4b4c82612b2e3774482900f21564424af550aba156442448d50abad325df46ee88ff12564efc48282612b2e403c05f80c32156249cb5595f3123260b447d88fd13b201048848e03296a0d3c7b78f83124a050c936933b24560cac9458c4710964d4c17c8f4f1eea4122945cb5516a63774b4c977d11fe24ac9df88fd11f60984acb8905201e030c85580bf124e380ca5a834f1ede050c99d8db121ce42e46638d05194a) (ReplayFast.packedGroup 6 0x5fc0c095109fa74f2c8bc55c5924e247c89f95c49c47388c7e989191ec6246cb4c95a12b2e5ee448291069c470744482891e9ec734549df92f516f63f4c55d8e3f24425a6448c95a1097a565c6528927198e241448f8bbd27a607447b180b9171e5ee4682892519264f84711983325de2d04c008b2d26ca3724be090e32a1e614c48296991fa62464acb891f03a25ee4977865713b2568425e892711a23e0ca5a9088b0a73174c298ffb243a5454afd95529fa7565c9df92f5097a561c7e98c93124a3414482891f26365ee45de9699194a249c5bd8cc71a2a512468a9597097a561c7e98925120a247c47e88fb13b2249c32b88c12322249c46086571a2a565c97a84bd2b0e3f4c64989251a0a5a64482891f04c25ee45de89d9194a46ec3a2884b25263f94948840b08264504be2952b209a541c491955127c2415c160963f124643c41608c5d0826413420593bf25ea2deca5a836509363dbc7ca94a5006e41946dd908f24662ae4ba6912f290e32d4c008dc926ca21141f982f505ee5f042cf8edd2a8243bc850563faa0653b4b1f862b1dc23a0c9e595d71c3e5254b7e8ecd0d3a14d499990a49fcb241448f9587097a565cb4c89271fca0d949b79171124e241448f84bd25ea565c7f2836526de5a644ec95871fa624948288f83296612b4b5191bb1a2a5ee45de8b7b16823e7477b97c32cb24ce4c009121220e2ae2be1d7c325ea2dec5a08e45124e565c482891f2d32276425e8fe506ca561c7e9892520a23e0c62e8c93177a56d4be898531ff6249cacb93bf120a247cb4c89d9097a4bd47f283652b0e3f4c49290511f06317464997c330a62ef45bd8b411c8a56d49b790f129663a0c3a2884b2e4e41042568d0504c24c6c47e88fb194a331c90e8fb51e8a249c9df8905123e12f4acb8fe506ca4dbc16095871fa6249482897270cae3414b4c82612f7223f447d8f8d2b46529486196632d9253ec77194bf2a0e32949df8cc71dc610843498d2520e654daa5fc91d1e9e5d34431902b297e4d8434e98469e8b2cb4a8a95fb1d522a94c058b8f2c3e3d1455c943315a22b3cb1e914b02563bc48505191924246443a2884b26ea4efc97a8b7b124e565c25e95871fa624947898aa523f6488462289210cae324cbdc8905177a247c4ec9699194a331c948840b08264504be2952b209a541c49193e105822d04c1b9339301e5964993950306ca3dbca528dc120ca36ec5969233157232d46e4971aa64f4a4449289211096249c3a288c12c7e4c9c3159028a6eb3f94b93905106ca4dd4a2395d726de18c44558eb50582435444f97951d1e40b4bd3544992362cbc7aa922128924a4420584132a5619aca52816902e20d94ad0926f260e36945a08ab9123a2e3c78497ad21c64ce4be092e530125ba4ade90232a1e3fec90e95152bf639a49df92f516f63d549108905177a247c98d8b412f5a5f0455c90e33012543c493977111fa23ec6528cc72f8a2344ba59193188e2a94b8d4e6998ba554aa24d3bf25ea2dec5978f552442246cacb84bd1fa6324c4928d052d32241448f826126365ee45de89d9194a249c66394b31fca5c9c82895a306ca3e0c0b681432d924a349b7910718ba51245c78b4115725eb48719339301e6024b74965930a63fec90e8e69289e43c4a8a95fb1f69554eaa98fb5188a6184c3296e33079554e49393bf198e248c62e90f11f6939a64928d05277e27644938921188a4644b2f934b1d0639a445993d52aa53aa632b8925233e172c7549066aa2b4f94a8a57c39682249c9df8905123e12f497a95971fca0d949b782c12b0e3f4c49287452e4e4144aeb884b20824a4c32b969904c24c6cbdc8bbd11fa23ec5bd97c32b46441ca5296c9157253ec48e8b8f30023d3c97288632b7e4c648758aa5245a5dc2be1cb410cae565c9df92f52b0e3f4c4928905123e4c6c5de9699124e2dec5968dc92f523d5455c8f4f2f8602e41fa85f30be217a4c2298091f224d847c78f5d206e2a942e593eaa377249c46086571a2a565c9df92f5097a561c7e98c93124a3414b4c8905123e5ee45de89d916f6331c62391bb29e256e46239597277e4bd425e8fd31926249468297b9177a247cb4c8ca5124e2dec66392910816104caff952b209a248c62e8169294a5544be390f1241e2d049379307157260545c7933925ca5964af494f51ff64874a8a95bf269a4564aa18e551c9e4cbcb6d55b9ad463f9482895a306ca3e0c0b696c9251a4dbc8838c5d171e2d047ce90f11572483c77b981526724b94b2c95e929ea3fec90e95b91db25454adf51bb988e249c46086571a2a565c9df92f5097a561c7e98c93124a3414bdc8905177a247c47e88fb13b25a646528b7b198e2cb47aa922123764a44205841322825dc4aff952b209a541c4918c5d27c23e4416090f1241e5f0c99c96592bd253d47fd921d2d6e4efc97a8b7b165a3d5491097c3267259645a08c5d12463414acb8ca5124e331c1b28f6f1f2a41946dd8ab9290e48cc6e48cb52e36411cb6d56b7ad6e53b425696692b4249bc9838ab9171e54546e48fa0acd32d0449182c10826102c5968927277e4bd45bd8cc724e63e548328dbb211e2ae4a43912f1b92438c198832b065e0fccb3497a12ca22e3cc1e51bb988e565c25e95871fa62494482891f13b25a644938fe520a20d947c1936f18ba)))) (q (q (ReplayFast.packedGroup 6 0x6345688acf282658f483185df0c2e5c0478593611ef93e067b18c4712425a64bce93bf120a2ef497a8b7b123e0744aa88e2327c24d4499c96592a1a09848079125192624a46828d1521fe1f448768927198e3e049df8905123e0744b4c8261224a430c9f08657124e230471190ff0fa257fc468965d1c4e36f443c8e5d271e39cc75f8919208639d49e993351ef53e064918c5d1f022a947b18c4712425a64bce93bf120a2ef497a8b7b123e0744aa88e2327c24d4499c96592a1a324c4948d051a2a43fc8768927198e248c62e90f1309e3fec90e934d1ec6248449190f118ba311cb4c979d277e24145de92f516f6247c0e895511c464f849a893392cb25434130900f224a324c4948d051a2a43fc3e890ed124e331c9e992bd050224644348f4f20024744bd493df02e23dba9a6c91d171e36b49a691d122b23494693917b28ba2274a7b947d2c06489c9a0952f2f720d9490893c11dfd3e0687894ed20e242549a493d3257a0a047c089192002104443491d11e9e6114bd4821102e2478a9a4d3bf1a0a331c87f8c4712425a64bce8905177a4bd45bd891f03a2554499c96592a1a248c62e984f1ff648748788aa527c22d04493891d171e36b49a691d122b23494693934922f6517422394f728fa4c3cb019227268254bcbdc92112bf6617cc0595a1217d36b697a8b7b25ca248c552891f03a24f845a08261224a4c6c5de98091b5a4c64adf962b29e24f7c07f97e901fa58bc07b8fa72e6e3e52800cd251a4e41f42219559285e4004aed951c9ec7388c49393bf25ea2dec6638905123e2ef498d81d11ec6311495482612182246c59688c51eaa48848fb8f591ffe43fc3b986571e2643b43e8884b0e8a597cb9d89291a2a2a94af890fd226a341499c96592a1a3b1cacb93e1201e4b445a093d3097e5b0448c8ab93012486c2d790692b9e5f149e3950718ba4e94649934b2b3a60c490f9071254a4744a598365296e349469382c11b82111c70b52d1971e24747638905177a3d8c62293bf25ea2dec8608b2d1eaa48848fb8f59124e246c7ff90ff1e262a9489a93392cb254349548773118a597c87e8e23123e1f4442595f11a2a24a496890ed04c2074498d93e116825b047a998791ec64aa47118905123e3ffc87f87d10ee6430448d8927118a57fc94783651f0561e662e9879274a324ac3cd3bf1a0a249c97a8cc730f260c490e98692de645ec6928d2726925814a7b84472e1a47b4b01952d21614e969d28f729d8f249c7ff90ff0e8a212c860891b118a3d8c482891f12464dbcaff8ec721913ffe482891f09be3d8c954826103a23ffc807817f030224a42058f709fff3ffc4828f632552247c05c910712313ffe7ff8924a1832414bc88929120a247c0e88f632552388c3b990ff0fa2212caf8959721824f7c0b88da3123e07443b990ff0fa2212caf893df2522568a6d1d34b20e23dbca764f63ab2e241448f8f631b462464b4c80b92f8d368e7b18905123e388c49393bf1b46241448f8f6304be074471193bf1b3e0b3c17690ff2436585c883927529f5367e71189051b3e1f44bc889249b3f367c71193bf120a247c7b1825f03a2249cac589052f21562e492884b2b1624a47cf9699117e486cb0b910729f616bc9ef92bf20d2573cbe295072d320744bdc82c11ede529493a807722fe0bd46d04da392464dbcb4c97911d8e368cae289250cd65f143e8884b2b1641a26d0c3952261367e482891f1ec607446cf8da102e23d24b4c4f63920a247c0e88e23124e4efc48d88c51ec636747628d9f26de3e54b4c8261006e030ca9581811b7643fc49487730fa2212c3a2954b120a247c0e8891b124e3d8c6ce936f2d32098401b80c31c4654ac87f89290fa2565cbf4912504f64c844258773124e4bd41978333065a0bdc17a96431cf6467c8bb95932e5a400485e8f61283e60fc7d19042a6431dcc6dd8d9f1f2a3e0c1fa8fa6aa972464aa5921b0b5e41a4aff93212a0e12f486394872a060bd47e9552b923e36846cf81d12b2e54aa7b1d6992b2e3d8c97795ab120a4efc492884b1c46247c3e887732be23e440e88261201e4f8449489270e8a246c46284bd25fa24a4482891f03a25ee432b8e23124e4efc9e9916d24de246416092731d7a4a4c90d85af24a63b24834950721014bf648e92fd252221dc43c91c12c765c9c9be8e01095a3a0c6f992852796559c8c689191d5245a414490bd219d4bf64948905123e0744bdc84bd04c224944258e230fa21dccaf8900f124e1d14462932126fa104c9398f6f2b424bf4a8189191d06425496d966ea5fb23fc97e55ab9c46241448f81d11ec6249442587d10ee657c49f08f91218624a4130900f123656ac9778f6312362414492884b1c46247c3e887732be23e4486181d127c2195c9b088fd04c2403c4948927097a601c948841324e65dc47b788fb2b42540c6d289192c3a3c244349116ab572474c03926f24e55d764938d2711025d729bec4bd2c7637cc9be5807897a195c492884b1c461f44482891f03a2249cb1d94b32e4e37cc741909526fa601a977c905123e0744494840b25de2464ad5817f1ee14bbe494840b1ec62494482891f04c20744883900f02fe3dc2883ce23277e541490d4f63920a5e42a44c9272d3256849b74e239c4624a2a88c4c1123e5444a44584f9242311cc275511a4de) (ReplayFast.packedGroup 6 0x2e468281d126362ef497a8b7b2fd244145c796e92bf642d4b7996ed28f607bc71a818522a1418e8319039045e42d4a3d96f2a8bb2414a44891eaaa32414bc895972aa142ee4938d251a4e42eca2e94cf30e24cb4c40573992325ce478d940caaa3324c9df89291a0a241448f81d11a2a2ef471190ff0fa243b47b18c4712425a64bce892725ea2dec66395512a0a02e489f80c3017e246455c90f124e621a4b0b8e3f1e9e2a94910884d226a43fc71193bf0fa25414b4c8905123e02e448c88691e9e21440e88929018602fc93996a3124e44fc7b1892129e20104815891d24065b248268f951c0e45248b99435065a063cbd096c4a26b44d499c96592a1a3c1c96f88fd0afe31747f08f1b23a2621c6e44f079ec6311c49096992f3a4efc4828bbd25ea2dec48f80b9157238fc9108e2321fe2464b0b8aa5226a4ce4b2c950d165a1f44a8288691e9e21440e88929018602fc93996a3124e44fc6828d1521da331c48e8b911e0e611425f920330662d04c18921f23825fc4a6594b7095a42d4b0f82c11ee248241c390a72de63bec23b824904ee349ca3d8dff27e25174b405551a77e5a64482891f03a22ef471190ff25ea2decaa893e126a24ce4b2c91252c2e2464be395fea24b3d8c62389212d325e749df8905177a4bd45bd891f03a2554471193e126a24ce4b2c950d168209848079125192624a498d8d1521fe43b44938cc7154a5dc487e803d008200dc4a48b2d2d826024c1890c327a64af414084bf12322ae44348f8b243e5ee4937916d24e63af4b51920326fa470476494611dea52dc1c39623095a38949f8887720d24a9c9c79638a1874efc4828bbd25ea2dec48f81d12aa2388cb4c93e126a24ce4b2c8f63188e4c6c5a090ff165a5b04c049831154a5e74a868261224a430c32b8d051a2a43b4493891d171e602c9838dbd2d9e5ab4afd90b52de54c1e9df8905177a388c97a9699123e07449f0935126362dec5a090ff165a5b04c048f63188e2484bce955126725964a868261224a430c8078657124e24a46828d1521da331c4918c5d21e24744b9496ad260e5574939891926fa3d32bb8c9d92ee140ae482891f1ec62484b4c94f103a224a406180bf24e65a8c493913f0172541471192df1e8240ac9078169247e4a342419697050e3d249e68efca41f5a649df8905123e02e448c8e2311fa249c87f87d12a0a21a47a7884d0afe3f8478d8f63227e4b7c62e920f1e8240ac97a892129e22dec55c8e3f2442585c5528929018602fc93990f11a0a09840e8931b1a2a2ef48768c47198e2d049a893392cb2474498c941525ca2b3ca6196d3171e036c095812921ea5b2482c9774abff3d8c49095ff124643c462e93bf1c4623f487f9617188e5a64bce950d19263414482891f2636345487692f5198e567cb9891d0abff249c46090ff1c464efc3bd95ff2cba21e4b955731a1fe249c9df88fb109e195c71187d12d325cc49f585bb0e0e5e14c375771954a3d8c62389212d325e749df8905177a4bd45bd891f03a2554471193e126a24ce4b2c950d04c2403c8928c930cae24a46828d1521fe1f448768927198e5dc4428884d282250bc8bc917726de606487893c927a612fc48c963d120a247cb4c89271c4643fc3e88f82ac7b3174b1e89191c46249ca8e8611105a609ab1ed1d1308a3724a0a88fd02e2063cb1e927322de524495895d0aee32a949df8e2325ea2414b4c891f03a24f849a88b4119264c6c4948bbd21fe3d8c490892716f65dc448e8b8f1c864e5cc048dad2c562344b2e96b91c4d4e5e7b18921277e241448f8c932ee2390caae9699272e2e3c48e8f81154a311cbce8bbd25ea2dec0e895511c464f849a893392cb25434130912521862d0432b8927118224a46828d1521fe1f4487698312cfe4efc482891f04f60a247b18c4712425a64bce8bbd25ea2dec0e895511c464d4499c96592a1a195c49388c1125234141308d1521fe1f448768cc710d203dc9cc93f31e9e45d487885af07ba0f94834947b2bfe47e2b3fcabb2cfe395caff8dbd26be5d747bd96f3208642d478595fb2fce502cb6753c9ad324efc482891f04c243fc428942f154a388c97a81d127c24d445a08657263634544948bbd21da3d8c5bd891d171e4b949e48b8f123a4efc482891f03a25a64130912522ee6064a178aa5188e2484bce8bbd25ea2decaa893392cb2543486193e11a0a4e5ca21981d2cfe5ca4c188e572de636f4c4790b4a793246498c857f1cae20b49e44e57988e2484b4c979d277e24145de92f516f6247c0e8955126725964a868d05124e331c4918c5d269243c48e88e572a39390e9df8e2325ea2414b4c891f03a24f849a88b7b171e4b9448e8aa51ec6311c490979d177a554499c96592a1a2d0449388c112523414130931b1a2a43fc3e890ed198e2464721931910d24fcc7a790f10b5e41a4aff8c5d269247447298e5727a95dc67c08aa51ec6311c49096992f3a4efc4828bbd25ea2dec48f81d12aa2388c9f0935126725964a868261201e44946498657124e23044948d051a2a43fc3e890ed198e4f4c95e828112322ae443493991e9e23f42d790692ee257fc4918c5d21e25ea48e88d251a4e41f42219559285e45e4a8e8f0b2bb55ea69df90ff0fa221a47a790c326a25a64482891f04c22ef449392f516f66114bd49415041a)) (q (ReplayFast.packedGroup 4 0x31743bd94af1f054f86acb979119263d8c9df89052aa22cbc6d48ab91ea22484b4c8e2321fe2464b0b891b008224a448f826103a234543e890ed124e4f8480793df02e23dbcbdc94ed278249d4838926f24c2425448e93492d222344b2e85411d255e4648297909b534bd4aa88f6312425a6448d8905123e074405c8da929e212bc03f83df1b665d42a78c905123e52246498da92d32241448f80b91ec62484aa8891b29e2098449490f12fd260c49df8d05198e24145de8e232aa2246cb4c92f126a2247c98d92f516f62cbc87f8b412d8260248768f63188e3d5491093392cb25e74a878c931b5234543e88927109e46b48e88c5d0ef652bcad08f82b06360c46928d2720fa42ecb9484432ab206d4a295831a77e24145de8e232aa2246cb4c92f126a2247c98d92f516f62cbc87f8b412d8260247b18c471eaa488499c965930622484bce950f0172010468282611a2a1f448768927198e5bcc8e890b518ba612476b88670ef62344b2e85410afe1c84b5c8dc52dad36a67b18c4712425a64bce93bf120a2ef497a8b7b2aa22cbc7aa92211c46246c97893512672596448f931b21fe2d04b6098092a1e02e402094f1125234141308d1521da36a46d8807d2aba043cabc96172c160f74649983128ba5fa483193e51b525a649df8905123e) (q (ReplayFast.packedGroup 3 0x3fdcbdc838f06ca3c849ff94fb1e814dbe97a8927120a247c0e884df26de0d947fb8928a9135a64482891f017224a40e892f509be3d8c49094892906568482594b309560b4c7118ff72f7251c423d8f71070e4ffcb65972328cd5196492807f069e4bd47b189211c462494a3284af07123e6297acf63188e2484711892725ea2decb4c90ff120a5e7487687d1123e2ef468a8d052aa2246c5978f55244236a455c8f5126725964a86979119264f8489f80bf21e247449df90ff1c461f446d4891910d24f84a828f4f108e21344939599299a383c47e9738a3a34744c229597205547469df8cc7120a247cb4c892723a2) (ReplayFast.packedGroup 2 0x10ad2d324efcac39464a77f24149df94891232388cb0b92f5123e137c0e88f6312424dbc1698e230fa2249cb548ff72a2209dc1408929081611ec16092032b0a0e3c9e691310ef64862b0bd617122d3fde48f82611ec64bd4490936f05a6247449492f509be0744a4489191c46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084008000000000080000000000000000010008000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084008000000000080000000000000000010008000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084008000000000080000000000000000010008000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 87, 100, 175, 219, 230, 235, 251] 0x800084008000000000080000000000000000010008000000020000000000000 hsat ?_ (by rfl)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
