import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11c888)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x5a034)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x123816)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1021fc3085f)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14d86a))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfbdf03de)) (leaf 0x1fe37c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1922a44c889) (leaf 0x138840))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc6585308)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf35df258)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1b22644b889) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xdd5b3364)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x107607262)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 21 5 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 19 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 24 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3105209411822042804) (leaf 0x115623444))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbfd7823a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c629c528a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xee5d5254)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x2023f47a87d)) (.fork (leaf 0x13225c49887) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd85a9248)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1822e450899)) (.fork (leaf 0x1622b45288d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x101177) (leaf 0x101dfc260)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2344280d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcd593242)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x820f41882d)) (.fork (leaf 0x15229c51827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf7de825a)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x2023fc788c1)) (.fork (leaf 0x1b62744d81b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe1dbc24e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb4d622c2)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b3))) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x1338b6)) (leaf 0x1e23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 58 0 0 (by decide)),(inc h 23 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1021fc30841) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1821041e839) (leaf 0xbcd722e2)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x70060)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xeb5cf252)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1141fb)) (.fork (leaf 0x13a2644a815) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd5da4246)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x15a29446885)) (.fork (leaf 0x15a2ac4582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xfe5f525e)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1161f5)) (.fork (leaf 0x15626c4788b) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc9d8c240)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b452885) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xd219424829) (leaf 0xf55e33c4)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdfdb824c)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb255d2b8)) (.fork (leaf 0x1e2304588a9) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b414)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 16 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 22 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x15226444887) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xc2d7e23c)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x11221404805)) (.fork (leaf 0x1c62cc51883) (leaf 0x1458da))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf0dda3b2)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x13225c43817) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdb5af35c)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x153876))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x105603262)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1f23a45c879)) (.fork (leaf 0x1a625c4a893) (leaf 0x124e42482))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd0d9a244)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc216428849)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b866))) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12e82c)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe55c3250)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb7d68236)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x10de14266)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 24 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 15 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 26 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13583a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbbd70238)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x43)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xe95cb252)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x107151) (leaf 0xd45a1340)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xf21d434865)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xfcdf23e2)) (leaf 0x1c23746c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x115189) (leaf 0x11de34466))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc8589310)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2a452825) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf45e13c0)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1b22e44c895) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb0559232)) (.fork (leaf 0x1e2304588ad) (leaf 0x15687c))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x108609264)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 10 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 25 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023c4778d1)) (.fork (leaf 0x12e23c44887) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x2a04c02803)) (.fork (leaf 0x1c62ac538a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xefdd8256)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12581a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x103e00260)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1f23dc748b9)) (.fork (leaf 0x15a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcf597242)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf21dc1c837)) (.fork (leaf 0x16e2a453827) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf8dea25a)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1422744d88d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x10215d) (leaf 0xe3dc024e)) (leaf 0x3a0380688ce19832048050))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xb6d662ca)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bb))) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x10ce12266)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 23 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 26 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1021e430841) (leaf 0x114621440))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x7f07e)) (.fork (leaf 0x1822844e821) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xecdd2254)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea15429845) (leaf 0x124818)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3345688d)) (.fork (leaf 0x1171ab) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1005f925e)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1fe3e47b877)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x10714b) (leaf 0xcbd90240)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x15229c14827)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12d8aa)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x13e2744d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe0dba24c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a884)) (.fork (leaf 0x16e2d4598a3) (leaf 0x158880))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x10a60d418)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13222442809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x105147) (leaf 0xc458123c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xd212414809)) (.fork (leaf 0x15a29451885) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf1ddc3b6)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xdc5b1360)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1de2bc5588f) (leaf 0x154878))) (.fork (.fork (leaf 0xf21d434859) (leaf 0x106605262)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a62cc4b893) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd259d244)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xfadee3da)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x4c018)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe6dc6250)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x134838)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 5 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 21 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(filled h 11 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbb56f238)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1298a2)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x13225449885) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xd3da0246)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ce38c33863)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xfc5f13e0)) (leaf 0x1151df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x11d633270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a624c29813)) (.fork (leaf 0x16a2a452885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf3de03be)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1422644a889) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12689c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x119802)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x132834)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 21 6 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x114a27)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11662526c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12b826)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x13225c49817) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd95ab248)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23645c899)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x102dfe260)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2344280d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xce595242)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x820f41c835)) (.fork (leaf 0x16e2a453887) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xf85e925a)) (leaf 0x10f1dd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2023f47c8f1)) (.fork (leaf 0x11519b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xe2dbe24e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xb5d642c6)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b7))) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x10c611266)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 26 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021f43c841) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbdd742e6)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf3)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x12a8a4)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1181fb)) (.fork (leaf 0x1aa2644a885) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd65a5246)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b23244c889)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xff5f725e)) (leaf 0x400708de1b836068060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xcad8e240)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d452885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xf5de43c6)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe05b924c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xb355f2bc)) (.fork (leaf 0x1e22c454831) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x109e0c416)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 10 7 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 22 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 19 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc3d8023c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x9a11406805)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf15db3b4)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16e2644b817) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdbdb035e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1e23a4688c9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x105e04262)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1a62cc4a893) (leaf 0x125643484))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd1d9c244)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19a32c2684b)) (.fork (leaf 0x1d22a4538a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfa5ed25c)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023c4708c1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xe5dc4386)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xb85692d0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x10e615266)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 5 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 15 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(prev h 2 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 26 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1021fc3c861) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xbc571238)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x64048)) (.fork (leaf 0x1822844f899) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xea5cd252)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x10f1fb)) (.fork (leaf 0x16a2744c895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd4da2342)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023fc4087f)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12f8ae)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x15623c4688b) (leaf 0x11e635468))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x1722a44c839))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf4de23c2)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b724c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb155b2b4)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x108e0a412)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 10 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 25 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14e25c47887) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc1d7c23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x5209404805)) (.fork (leaf 0x1c62cc558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf05d93b0)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16e2644b887) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdadae24a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1318b2)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d474879)) (.fork (leaf 0x1a224447889) (leaf 0x124641274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x122894)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xda19426845)) (.fork (leaf 0x16e29c51827) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf95eb25a)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023f4788c1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x128820)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11b886)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2bf))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x10d613266)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 5 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 12 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 26 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1fe3c4778af)) (.fork (leaf 0x14624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xbed7623a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c230450899) (leaf 0x145683286))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xed5d3254)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd75a7248)) (leaf 0x1ce35c63887))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1722d44c895)) (.fork (leaf 0x1622b45588d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1308b0)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15a27446885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x121892)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf21a41c829)) (.fork (leaf 0x1161a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf75e725a)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x13a26c4988b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12781e)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4561234)) (.fork (leaf 0x16e2d459833) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x102a03) (leaf 0x10ae0e41a)) (leaf 0x1f23c474869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 4 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 11 2 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15226448889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc4d82302)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12c828)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1422644b895) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdcdb2362)) (leaf 0x1d632c4584b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f4788ed)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x106e06262)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a62cc4d893) (leaf 0x126645488))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e244)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622a444829) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xfb5ef3dc)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x54028)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe75c738c)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xba56d2d8)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x10f617268)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 24 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 27 2 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x5b036)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x129822)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13a2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0xc214424811) (leaf 0x123896)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ca38c32863)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10c16f) (leaf 0xfc5f125c)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xc6d8630a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2a452825) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf3de0258)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1b22e44c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12681c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1e2304588af) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10760740c)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 21 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 6 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1e23bc5786f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc057923a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62ac528a3) (leaf 0x144858))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd8daa248)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c236450899)) (.fork (leaf 0x1da2b45288d) (leaf 0x151872))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1025fd260)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x19a2b446885) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xcdd94242)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf7de83ce)) (leaf 0x3b83806e8da1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x2023fc708c1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xe25bd24e)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb55632c4)) (.fork (leaf 0x10f1b3) (leaf 0x2b5))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x10be10266)) (leaf 0x1e23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 23 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 20 4 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 1 4 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1021f43c861) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f418821) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x73)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc216428821) (leaf 0x12a824)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1161fb)) (.fork (leaf 0x16a2644a885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd5da4346)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722a44c889)) (.fork (leaf 0x1d62b45582b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xfedf625e)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1181f5)) (.fork (leaf 0x13a23445885) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c628c31823)) (.fork (leaf 0x15a29442825) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xf5de4258)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3605009912c25044018) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb836e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1822c454831) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x109e0c264)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 22 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x19226444887) (leaf 0x1378be))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3a05406805)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf15db256)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xdbdb024a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1a2334648c5)) (.fork (leaf 0x17e2c45788f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x105603404)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1f23645c879)) (.fork (leaf 0x1a626c4a893) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd159b244)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf21a42c849)) (.fork (leaf 0x15229c52889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10716d) (leaf 0x12e8ac)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e478881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xe5dc4250)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x10de14426)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(prev h 26 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3e841) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc3)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xe9dcc252)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x13a2644a885) (leaf 0x128649490))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd4da2246)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1021fc3c877)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12f82e)) (leaf 0x1c23746c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13623c4688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x120810)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf4de2258)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdedb636a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822c456831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x108e0a264)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 13 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1e23b4688b1)) (.fork (leaf 0x14e23c44887) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11e88c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10a20c02803)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf05d9256)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b817) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12589a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x131832)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc74879)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122814)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x820fc1e83b)) (.fork (leaf 0x1ce2a453827) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf8dea3d2)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023f4788e1)) (.fork (leaf 0x1ba2844e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xe45c124e)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x11b806)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2bd))) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x10ce12422)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(prev h 26 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x12621441803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xbe57523a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822844c891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xecdd23a2)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x16a2744a885) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x124898)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1422744c895)) (.fork (leaf 0x1622b4558a5) (leaf 0x150870))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x130830)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x139842))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x121812)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x820e418829)) (.fork (leaf 0x1131a5) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf6de625a)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x13e2744d81b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe0dba372)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb3d60234)) (.fork (leaf 0x16e2d459893) (leaf 0x158900))) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x10ae0e264)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 2 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1922a444885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc4581300)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a29451885) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf25dd3b8)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16e25c43817) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x2023e4788e9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x106605408)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x126645274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd259d338)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15229444829) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xfb5ef25c)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xe75c7250)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb9d6c2d6)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1348b8)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 24 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 9 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 21 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbb56f2dc)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x60040)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xe8dca252)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x127e48276))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xd45a1246)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1d638c35863)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xfcdf225c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3103205409011221842008) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xc7d8830e)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf45e1258)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1b22844c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xde5b524c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x119882)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1328b4)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x2023c4778e9)) (.fork (leaf 0x11e22443883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1201c02803)) (.fork (leaf 0x1c629451883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12b8a6)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd9dac248)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1035ff260)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xced96242)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf21d41c835)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf85e93d0)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1422744d895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xe35bf24e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb65652c8)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2b9))) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x10c611420)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 23 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 20 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(prev h 26 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021f430841) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x11d80a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7c078)) (.fork (leaf 0x1c23045089d) (leaf 0x143856))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xec5d1254)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13225442815) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd65a5348)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1131ab) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xffdf825e)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xcb58f240)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x720dc14827)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x148860))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12d82a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b9370)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11a804)) (.fork (leaf 0x1e230458891) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x10a60d264)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 25 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x19226444885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf1ddc256)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ae2644b817) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4688cd)) (.fork (leaf 0x17e2bc5588f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x105e04406)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1a626c4b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd1d9c336)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc21742884d)) (.fork (leaf 0x1622a452889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xfadee25c)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x42004)) (.fork (leaf 0x1ba2744681d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xe65c5250)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0xb8d6a2d2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x10e615428)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 24 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 21 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(prev h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(prev h 26 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3c841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820f41c821) (leaf 0xbc5712e0)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x6604c)) (.fork (leaf 0x1422744c891) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xeadce252)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd55a3344)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x13a25446885)) (.fork (leaf 0x15a2ac5182b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xfddf425e)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1141f5)) (.fork (leaf 0x13623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc958b240)) (leaf 0x1f22e44c839))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x820f41081d)) (.fork (leaf 0x16a2b452825) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf55e3258)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e22c456831) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10960b264)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 10 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 22 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 2 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 25 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x13222443885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc257d23c)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x9211404805)) (.fork (leaf 0x1c62ac51883) (leaf 0x14585a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf0dda256)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ae2644b887) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21dc34839) (leaf 0x104e02262)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f23d46c879)) (.fork (leaf 0x340580a012223044010) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd0599244)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x19231c24847)) (.fork (leaf 0x16e29c43827) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf95eb3d4)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023f4708c1)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1288a0)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb7567236)) (.fork (leaf 0x1ea2d452895) (leaf 0x63e))) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x10d613424)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 5 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(inc h 24 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 9 2 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(finish h)⟩⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(prev h 26 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14a23444885) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1822844c821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xeddd4254)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd7da8248)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1722dc4c897)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1015fb260)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1f23dc5b877)) (.fork (leaf 0x19a27446885) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xccd92242)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf75e73cc)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x2023fc788e1)) (.fork (leaf 0x13a26c4981b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12789e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb45612c0)) (.fork (leaf 0x16a2cc51893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x10817b) (leaf 0x133836)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 23 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 20 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 60 0 3 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x19226448889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc5d84306)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2a452885) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c8a8)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x13225c4a889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xdd5b324a)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x2023fc788ef)) (.fork (leaf 0x1622bc568a9) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x106e0640a)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd2d9e33a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1021e430859)) (.fork (leaf 0x1d22a444829) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10616f) (leaf 0xfbdf025c)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe7dc8250)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11c808)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 6 2 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 24 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 21 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac5548aef15da28a451580c709d223ea7d5cfa31f562baa7d1cadd1ee62b7a7d5cfab1f4a3ea456c8adb15862b147d18a75152637fc55d8fa7955225345554dff95322a927d1cac5158629ac4a48a6c9f533e947d48a7a9f4b3e947cd8a649f4b3e947018a549f4b3e847d28a449f573e747d54fa19f3a3e845194f9d9f3a3e7c50f4f9d9f3a3db47cc8a09141627fc50089f113ba275c49889d89f573eac7d08fa51f523e6c7018ac115322a9455f8aab155228cc5228a5514ca29ec5498a7514ee29ac5368a6314a6290c5188a291456032427688fa9f533ea47cd8a669f533ea47018a569f533e947d48a469f4b3e847d28a369f433e847cf8a209f433e747d08a0e9f3b3db47ce89f29edb27ac7b689ec9f573eac54c8aa69f573eac7d28fa91f36380c7cf8f9d152a2a5c5408a831f46288451b8a4714ae299c53c8a7b14da299452a8a451466287c6ff89f31412280425f88f89bff27ac6ff89ec9f473e847ce8a0d141e28044f98eab13d93eae7d58f9b1c063ea47d28f9f1f423e747cc8a7d14fe29ac5338a57148e28d451b8a291442283450789ff13ea00a44eb89dc9f4b3e7c7d28a229f3f285c7b78a189f573e6c7d58a689f37296c7bc8a5c9f57380c7d58a589c07292c7b88a4c9f573ea47d58a489f533ea47d28a39147628a45118a171c0628627d5cfab1f5228f27d5cfab1f36289a7d5cfab1f3e28527d5cfab1f4627f27d5cfab1f4e27a27d5cded1bd627527d4cf9b1f4a28927cdcf9f1f36284a7cfcfa31f3e27ea7d1cfa71f46279a7d3cdeb1bd2274a7d2cf9b1f4228427cdcf9f1f3627e27cfcfa31f3e27927d1cde91bce27427d0cf9b1f3a27da7cdcf9f1f36278a7cfcde71bca273a7cecf9b1f3227827cdcde51bc627327cccde31bc2272a7cacf951b4d3e5e6d28f959226368a7c4cf8918cd3e4e7c48c649f233e246314f8f9f1231827c6cf8918bd3e2e62e8f899212316a7c3c009130e002a7c2c009130a002a7c1c0091306002a7c0c00512fa001a7bfc00512f6001a7bec00512f2001a7bdc00912a6002a7bcc005128a001a7bbc0011286000a7bac0011282000a7b9c001127e000a7b8c001127a000a7b7c0011276000a7b6c001126e000a7b5c915121624927b4c9131212248a7b3c90b122a24827b2c9091226247a7b1c7f300153d863f8800a9ebf1fbc0054f5d8fda002a7adc7eb00153d663f4800a9eaf1f9c0054f558fca002a7a9c7c100153d463df800a9e9f1ef40054f4d8f76002a7a5c7b900153d263db800a9e8f1ed40054f458f66002a7a1c7b100153d063d7800a9e7f1eac0054f3d8f52002a79dc7a700153ce63d2800a9e6f002c3d180089e6b002c3d080089e67002c3cf80089e63002c3ce80089e5f002c3cd80089e5b002c3cc80089e571d0c0034f298e82001a793c73f000d3c9639e80069e471cec0034f218e72001a78fc737000d3c7638980069e371c440034f198e1e001a78bc70d000d3c5638580069e271c240034f118e0e001a787c703000d3c3638080069e171bfc0034f098dfa001a783c6fb000d3c1637c80069e071bdc0034f01800e1bd40024eff800e1bcc0024efd800e1bc40024efb800e1bbc0024ef9800e1bb40024ef78daa000a77ac6d300053bce36880029de316f40014eef8b76000a776c5b900053bae2db80029dd316d40014ee78b66000a772c5b100053b8e298800a9dc314bc0054edf8a5a002a76ec52b00153b6e294800a9db3149c0054ed78a4a002a76ac52300153b4e290800a9da3141c0014ecf8a0a000a766c50300053b2e23f80069d9311f40034ec788f6001a762c479000d3b0e23b80069d8311d40034ebf88e6001a75ec471000d3aee23680029d73000c23580009d6f11440014eb5889e000a759c44d00053ac622580029d5f10b40014ead8856000a755c42900053aa621380029d4f0d9c0044ea586ca0022751c36300113a861b080089d3f0d7c0044e9d86ba002274dc35b00113a661ac80089d2f0d5c0044e95868e0022749c34500113a461a180089d1f0d040044e8d867e0022745c33d00113a2619d80089d0f0ce40044e85866a0022741c33300113a0619880089cff0cbc0044e7d80120cb40054e7b80120cac0054e7980120ca40054e7780120c9c0054e7585a20012739c2cf000939c616680049cdf0b2c0024e6d85920012735c2c7000939a616280049ccf0b0c0024e65855a0012731c2ab0009398615480049cbf0a9c0024e5d854a001272dc2a30009396615080049caf0a740024e5585360012729c2990009394614b80049c9f0a540024e4d85260012725c29100093926002828f000d391e002828d000d3916002828b000d390e13b80009c8309d40004e3f84e6000271ec271000138ee13780009c7309b40004e3782c2000271ac15f000138ce0ae80009c6303ac0044e2f81d20022716c0e7001138ae07280089c53038c0044e2781aa0002712c0d30001388e06880009c4302440024e1f811e001270ec08d0009386e04580049c3302240024e17810e001270ac0850009384e04180009c23000404080029c1f000403f80029c1b000403e80029c1701a40004e0980ce0002703c0650001381603180009c0701840004e01809200026ffc047000137f602280009bf7010c0004df9808200026fbc03f000137d601e80009be700ec0004df18072) (ReplayFast.packedGroup 6 0x8728a8c71b0e463d9a8a7c7330e620f028a6c8ed100622a28a5c2d505d60c928a4c0bb213e3d928a3c9110f223c443c751458cba1954481810d228705ec85251418222045448d513f84d225b4132511da23a218c481513d920605fc0d4513b8fee3daa89cc261121d44de41b89b5106544d648086391f9544ce0908f68a263140447d512f91f2110439884caa1873ebc03780752186243a896c88707ae2462895c88322531fd4458512786422442892c263121d448e88e91218726447e43e8916a23b414c1cd8916a237135447c51199e563d9a88bc903221605fc482511590ea245a889c2ef2069444687390d92081443648882ef1bfe4434887c6df121d443648882811bfd442e0d38902a2131954481890502fe069a883c3c513120f02882c3c1122d440e29e88fca203240c70b8e15034d43fe29e85a4a1fb3ebc03890cd121d43ee21a8580a1f3172433e50f7921e09f41118260a1eb24640ff8393206943ce47d84ff131e13f2878c9170fb221d2877c1d903ae23ec22e88fea1db243c3fc8f5f0d9d38a609980f71c5143ae11d890ca1d323ec27f89970a01439e409880d1ed541762af905ca1cb115422d891ca1c7258410e50e191fe119c86fc80b0b49437648388f521b7172433950d9903220447b550d781f2152447e50d181e6434286ac1fb1209434e09a88fca1a303d407c88f7219f126c2f950cd91fe201c2e485a4a197126c2a285faa193069448150938fb6424c47e50c791fa158c2df8588a18b23dc49a803311ed41de3ae9076a18723ec3a8851709f142e685c8d1ca18342e468d50b7a16e35d285fd0b91a3d42f685c8d20a17742dc6bb50b99a2e3dfc68c50b79ae23e146b950a7a14e3d9c2ed85faa157240c0ff90aaa16b07ec4825083a10634d2859d0831a6542c68418d36a15f420c69c50ad9a8e0be46a450ab8726069275fd06f0ba23f12787c8fb09f213f47878ebf1ecd42a67c18336a14f122424e8f66a14b06ac481509b8722426a851c2431219426e7bf909aa14304dc47e509f817e241284ec9070a2219ca84dc2ef055d4266120890ca12f1b643c75095847e2432849c7db0fba04da848d02b10ea3d0c3e78f6aa11f195433c508d8b5223fa845c569023e240a844c5110ce5421e7c1836f066d42163a2874d1ecd420e6978f811a6142061c5907f9096240283ec34d066d3a7e2008e9f080941ee1aa87e311f941e643d89169eab15dc2a38535106220bc7a48f551ed541de40588a8a087410c0c985f2a0eb1db47b350738e921d647b3507191fa03c40868fc4a0df05a42e988fca0db240442086430bed41ae03788f69c5323f409981351c5241a67478f68a0cf114c280506581b6145447d5063864225dc6ff50619e323d9a82fc7671ecd41762b38f6aa0b71f343eb8f6aa0b307e41038fd2a0af25ac10e5055884623da829c85f10b2240c1ce8918a0a31f84370882ea09f11042c0504d8a9a14dc7b5504b908222c2824c385071622c2823c5410a663daa822c13f02863da2821c0f90a9e23fa820c407123140fe7c28f68a07b0ae41598f64a077204c3e28836a07323fc2c785370b5540de47c805300b623dc24984caa06b101448c5033837e0d541e05031892617ca7eac9071faa19ca817c0d901ba40b63398906a057245c43d89bb10f140a6122890ca04f377c6f750259bba37ba7bbcf7719e1408e7bb8ceea0433ddc676501f9eee33aa80ecf7719d13ed67da8b98a0373ed45cb50199f6a2e5280bcfb5172540567da8b90a0273ed45c74fab9f562c8a7d6cfad161d40467d68b0ca01f3eb4585500d9f5a2c22805cfad160d3e8e7d18ae8a0133e8c57350079f462b92802cfa315c5400e7d18ae09f533ea456b50019f522b527d2cfa515713ffe7d28ab69f433e845464ffd9f422a2a7dccfb914e13fee7dc8a6e9f373e6c5304ff99f36297a701ce0314a13fde7018a4e9f3b3e745204fb39f6628ba7facfb314593e7e7cf8a1c9fe73e7c50d4f6d9eda27c27f8cf6d13dd3e667cc89de9fdf3e644ee4fed9bc227227f5c91511153fa648a884c9fcf242c3444fe5922a17827f1c91307b53f86489839e9fbf242412b4fdd921208da7edc91303053f66484801a9faf23dc017892700613f5628f88f89fa719e44834fd1806e23da7e7c1a912053f364808fcb8a7a17ca7e4c1fb12093f1e06c88f911f6110424684ca9f8b04f447e4fc38dae206c41c4fc18ac215ac7b54fbf921a088c13e823a9f7b243436e86e7121e088c11d4fbb8ea622a27bbcce51eee339a7dacb8b1eea2e326ffc31d12213ea67d28abd1f5237fa7d2cfa11f4a3ed27d4cfa51f522a4a7d0cfb91f4229ca7d2cfa11f4a29da7dcca6b14da3ede7db88fb092223e27dbc09d11ee125c47c4fb5951e2a645514fa19f423e6c5314fa19f42380c5294fa19f3a3e845214f9d9f663e745184fb3945228ac7d7cfaf11f6118423488f700ee23fa7d7c07300f623dc23288fe9f573eb47d58b109f5b2c0c7bd8b049f573eac7d48fa515fe2bbc54c8fad154a2a445498a8314ea29b425e88f89f5b3e8c7d58f9d1f42380c7d28f9b15fe2a645808ae91f622b5455d8fad1462290c7d78a5314c629da7d8caef15da2b0c4a88ac49f5f3e747d08e031f362bbc5768abb157a2aa45558aa3151e3eb45188a4314a6298c5398a6b14da031427388fa9f5b)) (q (ReplayFast.packedGroup 6 0xc9448852b98b0623f295bc58b11f94ad62c088fca567161447e52b18b5a23fa957c4fd11f54ab627c88faa557109447b52a9899623e2953c4d311f14a962fa8900a54717cc48052a18b0e23f294fc0cf11f54a76132890ea5370c6c48852999efa0a7a94bc26b121d4a561918910a52709a448752918f1e2442947c4d111f14a3601788f69ee33dc4237528b8d5e2432944c6ad1219481e7ae9206a50f23ec3a992858a2e13fa941c28104fa20bc3e8890ca50310e447c527f8f9e447a93eceed102a247293dc6c7121d49e67be8704a4ef07e448252759036207448e5273922e103c1c9921aa40f3d3490351bb91fa189482e8588a0a7414c8dd527189f244c47818f23241149be480848d0c7e3f32936c8eb1f753db67b68a06a4d73db450251e7a3ce2e7a934d1e71741499e8f38ba2a3d747ac5ff5265a3d63002931d1eb17f949866118c26a4bf308c614525d984630928f2d1e5186d496e8f28c38a4b3479461a51e3a3c6344292bd1e31a1d47868f08d40a4ab478469f51dfa3be35b28eed1dd1af9476e8ed8d84a3af475c6d651b1a36236d28ecd1d91b89494e8f38ba4a4a3479c5d3524fa3d6300a926d1eb1809492e8f58c06a493308c6155247984630b2922cc23185d490e8f28c3aa483479461e523fa3c6344a91ed1e31a2948ee8f08d42a47347846a25237a3be35ba91ad1dd1afd48ce8ed8d86a463479c5d4522fa3ca30fa916d1d91b8d3eb67d68b20a457475c6d75229a36236da7d5cfab1675413e47e863f209d489e2c9858f1ed548961a581170275414e1ca9053122d488e1bb83791ed14886417921d0baa23f290fc8030b9220ba90ec167242a23fa90dc3c5122d486647e85831da6160290bc73311f1485640185cf105d484e2e88580a423215c88f4ec1920217e476085f2a3f723fc7d985a91daa47ea905cfaf241644c43a59208a3ef23f42a291f6a41f1d2c8be520d887a10c448e520b9f5e01e427c50cf9202190486752099d923d9a903cedb1ed54816400890ea40724042ed84870bf5480642385f2a3eb240487391f523ff17642fd51fd850a20e44d3917ea3f73d747b54fcb9f962402842c7192109471e48085db238d447688e83f311a147e647f853f08ba3eca8fbc8fd0c6243ea87bc90f00ea43da8fac5470a6a439a8f9cfaf08ba119c87b88f6a3e3080432f8902a3df245c0df8353077d47b60dc81bf1202210448b51e9863e2442800c74f11ae22b27d4c249049e246a7f7c3cd08093e667d7807522bd3ec60f590dc9f3f23dc017892900693ece2d288fe9f472a645504fab9f563eb67d68fa31f423ee47cd8e031f3a3ecc7cf8f6d140a28047d888fd1f3223dc02a89fe9f333e8c7d08fb91f36380c7ce8fb31f3e3db45028a0111f210e44ff4fb19f463e847dc8f9b1c063e747d98f9f1eda281450089ff088623e27d1cfa31f4a2a645504fa39f462bf48048afb1f622b427b6cf6d1f323fb44e389c51fde275c49589d89f473e8c7d48fff15562aa48008ac3129a2b128f3d1e711fe2e742e78b9aa3cf2e6c8378b9ca3d747ac48191e711fa47a448081b117f147ae47c8bfb0c6e2fe28f4c8f917f619145fc51e791f22fec3268bf8a3cb24148f28907186607f461851e59866456461851e39a163df468651e1a3c2243c8f189110e9e34f28f0d1e111f634f41728d3aa3c7478447d8d3d05c634ea8f0cd3d0ec234ea8efcd691f0635aa8eecd7b20f635e28edcd811f0e360a8ecc9051b8644b46e051d79b52475c48b90811b55475e6d488431b5546c66d88db3236246ee88e8918a36346c48dd8916a3ab0b8417188aca3a712147b351d1806a24cc01951cf98d21a0463551cd9906321434c868f1239472e29e8580a393458486951c7890e17da8e2c3c912d20efa8e1c61d1205470647f85c521fd46fe7c08f66a37b17740bf8902a37736c41ca8db2a37317ec48051b39ba237528dac1b707260f1a7accf591eba443c41991b511f646cc48385c911fe077448251b383a624128dad1b5120e46cc8dbc1d5120946ce7ae8f59221e20cc41c89a711fa3d848da890702de46cc8d7890f04fa24343ec8917037e106410e896b120946d628888f8a1a303cc8688900a367038428c8906a36336c48298db2a35f1d7445651ad922e06dc1cb83c2a357133c47c51a987f20fdc0b151a7821e04747b4510f8502443a8d2c833134e20e28d1ca81096a2a0a8d0c6db1071467e20c8916a33b06fc48b519b813e0a7a8cccb250ad22c9a8cbd07b106d465648786cb13661b228c9c2d705b63d928c8c42111ed462648c911d2311463e15e8916a31b08f44979028a0f71f7483d8916a3173e7c7d95189919e24628c3cc690d0e31aa8c2c2b11bfd460e18f831b056e45a28bfd17f1065460672d910aa2ff0a1489b890ca2fb128c2598f66a2f70f547b2517991a22462837c16b20de241a8bbc6cb121d455626688f8a2b345648aa51758a2223ea8b9c91111ea45c6370878ea2df243c132893504d545b632a890502e2240a89ac901108244d28b5c09f012e45a617582ef1ec9459e481861f133e185a867c545219d459605880b31ec9458e36d87c71075458608b810d1ed1457e2d485a51eba41328aec90307260f028adc17102fe17ea8acc207120940de2659037088a24328abc2030412241c8aac6571205454e483841103fe) (ReplayFast.packedGroup 6 0x462e935918a9f4749ac7d1533da4d64cf29b3c66911294d963348852a6c71e1c3c253618f0e1a2a9afc78709c94d763c38448a6b720942cb5359904a156a9abc88f11194d564478764a6a7223c2f1535184160e0a9a7c30101454d36180801ea6970e041445349870209629a3c38100bd4d161c0801ca6870e041b95341874608e299fc3a3015d3e961ee83a09f433e847d2533b9f422aca99ecfa126793ff67fe933aa317462c5574f9d9f3a2aba99ed18b15694cee7ce8ab49f473e747d1522da45a37327cacd971f293fee6cc8ffa9c07365c7fd5237a46e363a7dccfb91b1d48f691e8e02a027404c7015339a47a354a99bd0131aa53dde6668f76a4d333349345335999649a2999cc9b19654cc664c8cb2a65f326c65a532d993232d27c4cf89190149167c48c7ea4b7496c63f524ba4964912860d24b218142ce85990c0a6572f0c5ed532997822f6a993cbc117b93ed65b68fb4a3af2dbc7da523b96de48ea7d5cfab16a940267d58b529fff3ffc8044fa59f4a475a7f6cfff23ad462e8c58a9e9f3b3e7454f4ff39b9e37527f8c9d71fe13fd64ec8ff0a453275c9144f9b93b248a28efd1df1b1948fe91f8f9a9c0748fc6aa5257a47e353a8f1d1e324ad3fe68f18d4a9f37478c6a85257a4ae35327cecf9d150d3e867ce8fa0a3173e748c5522d9b7e48b28eccdbd23b13e566d08f949ff7367c7ca4f979b3a3e5a91bcd63246d3ee66b09236a47b340491e501399fe48f27bbcce31eed49a66708f76a047337c811526799ba408a810ccdb2041494e66c9020a03f335c80f525199aa407a80eccd3203948c69188cbca4bb49746525231a4ba32828f2d1e5191549768f28c869fef3fdc63851e59fee31b27c4cc591f11496e62b8f889f2731547c9524398a63e4a7c8cc511f2149066278f909f1f31347c74f8d98963e3a917d22f1f193e2e6238f8c9fef3fdc7c5522f9fee3122922cc212489430660f9244a48f307492350b99836491a924cc19249142fe60b9248a4bf305492f52619826497a85ed0bd24c1496660792609fef3fdc92c50bd9fee3042925cbf7249542ce5fa924aa49b2fcc926508397e24932927cbef249d42c65f6924ea4cb2fac93251eb97d24992857d0af23d5498e5f291ea9fef3fdc93150af97ce3fde7fb8bc8a4ab2f347fbcff7175d47867fb8bb29f6b2e1c7da523b97123ed280dcb85203548e65c1901aa0332e0480c50b796fe406280bcb7d202d40565bd9016a17742ec80a51e796ee40527fbcff723cd42ee5bc8ff79fee2d6a8eecb5f1fef3fdc5a05235968a3fde7fb8b28a3b72cb47fbcff7162d40367fb8b1aa0232be4808500f95ee403a919d2332019402e579900c9fef3fdc80552339fee2bd2804cad32011475e5689008a00f2b3c8035005959a401a915d22b2009400e56490049fef3fdc801522b95963fde7fb8aac9f473fdc5584fa19f423e8a7fecffd1f453fde54e8ff71509462e7fb8a889edb3db48c5526ba4d6462a812cdd9204946c66ed90249fe327147f85229938e3fc27cacf9524513e5e7cb91b09f2b3e549154f979f2e475a91bd2372465477e8ef91daa46f48dc91a51dfa3be477291bd2372175477e8ef90b6a46f359c91b51df9aca477a91ed23d247148fe91f923aa3c7478c8f05257a4ae495291ed23d215d48fe91f90b0a3c7478c8415257a4ae42ca91ed23d1a5948fe91f8d2aa3c7478c6945257a4ae349a91ed23d217948fe91f90bea3c7478c85c5257a4ae430291ecd09247948fe683923ea3c734148f152579a06495a7c5cc451f154916922922ea48f491c9205249a492490a92fd25f24b5498693091e4a4b34964606925ca4c72f8c9314fb59f6a48c280dd01b24a1406680c9252a02f405c9335015a02a49a28f3d1e716ea404a805caf12015400e56390029f3b3e747dc4ff79fee3fea7cecf9d1f353fde7fb8ff89f3b3e747014ff79fee28fc7fa8a031fe53fc67f88fed13b54c968968904a6470afc990d2171219409e6eb90271ba637446e790251bb626346ec531f91f218dc481864f122e19340db88fca41701e490550a7a14e2402714ce2911f940de81b88f8a2bf457c47f5183a3062442848d091122d3f1e0708fc69eab15e47aa5225a44a23f28cdcf7d233546a624688f89eeb3dd48d450fd80de43f28a5d14b122144268ac9108a197432c480531d83a2241a83ecf8320f940ce81989169f7b1b847de531b9f6e02828e8d1d111ed47168e28916a23b221c88e513fa27e243a883d107122d43168628fd09d3f3a7c48c509b8566426a98ccf8105a54c5e7bc8092a62b3dec0765313839a2412988c1a312054c3e2008918a61b19dc483530b8b5623fa984c5a711fd4c1e2d488fea60b19ec48353038cea241a7b9cf730a114c06133890ea5ff08f448652fd877e245a97dc8cd12314be627f88faa5ef00d447b52f5806223da979c13b11f94bc609c88fca5df04cc47e52ed8c32240a975c877122d4ba643f8916a5cf188448152e58c36240a971c5f912014b862fb8900a5bf13ec47d52dd8f22244296dc79512214b663c989109fc3414c7f052d78d92243a96acf7909013e167c287c2a5a73dfc38a52d188062462967c3ff12314b36366890ea5973e0c3d652c9832a2402963c21d120d4b160ad88fea587162447e52c18792245a95fc3c3122d4af61e38916a577))) (q (q (ReplayFast.packedGroup 6 0x4af2a3fd23f246e35746af8d5928123fe2a3eca8122662a0aa3dcc69045631aaa3cc0a501523d92a3bc3cf208151d60a58904a7b303f41a893d8a67b2a6499e54739c32442aa38c80311fd51be47b8223251951b6488827d05be4a6a6f9cdf3123551ae8be91aaa3e3455c8f85469844a2432a33c3971f9d519622e854b1f6550f61a7943ca0ab3b1c82a546391f6117424d92aca8c3052c0a78f68a8bf488c820545d906622f496e545b89b62aa2a2ccd93103e364299ccc97195e331c933926919fa4ce49c48fb918e635747c6925724c233ec8f59253179e330c5da8cab202a32445b08c8519061a5c9e754578ea6512c20c8910a83b0b64a0e544b8eba512c487544586de5112a2acc8512de320aa29cc69046631aaa28d37124c550e6480943911f9513e55580b71551433e4808841219d51365da8bcea1172c9c8458b24a8971d4ca23827d1221512617f82fd1ec93d467a88f6aa88f506c3a9929aa88b0d341c3810527b13fc665c8975196d48a6914841b1fe1510e634868518d551067b590e70f8e20e27edc901237a3f6aa1fccb9196e0954125891aa87b0d2c7b4543b93564a92a1cc625237646e42ec94378f921f4c7b54fc1964e3f045924f439e8620daa1acc85046a320aa19c5f1115150c66468ca6a85f435c2a188fea85b40fc913542b9d0e3a8c7b4542991fa4adc95a87d320b94ace95b89a7256550865e79420a84f439c41b54258a8e14d47b554198db65062a11ccb904a632daa0bcbcf282d50868f59260a8231384a08541f82ce200c47f541d85aa3d92a0dc7610eaa1d7c47d941992220b7c487508b9f823e1c8455417a3d649847c653859f1e32b466492671f1632a46629384a82b4edc7d954138a9623daa08d14909be3dfc7b3540381fe03eca018fb2a81f1f1442d911ea81b44544d792e8a81701ac036891aa813351c3ba8d48a80f3a6c9495405a586481c985540388ba23daa00c91711fa18cc88f92c310b6411a9ffc22122714ff63fd88091ed547c68f88918a7e715c49f953fb9972094465b4e5f9cbe442a9fccec51e2e3d9a9fbcb27234e2c92830cf2720c14fd66a38d4905da0bc47b253f38ada3daa700ce0112354fc66c992231b214fbe24d88f6a7db138426f8f66a7c713649f153eb9c0648b29f4d3c71c054f864878cd127c24f9e634822518d54f965ac814516ad4f8e26e891ca7c331cc9338c9319fa32ac99c8cc31f72494c6ae8cfb24ad4f7e2e5906fa0de23fa89ed13d12094f7624688faa7b745b448282071f9d4f6611090a8a1af435c0838900a31b463448653d791f6117424592aca7ab244482f92d8a7a7243422e846711ee243c9e8c0531f7d442688b910922ae24629e7cb59244e2d5a8e4c92d02024722835c48d092641ac47d53cd93fe4a0450053cb975646f45d653c9893e12a47b353b9997232dc9dc86b312394f1e6c990d91b214f16593811916494f0e179827b25754bc6977895725e14f0607980f901ea4a8c24988f6a77f33d48878cf2a77b124c21b92a8a0bf1dac82f51338156029c7b2508ba11644ca9ddcaab016a2aa29dcccb90d7632da8c4d0e723114ede29c855121cd4e9e9d38836a0c33b0c83053b5a21e09f441787d9121943268b090c8a767417495c51c3a2fa21748e153b190ba3d9a9d7c7cb0faa3daa8e9c49523a54eb62e888fca757439c41c53a99a8e4e5c6a450df88c6437a9c3d1151e8641e29b7c42f11ed478648b873121e14cae7db809925453fb623190cca72f1dfc9cb4e659cca4292919cd93103e36427b6d1db1eda40148078b1d2466402c5a38f9d202a3fb48088b1f16662d347d6900916722d3c8eb8b6924724cac8f08b65216e2efc5dd936f17ae2f4c5e790c1249a493c932925b217242fc9309331248649047c68c7b18ee31cc64a8c91191a32bc6558ca724d233246629386a74f26dc41853a59222449c4b891e8a7471c947b353a187e20fd4885539fa40e20d29cec8e121ce20ca9cdc433096246aa9ccc6950d1a24729cbc7791ecd4e567288f64a72712847b3539185ea0bec48d538f99721adc65b5389992e324c99a9388a71b1f149c5c855223d4e266578cab198e330c9c3d267270b494c67e8cfb2672495c6ae8fb8a70723f48b081b725e54e0647e92f112ba3f129bfc05311ed4df683788fd1d7e24e4979528180aa4a0447b537b9d963d9a723c09501363d92724ce491c8e245c0db903d26f30e6490d537785821cb448b501da03a33da92ed25d19814dd66518cc0a6e7328c65d4f8b98de32227fbcff7191d3e3e6378c8ea4b349647c750bda17a3e2a931d2591f1549965e59264a4ab495493153719796498a85dd0bb1761479e8f38bb0a6df42ec5db5235a46a2d729b6cb4316b94dae91a8b629f3b2d0c5b1500d96322caa805cb19166148ae915900aa007400c8055231a462497692e91e5a3ca3fde7fb922fa45e42f685e90afa15e495692a91e1a3c242ee85d91dda3ba48d691a91dba3b64034919d23324573e8c915533b839e241a7b6cf6d267549ae9358f9c9ffb49ac7fe4fa1a4d63e829b4d26b267548c69359230a4bb49ac92e51e5a4d647927fbd26b1fed48be935922ea17b49ac85e50afa4d642ba92ad26b24a9478693591e0a17749ac85d51dda4d6477291ad26b2469476e93591daa01b49ac8065233a4d648ca915d26b2455) (ReplayFast.packedGroup 6 0x487aa92ced31db64c2aa91c80b2a4623ec0ec8904aa47244447d88e912025444420904b11ee5274a8f8285243e17243e2917f1eb62414826932b21fa54864a5929eaa3f244494a89812535546ea85890f11d2202ca8d8901108222a448c89052096220c28888fb134207740e985c91fa622fc81d8833209a1b147d9551d829640faa8dc51111f60764482505991d241644b58fd2aa3345f49765517928e4b22a85c5c92a154e5e17882ed272e54567bc8f64aa27076447d551192022104818c54b2061542e28f851111f6147448882df1342542ca88890110824a8c7db849311ee01c494f894b1209544628888fb2a1b0764482550b91d21474488851f0a2223ec486946d05be09f494a89811232542c47d950d1209397e7308e5eaa1f4ff47b58883116154360ec8900aa1714f42a5854d0a6e23f447b93d120f6509a86dc8f121b55426288848b25514f469e8890ca937245c0de949b25f94f5e47d851127ad541ea0c93cc9c3338647b24f399e8a3ce47b55505968e2d2459e93c520193a3e3a988ac9d273a4c7479040a9fb23ec28b94fca85f50bc4885503a0a6066c9725081a102210495e550192221d4c96c54ff8ea623eaa7ec753255948f699a8cc724ce33f4661925319f648f465f925119f248fc91b8d5d1abe355c8568ff8a9f74da47fe94f328f9466e1c482b905b208bc8cd54f99cda39cc87a548799f633e491e9486a9ef2aac5549149120940fe9e794c9207d53d66059260a9e72aac84f8aa8a9e3356c8ef8d94a94723dc7fa80171f35403e80794a29cd339a473390f4a9df08cc47b54d399fa48f492b94d2a9d353a464254ed91f6144c9eb54eb891e3d9aa70d4e11221385670a8e1b218953a634b8c82a9cf1c5c38f8f66a9cb413476054e38e6223e2a70c2d505d647a2a6fc2d925353f9e486890f044a3f9aa6ed16129b705cc7e754d99f9e049496454d79202152c24d94cd13564a8a9f3c99f254d514ea2993e711ed535604b8f64a9a735747dc54d1839e2412a67cb2727e62c92a66c9010a96126c952515587de42044574ebda5523af48aa54cb92221d4c28b9290a7974f2c48254c996b22d5ca63c14f12095036a068916a98b240c97389b125c94a5e8b7929d252e3ebc8c8868511ed530e1cb92bca98323e48aa899b235552fe6ae8ffb1ab6477aa5ecf67297732143498c82a32b243c22c91949dd30af48f74ee59dca3ba498554b9929e4b1aa5bc8f9091a144c95451bf894a46faa57c8f9295e144447d81d3120952be47694ae9edb244415982ef1bfd44ce48b82b307224412a57d4af11fe074448254af91f2191c2e294af0cfa44cc0e88904a26723e489989010a7a17143ef8f6ca96b074c4824f6d920223e432384410b1a3db48dc848d11f6074c4824f6d9dde23e432384410bd23db488d5133a4de23ec0e98904a8331b84a0c4f6d91fe19bc32384410b1a3abc37186d710063db28dfc4b7237e44caa59d16d123252cc0bb8904a96740f48b482d523d152c63c6929aa95f073c48254ad8caa240aa55c90307262462a54c46711fd529e8b490f4a94b122c47d50118e361c8c7618f2322a23cac4564fb5a55a3c8c89851958d6a46527b6cecf1f664c2c759891c9d4738b4751510fa21e1b9c488527b921e1b6c8ca927b1e5219fc7b353cd8dca1b8494d547f92220bac89353bda77a23e2a17d10f0dba4a6aa43d487285e51fa9c2d42f290e4e129c4d42f290e4e2299cd487285e4ce29f0d42f290e4f82a21d443290e4f34a178f6ca47f521c91f51e3a90e478a918d3cd288648c28f2d443279a4792917d443279a48ba857d443279a42ba8eed3cd288647728edd443279a476a804d0091f69475e80491d6a477402491d526ba79a49aa7fed3cd1ff9462e9e6918a9f474f347d1533da79a4cf29b5d3cd28864daa805d443201548ae9e6922a9f433e848085369a79a4da292ed443279a4972809d48720253fdea2193cd1fed48f6a43923ca46f50bc91b500da88640327dcd42f1f71477ea1791dea66f521c99b5257a90e495a7fcd4871ff148d69e6944324694956a2193cd24a942f69e69443217942ee9e694432175528ea218b1ca943510c58f4fad9f5a2ce2902c2df240a5272a4fc53d1201527617182e111513c8e7618f231ecd526e1609320a12f24443a79096a933210c1c58916a92f154c08188f6a0b3455c48c86551206416448254958022246aa13c803284d524e47f85cf26155246246862725c141a648b871d0c6a21748154ea39d4641a2a47c8f901e603d448093bd11ed523665c86b9196d522e07780f71ed1522633f92789fff494480f93739fe24dca9eec1e503d64f744804fa791f624443a992f920c24b627d5c179120940267d69009167e2cf47d58b2512b22c9a7d0d3cd1f422b145618fa71ffd3fc66678ff119a1521e6919487121a3494a4493771221522669193231a49521e69192171a4950be6c588051b113eb67d69443a88623dca1788fd162a040c5895443a88623fc58a8553162550be589942f1629510e58990d716294f3647c8a0113fe4f3422188fc9f572cdc7d54fffa6d23ffa9f3d3e728862432783cf211ecd4f661c693d89e173c2c7839190a90b1d4c488548388824aa27a8c8fd086a14fc95a52b9a5e624e47e2521991fa245c325921925723d4488f540191fa4174a00548192e6)) (q (ReplayFast.packedGroup 6 0x4bf28aed07b10e2189c8ae55ab91de22a2ad4d41b09ee4a7aad3c215243a443ca2355a590063eeaad1c8fb0ea25642ad0c8b5106d567e38e88f8a8df3ebc22e937fa6fe51ba908c8db2421525647c89170e3a4a3c78e902a9bf31cac88a4fd191ee3f446fc9494a60b07fc9824e199fa224bc97a4e619ce2398470c559da23e184c96152b991fa458495c5157840e455c481865f123140c68188900a34f23f40299552aaf355e48d353ef9f5e01e403a88fb27de53f2acdc40d123152967d78079294a4ab2accc8ef0e9e22b2a44c4992911565e21c844511ee014c48655958872124c88d559392c64b22ac8c4672559563e48b83532209563640188b0a7d724647f9923327d5562e991872f1221562615e890d088223e2ac3c8ff0ffe4c2aac2d499254555fe48888eb2afd560e47c917d251d560625684a721c955fe488875322e155f6939957b86123a7aabccf8727e545c68b88910aaef41cc9565575869e4582ab9ceb7226145ce488875322e555beab788ff03ae2412ab8d06f02ce40b2ab7c8ed0b9255742f6902d039e24127d3cfa7251d4e168d68f68a013514c8048fa11ffa40148078b351f5a2da491c8bbd264e42cc92d8b4b16ca42dc5dc8bd9210642e49218c7b165e2d1c5b09015176a2f5485890bf248231dc64b932f1f46400c806936d23ce2f448f592611f1a31cc6498cb124d253dc7b2925527f6498c9c493852adb327ca2a8c9caad74c944565569905e559e7a08832aacb0e6415a92beaac745f448191bf22c24292ab0c1bb037a4eb448355138e8a2214456505191d64142aaed55d2a25557e15e89110a3a23e2a89d5131209557648281cf120e144447c555b90065192aacc6d72515555e0f281ed120e172447f5379922e0acc9bc555591fa10dc21c890d2aa70d4c97754d5813e5352832d06511f141be2e7906ea5f7246493a891d0ede4bea7fdc8f90e3a12cc9475339a39e4ce2a39c30d28e552ce4bf94b2a3bf477c7fd4fad9f5a2d42a50cfad169d3e867d094a0aaa305fc0b892a4aa9f154c47b810b0a9e2402832c51f20ca241aa01c0f328054f6e32a93daa393472447e537d8ba24df2938d27111f5548ea918918aa6354c447d554d839e241a86dd0db120d5426a8488f8a92352444805465a8ca23fa9e1d3c312214e6e9cd88f89fdb3fb447f50dfa1be23faa8bd517120152e6a5c8906a7b30db49ec52b9a57223f2aa5c1cf12013f6e7ed8904a5e34bc447e52b3a56623f2aa4c3971ed1551e41a89bf105d551640088a8aa8732143508c82a3a3329c65491d1193d55066678f8f195a3324933890f270a534c6428c8319f6494c661938f27721a847b3553f920e06d48a94f6f9ede2472a9ec80111aa22b2a9dcf15223d54e642094992435520e47c848d22a2520aa91c2052a4554de1a982bd25f954d6a9a8906a0eb1da483a55358ba218e4816553388be4ab28e7d453239e243aa98c511091a4ab2a97c5170ea24a42a96d331271154aea0592c4a70f52641f193afa64a22c283fc8fb0a264ab2a4cd49920fd4cae7fc8d5ea96f23e4220863f296d543689b88bd0f2d54a6483862d0caa4c329f3d3e72551412e15e890caa2323fc03a92c49f572eac7d58baca1934324481551b90161d1c454552387264102760c8e90a22147428f89a111f6244476087312a462464a8d89012a22210447b8803209654a4a86932b012a14dc82693af270e10347b6910f243d5436288851d0a3e268447489011082244447d951111ee200ca4e89052a4201c4a86890eaa53200c7ad9528aa43548447d55298b9223a489b53b1a0a60ec483c549791f607744a5949721193a3621b84452189474664e94551f15382e8b490349c7b0bcc48d551b8a22546a7b6cf6d1222464ca8f91e920b30bac81e53df920645f49725473a3aa0c0c9929034a9670ae4a594e0591ee3f5c94692f500a2381448d4e1f9c3e51caa8dc8fb03b22412a86c8e90fb21b6c90f5523920a144447d952310820764480550b90161d1c45655238b9223a440188b11106144447d89051d822684a91950b0f9641340ec8900aa47220c474851111f6241439889a12a4622049d7950d25c63b7c0ee930aaa1b241428881d911f5548e45a9136aa171cc44748881116a44daa72d4e512013b0628e89110a2223ec4018ec112322434a8582bd0e6a26842e4952310825434480552391d222c483c88b911f624140e98fd29d83200c486851d1222542c15b82b112e20af439a85111342147c7609522a92f3ebc94f4f2fa046534c67d9165a4a640847f88cbe9d83244447d88e9120a3b048b28f311e5e20f48484ec1a93a21040ec8900a2cb23ec482916510820764480516591f624148b2890d122223a445488b1270e41e488a93251e4222ec829907b0fb63b04a4b951b1202544482688f71f0e3d847ad805327be4a7c7db80951c8e07748369169263246f42e49059211a20cc96793130d8a38d471e8e0b121e088c8e890991c5e3a340a8837d26a205529efcfaf00e201bc48793070eae4f7c9788903238e4ec2a8dc90503b223ea760c8fb120a076447d890522ca240495192e31d823edc24c91bd253e3d9c0ee8faf10ba4c244819227040a4c4aa91c911057a1cd447488fd2a461f6c88a55239082241448081d911f5542e486851d0a22268428f950b121e548ca8d5527850a) (ReplayFast.packedGroup 6 0x7744824fb19f6207c447f53db8946454279dcf3b0b9223fc0eb89049e7723e479d88ed27b640b40e78904a7b7144447d81d91209455e36d8801105d3cee47688f913423cec8ab863b120219249ed8e51120952ce1758408a8bf517c48c53dba2b24f6a79dc8f90c76172447f8e5b12094d0694e8ea7258953be34294eea2af455c9a088fe9cb7075c480534191f218ec48081d71209455e2e491569fbb3f749a0837ea2af455c47c862d12060e4c48c88d9120a394647c863b120226840e79302a2af455c47c863b120224140eb880311fd455e98f88f90c76191c47e862d12060e4c48c8901120a455c72888fb03ae23fc33586491342396c79d8f351e5a3e2497e949b296644dc48682bd122254044618e8e9f1341eca134e51920a07644804f3b920a455c47c863b1202191c47e862d12060e4c48c916d1cb6075c47f8c0b0cda310432c865b0cd62f845e3864913424c7c54c88fb1586500c9648f3b1ca23e24a43c45d1cd715447d94f8991fe3edcac8890f11f64efca648b71181624141cc88f7013e025c7b283d91f1209347fa8025004639ac9898e9d029e4494985941b1e7e22a2735c90f11f650447359287280e4a0c488559191f61d74ac84f899f562bbc7d08b3f294223f49e28b3316962dac91c8bbd17ae420c85c924316ca42dc5dc8bd3216242fc9208c7d1586027ca7d9005201e2cbc5a38b61202a2ed45e791eb24c23e3463c8c97073253dc8c59003201a4db48f3937124c631d46498cb124764ca48598f89265e37241c989191b7640944878cd128a6508c9348cc724ce521c6cd93ea9ca3545c6058fab15de3e8459f94a111fa4f145998b4b16d62dc491c8bbd17ae420c85c924311fe53245b290b717722f4c85890bf248231f47c38dc924764ca48598f89072624641cc8dbb204a3dac828846708ba243c66888f728a6508c7708f9b1ca2027c63b933d20f60d4c8cb94f7192e40144178d9b121a3274463918b265e403cad993eb1a92400c5978d592a0a4ce2728c90f2846514c6688fab15de3e8459f94a111fa4f145998b4b16d648e45de8bd7210642e49218b65216e2ee45e990b1217e490463e9025072636ec6e4923b265242cc7c4891907324bf472894fb29ee40148078b2f168e2d8480a8bb5179e47ac9308f8d18f2325c9978c73266a324c6588cc724ce366c8c59003201a4db48f3937124c6521c9f54ee19dc23b649855487aa2e521a828cfb31daa4c1a79dc90111fa240c0eb88ff11f6500c9648fb7158637241c98919072e414c5f08bc7167e2bbc54c88f91e764f3c828950f1ed6220c4568e8f1e1224447f4884f26b240248b08f691d6a155c22e913123f645e483091972936565c8504eb591fe3ecc985845d0b263d7447b93150042465c85050099ed6240447f88fd11f6500c1a792fd29360af448690090aae4c2c7ae9136a01323ec47f88f908ba10dc89891fb254e41848bc5051aa2e3eac7d094a1278a2ccc5a58b6b16e248e45de8bd7210642e49218b65216e2ee45e990b1217e490463e923b265242cc7c488ff072624641cc8dbb204a3deca1e92fd1ca253eca7b9005201e2cbc5a38b61202a2ed45e791eb24c23e3463c8c97265e414429c8ed51db223dc9838f9b012e119c8c58f65121e334480193fb28a6403499a8c731b364db464993eb23ce32c49b88cc724c6499ca43cf8f19fa521a828d5171f563e84a508b3316962dac5b89239177a2f5c84190b924764ca485992431f122d9485b8bb917a642c485f924118fa31e464b932f29ee23fc48c8fb32616438422e8ee1121e334447b8f9b28a6025c8c58c731b363d948018c9327d64fec8068cb1266a4db466391e724ce4dc467e92631f1e521e65691d1198632fc9299251290d3ceea8b88ff11fa500c6e48b7122ae240c1c9891907320e5c9e28dbb167e2bbc8128a9911f23e0c8b08f69214a4efc79d8fb32616438422d845d08aa052c4878cd111ee2d5c98a9453013e008400c94f7237e42847cd8a831b36465c1a993eb117e231c4868c9d1d1e35248e68d5928853cee79d8f3f116222fc41b5597ab2e4a9a9dfc75b108a22a2a8bccf5221e33caa59c8f92966204c48c4e5b83b624129edc8f929662464605890522da196432d866d188219ac31689030c8e23f49e28be1167e18ec98f8dbb122e3eac577902515324af490d93db221641ec1a994dd29b2562c09481251cb6366c4868fb722023944a8b88fb1586076c0eb8dc911fe2dc48b993eb2992200c90f93bf27ea20dc8288fc30db61b8c45f8d59121e3344456875b237e2a0c95390092aaa10cc7cd927521ca3ad489854b38cd618b4481864711fa18ec98f891707264af490d907b2b1652cc4658905106e075ca3854b392060e4ca6e8353121a41eca598e9f1d4a0f4474c8e59272a53640ba8f65207a3934725891122e6425c89286e111f6243c90f807911fd4e568809394a967240c1c994dd06a6243483d903520820ddc9d38831121e443c370891106120bac81e94b322025362a6ec34f12065374a1e55c1a5a63d9aadfd2c31dba46e2adec8a903aa2412addc1d1120956e62e38fb2ab670d4cad955b782624bf2adac5d10c5619f2ad9c6e11219553e829907b10d64af2a03d4072271435e86b954f11fd3d5e4548f57115d56c645789b9116156be6469253195a330aad6d07b10da)))) (q (q (q (ReplayFast.packedGroup 6 0x473e5e28ffd200a51ec7d08b4b2bf62cbc5a38b67203657dc5eb923b2106492c92d890518164eec9f290b924d6490c80195f3201a4ccc8e7549d9f3a4054b008bcf23d6492492095f52b5e57fc7c6926124be30249b893e521fb4db48f34fb1836a0e4c8404e199c3223daaedd5db03c224129eed07b105d576eaed81d312093ba67748916a383245c15e958eabb7576c4ce890711da470481788ff03ba24128e0d1c1120951368ab890ca383200448381dd1296267447688ff0b9240b426291c12bb651347608917081a143428e84bd098e3f4c9ee8fb1091a12642438fb7181643f42f285ef0a9a14dca4e95b12a36525c9928f611ece3fac775904d11264d9c9b186670cc2219486692e51ea6481c7a392d310760be47798782a19b245c1c981b72222465c8b191052abe243287ecc4103b22f140ee8b71091a2b149dd9369200a51ec7d0899d120e23b447f85c9205a12f45418a9924d6400c8058b4d2bf648e4afb8bd72476430492d8801129613148e08dc923624f748d98ec11b7648b4aed944d122e103428e8d590a1a146c2638fd3215a3ec424988f70932121c7db90fd219a4c2ca9095a91dd60b7c90291d52bca333ca4c88471ec24d64a5191db16922d9cacb95f917a6493485c92432be651cc4818bdf299e42c49b590bf202a4904b0095f5179e325c8f5932f24c23e34aff8c93196248d493491e726e2498ca8b8f8f195a47446648cc522ca499caf895ef24ae41ac6ae8cb9271e4ee48ef86c10d863d9caa18d5b1f163fe4afe92511ffe327c34886b10f8e1f7cae48b3f24b948d6a6791dd246a2cfc9e787c920b941ae7c78cad23a2330c8b28cbf2be2494492b95fd1aba3fe46ad91dea0bb41742c65473922e10341c981b728e5470647f85c911da26747db88fd2396470429e906b2b524c2c95988ad1db63d84a1b544d923224149eec487093226744838fb111da200424988f7091a3edc0ee88ff0b9240b47e984c7097a146c28693dd2a423ebc87e90510bde1534ad8951b2a1e22e44618f6725a63d148eb53dd8caa240c32c81dd11fe17244a588ed1002576c24c8487283648148ea95e50bde211c44288b9118643349858f6725a611647bf919302fa4c4c913869b0d3a24727d8c90711da26748ac8fd30b9223fc0ee8904a3bf366c8ef55db933a2444aed8fb127ba147448355db9222126424388eb2bb6241c0e98904a1ff23fc2e390fea39f473ca2651d1a39e4742a3dd47b201d545ea8b91cf2a8154b6a8b952ca9a7545ca69523daa2e48f29c4d51727114f2e9e5951726714f86a8b93e0a88751ec8e79517288548c68e793cb28f648c28f2d3cb28f6473c8f2522fa79651ec91750afa79651ec85751dda8f647728edd47b23b54daea3d936aa03b545c80e522ba8f648aa801d47b200549168e79244a4bb473c9e5947b24b93e2e8e78f8aa027545c8094ff7a79651ec7fb4f8fa39e3e3a99bd517266d48d6a3d9234a4ab51ec9e59254a17b4f2ca3d90bca4b7473c92d50bba8f64f2c85d51e7a796479a91dd23b27964ca2993d3cb24764c9ab00d3cb176957fe8e78c72abfb545c67c4fad9f5a2da27d0cfa1166957ee7d68b6aabf34f2c5dc55f7a7962ef2afad1cf18ed57ce8e78c7aabe3545c67d55efaa2e33f2af6cfa1166557ae6cd93eaa05f036448385c9205d57a6642869f1905572e6558c8d1992572aaf3c0f102023da2a18d4bb28615796992880111595206a40921aa6b3246416d93592325578e9dd8904abc3366c7015215871e0d2496051479d82436a835cfaf20d64702aedc9110dba1474aed874f228d4e7e7a3939eabbb20ccaee882eaacf41bcab39214a6b345a49ac5473a8e6486aaefca8124d557767a0915ea28f4b748a38f251ecd576e4009598abb31ca439791ef1219472e8e588fcabaf39f473b906f244620d2971d0d701f64a944ce92e2abab23dc11481012519396648088410c523962ae9c5510a723daaad7d517192e324c6588cc724ce3ddca69938919f655b4ad755d187263f3a909d21311f944ee3ff913a9ccb39947e755cf9222355ca048f2eab9b3234ae5cca71e5f545c797528b857a4c8c94554b1a21e506ca584fffa6ea3ffaae4d3e5279e23fa797ccc51e5d461e47d846725bd46161779184a943468ca3e8902a8a7200c4758e8ea3af20dc82890e6a47724147d6923b23ae4f945b84fad9f423eb45999453120652849e28b3ca8a73e847d68b3329423eae8cc8b3ea7974f2c7d58900a39f473c4869453230e243a91dcb69247549fe48b88e5107a49fa8c8c8f7086e1a0c8c852f1a5e241c4a1e55c78afa4a0497855c584f209fc48d55c391fe435c4af95109f433e84a3dcaef20ca2bb2803cffd200a401c56193bb24d55136a8b890127962f145b0901917722f4c85890bf248231dc9c48c731f1a49849b691eb202e51328c3d18728f623da84bd0d9261d392e306928e9c9b240424692a29cb3176c97051ff920214d48ff54719fea00647cd50759a8e41d46a45597a16e406475acb7127ca2d82a2acc97195e32c464e9455192151ae47c915128d5402692b8ff929e33574a785359872240d2a82c1bb037e23e4480904f11fe074448254b791f21ca4a5b4e519eb63daa827c8fd0fbe171c29e904ea43f23b490f517386a6243447c89110e5223d428e95b320f6487c8b988ff11f6) (ReplayFast.packedGroup 6 0x4e74a1392511f1206dc9e28b4b27a2443c4868c9f165e57ec4878ccf00a62d1c91c90eb21422d9cafb8227045204348b090b7264e40fc7c395f921662d848268bd924b640547a290832c02321485c8bd52662490c85895f3217e32549208caf2bea49a46488cab1992591cb188f2f29a6329caf88c8d24a657fc6618f8d1972498435f91eb28662f145e756319a8e3524461939710925632b33c4132cce2442b34c90503b2241cb2a88f911fe59a4b2089050caa240cb2c96632cca58c44808bc50c76456cb2d9585254646e4488897f081a241c47f9641120a4eec9b4863b213a2b14802947b1f42211c9858edf24a2327c486939d221e439c8cb91b11b9236ecaf594271882302c32a8be1247642cc92d8849205a146cb2d8d5912223f5448191591f662dc44a58e6f036e4f148d692bf165e414c5a695fb247257dc5eb90832172490caf99333205e032c94a8ef3264a220c4619313286e3ce46a4814d02922cfc6428b47192a2d9c65790b72bf22f4c85890bf248257d46488cab19923ddc7978ca7191a57fc7c6926123d62f3cb0090151f3a40348018e55237e2a649354e55921a395454c90eb205249ac02780591c7e2a04713891a9de7443c45691790d8a3bcc78f86e90ec64d54375502f920a23fc7d98faf261640bc16f91d5121e4c9486f931311ee052c0a780532baa3da2737c90527764da4802947b1f424c2c76f9251193e243488790e7232e46c46e48dbb2bd623fca138c0b247642cc92d8d5912223ecc7d78b7111fa2cf4a1b87c916963e1c2c98f611ec64f3cafd9313115a475465c8b6524721b14b2f9295216e57dc6688e6f2bf22f5c7f18bd321060f7c85890b9268e4d2485f9243248257ccafa9333192e4cd46578cc71c7646fc9cb8d49223a4f8495f8f8d1532498493595df23d6400c5a38bcf2cba51ca71dc8fd0136395447b90eb252640a421a8e3b1fbe37d4706805cacd3599447c88ff08262444b2d81ef1201599eb2d81ef1201599648b9663920e23e432488ff246a078448256618dc21f44417508fa11e241a804cb6128e551763a786dd28b949468739136a2cb3e3c8e88cad198a32fc8b292512be257f4804565f9f5e506c27b9520acbb2d847ce8b57201a164c7e0565b920e147431d90dcacb3200c47f508f8c56423ab16c9070c46423ab1dc6e12c755956b2a962cacaf23fc983899126154e4e2579392acab0764482562d923258b4483840d12222404b2a863b11f1595647f960d11f1594e480854b2ca32104951564f9c063b069f88f7b278d58b6b1681d9120958b648b890711fe2404b1683eb1d8223e2b26d0b92485577e9b4900528f62cbc8058b252006065caef5421abfe2d84a10564b910622b2b24cfad247257dc5eb923b2106492c92d95ed26d24014a3d8b2f169a2d9485b95f917a642c485f92412bea325c9978b4716c24054b008bcf23d649847c695ff192656bc658900f24c64dc48f3936d201a400c9358a81150612e425d93b8ac3349acb0c55a99f5e56a29c5c7db1101416e7b5905b27153c5678a8f66a71342c45e79243217e47acaf9924124c24ccc9c45617a006585ab23d26720463fc46615171a2e22442b22c71927a9590e7788662ac833f4c4d09302a2e31ca48b8563f921e3344a1f95aeac7b2c9cabc8b24ac771f1c4185639a00a51eab1bcf4b25a558d69fd95aeac6358c448081d9120958ce65b95aeac63576c47c55e5abca4032acdc8f3122e2354475959aac5f51cc5e7562d920e18f481654319e5e50c47b3562b86de0dac8b0562991fa434c97780f722c1589e7b08eeb1da2230c9ab5625a35a522a9abc6611fd64d5c33255cf9f3a4054b008bcf23d64924a7a92412b9d588e48386550c464c32b10c14b1ed1587e663961d9956499c661961329a5586e0e98904ac33400cb0c547f92220b5ca3f5615ac2a498ab0cd2632c2f4034b0ad0fd26e1584e92995f0ac23400c8064fbd80a63ef2acdd59b1221451e8a389069dbb06fc0b394b8a56f23f495a92b71dba50daaedd5db03a62412b07d5b327b9393e95e8e4f22095836483851d21b940be48388e1205e5484482533999a2243c73e942327e24ce28dfca81237e2a0ab05c36b06de4e0ab03cb5902822d5a9a0c8ff121e0dac9a055db933a2414aed960703ba23fab03c9071222147447785c92059576e482849311ee576c48780711f6e123416f9521120e26740ee960711fd58268df9116ac0f23b48175417ac02505caff508d9d6e4232ae7d5f51f1a3244aff8cab191a3324ae756059b96409aa5fd2571ff252faae7cca72b9d4ace959930aac0749848f58bcf2653580480a901716e24f949b653899f1a57d4aff9388a67356bc701554191ee3e6c7fa800f0026246a807cf8f195a474476dccc91db551c6a3888f6a387240c8e18f669db73ddc79752b393324ac292ed2512bf93ffe442950aaa8742fc83593caa71f42fc835d2412be957364868c9d239a5732a10d0151f1a5804a1055179082245c1c981b72101573665595cc9c7b0bdc71e5235920e23a4760902ca6c72d645ab814d26c551ce80a9600ab2f548c4815359a17e4984a8dd2411f1a57d4a8d51c991fa06dc8e455e5a4d6400aa8ecb592a3a2d5a7a3ca81096e2a0a7a9c393036e4412866cf8d2bfd3dc621f8f70a6c7052448d551babfe56baad8c1fb1209)) (q (ReplayFast.packedGroup 6 0x243c816851b22b235644a595db10063bcc066932521be14dc29e854b278e2cfc47b80532baa58f4b1096491b36380a86fc9052616437c8dc88f70bba014c98995d528c1541ea83965503ba2412a83d50703ba2412a83d00d11f218ecaed88ed0b92200c7ea950727ba5974a4c8847108238ec96091c5037a06fc481960d205a58b4488891928fe0e4494f80cb1c8e4a6c47b854b2cae46e47ac85d91ed61f1cafc529fa01a597442088ed0b92200c7ea950727ba52649608e3b037e4714481962d12320e4447c8905129618ec816851b2c1a2444b2086530ca2427482981bd1092211caed929f28360b7c7799193121e3de481785e71fbe41348b18f4d102a4b949ef84ad232a24727efc8891eb643b48a8917d10761aac8d5502f900618ec2e4930b23723d842ec8f6b0f8e487a94fd29f1f5e5772b2ecfd5201a23b440188f927c22444902863b2bb61724a8389052cba076495190310a9a14dc47b8095013640bab2ed00d11da200c9f08911240a3f542e489052bbe3ebcaee55dfa01a18ec0e9909d2a414f86806965b03a624127eac5c911da40344a78fd50c7623e2a28c90f27f63344a398bd52162491c7869333179e47ac85f94f520d64334a2a96351926331c7ca926723ce514288ed28f132a446a71dd49910824bf29a4d0d70a8a4bba9a3d6352bd53f8e28b8796a52b23f431c854508764a52a65c8ed12221b84a654f1f9e3a3c7a9aad1bd12093c7e7628f66a0530774482533fa67e030a72ad41b07da22a2a2cd62d12313e3e46a9250a6d74da4b1c8b2f168e4daca398bcf23ba479c9329261219a4dc493191d120162d9c85b8bd3216242fc8358c931f1e32b466295fb17ae420c85c8f0d247642cc92d8c97265e32bc934951d28b1403648081d912094e1e401938728be44da87dc8fd0c8e43ea79cc8ed2b1945ee899917aa11f23648475295a52a23f2779c2df121e23b440091d4a52b1f7c9094e89a5fa3a2490d5537aa6e245a825c7df2096406aa26d07b06a65132817c9112536449c8879169273a2462a2cd45923ca407c7015509a502014ca845025a45a46caaf5d5eb20494fae9f59024a36746cc8124ff39fe64092afcd10f243d57de398890cacb34144b2c4df3a5e64bbc71b8df2a8a351448b25509aa1223da91ac9070c9248d27fbd1e51fee32a4662901ea36351c47d15025a04a566c8d855f596ca57eaaf9cb2f1f41572e64a90bf24c232bc83590cd24d23244ae555f19c42386280fd375203d58865ac8b5729925882948d3772521474e47c91d32bdd47467c791d0a447488c89b55ef91f214743169004a9b70434a6d5239886e4f9a9d9d3b311f94fde5b08f9d29924fdcb085467920606c41c39466a03741ec3ed92fca76750dc9d94df9922e192c6fc51819206245c1cc9181220948de8f28cc526ea408c80fd0211f72357491f9373a4ba4dcc80f5291a21e0c549485321a20a259c9605377a6ee4c828f1c57527bd4cdea4c907b10da4af2995d32b266d407680e91e2a027404c91b5337a66e48da7dcd0131f7157f699b8fb8a03f407cafe55fbabf6406a7d6cfad247157feafd92389f433e845a6500b9f422d2aaf6d5ed169548ae915900aa007400c8055259a4b257fa811d0232bdd408681095f09f273e4caf94f919f2257d280dd01b2bed48e691c95f6a0334064afc50b7a16e57e299cce77267139bea0d9496ab4f084cad3505ba0b6245a978c1b725e13ec62078fb0a9bb2574a6e515da63e4572a97d52f12213f9e7f388fcac4f3c94b135565aaca245a7a9cf53122d3b7676e8906a30b46144885215a42a245aa44c72329115656aca88f8aaab10d4aaa5433900a0dc27c6d0d70ab1505ea0d82e6a08752648215421a21e0a1ab20d641120d571e83795c6a903520448b55ada93256b27f4d4991fd155163ae9544a8f72d640a38b56a86b243464f94352b9558be8f58f9d2c5d401e5e78b472011490625293a8a4873eb491c95f717ae420c85c92432be6325465795ed16962d9485b95f917a642c485f92412bea32446558cc92476430492d933324d2356448891bf24a6401c797947b194e2cbca108c8ca02b329c80a94171919494e6a393971a915286318900591f24014954872122f959a6b3494a0ac0332bca2a8c9ea02f405cb0054d3a0c23c9c90492e4ac6345947cb91d8a6c346bc4875267a4ce57ba786d2432be53b6e6538edaa45348a447b53e7a7ce23e2b2ad65503a6241279ecf3d1e194726a1195aea5e341c4978943d23913f9e07d91a6ab9f3214ae74f0da9323c347f393611fd140fe48887290a2655fa802d1ab1346446a82ec63120b95986b309250a8cf240c8b094671ed1591e25b8f66accf351c6a487770ee22472b34cf7d1e8f2a045418f47094a3d9ab31cf83279d5686ad092e8a0bb10d482e5665a0ca560a7f8d61126d9462e54c918aac3b3244b0e5421968e50829b7d36f12395936b2695f29eef3d249745361a6c22142b2ac8ff2b36241c2e49654a4d349a47bb8ff1198d58d64878cd12c6950c69d49430acb33d847b55655920e23fcb2a965911f25994b318dbb2cd2599c48293bb26d2591c31d909d158a4014a3d890711fe59046e491b12cb624446ac897f081a40fcaf55647920a0764480503f9f42241c605865517c2240c86b8c4116e223fc29b853d0a96153447e8b3f11ee) (ReplayFast.packedGroup 6 0x3e4c91d90b3248a41ac64b932f20062d1c5b09473179e47ac93090cd192656bc658900f291a498ca679616a8ab23e421f851b255158be86696112c5e4982b0dd3232b1246aaad8d5b11231577e991958925513b3635e8f6aac77204cb1d4fd3906622fc7475031a57e262c48c4fd5911222caac5c221210d48162ec853b237140066cd8f969db30df47ec8ed921b14d769ae855ca8bb2004a2e9000a7c315cc97250dda1ae03cc8dc55bf8a6a56faaafd43d25e54dee420949926f654e2b06c919072644428a3d07b221e20baa83d50711fe0774482511da23a23e29a9c8fd01ea469a9bdc95d25814e466a393911a914e369c689169e174c941e788b0a5574aac785937aa81f503c48b556b87c255aa7f2cf5b209946f67678905237a180476286611fca4d4c3325029a10e4112a83d50720525952a83d00d2a0e245c31e8905122e074c0f0914711f1541ea8381dd1209541ea8388f8a75f0f9c9d75507aa0e403431d960d209e243415e955f122243740e98904ac1b5834a83900d11da200c9f08911057a243415c92052b1618ecaed8fd50b9224140ec894b03a6078481892a325c240b47e99089116223dc2a68537237a3b3428d9159264a4c4caef890324a24c942e4900d0c7623b40e98fd322b21534a8382b91232586c1c980951c15577e8ac8911201a18ecaed85c90caa180448c91ab0866577c04a916928a9577e2e495df292e01c49138591121e49f48b1560da01a211ca83863b2bb6200c2e488ed120a07640e9902d1fa65834aaf91591222243415992cd1f664c2c8dc8edf1d661814ad49251036e24647378393272956a67d7950711da403431d85c903a640b4aaf890d2c1a24447e981e11296211c7ea88032b52577c45682df264a3d8448791d51ed622fc8b14eb3a01a211c40185c9259a4c2c31d890503b2576c8dc8edf278e23b40e9902d0a363f4c7668eeb2a0e557c4868fb31d664734b06891115324eec9b49089158a58e464e8d59178a48ec0f08dc91882302c4208dbb2b162dc44818bdf234658b42ff8601216649ac48c91b3164e46ac92d90032c2242b491695f308824cc45a495ff167e2d9c5eb8f9d216e420ca398bd321722f3c8588f0d23d642fc64a926120d632bc8668c9124d232346558ca719923cbc6cd8e02a59b541c806863b120a074cb068911056623b42e4902d2abe243442388030a6e152c47b92cd2cbe391c9288e6f92320f548eac8471232548ca8b90d9232d597e0db900d0a9623dc29b95070c76074cb068911057223b42e4902d2abe243484481e11092211c7ea88032cbe22b48ea8e6f2bbe01c448786db27ba545c840891920a6439c8b19179209a4e5c7ac91e8acbf40342a588f70a6e541c476863b0b92074c816955f121a42247e988471faa200cb2f946b1ed6586c45f883b22c65064876561baa0e23b4806863b0b92074c816955f121a24641c9961aacbf41ec3e39517209a220c48c52cda01a152c47b85372a0e18ec48281d32c1a244415c82b311da1724816955f121a3f4c8ac88471006240cb168919259a0254723916907aa515696890d9226d4b36a83900d0c7624140e9960d12222a649dd8903234649ac2a588f70bce23b42e4902d2abe3274486908903c2302c424884716e23f5440192cd28aa22b48ea965f1cde577c038890f0db6542c41d917d23f6481c7a492e4a8ab074c62081d9178a48ec9dd9369201a18ec2e488ed21122b14b1c853d167e402caff8bd72182496c5ef908321723c349999003168e2d9c85b8bd3216242fc835945524d207846e488411b76240cb1691b3245a58344888919215a211c29b93c71ab23f54401946b1ed6533ca74961119223e74655947319922f3c8f59261219a32346538f2f1b36380aa35cf611eb6525ca0c883aac374c94806854b11ee14dc31d81d32c1a24442e488ed1fa6456484495071faa200cb0d9111206a3dac8b1830321db243c03895dea59b40342a588f72a0e18ec0e9960d122223b42e4902d2abe243484488492b16576c7ea8803136a1f1c82692cd113622247b0917d292e46ac16f86ab21d94b3680681d32c5a2464488863b205a0784aed88ad23aa597c73795df1ec63d6403892cd1eda243c3558f792a1651aab0dd3251ec240d41819496aa0f23e4a8389170b92586c91a81e11209541ea83965503ba2412a83c8f92a0e07744825507920a4034a8388fd0a7a17244018fb326163accaed86391faa23b40ec81d31f9644d4ac291b92a6a58344238edf0a1a146cb2d9439256e3dac4818431238a49f48cb565b92223d847ac91d52535541ea83965503ba2412a83c8f9120a0774806863b2bb6541c4868fd510061724476890503b2074c0f0965b12223fb495188b1240a4a6ca93917f1eb63d048264feda01a541c4868fd5120a074cb2d946d121e3fb447b89110b92078491a835311da526477991c50196025404d8903224e45a4a2c4fed8a963fb2779c5c9120a074c0f092352a0e24341a99499258223b480691c5120658b448c838f1faa596ca36890f0c7642744018ef32a4250bc7d795dc9de724140e98c41181617240f09235293247145ef81d9178a2dc49dd9369201a18ec476909d158a58e4b2d89111532240c8d1926b20063e84aff8bd7210642e47868dc91b7658b48d9922d123242b4b208651108e24347ea946d199e))) (q (q (ReplayFast.packedGroup 6 0x508c74f8b652bea0bbc1758bd729ee51f4841936911f22a649259639211249ac92d8b2f0c9258445a38dbb23823e74916890d193a40645e990b1248e3c34999891927e2366c9c38e0311fe2dcca4e5563aac623e2919d50711f6144447c4ea79d4e3fcca4c8385277e3344487923311b23a4c5ab8191178e48ec0c3950711f62b0c6e48389070e259c4828c0b03ae073c47f8b7118823ce4401914d0b9249b47d69325110a1d6c4888d5917ae494c860925b2856456445f86552626240c5f0941121062aac9b49639295a0eec1d482bd056636ec70f88f91532243464e922d1eca558c7a3926b11fa2cfc80193c520162d1cb088b6516c24db485b9450a95b236448894ad2a0e23ec72a8e2f15861d6ca088aab26d258e46208b711f5a2f5c32a8be1210642e4786890322b248ec860925b24a6356447f8dc92576397c7308e7111f23d9491a95631b7623f459f922d278a55248058b2f28462d945a390b716c22f4ca3990b1179e42fc8f5906b24c2325cb0090cd265e331c64995af24ce3e548b2926326e2479c9b696112316528ca33c45d091644c2a56d10f106538be28888f8a857590447c4ea7a9320e1446c890503ae073c47f8f390b922314b2088f89d273a4c0eb89049cf7558c47c4e93870a23b447f88031d2624140e794991e72172473d9137117e590447c4e7b870a23b4a8388fb11fe200c7498905039e0e1c73d8ea71ed252649368911277e243c2e4914d1e7250ac4b3890d04fa0af47179447295a419441b88bf260538bea4c88ff070a541c47d880324da244448682bd277e243c13e88ed1d2624140e78ea70b9238bca158e7b030e0e94a3386552c8223e2a33c3871ed2259c7e794671d2a23f48c691f911ed52b6a8388fb100649b448882bd277e243c13e85c9229a23b4876944710e241948829303072e52b2749c3871cf63a9c7b4949911fe0e14a8388fb100649b44888f39264a17244768e2f2856061c4b38919081a0e3c749945f270e3f3c419890d221e0af4876862f26413a9ea4c88ff070a541c47d880324da24448a6874b0eb623b472a93bf121e17247178e7b070e3e1c74e8ea7298e595c985930711ee47cc8b7890d250657e489b87c71ed63b4c76b8e19123210349c39053072623e4481862d27bd386647f8f39117e24140e78e18a85b531ca164e8b91fe202c23393069c5f07044824e1991fe541c47d88ed100645342e4930709e64c0aa15d42b03822412a15c3871cf650ac70c83a70766061c4b38e2f2082236474595b529320e1447f94c72a0e23ec46c90771d4e3a748a6907b11fe57e42e4941b253a3ebc4019306ab6b075c4824e8b9ed250f474588fd1f9e1954ada4e2f8392241270cd50711f6144447c4e7b870e39ec70c904512094efea8388fb11da5512716c9772b8a0bdc8934e19830e0e144b394991c320ecc1dc83a71c5a073c4824e2d91fe38b42e493bf1f9e23b4a8388fb1c5e26b484e88f89c5f41eca8388fb26064194afc944722994efe0e089049c3338640e089049c33386447f947512ce38b49df890f0b92061c7179049120a57440e7891911b223e4ab1d50711f6191c8444e2f92ce38b42e48e2f030e063c1d48fcf2ac62444315950711f64c8cac494c111f2128c28884b50966577c2478f671f0240f498b81c71209412647f8e19209224141c285c92ac624440e7908f12321034990923511f141261c288ff1c321724ab18911209218aca4c83a521d9558e315950711f6145c47794d1205943b6a8388fb11da4534a239065043240b2824c27d2bf21f7c4865419922237fc17b94189c33259c0c58e2d030e063c1c288fd25e6085c70c89050382052c82493bf121e23fc2e48f7b2a0e23ec40190ed28de3e3c486504991fe1724a8388fb29322464ae8880311da453487684f3260626b48165601992e58029dfc8ff2a0e23ec405846721d9386648288ff101206445e38b711c5a2c9459f95ed2bfe2f5c4b3818b25e6085c62090a111fa4a042e48e2f1cf639f491d8187031e541c47d8ac3070e071c0e0814b2c42302c55490ed2cae2d9486093691f5e51c485b925b2c7238648c58bd3165e243464e88f92c2249345a385111f3a4db49df8919209223641d295291f9d4efea8388fb0a2257443168fbb91da40b2824c38511f248d46dd950711f614442338809188206445e381871b920e241c38967293224647f988d9245a22a48248fbb277e5904a94874b09ea230c6ac9563117e2f848c092a71a92364ca28951522a15746ae88902a1db23fc2e493069d6353f47589286a40324042a39200a76723f42998541276550a647e85d10c5650a2a0cd5c512360bcc6ff54a580ea23dc28894a4a8d7075c47f4f59881a24642e48f8ea72f257c9894e55a9323952adcc8032b71391e7888f19254d579655495e49d7f174447e916129163afab2fc43500ae23dab16d53712194eee48682b704fa087c87551d59a9256ba9ced10f273955260db90c9228a5522982d159260939be54c88f923d649945f091e7234657949b6516399864db4b0991e71f724dc46ae926322c648faad4c435088223dc48680571f7d4ace95988fe9d6746f494752cd8c0a2f7a8b1d25d244f474465f4ff1a3d649945f091e723323fc2725ce4b20f1525e47c903700a657dab0bcfad17ae420c85c900b16ca42dc5e990b1217e) (ReplayFast.packedGroup 6 0x172481650f991f2541c47d851111da43e2a26d41115514836872920d2ae755cc2d754d9a0f6465c77a882e9cbb506c3a992bb2526397473694d49f7717447dd4f2389de446c9548f031e2e3c8a9c4d38912aa4e2447f950711f61724401940311fa191c47c532bac264dd480f925d1ab248fca04932aa593076c4825487a90e23fab03cc0b24c154ce47d875d2a6551eea3d960728794a0e3fe9282a297443c370914aa71337f498f88f90c5a240ca83863b13424e24964817112094b269648fb72b2223fc72d8904a7134e24a6c88f90c5a240c6fe931f0c925134784864711fa18ec4d0890f23ae0434aa58e5b12093c2678492bca3af4e24a6c944d11f218b432386490c76268498f91d72a96396c482554b92060e648298dfd120a302c0b892c92142240c0b8891911b2541c47d88f92a9659048ac90a51be231040ed88ff10062dc447e928125e6384c66893c51b762f1c5f08b3f15862a647db8e47282a220c44288bf27ea23dc87793d723f244c4a7e8fb320a239ac7a38d592ba657b4aff8bd7210642e4786923b249649147fe9639165e2d1c5b390b717a642c485f906b192e4cbcb0092691a923724af59137106e327c7a295fd190a383c7088c9126c632ac5b08cc9202a3cba9fac053226e2432a0ac1db1b9223fc4018b71123245e445694530eb61d2c6ac8f47282a23dc9fa95eaa82b23fc87794149c8f3edc6e4880312322364a8388fb1b762f1c5618a9911f2231c4618e47115a514c79c875b0e9635647a38f67094a4a9c99195eb226e4fd49e98f3d20aa44c28ebd31f11f218b431d94d9123251349c488d9120637f40cc92c923ae5904aa58904a3af3edc47c862d1206067c54083992a0e246432388fd278a19246dd863b178e2f8459f8ac313422a643368c41120a302c72d81db11fe2dc46e488032bd6475c6ac93f511ee43bc735965720a24e729fad5ed1ffa58e45978b4716ce57ec5eb908321723c3491d924b24b642dc5e990b1217e41ac64b932f013e025ca6a94f727ea58d4935962ea3af200c46c88fb29fa3f4c370890d057a4f4ab2bcdbb123224140ed8dc92bd631045f08bc712064f14af6950715862a640cf8a811ffa58e45978b4716ce57ec5eb9083181642e4786923b2496496c72d8b71216e2f4c85890bf20d6325c99788ff100619640ce8111022a0e5c8298cd111b223ec47c90ef27ae39acb2b91f92262475ca7e8fb320a21d2c75b8d59276e49444868c9f057a39ec9b2822121d64a0402c95fd1186391c79c8f671e7a4152afed5ed1ffa58e45978b4716ce57ec5eb908321723c3491d924b24b642dc5e990b1217e41ac64b932f2c0249a448c8d4922f2226ca878f45190a32446558cc91e5e499c65395fd191a3574866925724c2584c8f58cc3179e50fca3980b72bca3e729b2c803181624145e38be112064584b10942d1f0e508c5b0859528e616645e7936523d63fa4930958d275e4334b1391d4a71323e431d85c911fe396c4824f0992fe4afaa26c8f90c7651342e488ff1cb624129b0c80506d64d82a26d4d911f2191c47e86491b7618b459f9507158623ec31d8a99263e5134aa58904a89b2464470944d19a2243c1a98c9d121a0d2c1a7907b12064f14af68bc724762f846fe964122b245b44828c0b2592396c0ed90b31f6e23fc5b8962110063eb45b2913717ae22fc46390831e7222b46a48f090e963d1c7fe9639165e2d1c9c4942327f63da48b08f7b1cca3e24a6a8f3f232243bc47b5389978e396caa588ff16e2076c6209621243e42dc6e4925b18162d843708bd32bd642e4a398d592711536647c862d1206191c47e86490c764c7c6fe840d07264de4a9b91b524362434a6c8904aa7b1d74a9e4f718dc6116c7b854b3886612c495354d9869e240c1c9840d1bfa396c102817111fe5744a6c94dd0b9204349ca83d311da200c91194b2a62b005498a5529921e1d7495651f991f61d6c24792aca517240c93b95d09d7b4c8c15e958929823af44868f670fbe52bc78d928a9d2745a474f4e6b9cd623fa7e0d4410fa220e26fecdfd0b9223fc0eb89049bfb37f447f81d7120937f6a4c83851bfa3f049df890f081a0edc6dd8dc92bd6246410d83b3076a566c7498191178e541c47d8389229a200c79c875b0ea6220c8fc9137117e590447c51f998162d5c48281d716e2200ca8388fb193e39ec47b90ef23f23ecc8288b3f0aa2574ca1394cf1e8a321462088f915321444a94890317c2490a73dd3d11cf623f27e0c3852a0e23eca4c89110ea624140eb914d11fd37f61c294991bfa4efc4874ed59d163b5487054cfa99e3f0448193c511f9483e3ad920e9d4f246455494f7120a0bbc1c881c3039640d26fecdfd0b9223b4753923311f218b4a68902c9bfb23fc0eb89049d4f3a9c48c89031bfa08144824dfd9d4e246448183931d26061c0c5838712ce0e148858fcf1bfa558c83791551222172447f85d111fa4584088962b1d3e4b1471382f3281545568378dfd2a0e23eca4c875311de4554ad59325100a410481a8e371c86389c2e4952b11fd558eab181cf1209558e1c2950711f65264ab18753229a23fc0eb8904aac752641c293bf19a223b462081871d4e2464481839312ce3f3c5f091b31d262d5c0c88bc72476541c47d8ac31b920e241c389111ab242b4ab188fd167e4f1408691612bda)) (q (ReplayFast.packedGroup 6 0x2f5c84190b91e1a57b45b290b72a3651cc5ea90b1217e41acb008bcf23d649848668c9322e633246468ca7198a408c99390c124b6325c9978edb121e333cb0992571aba477c6ad8ff924ba32fc9ba93b91f165854b08926b28b62aaa8c2d1851ec94a8647e92a113264b0a7ddcfbb120d44be47c864b225d4c069c4909c9ff723e431a8ffaa97f23fc22e95d326114dce9ba902126e652fa966d2cd17c1427e7bc9168a50f435ca0194b8ac974a0483d857f25dd521e4049486a7fb4ff4b258f6a9e771df43bd891caacb302c9314dfd921e333cb0b530391f6240424d8fe791f624042a5845d24e246e29c4c649271155de47d84672aed45d647c950722e95136a268aaaa1e746a495156539202541cb29849b11f554be31e9388a393243c66891c8ab472aac9f68aa89ceb24141ea8e75272d400641f875b115142f676d8e029edb1d6c7b65389a712240431d88f8aa373ff4b1c8b2f168e2d849f289049db732546468caf1db5419e47d84dd20cd4926af68ffd2c722cbc5a38b672bf62f5c841901917a642c49238f0d28e62f3c8f592492c0e546a7fbd5ed1ffa58e45978b4716ce57ec5eb908316c240645e990b1248e3c34a398bcf23d649248359601192645cc66492672476492c92d933324d248a47fb8aa9217a4794813d1d1198a4caa7cacdbb1f2a48b48138dcb2002476272dc90f05b209f410f9138a42f257c9625173995a32acab68c8c9fc7417c7f15253a15a494c48c5385922e50f49c254c3922e50f4a618f68a713245c9c4891129fe45cc90b959b122e4e24488950711f6145c47c8e5b2b461324a974e5ba2e6541c47c93d711ee191c47e80fb0c5a240c31d92172b36245c9c4891111f6145c9a7931f1cb643cc1a98fe700a641bc8509303022e043408881152b36244447d851722e24f5c47b80fb122e37f4ab2907f1f6e3ceaab2d59b100655ac8ac88f700a6243c1118903122e0d4c6fe956501f6244447d85171f5e51bc7cf92f7250e027ca6a909f26023da47c1907d27b2514c48281712626381c7e98e6d0492096c8759377075a4b644619627259e4c2c9a881509fa7381c7b48f83121e566c4888fd321d6426489f9377075a399c96c88c32c4e4b3c98581511c824d460aa815326a24d3476c4fd39222443c12f8fd325ba4c64a248918a603427cacd88032ad6243c12693011d3a24140b89312a603566c48b9301224a443c94883e91fa640c2879c8f92a0e485cacd89172712244447d851722e2243272dc63b1cb62412943c8fb0a2e4a1c8798fb726fd45ce47f81d71209485e47c863b242e23fc72d8904a42f245c6fe9389122223e4316864711fa485ca8388fb22e6537428b8903236a2464a8092c90c8e23f447d862d242e4d3c2e496411186514a90bc8e3201a24629a7d34f1202073c48254dd90e6526a9a7c63b11f13db63a58f669dbb0d4c48688070db64f72a7fd50729fd3ceeac98904a97324043218e4ca01b240cacd930511ca46d27f7c2eb1fdd4c16acd890320f6239448b81b70726486c98288fb201a541c48381ff297241bc09490ab2ba244f470e8f3b1dba23fc47589110572036447c91691eda576c88788d5137a41649878835287a20644088f7b269e3daa79dc1e3120d4c1647289172b364c1479d930511ca566c4818917036e0e4c90d8353121a241c0ff94dd242e04a485595d11c3a4166acd88d511d63a7c82c8910a42f485cacd92c720ca2354abd957ea60b23b498288ff263a2412982c90111ca245c1a9890d2b36240c0db83932436485c9828e6929f223b44838edd2c324b1c0ac815720ca55fc15c903d061e0c4c47c94a71ce64a7424695909cd3240c4728901260a245c0db834f11da241cb0c8e69287a45840c095d0ac33059c09496189cd324044818e69260b07fc48385c911f2144431d93049cd32394acd8903122e06dc1c9921b11aa23b44758e9f258e0c2448854f9ac3204a448188e5122e0d3c8b08353121a566c0db8393243623b448381ff258e23e4a7c82b9207d53e683281ff242e0e4cacd88d51d2655fab0cd61911da241aa53d59b11aa529cabf561991ca245c48181b703fe57448558e1d12020e4c89e959b24360d4c486834f20f6586446a88ed137a23ac48882b9207a45a447c94f91cd23a7c87a930f091a50f41ea8f7b1c5638c49a1906f042647a488788351032204486c934fa09a211c952534391f22404a5c92c703e6419418981f503ee56449a1934f121e50cc98d8e8d22de504c94b561983aa2412a59d4b311f146d68da8916ac2b241460593e52c2954be48886dd2a5d3fde7fe963920162d9485b8bd3216242fc8358b2f168e2d84a398bcf23d649848668c9319563eb45eb908321723c3491d90b324b6325c997960124d248a426f8aab1fed5426a83950911f550b6a1688ff03ae2412a75c48329d550b647c950711f6144498f8917285a23f40dc90daa85b245c474931f0b8a23e4a8388fb0a2208448165475a8ea50b2a1acffd2c72402c5b290b717a642c485f906b165e2d1c5b09473179e47ac93090cd19263eb45eb908321723c3491d90c124b6325c997960124d250d480794f72c3137c66f8890503ae23fa6f8cdf1039e2412ab9d0e52ae62472709d1f91f6937c69c488f92a0e23ec28888ed0b9240b28ebc41923ad552e89b9197121a0af49e851d7ab36) (ReplayFast.packedGroup 6 0x4a3c9548ec52aaa3d9c47b8f1d2716469a78fd0650fb2538c88e8f1f11014d3ea5a94850eba243c3a989110eb61d2c472890512d64b1c9a781d1039e075447f88b12ca6172447b93b521da4ddc87c867121e20ef475e88f911fa576ca4b928725dd43c6a4288e521e240ac48688b92b7a246287cc8ff269e43e2aded4470ea624443ad874b28360af48c188f91ef2576ca4a8f66a3ff074c482548591f6074c4825655a3da24040e78904aba723fc22e95d31f6547b68f6840b2caa23ec20888e512221d4c454880311fe074448251edacaa23ec4728919120a47b4a4291ff2b7a1d4c3a5875b122210640e881cf11fe3c5432188f8a0b7327c76d51ab9ffa58e45978b4716c23e745ab9611038e2aa49355163a992458a7b6c11722c258848b1d42322c53c5688a938d223e539478a55bda3da2394ade51ffa3fe190c47c51ff8f8a1f3c472965511f624648f694851ed624148ff95db11f147fe0e78ed7a5463b5c9705485a256220c20b9485116547b6482880303a223fab2ac1e72ca952d6a5a8965120152e6a5a8965120152d6a5a88f929722a648f68b3d11fa4c7c4208847122e36ec0dd81b52a0a2f144818bdf121a46648d191ff278e3db446a88eb137a22844768919236624446ac8dc9188648b415e90ad041e46ac47d8ac320b623fc5b890ff0b8e14f42339439121e24146058f3304fa572494d82d9286a366c701505b83a22412af1d5e32b4623ea7b6c90503aa52d44208917036a240c7b6931f037623e4a5c8847109247b4482917d20b623f48ff965f286e46dc0e888feab533cac97c565f8fea597a7b6cf6d2357074c4824f6d9eda23e4a5c931f251e23ec28991ab121e56a440190cea35752d44208917036a240c47c94b903763db498f928f11f6144c8d589052c36416c42391ed11fa20047ea94392b62597e44488aca35752d442089172a0a243448882bd1eda23e4a5c931f251e41948f688fd235610d4b2f905b037606d448191ff108e435c29e85e70aee15e42b988ff25ca4b9ca62905323e224647aa910f221a4a6c6ff8e671f3e243c40093a722224c941f288ac9f3f23dc111807505b23e7c7b2561ba96a4c7c47d8841122e06ec0da89031092429cb0d8803219d586ea5a8841122e4c7c47c94b92a0a24347b6928f11f6144c48882bd23da23f48d5843511ee4194b2f905b293256a4b0d92c120a647d48fe92ff21d64a6c6ff822704563a4445681d512093a467338e9120a6243c7bf94b51082245c7b688f929724c7c94788fb0a26244482d81bb23da23f40da890323fe211c44e941705d23e947f082f925a61a7c7b58f5f284a52a496b51f59eda52d447c94b9263e4a3c2898841122e06d448181bb120a244482d91ed11fa47fc42391f521b224640fd95b1115a4c947ad92d11ed60be4b1b55b183aa2412b0dd4b51082245c0da890311f252e40dd8905263e416c8f688fd23fe211c1d7961b23ea4364ad88919115a07eca3b561ba96a24148f688fd1faa465aad4d4b51082245c47c94b9120a4c7ca82890d12220af48f688fd1eda46ac947906520b656a413e83af25360b7445695b1232e171c0e888feab634c94a5a8841122e06ec98f91ed11fa23e4a5c81b5120647fc42391f52b62444282dcf6d296a210448b9505121a06d4481884911f252e48f688fd263e416c47d874b0ea6483cac189112c364194a2b505b83a624127b6d4b5108e210448b81bb263e47b447e88f9297206d448191ff278e468c8cc9505193e24345ef8dbb10922a6459e949926ee3db4a0d88a5114e372482d91df11f62b14a838c43294242144888d5928da4a6ca588d9b105e46944878ccf228e50dc8fa948d0e8e4b047ae89192366414c856922d23c6380c2f391cf2565421648188f90f1242143c59202a943240c47c906501b224443c4908524071d1490184a30bb652842b98f5525c9477ea5a8f6d26ee210448b9505121a083ca2b505ba96a47b447e85c711fe07444824fd58b8e074447f4f6da96a210448b81bb263e47b447e88f9297206d448191ff108e3db4a1b91b7219f23fc0e88904a36f23f42e3853d23753db67b687f5236e22b27b6d4b51082245c0da89030376211c47c94b923da23f444c8f6d11fe171c29e94391ec24c2aa12c1d11209478e8f191b89edb074448254b9abb6259448055db891a576aa5ad4b5037624040df88fd263e23e4726853d11fe07444824df991f61d4c83f512991ee243402692f71bf64252ae1c8051002570a783c8b11e0e22a27abcf5722523c1e7818f06ab87570c4874e4d9202393495195dbabb623eaa5ac8f9122e239498f94b511f637e447e81b30372240ca5c91c7292241a4a078ed71fe23db448281d511513fc63fa8ff09bf352d447d820f122e239498f91e1121a1f6c88a8df926ee2444a259425120606cc0d7890124de52e486788ff21ae14d42a388f71faa416c48c91df100a200487b890f05b2418c03a822322d23e7cb2f921920de570c48251df83d222a27eac8e503d23d5aa12c20f296a23ec48b88e5263e478448687db222a4ddca25871d0e4a503c4b288e5120252e48e394251ece1fd47ea51198e964be44598ec922314c8e3a592f8a6ef4ddc99189109fe31ff47b55005a00a240a803d003200e3fc2a50d4a111f13a6ea8d8e9b1b3632dc9248e02a4af302c48293e51f5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c069808906a17b366c79a94e9278e42f2816c90d057a0d4c9e953f9a8724fe488d50d191da4e24868909d03a22412868d38911da41bc2e485d111fa4344816955728361d2c3ad94ff0eba2444487946b244a245c8f0890d26fa09f49a093ff120641a4a758f67120a075c72c53ff921e23f4b1593ff2571489648295570eb61d2c81693890ba223f42e4906f0a22489475f89032a220d4c48690f922a2120c9708ec522393afe9c488fd22fa3afc1a9890d21f2471c8a84ebfa71223f4868851125de4a0475f890d21da446a75fd38922a2075c8e35225aaae1d6c3a58511244a240c2e4938921f22404aed9582a44b51acaab875d121e40b49c485d111fa43442e4906f0a224894a88834f21f2411448092c52bb60dac81b8ebeaa23555c3ae890f2712174447e90d120de582ca88546baaae1d74487875b205a4e242e885c920de144447695071f5e01d447b848b226251ac79153bf8f8e3e12a0cc911081a5062a35c07511ee122c9c488fd21a21444aaa964b2a76482c970946b12095446aab875d121e1d6c81693890ba223f486885c920de1444a83951112be075c47b92c509163ebc970913124163c8caaa9494aaaf4e242e888fd21a2172483788ed120a555c9df88a9121e2014a529216aaaf23b4a8385c920de555c8c28900a05b4e242e888fd0b9214444769507285a240472695db1dae4b8481681b3261a45648de965f120940b69c485d111fa50b448191c71202576c9708ed70a2223b4a83902d122e5254a078e4b0e4a3fec7f89118a05b174447e942d181624149c48b3f0a2223b40df81df1b3640b28ded42d1202255c0db860523794616aed93892ca654c47d7918511522014867518583be24128c1c27d23060b648c25229a452462a938cb4716922cfc8cc9610a4ff41bc2e492c6a25706d4a4053738c6a560a9dac8e527694956401948591ca5214454538ba1ae447488d938b1219552ea32954b11ed582647c89012bb64b84b04928ea057414c1c9902b0c86245aab2cfa32c224db48f393712ac94f6eaed862727cf4f9c9ed911aa02f4da4b1c926b20062d1c5b0961126da405cb008d9b23ce2f448f59261219a324c8b99339199250f4933947124aa498c8e8900f198a4dcc70191e51d82211c5e35239891648e2a80c91111d654029c6c8ab137a22ba728d06f2ace3944419553baa7644528dec8f92bb652548f08917237a4e348958ff11ed622c445c927ea37b241447d9545121e24349aa90d111f2576c773906f120624648de928f22364ddc938872b2502571c9d18faf083e244483d8f791d9223dc13e912325f2088cae1931128364bdc85192931e1637dc731951f1cea38249cb8e2301824cfc056502da05a17245b9930d2a0e3104480890317be588c48c91b32ae2576c47c5571978a4f947d68bd7210642e4786923b2182496c47d92e10c0618042ff8b272bda2d9485b8bd3216242fc8358c97265e55c43a595a9115d55c6541890125c2176c76b92a32ae223ecaa2890f158637245e2907912ba23e454c928f22364474a8d93772502327ca398bcf23d6581c86691731ff636ec91693a30e323c4478989111ab235246428fbf1db623dc7018555278d4e8e9388f07083e570c47b4ffb91f23fec9d15079aa8a33446e489171b72503c83c927f245a3daca738f57278e380c8368f5f122235648348cb9215a2a6c92455118b9223fc837895f2a215946b288900a19f4b144af8904a36f1c8c38d8fb51f5e23fc97c9011120a201482292c4a86f541c47d88f903ca07b498088fea7174a049c550db91f2241c9c4917521b5542683788f9271245d4a8492a90afa58a2b2fc1df11fd50e683292a89e2b1f6c8258916a66f23e4aed8e3b10924ddcaef8fa6a957194c32d94aa9ddf1944777865912064a8448c8393266d56f648095db254543ce8798900a30b53848c25287a9463d92af8ce172be14e7e9cf8f6aaabb55748dc54978c4e576c2fe53e1a7c2446a75ed5db11f13cc67988f37299d43c67968f33299d45ce6499172a71715ecaa9c8fd037e554a78fc53d0a9623f447b83531f79521ea4388fe9ee317347b853018b924c02ab5d59b2ad5578e77c95e2a0db1fd445854e38ea622a2acfd41b05ba22a2942d50711f61d4c9424e2d900a22b27f5c8f711fa24340298446a25b24148968feaa493546c924545d91ae5172a0cd4191c5a244287cc1d711fd570e40195c2a6c30da49b04f718a1e3dc27f7cfef123156e6adc88feac77237cb1d5211a422245a902d2051201576639595d8a5e34bc447e4f099e12245a831d06312214e5e9cb89049e4713ac7915593ab2624029d8d37727613ac6a838eb0a9fb541ca7e55e39dfa578a7d5d00b1f5657caa16c1bd285a06e448350ed80a623dc24588f8aab3556448651ff9f8624329a7c02b28e1466e8cd9168a90b521448081cf1209397685188f70eba39749465485a90a4d3c47c95db0c864194a5a91ff21da43e4acf94e320da073c482506d8eba243c3a98911121a09f43ad874b1ece4ddc47c86432bb6594ca0d906d1cb23b149388903223624147d7841f03a223dc47f822300ae49bc875940711fa0d4495c50f9a90a4d3c47c86432bb652d4b2990650eb61d2c472928f21f241b478f8ec5121a3d9c9c59494a1f3073c48250eda546073c4825653a1ae0634951538b91f2) (ReplayFast.packedGroup 6 0x4724a45529dab96241448795db27121c64a7e928506224fbcb2f93ed253a485c8ad948b1d4a4e5a96ed5072b963f3478295db0a22430c9c492b912221c64a7e92850ea63f9c9f688ff120a597c8dc93551d924e5c7b3956b1e4e4b74415821b21393f36ae58fcd2602434447f4fcd9f9a430c337955bab964344aad88fe9f9b572c28893890cfa172486888fea1872414ae585112712430c33e85c911fe074498650c391ee430c48295cb11fe4c042e493772a22576c9c488031f9a210478289172022244481f8719250a3a3c4868f2b1ece3b2478f81cf23713c7e78f95691fca20ca808d5cb2a0e544442089171e0a526428895db11fe1724401908d26024ddc9c491d7296a4bf4a9c919729b252ac778933706a624347b8911d123a4e4c80893229f9b541cae5951111fe200c28895db2b22243c98085c922b24e2495c914d1e72538c3a59325122247b448b81cf28d6475c9708ed725463f3486b854d11fa469caa5890d1de2444445f8f5b22a252ac2ed9356a3db47b492a50c391ee430c4868c9d230954a6a8395cb1f5e01d4a94565f9f5e597a8c2d5cb2a0e461448b951127124ae4aed851121a243a4a9a88fd2ade41140db8903223a1804907890523724be4ae19010a08b41144824f6fa5f23cac45651a1917e4682822d5cb268243a46209185122e544486885112a6a55bc5e2930116e61c8c38d95a326d258e459f900b2bfe2f5c91d93e516ca42dc5e9924d2496496c47e80f5271242742eb85c329321ca46ac8911132a36ec8ac93771b924ae4aed8a99223a3c0c7678faf208a38ec95f92f325de1034028804b18162464af590b90caa3c344818be126664f14088819f21622a0485f926b2a3641acb0894732c024db4b0a8bcf23ce47ac9b8926124b2324c8078d471a924ea49c8878109423dba822d5072b961c8c1a5834f208a46dc962889b0e96483c9b09647120650f48b09142a1d3074448250c3920a572ca83951121a2526447b91851b76245c9bb8dc927124ae4aed85111b36430c4888d5903a23104980909d2a6a170c2eb88fd167e4d4cab780f500a60d4c0db8bc52702240c32a89192366103490a922d26f6414c87493d104464474843920f236d43a6ae59507268242b454c890323463ff4b1c8c0b17be23dc02980f516e64f94a8890d1108e3c149bb93892572576c288890f199e43a4400875d235e54c47958faf22fa447488d8c9f1d3608a484a92f7225243ac71c82831d52585c70193c70bb215b49ef4ea9ab964d0447b8fa324d63e6c55495a31d52004c05b8f13123632140898b2724ad3a6e9a093e516e63eb45eb908321723c34993924b24b63ff4b1c900b16ca42dc5e990b1217e41ac64b932f11ee03d4822963d1d824b147018e9b2c2e46c47b451cbab96541caed93890a22200c29e91cb29b23bbc218920ca187572c8c289170a22430c1a988fd03a254d2861d5cb0e3254448688f052bb64a149f695a30ea63ac439488f71b364f944239499230a36ec48b915926ee37249c492b90a22430c71d92c1238a52d4829890318824c0484e9535234619543288b730bae558447e8b3f123246cc07a80531f7a48b49c08a9924d6534c9e8890f1002566483e8f2b272e429c8be95ef26aa540c769856f1f1a4d747f554d3ab964d045e28bdf1206568c9b496391816355c96e8f2729a6429c76985ff2af215bc9e394452cce37f470150c3ab961c64a8890d11e0a576c94293ed11ee430c3a987292932461448b915926ee4e2495c8511246e39e40848229210e42a4894890f100a5664ab58f2b272e3d9caf88ec728ba54d447e93532ade014c0db90eb212a4bdc7ed83191c7206149a2934b1fb23834a10545d883219bc207945d123148deae5871921a23c143948c9f1b364f948c28dbb122e4ddc10d95cb2682568c9b496392bb654449428c0b0ea6434442388f71b924e2495c851118824c04a9a8b7311fa2cfc9a9956f1f5a06dc7de900b178a4c9c5eb8a9912062f7c5b290b32106468c32a963d216e496c85c951b24d624648d98bd31e1a51ccb08840d1d8248b48589333179e58546ab92dd1c0642fc8f58f2720d649847b39601219a3b1c934917323a23e6c6649236acbf435c90b51bd885e4e4c26b5185ab96210486854a5ab96541ca6c9572a66f23fc401950711fa23fc29e9337108e3c8e83d9405232d4f06ae593890a223b3ca5595f7251d4236ae5950711fe11548469130aa23572ca8888ff260207544825043a6ee576c82193c1291621bc90a55f7a6ee0f2c90d83532bed43b6aaa928125e223daa88c1df12093afe43792fca573572c837821721393c0ea83911b1e2e3ed478192ac9cb34ddca4c905310ce486aa75d5cb29d6241c48281d71202211c86888f8a9d707444825069ab963bfc78090a6a7ff189c47c5341aa0e2b0aae5d50711f539beaf695ff16ca42dc5ec8bd5249a42e478693272182496c9988bcf249e39bcae5537d91fa24b4978518991aa462280cd04d2615527ea8388fb03a2073c47f949f21c143ce480950711f650ec8795507aa0e241c0e98904a38f189c8e34eb5a16e3ad480c507da64a0f3c456544586de511411091b921ae41f2912d5b31071591e2529646a8d706fc0dd88fd120223e4aed8fcaaaaf073c4805467a8ce23ea975d05307264baa86dc8ff21b6210448081cf1209)) (q (ReplayFast.packedGroup 6 0x40b499b4eb3a6163bac76f8f8f1d653f36a8395cb2a223f34a7f89110eb61d2c28895db21a223fcac8890f26021724986915921864e2495c955b10063ce48f688f7264a245c20c946b1e0a435c29b853d0a9a469c47e890d2a963e3c7788f5b222252acac193569e0b4a8c0e789049f9b434447f95112299434686895caa61b572c9c48511261a19f42e488ff03a22412861d5cb0a224e248618fcd1e0a4b7498695cb0a223c140e889049e0b541cae588ff0b92518c4529464a5bb4d04ae5950725ba54447e688411b76245c78294992bb6144486193771b924e24a64929512062f848e2907b21f64dec1a9895d278a51eca1e94ab072624347bd8905181624647f995eb0e3619648a2922d2b464da4b1c95f3165e57d45b2956f1fce56bc920911ca1f723f42a285d121f54a56a8395cb29924b74a888fcd108236ec48b88472932576c28890c32a66334448793771b924e2495c91a30caa24648d98905181648b494a890d242a4eb471d91c5258252d45ef8c4126024274a9a8b7311fa2cfc821958b2ac258f47608bc5153253f448895e126823564856890d27ca50d49dd821f205153f6a8395cb1f9a3c14aed85112a22430ca99890f27124ae438c94fd250a4fbc90b88051d1e3cac853841f23a54eee9a08c9f247642cc92d8fad17ae420c85c8f0d2666243413e90ad1ab250d492493bb05b232e465b812b009e01649e192bb04aa0bdc7ba891aa75b41ec1a993ad23ed4a569a095cb2a0e24149f295111b923f344208dbb0caa46cc9168c0b1232194432994c925ba245c4238f052932576c28890c326ee4e2495c871b207e4a54ad190ad26f64da41c783932c72522c5ef8fab2bea2d946cd949b06a60d3ca1e963d1d823dec5978e032b5e4c040e79302ab5f541cae58c9d264e42cc3948d5927ca3f3442395db0a22430ca998cd127122dcc87c90b7178a07445ec8bd318824274a9a90832162496c2eb8b3f217242fc5a38f0d20d62d84999960128e649a45e791eb24c243348b98c932b5e332485e8cb9196e3b34ae6549bab96541c38d89952a66243ca4d8fe7223a3c0c9078faf236e0dbc90b54c9a5ba3e1ca6495cb218623f421a85451f9a210448b949926ee4e242889429242654d448181b520355326ae59507268254447e688471f0e533caed8511218654cc4879423299239f473b92dd108236ec48b8f0519a24ddc6e4938926f6302c8c291a30caa24648d993f1072648b45ef905d167e55bcaf68bc5240a57d45b2923b17ae3dac8599083217249146cd8e032a3638ec1a9890d193a1c6c394903f29d2568c7f38d59215a4cc49b48b73266a58e485b8b2f17a62d1c8588b61217e51cc7c98bcf192a47ac6579261198e3e44b0e551ba682572c605923b21664914a5a8c4126022a647868b732a3642dca398bd3179e42c48f590bf24c241ac8669601192e45cc997923d23a25854b08926b2b461c6438d8f112bd2356464f8d492a594176ae590c30a8a3f344208917108e52649bb85110ba254d482e81bf20354616a8395cb2a223f34420891726ee4b749bd8905108e3e1ca6795db0a22430ca998dbb293237244818be1238a0e4c1a989192bd6243464e871b0e5246146ac922903a254d2914d3412b96541c60594c91e0a568c9b496392be657d499390b316ca2cbc48295db2712144459f956f168e2f147f38b611d6a2f5c5b9947317a6420c5e790b1217247ac85f924524c23e4c7c89333245207446205229a682334448794232c02331c933933529924da4b1c8b2f168e2d84a398bcf23d64984866917324514b76a8395cb26824564a888fcd108236ec48b8f052932576c28890c32a66334448793771b924e2495c92dd121a327438d87292b4624446ac93690832475c2069639188242748088b73123257ac4828c0b0ba24a548c2865527ca2cfcab7890317c23eb48058bc5278a4c9c5b28bd7165e42cc85b9083168e496c5e990b916c242c47869473217e4ccc5e7906b23d658049309269219a45cc66492672c16421cb129229a392458c9d492292c21421e1a780f7210e485c116825d24a658cab12c917120606dc8b0938501de05ecb1292f2ac17245c48181b706d60dbcb15938501de05ecb05962587563f3a96ed5cb21864b74402962511fe1724a325625aa0e572c96e880522b254447e68841122e3c14a4c95db0a22430ca99890f26ee4e2495c836b06de5894488871929fa4a143a98e8f27da55ac7958905272e4d548b68919081e54d447e956f06a643748dc960b083e40128b6d5cb0caa45b448190cb02f64e1447e5625922e10642069535123223f432a8353120658949c152ddab964b74288821b2a694b76a8395cb22b254447e688411b76245c78294992bb61444861953319a2243c9bb8dc927124ae447e8b3f2ade0d4c5e2923b25ba106480891d7081a09f46208b73123257ac4828c0b0caa4f944818be11f5a06dc8d693c521662f5caf6925b21062d9485c90b71e1a2f4c85890bf20d6580464b932f24d24a746ac915b1dfe1c6c78b8f132752327caca8c852c523244a11961ea2b74d04ae59507178a2dcc9f28fad17ae420c85c8f0d247642cc92d95ed16ca42dc5e990b1217e41ac64b932f2bb654cc48795a326d258e45978b4716c251cc5e791eb24c243348ad8faf2416384c8dc95952691456e72d921724a6) (ReplayFast.packedGroup 6 0x404e65f925d247e35748098e03245a3fccb0290ad2c6155bea8888f89be337c448888f911ea5442804cb4720124d027f1cfe32ade241a7f1c1cf120950eea1d92a2a50b554c47b564592223aac77f9644ab974e24b2a8911122e10549364df983a2073ca3289009cdf25ac93f5341a68239baab2d3412ac9541ea838df8a6034c04ae55573aa0e55ccae55239a472572a938d34124e140b681695caaaef541cabb5501aa02572a80bd341202d519ea839466aa97552cae55007a682401a72ece5d2b95483e90795caaba7574cae5544da89a572a709d5071c253e9ea838fa6a97f52fcae55487a90e572aa71d4e32b9546ae9a091aaa35346a4ae55067aa0e419a8fcd50723f13dc67b895ca9dab3b54ae54e8b9d16572a7fbd3411fee572aa9ed53d2b95400680095caa86b4d04a1a55a3ab46572a9b5d34126d5500ea0195caa7ef4d049fb5545aa8a572ab08d3412c21400e9a09002ac734d04b1c54b7a96e572aa29d4532b953a3e74795caa0ef41dcae55591aa0e56428c3d507230d51bea3795caab4b5694ae555a7ab4e572a83fd50720fd5606ac095caaaff55fcae55483a906572aa60d4c12b953ed6a838fb4a99b5334ae554edaa0e53b2758ce8f2b95535ea6b95caa9235244ae55249a806572aa32d4652b95511ea2395caa897512cae55457a8ae572a9f1d3e32b954f4e9e995caa8874d04a215231a68248c28f2d34123c948be9a0922ea15f4d0485751dda68247728edd34123b542ee9a090baa4db49b4ae5526fa4de572a872d0e52b95438687095ca9e1f541c787553388b6572a95fc4552b954be6a8392f8a0e741ccae552dfaa0e4b7aa84c4672b954aa63ad95caaa6f1d2cae54ee78eba572a84ec7532b95554e22e95caa8ab143cae54ecf8a16572aae1c4f52b954b3624795ca9d57144cae550c389e6572a8acc99b2b954c3624495ca9f9b120cae555358936572a87cc4e92b954d4e26e95caa99713c4ae553d789d6572a898d50722614abea8392aea55b541c956503f89b2572a86dc1d112094206207838f210150de7dd88f8a7cf23e4318844127cd4ae687692a6a85b4f6c47c4eb392063eee3139582a39335648e45463aa0e518a9d9d3b3256941d6856907512214e2620c9655122d5446ae59511271214447dd8eb31202073c4825511ab96544447f9301100650b448b938925723acc48094370436436ca4255119d6624040eb8904a85b541cae58eb3120223f4a169389257254444888753207e23fc2e4880328064f5cb0788f725de014c4868729299540fea8395cb2a2224443a9938925723acc48088fd285a40fc486935311ee4f5c87c8904aa233acc6f889009d67572c75988ff0a225444a9a81d112095446a8393412b963acc5b988ff2a223f344208dbb122e2124a4c930d22b2430c6e493892572576c28888fd167e55bc5e2923b1d5646e49aa92cd2b862a6494790371d9e18047628903036e4f14af695ff17ae420c92594552aa6310484e925b1dce54dc206897f123257ac4828c0b27524f9485c8b651e1a42dc5e990b1217e41ac64b932f255224349a983532a1223dc95f90d3028654cc0cf890f19a22a04b1594232492356475892850ea63f8c9f7956aa553572c7e68841122e23f498693890a22576c861928f0c02240c0db903725523acc47f884925724ef4a4788f725de43b4a9483ab242e44249b088852c8d54deae58fcd1082245c47e930d2712576cab78eab23721444861928f0c02240c0db90372552570c75988ff29324ae4a9b890d277a523c47b93812a5246f44028e99120946f647f921712095156ae58fcd1082245ca4c90c32bb64e242eb9455213a243420c8ee89fc73f8cae5556baa0e572ca998905105a20ac456956b1e564c4c8de9411123a396c8ff55c3ab96541c7e688492186576c9c485111f4d3aaea8395cb1f9a212486193892bb614447d395cb2a0e435c47e8eb311fe54447e68841122e2124a4c90c327124ae4aed8511251e40dc9c08eab2b862434a9b895712062414ac1920f2a624be4b2f8f2b1c59570eae58eab2a223f34420891721ae4e2495c90c32bb6144447e903727023acc424930d277a23dc48295cb2a0e23fca94928f2552435cae192171d32240cac1920f1edd3a66ae588fd036e43b4b15964b1d2e4d8474c890f2342548a755d5cb2a0e576c86193890a224aa49478eab261a3b3c86b9553213a175c77388fd1d6623fc7e68841122e52648ac92b9081a25fc48c89050caa240c0db90ed2b8e5554b25835311ee2434a9495c3242e3f0cb059361123a243c44d84572a61554e75988ff03a22412759d5cb1f9a210448b884729324c3486193892572576c28885c926023acc86b85370a7a23f44019037037e4bbcaa9919729b24f74ad9890d1de224447b88f5925524a3c9e08eab120a24740e8908c9d67572c98685c910064e242888fcd1082245c759933723ae526498094b9243e23f4a9b890d226e3bc47b890c32572576c954928f278240dca478eab294a4bba90fd5cb271214447e68841122e475c98094b90b92526498695db1e2a577c90f95391c7652aca57962d23954cdea8395cb0a22576c7e6884921864e247d34eb3ab96541c28895db1f9a212486193891f4e572c9c485111f9a210448b91d72bb64c042e48847261a4564861880329723eccab791b91d66))) (q (q (ReplayFast.packedGroup 6 0x576c313938b2b793946a7193012ca949569f7909b12094d863139360acab595492a54e3a7de241a980d3011006538a943d4f72c0258d4943956aa60323e498082131ca1552e480930124de23f486d946511ee552c7ad8419264a567c7d992a32059567e83295db209a5834409881912064b448be8627061244749e84e51900622c4728890120de4f4c48b88f9260249bc47e90db122241dc487954b1eb61064aed88a9255254dcacf944b121a4b2c951904d0a6e204cab38f491e964a0c48c94b123d2538417c9377207a3de47b392d3241e240c93b936ea5472404aed932526164a8c9528edf0c4e241492890d92b2d4b2e9e98917122223e49808419100622a4a25890d20de3944480926f11fa436c83b890f2a96576c95495371e5a1f442a692cb276a561c8af921d0d523bb486186d724414dbe7ad93251202583498592a51dbe2414928936eac1b413429b88132c194f8e47c92a708661a949f195c09deb23e4a6590c327923dcc953843321c94ed63e892cb0d4e4872728d3d3120a245c6f8954ca1fb42c49278bdf17a24f1487e4f479e8e23e2941c80320de443c9418e50a8970af4a255469a27253bea779468a4434a9c9e4d393279243929e9d06f20ee243c9e988fd1d32200cb2a87db24da22a44588911283654dc9108837276a3d6c77a90470c6640ec9d98ebb288e50049089115223e54ec2a0891926ee3c1c96190c72b3a547c95d86090c2a15949f1906511f20be47e68f732ae5511e47e87db20de18cc9d9890f100624449da95890426511a823c90327a623f481d864b11f140ee74c880324ee22c49e988fd0fb641bc41b8f5b20ee243c9368911276a4c9445496552076411c95a8213288e4ddcac49114a07720dc79a8f2d20763d24888912112314f4e74c906f283e4f4c86b9249282223e29e9d41f12b605940b6816720de41dc48793d32002521c9bb8f7728de24348f088f89eef3ddc83b890f24da24449da88a92836572c458930720a23eccb2c8f61209a1f3c8488901281a4ba4481927729b53dde3e28f77106d521e8379077121e507c9368911276a22a4ae58213288d40068379077121e507c9368911276a22a4ae590010426511a9e8c90d06a64f42800d41f24da572c454906f20ee243c48888f927a622c499295372002256c0b2816d02ce4ddc15e83b1121a1f6489b8f5b290e23dc10695932bb6190c4408f49116a58c48268f99123240d486195bd0bfa466c17982f726e640dc7e8913cab27256c9e983bb2b262412a43d06f2aa6521c828820d22214f4e0b3895b283e41bc83b890f24da24449da93d32a8a569c15c83b10566572c7db882f106e3bd494993071dda3c0c47c88a92a6e506c4589001042647a4aab86351102217445a8f67213e2462aabd5cb24da41dc487890324ee555c9ca94e11231569ea0f93d32b4e22a29b7d0d92a453c0e47c88a926ee2694398871d1e0e511c486906506a644c478193d1207e4d4c75d936eaa8b22c483788371eb622a4a0d926d1222572c47c9545222a447ca9d93771e0e3d2445a92bb29ca574c48c916b11ed4a4ea0f88b120de4f4c41b8f5b1f6e41dc487926d12224ed445495cb2002256c0b2816d2526243497b88f923c355148f052f792b6507c93690011152572c83789111f6e4f4c41b88b121864c94a9b92f726ee0ec415c937311f2240c93b91012aae382c48c5557916222d448288810c86555a97bd41f2b4e22a29b9d37311f14a4eaa988f721863ebca0d891120ee243c111805325264bdc7049495205a0af41a99457225e4aec12390a101ae38fc700549591f2430caa98faf2a6e55148f09495222a447c7b393771e923974a7253d39f6e41bc83b890f283e49b448893b5115254dca0d95cb116240044ad816502da059c83d87cf0fb21f1447c890d2cb23ebcaa990c327a640b447b9377056e5514ac193b1120649dc8499608aa8b200c93689112a8a243c48b93012caa521483793b5297222a4a0d88b10c96190c31a89a511fa2404481816702da0594a01927729b64ba43e787d90f8a2434b2c8faf28de4a14849c7d9121a41ec488890f27a2088c02982b12126045494994d51cda3ea406b93a4acb3596498354dba64a245c487905310d2536cad088371232517c81a8f491eb63e0cae991fb11ee3ebc118916b1fae4bd49498e091c79504648086432b793a669f78906a37b302c85f517595562aa405e8904aa5f54bc8ba95de9d7f4ddc75f51c3911254dc455508b9d5624428ccd1992115513e7d1926b289e5502966c8ab138222b27e6cfcd259a470a84dc1cf120d37ee0068dfb21363d92adfd5bf11f94e065938b252332046c47e5361abb644729d4cd491a8e0bb417e89112812246283ad07527522462a6dd4db1205442684e8910a117422c481521797c2182c5ef5013a3a2404aa94d371231643f2a47d5ed1ffa58e45978b4716ce42dc5e990b12bfe2f5c99390832496496c9238f0d2666334448794231816550a9e5cc9d1ffa58e4af995ff17ae48ec860925b210642e47869333165e2434ad1926b2c222d245b390b717a642c485f906b24a64f2a9ded46311ed54d6480854b2a6a4a8aab5d1db16e223fc7ce9473179e47ac93090cd1926403c931937123ce4db48ee90f1279d43f6b0890fca7df23e44769510ac633d248af4eeb9dd61652aefcebd2bbd) (ReplayFast.packedGroup 6 0x385e70b90c4a7a746d47d888e527a53f1e86d880328ca23dc9e88fc704264fbca9f88f920ca576cac8890f072606d420688f92bee576c83290db03fe4c0481b880328ca23dc978907111ca2354abe5071a0ca23e4aed9301072606d420695f7206e200c83883092a7255ba838c1ff036a436c206839328ca23dc9e8907125e239dc911840907a62412980d0db16e24f1459f95ed2bfe4c9c54c88f927de310c0ff81b50726103485693010c4e36eca4092731e124de45f0900d193a0ae418b83091dba0d3ca7b94fb1ab23344b1c8b2f168e2d9c85b8bd92106492c92d95d11b9249544018fe30bd621244239465232e2f1498591bf17a651d48588b57248e46f4786906b265e24146059017245a46cc40f90e708123dec1e9943caba30754482556fa9c655bc48381d512094f4648682bd27a1387670e95d09d1b3a34953530993524c229f9d3f30232240aab6cf2b25f14cce0e88906a65f4cbc999956d19293cb679690bca603190c47c54e3a9c6241ca8888f8a9c7495447f81d1120956ee92a95bb11fd495692a94e324de23e2a71d4e3260223f4ad289112712394448181b324ee41dc9f792c6a0ef538c98090772caa245a83bd4e326025954a7195a5122223e447e9077121e4c04728890324aa200c45488b124ee544462181b327f2554486b89010a9623dc8d3890d1ee232742a68537278e33446058be1178a2cfc9e295ed120a07445b895ff17ae420c85c8f0d2a6e4aa47a38a991ffa58e45978b4716ce3ad45e990b1217e41acb0091ab28e62f3c8f59261219a45cc6649267247642cc92d8c97265e49a4aed90651ab23724aa585a10b3617048988b592a1e3f1494092a722a21c6c81f8ec726a6568c8e68f9b191a47949188ca726ea3314810925d203e48fc80e94f11f29543e92a890129c6569448888f92bb6419483b9301100622a44588e51120649dca888c4311fa06cc9c493f92aa2243ca9b92a90a9a552c2d0913121ae17042a588f7234e327448685371b76302c5f08bc5120a07445b88f47278a2cfc54c91ab28e62f3c8f59261219a037c06b93251ab2372408c950f1eda39dc1a792b8a29f453c953550f91f23dc4a888c43181639445f09255178a2cfc47e8903278a57b448294e3100656940e88b712bfe2f5c84190b91e1a22a4a9b92a91e8e2a647fe9639165e2d1c5b38eb517a642c485f906b2c0248ec859925b192e4cbc93491ab28e62f3c8f59261219a45cc6648d591b92414c1c989192bd6543c87394310f8e3e1481f9353273155466dd8cd118162f845e28b3f11fa240c9e295ed120a07445b895ff17ae420c85c8f0d2a6e4aa47a3891115323ff4b1c8b2f168e2d9c75a8bd3216242fc8359601235651cc5e791eb24c243348b98cc924ce48ec859925b192e4cbc934890111f2576c06f80d720ca06cc9c493251ab2243c6e492a52aa2434c0888115287e330cb0991d9072657acb1f8fb91a8e35249c890751aba0bd48ba8ec91d9648fc9b194671f3649749179226a3b336ec54c88f9167e23f46e491c1121a581447b8f6d1cee0d3c08092b9a29e4ae27b6cf6d22c1581647c843728ce4a9c76491509edb045cb10890f022a0444a1f810d1b3633449e295ed2bfe2f5c84190b91e1a3ff4b1c8b2f168e2d9c75a8bd3216242fc835960122e63324933923b2166496c64b932f19263db4af590ad26724fc4916960523b23e5c8b295652a820bcc1ba84089edb04540888cd1278a57b4aff8bd7210642e47868ffd2c722cbc5a38b671d6a2f4c85890bf20d658048b98cc924ce48ec859925b192e4cbc934890f1eda58fcb088d471a920bd4a2750d397c22cfc47e8903278a57b4aff8bd7210642e4786953725523d1c54c8ffd2c722cbc5a38b671d6a2f4c85890bf20d658048b98cc924ce48ec859925b192e4cbc93488f92bb63724ae8913d123257ac1cb90d3069e0d4cb10890d193a50c477f8ec91d96568ca338f9b245e479481350d391f223f486992f3250224b495388f72aa6519c9558ec91e261c6c83a8c8520b54fe66dd907729c6569448888f92a22310c6058e5117c249545e28b3f11fa240c9e295ed120a06cc401927703a22dc4aff8bd7210642e478688a92a6e4aa47a38a991ffa58e45978b4716ce3ad45e990b1217e41ac8d59473179e47ac93090cd247642cc92d8c97265e2404aed80df01ae35646e4964727f24a94aa88ec5222e429483a839302220454b1f95eaa7f3538c47e8e51120606cc98090d724aa24042a588f7234e327448685370a9a41dc48795a512224f1c40188a92a6e23e4954964727f2130ca888c4318162f845e28b3f278a57b44829277271207445b895ff17ae420c85c8f0d247642cc92d8f4715323ff4b1c8b2f168e2d9c75a8bd3216242fc8358c97265e46aca398bcf23d6498486691732bb6419445893251ab237246cd954b0b4244c47da8ec31e3a3c6ca5d90751db657ac701902b215648b4888811923664efca8753f99ca22f8492a8bc5120a538c47e89030366200c93b93012b4a23e4a8881d116e222a4a9b92a91e8e4f1459f8a9918862404aed90651ab241dc6e495352b7a4b84b2988f70a9a4e2c9aa93f9234e591c76284c121da592c4868c9d221641d4a4792eb2bd5394648294e32b4a24449c48803115223f492a89012602394448b81bf27de415c83288f9241e)) (q (ReplayFast.packedGroup 6 0x54dc839890503f206d4957890f1f025264a9c88eb11aa244448c83931f6249cc094812d025e385481e553990063a64a919537120a07544564f25aa7a548ca9b880320e63a6448288fd1e4a5264a9781d5115954be0da88eb11aa244448c952f24e53c960ea938ca0e723948395523920a548c0ea93ef120d548ea9193ef120d548e442891907264c94482953d036a461c87a95231e4a54e41e5939b06124fbc9e988fcaa733c944428919230e4c94a9181b52a72200c44b93052aee49ca982d0f5036a241448c8205072654f4957890f1f0240f49cd830911fa23e48a593052bb637e49f7862720ae594caa355399e4a54f448288851232461c99290f5036a08141c992af121e3e04a719539113223e481e939b0612544447e914b20ae04a4096812f1bf23852792d53d110a24648c39523036a0e4c7928f21122223ac48894e3108254e4a409377121a1b8496d53d3a7a6415aa91c885264a461c87a81b512320e4c7958f212a7a4abca4c95231cfe3a0c7408e431222453489c83032aee44128a6c3072aee441289cd13911f23ebcaed92de9c875264401926caa4754f49928885123206d48c390f5120a548c0c8949910060e4c79092af121e3e04721817f02fa05eca6688f7229a55dc9368911222640f4a0e910520f63a1c7b48e971d4245bc887830b2bae415a721d53d264a221448c81b5230e43d4482952303225264721820507263cac79093ef1c6606b48858ea3262638948a095db11f14506a7181b5040a0e4c97c8fcb20ca23f482b916102da04a48a080b92aee41648824e33aa7a24147908f2b110a24640da9187264a548ca4c820521ea390c9f78e330322389caf1928b1d464c4c7308e531cae535c97c92df20ca3ebcaa9905711f249bc47e81231c09535ea9e95db11f1578ea9e89051e423cac4428919036a461c9929523040a07449f78e3303422c94af194d7262538ce719905720ca3af497c54d7a64a22148c390f51cc2395c72994992a7a2414a9181911c4e390c7958f2129ae576c47c54d7a9ae4b7c7e58faf11fa381486b90f2abc74c94442918721ea389ca4c953d123206d448295230322535caf193692c722cbc9f78c4316e22f144018e43072646cc4448dc91e563c846058f011df241d471a91c925f24b7c8329057229640e47e588fd167e05b45a38d9b2a8255dc936918b11f236ec4888d5927ee189c91691c1205a51cc7268c9d0b3e15348268b59278e53a49a08e029f9718947e551c9aa7a576c47c4e8f9b9224649f58e8f2391461eacd8419081e200c4889513123154f648093ef120e073c482557791ca538a839c84111654abe95793ef120e07e448252afa55e23e277ec84129c54abe9578901120a4fbc0e78906a1c7438c4835177920e06cc0b392c6a55f4abc8bb8919120a576c77e8f0120e64fbc483957711fe542496f8f2b03aa54f2abbc90527de07444835177a7de2414483917703a2241caed8efd1e0241cc7c088ff2a1255dc405918720fe41947958911259a22ac7ff891729323ec41c981b52a7e486c8a5949f207a37e487088fd21ae551e0949546a2ef241c0ea8904a22724640ff9112a55f4abc8bb88ff03a224128bbd3ef120d4abe95793ef120d4abe95789051e523bf479595091e0241cc403917724f624444869159293207549c65159900e24148ac891703aa4b328acc80722b24b340ea8904a2b30af40da890524e624640ea953ca55f542477e8f0120e64abc96f915911f1401e47e8b3d200d3bde5a38b49167a4f14b08549fa296527a8bbd509100e1b748bb5559882a245a7ffd59b0822105c7ff89189dcb2f1c7f18bc4ab7358049f78c4316e223fca7a90cd192645cc796900f279e5592a6fc9110572537aaefc80311553a3e46b8e8ea1ff23e4aed88ff2b22243c87f92ad11fa483c9b093d0a92f176429b94969f8f2354a715589839e24129cdd377273654bcac48fc69d5f201c87f5589aa5e1f6c48b552f857a24343ef952f120e562447f81d1120956269cd93772b1253042e3853d0b1a3abc47c82bd2bbe54bc48390db1d9e171c48688032b723b9487286d72ab23bdc41a4fc7922e21044729114a73718fc47c514ba0de172482b5547825e385284bd0db11fe200c206839303fe436c83d8353121a0bac84b890f069e06d4aa3914b07724e6c7e3900d2192465c1e883770811551e175907b03fe0e4c2069547206a0f544824fc7881a0e4c0ff90db20f60d4c48682eb212e243c47f81b51f8e486c8a5880311ca4f7284bc8ff2a12201c36d8fb320a2551c41a854d212d3f1e47c86271f8e23e431395db26ee0bac1a9890d20f6436c47f93ef03fe06d41c9840d2a7e04a4b0794e1221e451c401939b2a8e20d40d6930f26aa2064408904d2ab9451e47c86272bb63e049b095830c1e12d40d6818910924b82b07c8f90c4e576c7c08eab26c2560c30784b5035a062442492e09f8f4ddc86d8fc711fd4e6e17582bd121a23e447f8f71077241ecaed9377081a4e6c806960f228e465ca709065211a52cc7f79275103e232440988c1119612ac7b9840922be532c1e688ac9fdf3a7c7f7930f287a49547bd884721b14e6e47c95db11fe189c25a939b26c241947558ecf29c2443caa38835261e208c40c882121ca457a70ace211c2a06b2710ce211c2d51e647b81ff036a0e4ca3c8dfb035a) (ReplayFast.packedGroup 6 0x23f486d8b71167e4f14af695ff17ae430492d94fb2c722cbc5a38b671d6a2f4c92690b91e1a4cbca9188f71222243c9e88cd1215a356417582f705e645a4b349541289e46ac8ee9473277a479c5e790bf1f0249948358be124c2183c86694c12c7e4a0408a9478a06748e4b1a89170726548c47e90db1202519447b891127a206fc47c92731ea6418c819812f212e04a417c913d1c2a184430791c71eca50748a88f7d045e395c9e68f67251a20d49698f4b1f31525e91c9635122e23f486d8905039e240489d8803037e452ca3288f724da244448793d11f8e24648568dbb1b9246cc91688f92bb6302c6cd890317be468c8e39497287615349e38e03153244cc9bb915120c6470c1779286a2674fbc91c90371b3658d46dd8905227637247e391b3245a23e40e789011206525caed943b0a9a4f1c70191a317be245c47e90db100606fc8a5946511ee49b4488890f27a2334482b816502da24645e28c0b16e22cfc7fe96392016598c786913306a60d3c64e951d16ca42dc5e990b11f023a9c7229174a2674fbc91c8d9b2c6a36ec482913b1b923f1c8d9922d11f2073c4808903292e576ca1d854d278e380c31391a317be23f448b90db100606fc8a5946520ae05940b6891924da24448568bc5181644cca0c9287a47240dc0e78bc5247642cc92d88fd21b62dc459f8ffd2c72402cb318f0d265e24042a6890f100606fc8a594651ab2244482694cf23562cbca398b47179e2d9c75a91eb17a6498485890cd217e41ac8b99287217a09f4a6f5419a47240dc91d90b324b623f4b1a891721b62dc459f88f923463ff4b1c900b2cc63c3499788f724da244448793d119a23f1c48c90ad1ab2200c79991c3279e50645b2926b216e400c5e98b47216242fc7c0906b193a5804ab594a32305506655594f727ae3df4ac15175922242b46ac8aab155245d4a7b80b71efa0ae4a6f941904f24e04aa0933ca7af4f5c87c965927193e0681b90bf20d658047fe9639247642cc92d932f11ee24448568d5916e249ac8018b472a8655ac65c8cb727f6528c7cd8ff504aa40f40079418ac6b241489d9576a7534ea4b1a55299b362cfcadc8e02acc757fc5eb9083181642e2878cb3f11fa43c49e28bdf23d62f3ca398b612cc64fda936c80324d950eea1d8900ab1348e4ac48bc4a67b40dc7d68bd7210642e478695ed16ca42dc5e990b1217e41acb00923b2166496c997933d2c722cbc5a38b6128e62f3c8f59261219a45cc6498edb201e52ec93195a32a514d568018ef6a25748e448b840f072644aab28c1d12471384e4738efca06f4fbc6215239a7de241a804c77f2b454ef659f88fd2162493c5ef8bcf278a58449944fbda6ee1e247de93bca7d7458c9f554e9a6d258e4a678f6b165e53a4804550591a63bf2923d2a92bbd4ac68579262a1170af484588f8a61323fc98492b09d33168c95654919d8a4a3a6f8c905227637c4a4889069be337c474c5491a92224044728efca923073c4824e999d32240284dc5c91c3a426c4824e1dabf6245c70e890111ca3bf2afdc5c918864cec48182b9056653dc9b496391f562a6447c91a324d6400c9388b672bf652445e28bd7264e2f7c841924b24b624049cd88fd120e576c86d8b71216e2f4c85892471e1a4cbc70e8b3f0c4e0af44869505193a41bc6e490ad26ee49648328317061e0c4c91c93612b2240dc6ac8905181623dc90784b3096a384c66890bf25f23ebc2ce85a120d645245ac96512b7a46e46dd884926aa3eec7c08f2b207a3c94840860723660d3c59390172459420647e92ef2102579ca03802d004e4c5a92cc5c9120e10448a58904a923172484d8904a67717248a98901267624128a9ce1d22a6243415e891711ca3bf28a9ce1d20de17249cd88fd22a64194483958926ee524492c891710825952a48c8f92bb6548c31393612b06183c4249490a4b31724837939b11fa454c605890520ca0c5c6ac830907260ae447c95db2b2233444878907273623f40d98a9903fe10449bb925911ca235480690f51d3e4c3c1dc917b038a4e8488091611c36029c7428e8ca4b3366c62189072b122f1491d939b11fa4f1459f95ed21b62dc4aff8bd72182496c15c94fb2c722cbc5a38b67216e2f4c92690b91e1a4cbc5f090b1217e41acb009269056653dc0ff84111c3a372477e94e31b762124a8b8847237e0d3ca8e926b23563b04b08947326da2f3c8f391eb26e24984931925923a245cc6498cc51992408cb09901328464fec8b0903c9c3b44ec4825161836e0e4c8b08e1d219144ee0ea93ef120d42f64868c9d2179454e48381b322a558eeb1d913b2cc138868808e21218a386c8855523aa46241c4769523120e544447c5523aa4623fc0e88904aa5f245c9c694992a5d409631f91b89e5b3cb48125523aa464fbc4834e99908223a4a715523920a0754a91553dabb63aac97c5523aa46245ca9e88412aed548e482953d2a463a6483981b5230e0754a9b95df27de415c832946311ee4abc7d88f2591aa3c92a13c8d5284d3ec60da953d108252640fc8f8112320e4c7d89273273640f418488fd02fa3a7c81a943d2aea4df40e49314a55f2414a91907303aa514c4885073a7de241a792c8031159461e20a9186ab0323e4ac093609d333a6448295232a6e3c940ea938c9e4b200ca9e906f1d323c9486d94652a46)))) (q (q (q (ReplayFast.packedGroup 6 0x4274ac8957f1b9235644878cd1057240f4afd88f915324fecaf58fbb12062f849e28c0b27953c3e91c930d1e023bfc42089171fc63c3c97c8ec31d924f449f081bf231646e42d08e991e8639649474f43a472439cacd84151e864ff28c5d2392a6a40dc7728efb1dfe568c9b4963928c64c3497c8ec71f36462c8018fa11fc63b24420890518164f449f088f9204a2cfc5a38b671d6a2f4c91d891721b62dc4aff8bd72182496c313890317c24f14b3196111e1a4cbc85890bf20d6580493493292b36103c20a841927fa37248b88f4f2bd6327cae75329a47240dca9a8f011dfe3c3ca848cd11df6568c9b4963928c64c3497c8ec71f36462c8018fa11082245c9f090db16e23b944828c0b27a223e43138be12cc63c347f18ec9204a2cfc5a38b671d6a2f4c85890bf20d6580448193c52c223e749948bcf23d6498486691731992499c91d95ff17ae430492d932f24d206fc8298f472932520495e8c9d069e54749b691e726e2498c8e88cc515324794995903f1b923c9445d95eaa7c34c3497c8ec91fc623f481288f8a7a348e498692f91d923b0c42089171fc64f4498f81b5037e46e49f088fca7a33bfca31930d25f23b1c7cd8f011e1e3b2476188411fc6526447c902511fa2cfc87393d11222355c46f9171121a3ef4313890317c244ac85c53eba06e54d491c90db16e2366c59f92f127d607546e450b9a47240dca9a8efb1dfe302cad193692c72462c8018fa121b62dc4aff8b4716ce241475a8bd91dca2f4c92690b91e1a42c485f906b2c02502491d90c124b64cbc7808f47153255acaf5913b1b913ef6420891706a63f8c8dc85a11d3220cc7de928ea7a3241489d93d0a07f44ec48253d1a06e48e4a9a8841122e1064a4c8fe3261a4be476488f9204a23f47748c9d28c623dc7808eff1e1e542448793d11df6302cad193692c723b1c7cd918b20063e8486d8b712bfe2cfc5a38b67120a3ad45ec8ee517a6493485c8f0d2476430492d90e719a240fc76192bf2a663d1c6e488031f1e3c9446a859d0b42170444193fd28822d648dc9399239a533c3e386e10dae2d843138a991f0a42ec8578d5921ca4ef4a39890317c255949988bd124ca497c75690bf23ca325486692a720d632bc8b991d126ee49a46648cc524e6499c80f95eaa04b14f48125359a06e4d62a9acdb91be236eaa7dd239206e23f4b1a891721b62dc40df8dbb11f2366c59f8905181644ec0e7896b1b923f1c9368901178a24648d989111ab2576c91d922d215a53ec832821301ae037cac88a992a6a189c4818be12a464f141c990b32bda470492d9663121a3274786932f1efa3d1c7fe91ab2c7251cc5978bcf168e47ac5b38eb524c22f4c86690b1217e41ac99c90d711ee5334b029647222d435e91c89032a463d1c5f08a9911f22404aed8bc511fa58d448b81bf21ae4a949be90ed222e44f4b239575229d435e91c9037217e41ac59f88fd278a3ff4b1c8b2f168e48ec859925b21b62dc4af696631e1a4cbc668890f037e366c86b854b0a6e15349e38e03291e4bc40259543287e54a408894712abd3df691c8917037e24644818393238224348329591121e3df49238723255247e493c93251f5e53bc87a830506160c248b49407220e4582a9ad23911f224140e789012bb644eca7d90652b22243c109926d12223f1c48c896b11fa58d448b81bf2a6a56f4b2992e111ee4e2c9e88ec51dae240ca91839322a2445ca1c9647014e43b47be8e929daf48e481b8d9b2c6a36ec482913b1b923f1c8d9922d039e23e448095db1dae56f42a693c71c06245ca9a88f711fa06fca7d82132ca6469c64e92e120ca4e2c7629591121e49b448893d1153224648568d5910062f1460590db16e22cfc8d1920f21fe181c9c692f90b3e2c9c7958b5923564f6c8a8958328e63df493c8ea70d4632149a054fba47223e448281cf1202576c89d926d12223f1c48c880312d623f4b1a8917037e436c8a5946511ee53eca848e8b1dce3b54870959125be4e3486b854d1d9e515475b93d7264a3cac7b0912d1122224c9b3935b26be199ca44890d057a563c1a9805320a60e4c1c890a112064fcc31391c709c6071c8a48eeb1efa5462a44d3ef0a9a1b6ca4487c7106a4e7c7a4927d2c1a590c8b39393120626ac97654fbac6a245c482913b1f8e2464936890f29f62a64a4b54fb92220bbc1599062a92f525c487890529f64fbc91c9635122e44ec7e38919072623f486d81cf1202200c0df914b28ca23dc82b896b11f2189c71092e3024644f2710d3ef247223e40e789010c4e58d448b913b1f8e24641c988fd21b6200c0df914b28ca415c936891112d63884a0e8e4f224e43d41ea903c9c9f4fbc91c913b24da244447e9635122e06fc4b5905721b6073c4808803229651947e38919072623e43138e21283a23dc9e895db05d645a481e8e4f22ba40cc9e68129254a20d47e785370a9a07148884e2182fa38840938fcea9f74fbc91c903711fa58d448b81bf120a44ec93689111f8e2464a4b8393238232749e2952321b6073c48088032296519447b890f27a2334482b816502da42b46dd8dc9236648b447c95db1ab22f144b58c0b16e2366c59f95bd2ca63b5c970854d278e380c819937705723a9ca7d90f5264a0f540e492472cd240f45ab8f79294652f4a2154fba06e48e40e78bc52476) (ReplayFast.packedGroup 6 0x559681b9564a96b52d491c5435a06e50d2aecd5d92471433681b90cca48740dc9215535aa6a57aaaa1d0372a853ba67749238aa9b4fbcaa6541fa83e48e2939d2732471479681b91e4a45b54d491651efa3de48e29bdc1fb2471461e0b29238a0bf037c91c52b181ae48e2932c2132471479e0e79238a6db074491c4fc99f9248e27cec96b247140660ff9238a58f4fbc96352e5881648e293ec1672471445620b9238a7cb176429b91b8acd32104b1a54f3a6d23ff4a799668aa3b54749f288fea40f481c90d4df19be2445275bc38f122d481e1c88916a2bf0aec48b4f6b8566245a796d239081e245a96fc34b122d533e1a78916a4970e4c48b519da33a48e2786c34d122d467e8cf9238ac7348e40da8916aab3556491c4ef58572245aae1d5c31de956feadf8900a6c34d8447c5025a04a240292dd5db11f1430681b90c124b542ce81b90b324b53ff67fe9638a6d34da4b1c564da06e59329c7d037271d3abe47594e2aa1323fca848eaea1ab435491c50b5a16a48e2b31d0372a6a3ff4b1c900b2cc63c34aff8bd72476420c925925b265e533c8d59473179e47ac93090cd22e64b7c8dc85d91fc63cb47b552dfaa6a14dc8268fe31e593a2e47c862711fe3dc440186db2a1243847458ee7106a4b7c8af854d240e3adc93e84ad25ca179ca7d4eed91fe3bb440b880f2031476e7cd922aa04b576c812522ba06e2dc49b4963924562d1c8ed8f9d28e62f3c9b691e724ca4984ab590cd17be324c80793c525613f8e91c8fe31082245c424905f2b36461c20c8f6712224274b2288f8a0bf210448b905f12224deca1382bd10063e3c4865427a4724dec4208917284e52d4ad6537ba4724dec83294b51cde24129bdd05f1ab224444248fe31082245c9bd937727360ae415e82b311fa2cfc40188f929ee2434aed8f8f1ee2439c46a906f0b8257ecaa788391f863b94a3192ad27c623dcac089032a463d9c9e48861254e3dac9408f8725e13b96a9a9239206e3b9486d8b7126d258e480595ff17ae3fcc47c890d2bb6327454c884920ea48eca9b88a71e8e3d9c7dd8dc924d652ec4818be12bd648b49aa93c52cc6420c4828b671d6a5844786924b17a63e7464a925b216251cc9968c0b237a2f3c9a0906b23d64f3c64892611956433485e554fa47254d481b905f12224dec42089172736200c15e890d1f1e57ec2e088d521ce23f486d8b7111f23dc4aed81bf193a2a6459f82b926ee21247f18ee5293220b4aa787c71f824f3c441917920c254dc4538f671f763724a5d890317c257ac4828c0b278a490a830c8f9255a4be495f90611e4e4a9c79d8f66a6f7417c4888841122e52649bd9239296a171c8259426a6f748e447c905f122221247f18841122e526447e8803037e3ba49bd95ad121a414c87388d5284e3dc441c8fc30b82443c9f1941b2a6e226c95d8f670efe0fec8bc53e391f2576c95692f9257e560448195231ece45449e492a727c63cee2198f3aa0bf21247f1884120bd58ee4208fe31092417e91c905f11ae245ca4c90e7296a200cb1d85c711fa4f5497e95ad24494f5691c94b511ae42749ea8317229624129ead37727aa3aac47c563ba472200ca5a90e711ae5264a13963b232e56b44868ebf057a23e475595009fc7210448b8fe31e1e41a48849427100656b47c7908b1219442691c90691e1e41947f1914b120941a691c8f0f1082245c20c89111d5623e2787d2391fc6210448b8f0f20d210648844fe3a472210448b8fe3037e440c98f50699082245ca4c906911fa524497e95ad284e26a472c88df2b664eaa72cd23920d221047878917292256b447e949923de2434a138e5928364c3477d89111ab22a64747918924a62414780d2392a6a40dc77d8eff2b464da4b1c8b3f2016210448b88fd21b62dc4772949923de24347478be12cc63c347808f47153249ac48193c52c22400c5a38b67216e2f4c85891bd20d6580497e834f27ee51cc5e791eb29ea43348b98cc92bfe2f5c91d90832496496c997926924e63fcc8378c9d1b364c34a8e81d51b925644af5922d1816243c66892671fee4dac8b193eb045e4e149a792989d1f23e42519360a31348e45f0891711fa2cfc481949924e656b48f794270b9a26a42e092fd069e486c91c90372a6a3bec77f95a326d258e480590db16e23b94b318f0d278a2cbc5a38b67216e2f4c8588f011e8e49ac8de906b2c024fdca398bcf23d653d486691731992324caff8bd72476420c925925b265e49a47f98c9d121a439c6cd9499114e564444f889b2312372474791791da257ac91693852b9a56e48339470a92340dc91c8ee51df63bfcad193692c7241a459f900b1082245c47e90db16e257fc5eb8f0f1e023d1c9868f79247652649bb94911222356415c903d11f22a647dd925324d6240c5f09355278a420cb318b672c22492c78690b71f3a496c9978bd328e642c45e791bd23d641aca7a90cd268e46d499d9096a68f54d445395911b924d1aa48d09d1e1d41a69868fe320d24ddc47c90250c7e5242834c5c71082245cad69426a63f48e477d931f036a41a44814e59a472414c9868f011df6210448b94991cb2171ca13907b2a9e4b0447c81b526ee3aca72cd535206e48e48298f0f1df63c047a3930d1ef23bfc42089171dca526447e81bf21b63964aa7948124362dc44869427114e)) (q (ReplayFast.packedGroup 6 0x599677b913b10925264a82919f2a2e4af471d890307fa4ddc47c92c72bb6189cb32519fa27637248cf95df2a69467e48c913b233e244446b890526da23fc4019512abbf3bdc89d890526da23fc48c919f12224274aef884911ae3eb47b3964511f13eb654c8ef7227624149b688ff1232467c488909d2bbe21247a388f924763bdc8f39341181624149b68b71227623fc48c919f12224274aef88471fc63cd4ae48fad17ae3cc44248eff2b464da4af98b65216e2f4c926964d165e49ac9388b6128e62f3c927938f2c02430499785df2812355ca9e94ed204a3b1c59f91daa33f3bdc8f39341120a4db45b888ff1f3a302c89d89192a0a46746e4919f2a6a3f1c76d8803109247bc7f18efd193a3cd479895c91f66240c5f095231e8e420c91c927f292651948708ee11dbe23e454c8cd11f364094a868fa3167e57d4b0891ab2c064332841d23b26823bdc605890526da2dc448c913b1db623fc7e38fe31e6a57247d68bd721823ecc5f090832c9a4cbc42489032a463d1c7989505233e47bc64e890d1dfa200c46a8dc92a6a419447c8a992bb653ccac895f319a22d9485b8bd321624e3cb0092691e6e18fc59f91ab28e62f3c8f59261219a45cc6648f7128ca543487e4f71a4763bdc9a08c0b120a4db45b8891922763b6c47f8fc71fc63cd4ae48fad17ae3ecc5f090832c9a3cc4481952311f22a64a7995f316ca42dc5e990b1271e58044248f471b9254d446a8efd2a0a467c8f7890d193a419479b863f167e46aca398bcf23d6498486691731992430499792692bb656446688f711006170475c8e492aa64afc87e909d1d621b843948797118622dc953877308664bea87ecf471e623564afa90fd2861392691d93411dee302c482936d16e2246489d8edb11fe3f1c7f18f352b923eb45eb8fb317c2420cb268f311206548c47c8a9929e657cc5b290b717a642c49c7960110923d1c6e4953511aa3bf4a82919d233e47bc4868c9d20ca3cdc31f8b3f235651cc5e791eb24c243348b98cc921824cbc93495db2b2252647249507255a3564a0d93a928623de47b28ef51e013ae691d8ef72682302c482936d16e2246489d8edb11fe3f1c7f18f352b923eb45eb8fb317c2420cb268f311206548c47c8a9929e657cc5b290b717a642c49c7960110923d1c6e4953511aa3bf4a82919d233e47bc4868c9d20ca3cdc31f8b3f235651cc5e791eb24c243348b98cc921824cbc93495db1d72541c8988d591d8650c275ccef7268223e47b88a992a46212440188d5233e4afc9e48eb91f86473483d8e3b1dea0c5c9214f37a3ce3bdc9a088f92bb63cc479b8f35120a4db447f880316e2302c8dc911d0bbe3b7c771939320ea3d9c8a89483261252fc9858f9b1e3212a459f85c1267a43946ac86d7213a1e5a7d9cef723ce44ec48c9505233a467c7e391ef121a24149b688ff1db63f8c7ce8fb324fe41949b088f9133e576c9f24fb39dee24149b688ff123244ec76d8fc71fc61764a82919f23de243477e880311aa44dc7d98eed11f2206caed86272aba560277ecef70a9a14dc7f151159dee566c88a8efca41f479c77b923b268244ec42488471532576c47f959119a237246cd8b710c4e468c9b093e51ffa241460584b322fa483c7f193c71f56568ca9192f9236657fc9358bdf1e5248b45eb900324e242cc65c8e0321062d9cb268eb5265e2f4c8589542a3df52648f7550d91be44ec755957728a6243484e87290dc2543276dcef7108e3f1a77ecefd233d48ee91d9341a3ce2f1277bd1e7120149c69388ef71205577ea7189c32bbd4c9e45288a329c5479e8f38904a1fb3e6c20e8ff4a0172cfc9b4900b16ca42dc5e988fd16c251cc87e938f1f5a4c9c5ec90c1249a59349978c91268232ac76d90f124c2433281bcc9d121a366c59f9036a3df47bc47c5037a06e4fa2abbd57723de5264aa6926f29f55536aa68904aaef23fc9b68904a3df44ec8f795771dd223f48c789010c7e576c9008b3d2b1248ec9038dc9296a3c5474492fd1e1a366c8cc95ed2ca223fc5b895091006171c7a8926f204a14f4aff8cd1280a56fc4828c0b26163c8c9508bd71b262a647f19621218223ac44f8897242e24648d98b651ab254bc84190ad245a42dc481964d1c062f4c8d191bb265e42c47fe8f871ec63da465c947126b23e8c8035651a6da24128c7d1e7120955b6a9b956d115955de89d9577108224048f38904acd3239477e51efa27647bc4888e131202479c48251ef922223ac903913b296a4bf48f788fd120a59a48c7965126da23fab28d4e3108e23f440185c70a7a5944791518f920a479c4805669920a18fc8f38900a40f24149bb913b1b92481c8f38bc526da23fc5b89669231e457c4888d5715323aacabf8fa70c4e18fc4818be111fa2cfc936912b278a54d44248847123258ec8df94091e6a302cae494349f4f44ec4888eab2bb623aca7188491f4d481e8f38900a27744ec4824f6b9ed6481ab1cd63924e5530ea3894c2abeb57b4afa8b65216e2f64ac48bd3249a5934858938f2c0245cc664926719264c9c860932f24d23564ab291d1201e33149958d471a9240248f254e9a366380c9165037a06e53a29f7d3ef22ed48e691c93ef20ad438e9f790e2aa5f54bc91c514ba29648e2999d3ef266556eeadd9238a91f40dca47556ba06e55aa9a0d0372681) (ReplayFast.packedGroup 5 0x45f49b05341a682402a81bd341206d3a2e7458ef69fc73f8c77b502590823bda8f3d1e720494f968f393e51ded4ef69a093bcacc73bdc8f393412cc548ae9a0922aa67b4d0499e523ba4764302a9ed53d1ded4d869b08ef6a7374e6c77b548fa682523aab5d3412ad552dea5b8ef6a09f413c77b5465a8ca3bda937d1e724dd3f2e3138ef6a4b7212477b4eaf908e3bda8dcd1e72371576eaed8ef6a83f4d045e9506fa6822f5a871c63f1ded4b1e3208ef6acd33bdc8cf913b2cd23cb48ce92c721c641bca0f94649c3b3bdc70e95db11f138768f38ef71c3a3abc47f925b2a46240c7e58d9b278e4ffc9f25537aa6e221479253c79dee44ec6e48fe3278e53a2757d36d12093f2e8cf913b2cd23cb4a918fcb1205496e77b919f227659a479695231206211c92d8fcb9f9624149b688fe9c3b467c89d96691e5a467477b913b2cd2467c6e48e1d236648b475794cf1b36380c6c98d911d824fc440c8811108e4064481925b1f9653ac47f50199dee211c8cf924b203223e408695db209a53ac47f504d9dee479c7e5904d227a4a92757cef71d5e244489d8dc91c3a46cc9169669233e42d492590192a2e3d4c8e094e3273626f46cd8e031b263644414882706f60de41bb937727de53ec47f53779dee4e6c9bb913b233e545c80c926520be4ac4189830f061240d499288ab1dce243ca7d88ff1c52522c9408df325e64a24035962b28d142d677b8903216a419493288f92bb655dc313890d223a4f9ca16917d25022124b2992eea16b3bdc481913b1b9238748d9922d233e42d48d48fc8acd359a477b4fc99f9623fc7e490e29f973bdc8f38fcb29f542d677b91e7233e211c47c95db0c4e366c85a8e0321c64f1c9f288fe9d5f3bdc89d8dc91c3a46cc916919f1d5e212470995171c76240c9bb8ef711f2576c75594369c273bdc89d8eaf108e384c8cf94cf1b36593a70ece1d1f8f44ec46a8fc723de243489b86e12cca577ca2988ff26da2412aefd07b233e2264aef5137a33e44ec837941f226e23047584e1d9dee44ec7e391ef121a212476d88d5233e3874837927d283e3e3c77091371dda23fc82888f91036232446088cb27923bf4aed8f252b864c2ca6591511dbe4b5270ed13b1f8e3b6c46a919f1c3a4c9c83290d5258d4c9e77b913b264e541447c89112cca533c96f919f215a35648f78c9d121a5264482936d1f3a48e447f920f1fc6240c7bd924b2c72454c7b4830924460f4c2044e1da2763f1c46a8e1d1e4a23fc9b689049c3b3bdc8f3919f122242b46ac91ef193a2434a4c913b2a0a22644608905226e4db491c88ff20ca387447c920f2c72240aaefc8c11071))) (q (q (ReplayFast.packedGroup 4 0x55dc64e890d2bb62a64856937b1ab23f2c8d18ffd1f563aac70e933311fe2dc490793e52bfe419483792392cd248ec8c388f72b6e2cfc92c8ef5289a49ac801927116ce3ad4a0f924d2c9a4cbc96f91b5257a2f7c75b90b1271e5804b31956b1e663e1ca518f9b1fea57248bd9169001e4d049688c8321b239047ee837ca5bf24146058a991ffa49ac8019271167e2dc470e92df299e54749fb9037277a3e1c9c78f692c0251c49155259920a302c8b88911222a23e4a5a8eab2aee327448c90ad121a3564999920f20ca48e4adb8b3f26f659a447b918711fe49647678b711c3a52648128f6b1d5e576cb1c92fd24362f7c83d94cf20a65474b1e8e8b267a243ca518f9b1fea418ca0e800f00260bdcae2929aab6f44548129499273656da755c90511f245c448891152aee2434827936d11fd45c68b88eab11f145c6482917126da23fa8b8d17128a6226484e9325113a225c7ce90251e5a24648cf88fd110a23e4b2291e7241254f28b8d09d28a64c9444e8899112e3e748f7890d22e223e27cec905204a526488a8f9d11f252dcaed957711fa55b4486919f233a3f1caec917d0dc21e5c48182f9249640d2a29c90522764ccca2988fea58f467c47e8919204a4b1c46e87d90e4e37c2972d59b25ca56eaa5bc8f9296e55dc486517d91f2) (ReplayFast.packedGroup 3 0x244488a94b5209e44ec76d936d11fe3f8c79a95c92a6e200c77e91ef193a24348cf90ad1c3a3564a4c88f91e2a2cfcaed914b21364194b1c917d1205576e60595db1e622dc49858ee128ca3b7c7cd91b9267a3f2c5f04f1591fe445478a85c721c61104a92858ca09f24148b88911222a23e4abb890d209e4db447f4eaf920a302c8b88911222a23e4a5a8eaf2aee32744868a99123242b46ac902529323dac4818be12a46492cb1c8f47257a4e6c83d88fd167e3874999900d278a533c47f8b712a3a200c99d933d28ca455ca4794c29ed72414605949922e2244488a9025123223e489d94b51ed646cc6e4922d1d5e)) (q (ReplayFast.packedGroup 1 0x445688a936da6da496c47c926f29f558d648696352b3655dc47c559ba4b6566caac94e2ac6b496cb1a536d91fe4db4482525ba4b62414757902522e2) (ReplayFast.packedGroup 0 0x92d91152b364b1cb1a5115a22a2442acdd59b26d9496e9b6925b25c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002000000000000140000000000000000010000000000002000000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000000000140000000000000000010000000000002000000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002000000000000140000000000000000010000000000002000000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 61, 112, 186, 188, 241, 253] 0x2002000000000000140000000000000000010000000000002000000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
