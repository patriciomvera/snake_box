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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14a23442883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820f418821) (leaf 0xb0559232)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1422744c891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b724c)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13225442815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x120810)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc21741081d)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0xf45e13c0)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xbbd702de)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x6604c)) (.fork (leaf 0x1ce2a453827) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xe9dcc252)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xd4da2246)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d638c35863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x12f82e)) (leaf 0x400708de1b836068060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 0 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444885) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13422805) (leaf 0xb6d662ca)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4708c1)) (.fork (leaf 0x1c62ac51883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x128820)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ae2644b817) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x122814)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1021e420839)) (.fork (leaf 0x1762d459893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf8dea25a)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11e88c)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x9211404805)) (.fork (leaf 0x15229444829) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xefdd8256)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744d895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xdadae24a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x131832)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 1 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 18 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 12 2 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1101e9)) (.fork (leaf 0x18e23c44887) (leaf 0x10be10266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a884)) (leaf 0x1f22e44c839))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023fc788e1)) (.fork (leaf 0x1822844c821) (leaf 0x140850))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12781e)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e27c4c897) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121812)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c454831) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x12d8aa)) (leaf 0x1141dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1622444788d) (leaf 0x11662526c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe57523a)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622a4538a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xecdd23a2)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1762744d88b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xd75a7248)) (leaf 0x1121cb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1422744c895)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x130830)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 11 2 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19626c4788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb956b2d4)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x54028)) (.fork (leaf 0x10f1a5) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe75c7250)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x128649490))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd259d338)) (leaf 0x1d232444849))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0xfb5ef25c)) (leaf 0x1c23746c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x11d633270))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc4581300)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xf1ddc3b6)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xdcdb2362)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1f23045c8b7) (leaf 0x2b5))) (.fork (.fork (leaf 0x12621c41803) (leaf 0x107607262)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(filled h 19 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 5 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 18 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [67, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23c474869)) (.fork (leaf 0x18a29446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xb255d2b8)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1c23045089d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xe05b924c)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xca58d240)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf55e33c4)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x2023c4778e9)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7c078)) (.fork (leaf 0x16e29c43827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12a824)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x10ea1b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xd5da4346)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x19231444885)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0xfedf625e)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 13 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 22 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x2023c4708c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe5dc4386)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23645c879)) (.fork (leaf 0x13225c4a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd159b244)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xc216428849)) (.fork (leaf 0x1762dc59833) (leaf 0x150870))) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12e8ac)) (leaf 0x10d1df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc357f2fc)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd212414809)) (.fork (leaf 0x1722a444829) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xf0dda3b2)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ba2744d895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xdbdb035e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc608bf)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x158900))) (.fork (.fork (leaf 0x1021f430841) (leaf 0x105603404)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 18 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(prev h 24 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19226444887) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xb4d622c2)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe2dbe24e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x112a23)) (.fork (leaf 0x1ae2644b887) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xcdd94242)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xf21d41c835)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf7de825a)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a626c4a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc057923a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1201c02803)) (.fork (leaf 0x1722c4548a5) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xee5d53a8)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x17626c4988b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1c236450899)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1025fd260)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 20 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 4 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 84 [82, 88, 92] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11c888)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x60040)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x129822)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1b22e44c895) (leaf 0x12964b494))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x123896)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1021fc3085f)) (.fork (leaf 0x1ea2d452895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0xfc5f125c)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e635468))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc6d8630a)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762ac5182b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xf35df258)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12689c)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2bd))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x108e0a264)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 21 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 19 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 25 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23c4748c9)) (.fork (leaf 0x14a23444885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xb155b2b4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1c22844e899) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xdfdb824c)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2744a885) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc958b240)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1c628c31823)) (.fork (leaf 0x1622bc5588f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0xf4de23c2)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc768d1)) (.fork (leaf 0x10e18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x73)) (.fork (leaf 0x16e29c51827) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xd55a3344)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1021fc3c877)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x154878))) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfddf425e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 7 2 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 10 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 22 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1922a44c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x11b886)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023e4788c1)) (.fork (leaf 0x16a29451885) (leaf 0x142854))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe55c3250)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d46c879)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0599244)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xa213424845)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xf95eb25a)) (leaf 0x1fe37c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc257d23c)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x9a11406805)) (.fork (leaf 0x1d22c454889) (leaf 0x148860))) (.fork (.fork (leaf 0x10a175) (leaf 0xf05d93b0)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xdb5af35c)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x104e02262)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 2 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 5 2 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 18 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 12 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 24 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x18e29c47887) (leaf 0x10c611420))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xb4561234)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe1dbc24e)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x13e2644b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xccd92242)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e230458891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0xf75e725a)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1a22c44888f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbf57723a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22a4538a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xeddd4254)) (leaf 0x1141d9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023f47a87d)) (.fork (leaf 0x1762744d81b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xd85a9248)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1722dc4c897)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1015fb260)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 8 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 20 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 4 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 23 2 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13a23445885) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba56d2d8)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5a034)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xe7dc8250)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1422644a889) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ea2d459895) (leaf 0x152874))) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0xfbdf025c)) (leaf 0x1c237450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2644a885) (leaf 0x11de34466))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc5d84306)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x19e23c2780f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12c828)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xdd5b3364)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x2023e4788e9)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b9))) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x1328b4)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 21 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 6 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1e23a454869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x133836))) (.fork (.fork (leaf 0x18220420821) (leaf 0xb355f2bc)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822844c891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xe0dba24c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x15229c14827)) (.fork (leaf 0x1e2304588af) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0xf5de43c6)) (leaf 0x10e1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x11718d) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2702e03c04005006)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xec5d1254)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1762744d893) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd65a5348)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1b23244c889)) (.fork (leaf 0x16e2cc53897) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xffdf825e)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(prev h 19 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15623c4688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb85692d0)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x4c018)) (.fork (leaf 0x1ca2d452885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xe6dc6250)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b22844c897) (leaf 0x127e48276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd1d9c336)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0xfadee25c)) (leaf 0x1c237c50861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x138840))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xc3d802fe)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xf15db3b4)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x11621441803) (leaf 0x106605262)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 2 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 15 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 3 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 5 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 18 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xb5d642c6)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xe3dc024e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1161f7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xced96242)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf21dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf85e925a)) (leaf 0x1be36c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc157b2f4)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x10a20c02803)) (.fork (leaf 0x1622a452829) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x12b826)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x17626c4581b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x12581a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1822e4588a9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1035ff260)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 1 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩,(up h 111 [109, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 23 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a2344280d) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xbb56f238)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xc3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xe8dca252)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b22e450899) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xd45a1246)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ca38c32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x153876))) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0xfcdf225c)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2644a885) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc7d8830e)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762ac4582b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021e43b839) (leaf 0xf3de03be)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xdedb624c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820f41c821) (leaf 0x119802)) (.fork (leaf 0x1f23045c8b5) (leaf 0x63e))) (.fork (.fork (leaf 0x112a23) (leaf 0x10960b264)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 16] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(finish h)⟩⟩,⟨⟨(conC h 8 (by decide)),(inc h 25 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11a21441805) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xdf5b736c)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x120890)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1422741081d)) (.fork (leaf 0x1161ab) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xf4de2258)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x114a27)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbc571238)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x70060)) (.fork (leaf 0x16e29c51887) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13c848))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xd4da2342)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf21d434865)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x12f8ae)) (leaf 0x400708de1b8360680a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [65, 70, 2] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 10 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x19226448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11b806)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023e4788e1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1288a0)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23d474879)) (.fork (leaf 0x16e25c49817) (leaf 0x126645488))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122894)) (leaf 0x1d2364648c7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x820fc1e83b)) (.fork (leaf 0x1762d459833) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf8dea3d2)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a626c49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc1d7c23c)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x11221404805)) (.fork (leaf 0x1d22a452829) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xf05d9256)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1422744d88d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xdb5af24a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1318b2)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1131e9)) (.fork (leaf 0x18e25c47887) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb3d60234)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc788c1)) (.fork (leaf 0x1c629c528a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea19431845) (leaf 0x12789e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x121892)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x820f41882d)) (.fork (leaf 0x1e22c454891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1f21e434859) (leaf 0xf6de625a)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1622844888f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbed7623a)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15229c52889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0xed5d3254)) (leaf 0x3b03e0700d91ac35064058)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd7da8248)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1722d44c895)) (.fork (leaf 0x17e2dc53897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1308b0)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 20 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb9d6c2d6)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x5602c)) (.fork (leaf 0x1111a5) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xe75c738c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b22e44c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xd2d9e244)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16a2cc52835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0xfb5ef3dc)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a25449885) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc4d82302)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xf25dd3b8)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xdd5b324a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1722dc54899) (leaf 0x2b7))) (.fork (.fork (leaf 0x14624c45883) (leaf 0x132834)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 9 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(prev h 21 4 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 18 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 81] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xb2d5e2ba)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1822844e821) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xe05b9370)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c49887) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcad8e240)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x720dc14827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21d42c839) (leaf 0xf5de4258)) (leaf 0x3b83806e8da1a83304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x11518d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a8a4)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xd65a5246)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x13a25446885)) (.fork (leaf 0x17e2dc59897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0xff5f725e)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 19 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 10 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13623c4688b) (leaf 0x10f617268))) (.fork (.fork (leaf 0x19214424809) (leaf 0xb8569236)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x42004)) (.fork (leaf 0x16a2a452825) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd219424829) (leaf 0xe65c5250)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1722644b895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c244)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf21a42c849)) (.fork (leaf 0x1762cc51893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10617b) (leaf 0xfa5ed25c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13a2644a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc3d8023c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d22a444829) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xf15db256)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xdc5b124a)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1a2334648c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1021e430841) (leaf 0x105e04262)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 60 0 2 (by decide)),(inc h 21 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 5 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 24 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226444885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca12422805) (leaf 0xb55632c4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe35bf24e)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1141f7)) (.fork (leaf 0x13225c43817) (leaf 0x124e42482))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xce595242)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xfa1d41e835)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf7de83ce)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1a62cc4a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2a04c02803)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xeedd63aa)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1fa3d47687d)) (.fork (leaf 0x17626c4981b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xd9dac248)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1722d4548a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x102dfe260)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 1 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 20 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 23 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x19a27446885) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbad6e238)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x43)) (.fork (leaf 0x16e2a453887) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1298a2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b22844c889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xd3da0246)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0xfc5f13e0)) (leaf 0x400708de1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13a2644a815) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc758730c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xf3de0258)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xde5b524c)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1822e45a899) (leaf 0x2bf))) (.fork (.fork (leaf 0x110a1f) (leaf 0x108e0a412)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 10 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 19 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(conC h 7 (by decide)),(prev h 25 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23c4748a9)) (.fork (leaf 0x18a29444885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xb1d5c2b6)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1422744c821) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb836e)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744a885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc9d8c240)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x620b414825)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21d434859) (leaf 0xf55e3258)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23bc768b1)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbcd722e2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf3)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xd5da4246)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0xfe5f525e)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 22 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0x19214424847) (leaf 0xb7567236)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e478881)) (.fork (leaf 0x16a2a452885) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe5dc4250)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x2023e46c879)) (.fork (leaf 0x1422644b895) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd0d9a244)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x19231c24847)) (.fork (leaf 0x1762dc59893) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0xf95eb3d4)) (leaf 0x3bc3806f8da1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc49883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xc2d7e23c)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11e21c07807)) (.fork (leaf 0x1622a444829) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xf0dda256)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x158880))) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x105603262)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 100] (by decide)),(inc h 2 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 20 7 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 5 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13222443885) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xb45612c0)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe25bd24e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x10d1f7)) (.fork (leaf 0x16e2644b887) (leaf 0x124641274))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0xcd593242)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x820f41c835)) (.fork (leaf 0x1e230458831) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf75e73cc)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a625c4a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbfd7823a)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15229c52829) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xee5d5254)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xd8daa248)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1822e450899)) (.fork (leaf 0x1ee2dc53897) (leaf 0x15687c))) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x101dfc260)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 1 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 20 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 4 4 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 23 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2744688b) (leaf 0x13583a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11c808)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x5b036)) (.fork (leaf 0x15229c51827) (leaf 0x146685286))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe7dc838e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b22844c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x123816)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1021e430859)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0xfbdf03de)) (leaf 0x20238450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x16a2744c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc6585308)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5188b) (leaf 0x14a864))) (.fork (.fork (leaf 0x106a0b) (leaf 0x12c8a8)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1c220430821) (leaf 0x12681c)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0x2023f4788ed)) (.fork (leaf 0x1722dc4c839) (leaf 0x2bb))) (.fork (.fork (leaf 0x10d183) (leaf 0x108609264)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 6 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 0 1 0 (by decide)),(inc h 25 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x12e23c44887) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11a804)) (leaf 0x1722a44c839))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe0dba372)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c49817) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xcbd90240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xf21a41c829)) (.fork (leaf 0x1e2304588a9) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x12d82a)) (leaf 0x1121dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19e23c4380f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x10d1a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xecdd2254)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x13a26c4981b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x124818)) (leaf 0x3943a86d0cc1963084504a))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15587a))) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1005f925e)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 22 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xb8d6a2d2)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x4e01c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x143856))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xe6dc638a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xd259d244)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc21742884d)) (.fork (leaf 0x16a2cc52895) (leaf 0x151872))) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0xfadee3da)) (leaf 0x1c23746c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13a25449885) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc458123c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xc216428821) (leaf 0xdcdb224a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822e45b899) (leaf 0x2b3))) (.fork (.fork (leaf 0x12621441803) (leaf 0x106e06262)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 9 6 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(prev h 21 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 5 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13222442809) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xb65652c8)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023f4788c1)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xe45c124e)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e2644b817) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xcf597242)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf85e93d0)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e80c)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x5209404805)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12b8a6)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12589a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x103e00260)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 1 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 20 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 23 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xbbd70238)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x64048)) (.fork (leaf 0x16e2a453827) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xe95cb252)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xd45a1340)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1ce38c33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0xfcdf23e2)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2644a885) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc8589310)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x820f41081d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0xf45e1258)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xdedb636a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0x119882)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x114a27) (leaf 0x10960b414)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(prev h 21 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 13 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(conC h 9 (by decide)),(prev h 25 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e1c7df8b1e9f0f2c447c38b129f7f3efc7dc8fbd161a2c3c57b8af91c122aac5648fb715de3eee56e897d15bd3ede5678ad89c132be457b8aa112f22a8a7decfb91f7a2ac27dccfb91f5e2a6a7dccfb91c1e2a2a7dccfb51f7229ea7dfcfb11f7d3ed67d88fb514d13ec67d88fb314a93ec67d88eb71f5a28fc5208a37147228a450a8a0f12c628427dfcfbf1f6a3ee47de8faf1c1e2bd45678ad915e62b7c56e8a6914f62a2c54d8ab115922aac5568aa115462a645448a7914ce297c53080b709ce24ba7decfbd1f5e2a727decfbd1c1e2a327decfb91f7a29f27dccfb51f7229b27dacfb51f66295a7dacfb11f6a29127d8ceb71f6228aa75bca231f0228927dfcfbf159e2b6a7dfcfbf1f723ef47d78e0f1f663ec45658acd156e2ae475b8a5714da29f45468a9d155e2ac45518a9b151629ec5348a551c1228ac51f8a39095224b2704ca231c12289275bcfb51f62290c5228a3914563adc5124fbf9f7e3ebc7078fbd1f723ecc7da8fb11f5a2acc55a8aa1153a2a3453e8a6b14da297c52b8a43148a28dc516801d141e28527dccfb31f7229627d9ca4d1f06293a7dfcfaf1f7e2a7a7d7ca911f1a2a4a7dfce0f1f7e2a3a707ca811f0a2a0a7dfcfbd1f7e29fa7decfbd1f7229bc5388a5f14b229347078a4e9f7f3efc7de8a729f7f3efc7d78a5c9f7f3efc7d98a4a9f7f3efc7db8a349f7f3efc7dd8a209f7f37ec6fc8a0c9f7b3ebc7dc8a5a9f5f3ecc7d78a489f673edc7d98a329f6f3eec7db8a1e9f7737e46fb8a0a9f733ebc7da8a469f5f3ecc7d78a309f673edc7d98a1c9f6f37dc6fa8a089f6b3ebc7d88a2e9f5f3ecc7d78a1a9f6737d46f98a069f633ebc7d68a189f5f37cc6f88a049f5b37c46f78a029f533ea46d94fab9b623ea64a28dae9f3b3e746484fa79f3a323a7d2cf9d19193e8e7ce8c8a9f433e746444f9f990e3e7649d8c849f3700244e0800a9f3300244df800a9f2f00244de800a9f2b00144da80069f2700144d980069f2300144d880069f1f00244c2800a9f1b00144bb80069f1700044ba80029f1300044b980029f0f00044b880029f0b00044b780029f0700044b580029f0300044b380029eff251c49e89569efb251449d89549ef724f44a389529ef324ec4a289509eef20840054f75903e002a7b9c81d00153dc640d800a9edf20640054f6d902e002a7b5c81500153da63f6800a9ecf1fac0054f658fd2002a7b1c7e700153d863f2800a9ebf1f8c0054f5d8fc2002a7adc7dd00153d663ed800a9eaf1f640054f558fae002a7a9c7d500153d463e9800a9e9f1f440054f4d8f9e002a7a5c00b0f9a00227a4c00b0f9600227a3c00b0f9200227a2c00b0f8e00227a1c00b0f8a00227a0c767000d3cfe3b280069e7b1d8c0034f3b8ec2001a79cc75f000d3cde3ae80069e6b1d6c0034f338eb2001a798c757000d3cbe39580069e5b1ca40034f2b8e4e001a794c725000d3c9e39180069e4b1c840034f238e3e001a790c71d000d3c7e38d80069e3b1c640034f1b8e2a001a78cc713000d3c5e38880069e2b1c3c0034f138e1a001a788c70b000d3c3e38480069e1b001c38380049e17001c38280049e13001c38180049e0f001c38080049e0b001c37f80049e07001c37e80049e031b940014eff8dc6000a77ec6e100053bee2c480029df3161c0014ef78b0a000a77ac52100153bce28f800a9de314740054eef8a36002a776c51900153bae28b800a9dd314540054ee78a26002a772c4fb00053b8e27c80029dc313dc0014edf88ce001a76ec465000d3b6e23180069db311840034ed788be001a76ac45d000d3b4e22d80069da311640034ecf88ae001a766c45500053b2e22980029d9311440014ec78006113c0004ec58862000a761c42f00053b0621680029d7f10ac0014ebd882a000a75dc41300053ae620880029d6f103c0014eb586820022759c33f00113ac619e80089d5f0cec0044ead86720022755c33700113aa619a80089d4f0ccc0044ea586620022751c32100113a8618f80089d3f0c740044e9d8636002274dc31900113a6618b80089d2f0c4c0044e9586220022749c30f00113a4618680089d1f0024185800a9d1b0024184800a9d170024183800a9d130024182800a9d0f0a8c0024e8585420012741c29f00093a0614e80049cff0a6c0024e7d850a001273dc283000939e614080049cef09fc0024e7584f60012739c279000939c613b80049cdf09d40024e6d84e60012735c271000939a613780049ccf001413680069ccb001413580069cc7001413480069cc3001413380069cbf001413280069cbb09640004e5b84ae000272cc2550001395e0b680009cab05ac0004e5382d20002728c1670001393e07580089c9b03a40044e4b81ce0022724c0e50011391e07180089c8b03840044e4381be0022720c0cd000138fe06580009c7b03240004e3b818e000271cc0c5000138de06180009c6b03040004e33817e0002718c087000938be04280049c5b020c0024e2b81020012714c07f0009389e03e80049c4b01ec0024e2380f20012710c0770009387e03980009c3b01c40004e1b800201bc0014e19800201b40014e1780a6000270ac0510001384e02780009c2301340004e0f80960002706c0490001382e02380009c1300dc0004e07806a0002702c0330001380e01880009c0300bc0004dff805a) (ReplayFast.packedGroup 6 0x16842df5147a28e223449b5165849225028b1c86313da217a8b0c5fb1259457e7228feca2bb04947be515b89ea24ba8acd10910b9455e2cc8936a2ab22e48a9c82311cd454617f8942a29f092c4a0514d9c4625847f9514ba28e0dac8a4c8b31291451e83383731291388e4958e231c5a008a8a2c4c91259450e284892ea283168c89a513f92921d3488f513d9156252289dd1112212416289bc943057a3edc89b91398de6250289bc94304c63eda89ac1b3126d44ce1ce89c3073144c61cc8948a25f24dc7128e21036544b620d856ca257250412f9129842a0922893c941049626bc1275125929607941b59050a2471ce43978f7aa24324bc27989cb09e1447e4a488051155447609d80f91c85446e292859f0b8d446649b85990c96178288bc1e503ce252c45e88fea22b252c45e863d121623fa889c92f09e6273c27a5111906a20bc7bf510f836224da886c4cb09a2253a865c92f21963dec26684f2a0df14d4837510b9326083a884c83910663dfa883c0fb0a5624c2880c0f5220144160f481e30b3218ba881c13d1261440607b80fb125643fe24285bca09f24dc82785e0a1fb121429385c4a1f706bc49b50f99256259487bc025125543b68768d32a1d743ac6c150f5a1da34d2879d0ed1a6d43c68758d84a1df24bc3b684d309e143b66978f931a6143ae6bf8f991b0143a649b81e5035d439e8658f7b0b3a171286dc93703ca436a872c1e5126e07940f490e38b32177a857d0af1a8d43868578d48a1bf42bc6a550dd9aae0b1c6ac50db86d606ba86cd0950b1e3f9286bc93102ea3f9286ac1dd1269434e7cb8314a1a318f433650cf8dde20ac866c58f10b5432e23884891ef543260db8936a17b0da485e50c7845e24fa85ecf93217943161bb8188a18704fc49850c19272140c33350bf9ebe3dfa85ec2bd050d42ee37687b8a17341144558f5d0ff63dfa7eec94912363f7285bc53f024624da85ac5030ccd42ce7cb8347062942c63b587751ef542be6a18f951a8942b628786070ccd42ae1b090a990ee24d282bc57920ad429e1938314a14b0f3475583d0a1470cbc4068930a14322c44a4509f8ab614a4291909d90ba216c7af8f6b1efd426e3cc8f7aa1331dc43c08f7aa12f24c4079810d1fc942560bb85911261424e49a886d2123180c2e04f01929623fc47e8efb1e02253a847cf2f093a3ca449b81e5211b23f44a5508b926a42262cc85c2a10f0184495508580b601544a64e43926204ec09e8e4321073a847be508188761b6283fc73d0e663dea83ec94f086a13d283dc0d70a0e24ba83cc2ff135e3eda83bcf291d9e3dea83acf291ef541ce3c98f7aa0e33dec2ce848d0bbd413e827906f8a7a3dfa836c7f910063dfa835c9a3041d41a6206892aa0cf221443e893706ea252a832c4250ad9418e43688e6a0c30d641b088e6a0bf1eec4a1505d829a054c7be505b9186137c317505987a6252a82bc57f02a23dfc7cc8f7ca0ab0a3c1448f78a0a724b401e8045125611f425f505187a2252a827c9370a6a166c2f0504d926a149c23e85bca09724e47fb8666a093035406c90478cce24e2822c949116227d445750439bda37f2820cdeb1bf93f367e68d0ea07f3f34686503d9f9a342a81dcfcd1a113f1e7e38bcea0733f1c5e650379f8e2f2a81acfc7179140ce7e38bc6a0633f1c5e24fbf9f7e2d6a704ce09168940be7048b42a05b38245a0502b9c122cfa814ce0916793e1e7c38b1ca04f3e1c58d50259f0e2c62811cf87162d40867c38b149f7b3ef4585501f9f7a2c227dccfb915d940767dc8aea9f6b3ed4561501b9f6a2b027e5cfcb154d40667e58aa49f5f3ebc54b50179f5e2a52707ce0f150d40567078a849f633ec453b4fc59f8a2992809cfc514c53ece7d98a52a0233ecc5284eb79d6e28a2807ceb7144d3eb67d68a16a01b3eb450a500b9bde2802804c9471129401e4a38892a00b251c4485003927a1b3a800c93d07e93ffe4a283a89ffb25141b14ffb928a061a78cc9430f721eec78c89f31ef53fe6495802112b2008a7fbc51112593fd633689389fe700ac4954ff18b323fb47f7c36b126d3fb62cc85a31fd706d449b4fe9926a079449b85990b813f9e06a892d125e109423b84be9fcb05144984fe38dd220ec4324fe1897e10744954fdf9292180c7eec86d11553f6e17c8e7705f93f6626988c30c553f5e4a082a7046a094a7eac93d1256250411186849fa714dc2a08f7e9fa324fc10a825f04593f3e45e88e29f9b34147c58d069f8f2f047c48bc29f6f0bec4a14fbd9f722bc47de8fb69f733ed47dc8fc69f7b3ee47de8ac89f6b3f2c7da8aa89f733ed47dc8aac9f972a845518fc99f9224bc23d892c9f93023c495848112593f1e5628acf15ad3ed67da8faf15313ed67da8e0f15113ed67d88fb514f13ec67e28fb114cd3f1652f8a611f833f04497843d1256019c4994fc180d624ca7dfce091f7e2d1a704cb391f1e2cea7dfcfbf1f7a3ee459a8b23159e382456c8ac715922ae45558aa3094e24b2704cf871f7e3ec47da8e0f1f723ebc59a8acf166e2c747e18b0915de38245338a791f822a2454c8aac9f872c8c5908af713062be27e0cfb11f6a383c7d78b2316422bbc5788add15be2b5c5628e0914ce29e45448a9915522a8455180b309c224ba704cadf15ba2c8c5908a5f14c202d4271892e9f7f)) (q (ReplayFast.packedGroup 6 0x252280fc2fd12853ef6118823712993a067408e8701794036897892b1c5638a40da8129025e00aa7d6c92b0042256c0134fc3897e466c23c91a4a36346c440390a3126205d409d4fb381623de27e2d18d12953e1e5678ad49f7f3efc704ce091f0e3ed47e58faf1c1e3ec47e28fb31d6e28f451c8fc312623eb4495803f146d3eb67c38fb51f963ebc7078fb11f8a3ecc75b8a3d147224b420f8a369f873e1c7da8fcb1f5e383c7d88fc51f663adc51e8a39146e109c4964f879f0e3ee45678ad49f0f3e1c599902716623f0c5824eb79d6e3eb480589ff13fa4034507895d14213e1e7c38fbd203a2b7c56e901f15ee25f457c520d92662f4484a8bd2a423484449b920d1262483c49a81bb184d48464968c290bee309a907c92d18521814613520d925a30a43078c26a417482c4a58c5f0ca23172905cc5f22f23172904cd251f22349a903d207128248244a187791a9d481e903892f1a9e0adc6a65209a40e24bc6a782b51a99481e6a787891a9948166bb8f971af1480e6c490a31b0d48066c78f9b1b2147fe6e788c51ba1478e6da91e3129242ac6db51e39b6a21bc6db51dd9b7a36fc8ee9147a28e252a8eed1dd23c625228fecf79231a0aec8d151fb85660ad447151f9900a21928fbc549129d47d608e8115129947ce6498679192947c66548cab0d3a1a444a751efa306440a73cc9371cf639e40d651ed88da17028e5c3a1133a0e5a8f5c5df126d3d1626d91d38b4218ba8f0c63723c147a67ca8f7aa3cf07041cf836b2369477e7968f7aa3c736f41b68dbea33f138c272919e9def171449a4ecb9bbe378a7b7c1c106d60e7a8a1d1431ede3dcc7bb8f751b5244e442f88651d963bdc85189df1262478c49780d91642477c49c8c6d0b2e196c33089330afe077c4b681db03a2375c47388e3126a30dc78b886d10ee0ad42bd89491b6a479c0e0892d126e13fc2cc862f1e6e46942ef85e323d2474c1d082d9052e3b1c4d480bd127e3f247a24ec7815602c482a4f45925a24d44998f4b1e8a171488381650986107420c86ad0d4a14bc4a785331f161b9c1fe8f271d8e111c4a084430dbd474e1b691b4a3d3317c6278c29126225240e08c0d17e624d449b859917c62f445d48b8f16ee2be480f8f87166238247df8acf125a471c80d8ad51f722c148138b2d205e2d645b98b8b174a2ef47e38bdf17e230246118c351896316c6358c811f3a3cdc8d285e30bbe24bc15a8d4d1b8e349c4998d871a2637a48208d671b32368466e8dd11f36363c7a28d7905be0bb41ef837d1aae34e44a58ddd233a36f44458de31ef6376c23684db1baa171456e8dcb220e2b9c6e18b4902ca2c046dd8b55204a3ea45b88b2b1b5a2e1c8168da517422d4c6ce8bb916da365481c8b831b1a2f745ce90f117de2ed46be8c05206e307c5ed8c3317da311c6008c59183631a46188c7f18863e9c62b8ca718ce31ec7d28ca319823b1c67891e923a647ac26186ab0d46472a8f5d1d30d5a1a948e5cc951956327c65d91caa3d325044968f4b1e8e3d14407881110260fec1ff85310eaa14bc3a984c3080e101436f51d3925a1ac435784c2a39724b449f8cc319ae33b46808fcd1a36334c6748cfd207e34646918d2d21e6350486f8d551ac235bc6ba8d6b1aba354c8708d3f21ea34ac6908d17207a33e46728ccf196e32ac35186a509853b1e4988f9b1e963d1c12283470f161e341fc854f0f521e9c76391caa3cf25248f382ed23a5479e4a4839f236a0dac1b6892d126e166431785df1e6e46928efc1d71265478e8f1893923be076449951df9ee63dbc89c885f10ca277c4988f7523c624e40bd91df2146239c47191db09ca250412f893f100a25240e490ab07d6083c1cf893303a624d48f3894b0ca246d28f3c36b23cb441449b51e38a0624b28f0c5990c5d440607a91011269477e06e850b127147766de90671b7d476e3c288e2a30b16648c251d99e623dea8ebc94903820dbc1cd51d590ee0ee447351d387360f7c8da51d1898624b28e7c10f021625328e6c1bb2306050a8e5c54d2393044408f8f7ca273098c89c4f819f02253a8e3cab7093e2ae28e2c3eb1291470e0e48948a383024413e51bf96ba14fc5af51bd8a76253a8d4c069235146ee8518862a373250436e89eb0db546de15482ad1ef146d64a59147235946ce1498948a363070c49881c5100e2522851c809214625228d7cfb31f8946b647f894aa357324c3418c94a35325047e080610dbe19dc49551a785fa0be4146918ca34b123424e8f7aa2873dbc7ba87b70f6a450c47151a39202252a8a1d143126542560bc90951271450e0ec81df228624e28d0c94b11f6279c480519f8dba25028cec8fb1295466e260892ca333140c497519786c20d644725195928624a48c9c6f50f7146464a0824d12ca094a8c7c0910116463615c82bd1ef1462e49b85e113aa176287fc52721fd462605480af1ef1461e4a4874520ce22c28c2c9370c6e179c2f05183823204347be5181839245ec4964ff792723fdc33585fb125945fe36186c9129d45f625f9053085224fa8bdc9390bf6140c335517983d207c449c8643126d45de45e890520c545d649c83e303ca083a8b9c68d0d2a44328b8c7350e7e3dea8b7c74f0e960e628b6c9430f7a3c743dc4e0d928209247068252a2d7044c08b894ca2d318f4335516788e6) (ReplayFast.packedGroup 6 0x4a0a94acc192529484660b9294a15f42bc90852939826484280ad015252542be60a9015a02a2fda870cbfb202b40545f250dfa02a2fa27e3cbbd1f8d481e5df8fc6a0732eec81c526f977240e281bcbb7206d49b65da9036a06b2ecc81a5033976240d2875d0eb206548365d69032a02b405490650eb975e405680a8b92a1e32e5c80ad01516f1480e5be9015a02a2d82934cb65202b40545a65201a02a2d42817cb2f205d40ae596902ea05b2cac8165267a4ce40aa814cb272055405680a9028a4cf40545945027960e409a8f1cb05204d40965819024a0472c04812525fa4be408a810cafd2045405680a9020a4bf2bfc80ad01515c13e1e80a8ae49f6b3ed47c3501ba0363e1a80acad1202a2aea8d7d015157d3ade75b91aea083379c82051dd9bd24102807c9fd201d49764ff900e9f533ea492e4fab9f5647727d4cfa924bd3eae7d591e2a4d749ac9335205a40a4802935d26b24d148169029202a4d749ac8785205a40a43aa935cd7524d548166b99204a4e349c49365273a4e649ba904d209240d49c693890dea4e749cc8705209a41242ba938d2711a8149ce9398d3ea413482469e5271a4e243ca939d27321e9482690490eca4e3348c93852739a4249ca904cd1f24113e7e6388f9ea4f349e4931527ba4f649d293ed27d24ed4a3e947928aa5234a449055289a51230e4946529398224a4a7e3cfc724c940e681c9284a06f40dc9435035a06a4a5a819d033253148369068bab206140a65929028a0432bec8104fb19f623f2a80ad01520313ec67d88faea02b405480b4fb19f62383a80ad01514ea404c51d9010a01f403c8058a12a6a30a549a7d247127d410e6f290431bc2377c6ee90411bd2271c6f3534d925a17dc49b86111292183c0e08930a3cf479c4a4500da01a24da873d0e71269447688e8930a2fb45f449651a7a34e250a85cd0b912913f9e06e8fe6a13f157c84f534b83a624ca92cd259126147067c891c0a69311dc4965167a2ce24d29a3d169127143fe87f89349fef03547fb50fda1fa24d29a2c1d91271429e7cb90a6a15b42b449c53439f8211029a0cfc1087d4cfe7e48092a397472c4a44e819d0224ba899d133129143e687c8ff2a14b42944a550bd851242f299ecf9505494cee7c780eca67306b449b5337879a252a99ac66b12714cce3378938a66319a449c532f872e2522996c8f912954cae47b894aa65313cc4975327804e24aa992c02312554c8e0a18930a6430504498531f827624c298ec5db126d4c6e4568948a63322d44a453178bb224da98ac5e3126d4c4e2f08936a623177449b530f8b8624d2986c5c112694c2e277892ea6131ef44a153078f82250a982c7bf12854c0e7c586e69f073e0c21953019f2a1da297fcf8d08d14bf67cc87eea5f73e4c39652f98d6e24fa97bc3cf12954bd61ea894aa5e71af449f52f19f2e1f7a977c19f126940168339004a013419c8044f859f0a01d2976c20f12714bae0b28932a5d30e844a452e787362522972c39f12914b8e1818942a5c315bc49852df8aea24c296ec56d12614b6e2b88930a5b313c449752d789da24ba7edcfdb12854b5625f892ca5a7131c49652d18b7e24d2967c5bd12694b3605e892ea59709344a052c985f2250a963cf9104f94b161298940a5870c044a152c184a22502803d067200d4afe3dc8942a57b131449652bb805224aa95cc02112554ade35d893ea56b1ad449f52b38d7224fa91ac6b3127d3dce7b99234a56324bc3bd92af8a1213ca82bc15b20ad4ab60c185a9126d3bc67778ef10c614aae20f892c9df73bec41b894ea5531b644a052a79f221c5a952c1e5254722f44a552a19cfe3a0c8c8529f907620f44a7529d92920f841b5924ea46b3d8c91a5147926217a48378572a0cf419c8a34f899f1205ba94dc59922813ade75b8a3ca41b48345ea5299a41a2f5a94bd20d17b148469088c2ca52b48446175293a42230aa948cc4f18a54a3e6278c54a51b313c628520ba416318a945d20b18c94a269058c60a41348246945207a40e3542902d2051af5480e9018d8aa40348046c951e3a3c636e28eed1dd1b8147fe8ff8dd2a50f48345ed5285a41a2f72941d21118614a069088c32a4ff484461a527d989e315a93dcc4f18b149e66278c5aa4ef482c6335275a41631a2939d2091a5549c69048d2ca4df481c6a9526da40e3552935d2051af949a69018d8ca4cf48046ca5265a41a2f7a931d20b18d549868ff8dd49c1338245ab525fa3c636ea92ed1dd1b853efe7df8b72a0cb24c42ff9064a4b746b41638902a4b30c9408c8142a0cf0db48338948a4af25243a285f5116149561a6834f1ef9494e0ba8932a4a3252c78e8f2111f9493e1ce8948a49b14b42928f7ea49738544a65249926215bc773856ca48f1d3c49650cd900e4332922c58f0ad9490e49a85c31da616f2920c0fd125548fe3b991a4a47b3f0403084f113a213ba91dcfc100d213b291cc9350c0243fa91bcf631efd48d67778f7ea46720ac4a05231926a167423685c4a45f21cc2de522d89a618ba915c59b0b8948a67b98f7ea44f1cc485851ed926a16748f652259da618ba911ced51db218ba910c5990b89487e26684d31ef548764a080652255486e2948523222148660818934a42f102c495521583ce194c49b5213929207241968396a41f070c0e4893510da))) (q (q (ReplayFast.packedGroup 6 0x512e7e080692615512623784871ef5511e90f8f7b0b5618caa22ced91e463deaa19d4331efd510e43f8f7ea8832d7c8e48b5ca0eb3cf483a543f9aae356415d82bf1ef150f62a28f7ea87722f44725439830605f43155437830605f431754359d5a4b2aa19c62d1de618baa18cda124aa367aa16cfc100d20194a16892ea85f1dcc3c1942aa85b1dcc3c1892b285724bc7bd921f08de456aa14d2ab1fc9509e95288e4a84b135c2678f7aa847208c413906ea843404480b541fa7d64042a0ecc93042e3252a0dcb9102aa2e3aa0cc21500ca4ae2a0bc8c1104a239a8dec5392379505685085cf2619504e84a8932a82324dc8d28f7b0b4e4c52a07cfc925a9503610990d2a81715fc2bc8f7ea20f441c0838934a8130844963540788ea4b5aa02c9430dd64afaa01c94320e64c12a00c42725a94ffe01e8fd0a7d3201c9f453fd929645e499b53fb9e523c629fcd1410c7a4fde8bc894aa3df257c08091eea7eb082c82353f3925e487c8ad53f1925e487c88953ef9b42367c1a9835112994fb651b92ab14714f6666e8cdb27b21b144a753eb9b4244246cf53e9a14620149909053127d4f9e5af811b16b94f96160825d25c54c8698f898b26414f8e07a80fb01ee4b3c23e892aa7c311f420e92d4a0e71e5c83953dfa57a4f7604f80991ef14f6e89c885aa2bb42dc8ae4e799cf24ebc7bc51299282019489453d999ba1b2c66d5129a25225029ebd11123694f567758ee90c614f4e7758ee726254ede9db8862a0eb3b5483a53d1a272097c42d93cf900a24fa9e6d18321f54f2e83792e09c8f391c84153c9927e107433b9234a78f1fdc4008f7ea78b24fc4a487f726364f0e7b292b4a78324c44059064a77f355c9d68d589ebb44f47ae90a0a7773dfc88893baa77b25243a5911ea77721e48d653ad8f464eb29dccda1107e367a9dbc9ef10b94ed611090d2a767250c8a889a9203d4ec63a08e62a3eb0f6c1f491f512954dee1df83c1226947d631e91f49c7b250c71e80a126f547d64878ff4a39f473c8fa8f7ca75f38bc7139338a75b1e7c7bd53aba0ae18c29d4ce6f1ef14e9e2458f7aa74b0b0c164894ca74733743638cdaa72b32f465c935d27294e8624d894ea73f1fc49cec87922914e6e9c58936a71b415c9c653998fe221e445b53979c4a388499c539599a6333c6748ce520624d8694c8d191a2e4d848098d6b1f5d4e4e78b8f7aa7174e2c4985391828e3df29c7c3a50c7a252a9c6c5990c614e2e8c181c126454e2688891aca70f24c4990898f1fc94e1601e892aa707425449890d912d24c8a955c03f255624aa9c0c089011a3de2731c7371ef539967328e631292070482a937f86e2493a9bec943231a4dee82a9150a6f3417c7938f18a6ef0a643a38948a6eb10e44a75287a50e338a9b9ccc719c53ec69438cdea4bf331c66f4f9f993232ba80ad01519693e8e64c8cb4a5134a247d15263a4c63e7a949d2891f3d4a565fc9294a1c34384949526797f24a4a906d20d17cd480e5bd8b94a1d72dec5cd50df969e2d8a900d20116d140a65a78b68a04340848145287a50e4a169429015a02a482e9059263a4c642be85790e1a1c2437c87590f1a1e2480c934d269240348049338f8724bd3ade75b8fb0a0373adc80d4fb59d6e3ed29b1ceb726c54a1e75b9286a50b3adc94250159d6e4052905ceb72415498e75b9262a15f3adc85750e19d6e438286fceb721bd43ae75b90eaa1e33adc87852039d6e480a934ceb724d1480675b9200a4cf3adc933525f9d6e497a8d7ceb7235d3e1e75b8f86a6cb3adc9b253718caa1a2a9b7c7ab08954db64218448a6d72264344536985a602529b3c8c9112d3ee646483f69f6b3ed47dc53639f6a2b9a9b2cfb526c9406e80d9362a35f46bc5714fb19f622b8a9b2d1af15d14d8e7d88ae89f0f3ec47c35261a4c2376a80bd0171bb53ea66d38fa8a02336947d4526ba4d636727d7cfaf1b3949c69389010a03340648085361a4e235829afd0191ac13f366778fcc9f9733bc7e5535d99da3f2a9adccc119ad4d6665f8cd6a4f3330466c4f9d9f3a3292932d265194949fe93f9278a1db43b493c528ba4fe4a2a9abd0ed25154d565f88c08a3c72fc46054fc7974e3f1a903cba7240d3efe7df8b8ca04f3efc5c5501da03a409a7dccfb923c546be8d78ad29f633ec456953539bba378a807ca0f201d402e508900ea4bb283c92e4e0f94224972902d2051b3549ce9398e0ea02349cc6b15013a4e63572904d2091ab5383e9048d5e9f633ec455e4fb59f623ed28d7cfb1235d49866e69260a02f372c93051ff9b9247fa7d4cdad1f513eae6d58faaa4d735c49354faf9ade49aa938cd1d24e1406668d92709f9b340c7e64fcb9a023f3281fccff207d40c667e903ea07b33ec81e529999f240f281dccf720754a5e67a903aa50f4a1c6645285a50a32c2943d2851959405680a8c9aa50b405464b4f9d99063e72932cc811f393e9e63f8fa69f4b31f47d2528d98f63e927d1cc791f453e8663b8fa2a417482c7d04f9f98e63e8280ad0151f3d482e80a8c74a4f3313493c528b989649e293dcc4924f549de623927aa4fb311493e5275988649f2947cc41251d4a4661f928ea4c7498c948528998764a4280ad0152511498e80a8c3ca4ff309493f50ed984649fa940cc21250143d660f9280a507307494150f39836) (ReplayFast.packedGroup 6 0x55661b792e4a90b5214914919ca37324b48cd89d123a145fe4a091bd22fe10dc8dc5557a5b6173477b517f8a7214ec8bf906ea98f27dca63555583ae24caaa9c8752349554665586971951553e49b8599262955361499212aa9725fc9765549925a11dc28292d4aa8f47442da91eaaa8b123c8f45537925a54dc281892f03ae24caaa1c94305120af47db55418b32416aa9fc49d126d54f64a4828906d244c2a9cc20503a654e449a553b899a134c8b85537925a181c89c8425040a54dc49a89332a7324b410381d7125e11dc8a292d51e46491c39f94992a0154de0e98932aa6b54441ac88dea8bf1bd4a2f552d8c6e18f4a9651e9894247a49ee55338c7a252ca9981810c6e24daa99d055231a54c6153901eaa5f1ecc964552d92964a7449b552b8c6e18f449b836b129554a68c69124aa4f11d44975525a5ae3b548ad53fb9d9e4feaa91cecf12861bd49fdd3fb20bd3f1e37a9378a893391484150efa1de24bca24942b0eee4b5a89cd1390df6250a817d0a3071244f2942d17903ca4cd29f6c6f70dea4b229b0c8bd211953a64a182b922a14f869f0892ca917522ca749360a72b522ca749394a4e753a49395475a8ea4fb4942520ba8ea4fb490550afa8ea4fb485750f1a7da51d48785269a8ea4fb49344fb59f6a40ba813d0271f8d481e81392069f634fb4a3a8fb09d6f4fb475b501ba7da406a8d7d3ed235d3e1e9f68f86a6cb4fb49b25201a7da4802814d475205140ae7da902aa6c74fb49b15287a8ea4fb49435019a9d2406280ad47527da4052938d4e924e149aea45926aa1bf51d486f4fafa9163eba902d48b24094d7ea74935ea02753a48095209a9d24822870d47527da4382931d3ed28ea498aa90d47516a5547ea3a8b549c1338245b8551d9c122dba919c2b124665462a8dce4b1ef9546615a82b311bd3b5676a95179e6e3dea87ec9350bd2166487e551585324d3a85dc9430ef242eaa89d1a523d5544643783611291543e398892caa1b45e431e894aaa17003c4a65509a42a446498a862f1e5e487aa83c4770bd64c32a82c36b094244d2a81c6510c7a4bb2a80c92f243e4ca2a7fc25f227248d2a7ec9490e6e17d44419044a9f748540f292a5211e241c4a554f9a25624fc4a0880b25f24ad4111913922c950bea17892ea89b24fc210944ca1073abc84154f78c5a278431554f5a69a070c49a892d0b3211dc986539182924e42a79c92d01ea03dc49a93e11255384e9928ff91c262532a78c93f1fe64c949558679246953be07780f91ef953b633992a6a9d74a5c81d925fa926497a80ec7731f77230c4714fbf925e250c3bd932920ea4c12813ce09204e2ddc5ba8fbf16ba26345af4fb5a7da3ed457c8af71f764072a49ccf1292633caa74cd3929d224fc69d94eb26ee250aa75cd3926a234eaa74cd39248e34eaa45cd99105a365a704ce0928eb2d24a3a8b4aa7db24b451c8a3727da109c4984fbf96de3efa80ed36320395076a0e948b127d539e21292d4a9cb4c8c4b48fe4a9c726ac97254e18e8a1d44a6654df956e4f7455c54dd9926087464a54db8212434aa6cc097013a3de2807d25d07da403aa6bc0ff281b0caca065365959e4d92a6ace272269534e4958215257153468a789a52595533e4a1850f257d53364a1825f05624b22a65ce0112994eee9dd894a9dbf2b7c26d8adc9dbb18b476e86309db73b6c76f862ea99350f49894e9f9d3e3faaa63d215104651ba90ad1792429531610b893ea9870dbc7f54f8182fe4bba8e9c5a12619521e1949486a91f209c4a1877b129622f4a1d948f23a618bc8ce859f2221523e4a1877b129622f4a1d8875291d3b1666e94891d8a3e02a60d2d71da24b62a5fd2d113b64c32a5ecf89129952ee7898f23243d52e692a9058a09f17a42cc904ea96b41cca018845296952de8399403296b3c848d154b386460d9c89854b1a57e45b4789921ea8df4a940f0946ea95f1deca4e83eb128552763c2949d1281525e1a39496a95b32ac4d38ca8a957324c1118c94a953148c77b54a7926a21b491c54a595be135456e54a397d62ff2a50cb5f22ba2d72a4fcb9120ae2e3aa4ec77b2932097c4a1549b9aae356416682cb1ef151bea378ef1222e3d9c7bf5499a8c21dec9645497864e0d74082940ca3a7250c3bd894b10ea523c8e99072a92b40cc9488beb17fa4842a49ccdd135a336aa48c94b1efe444444491aca91f252c4a184cd243e41cc928919d108a4c1aa46d25d07de403aa45cc930d023252978c7fd0cfe4bc2a44ccdd19b608f4119894ca90f0c947be5485a33a3d7c84654838fea1ffc7bf4fd396be3f4c5ae5481906a4444a05859f0c6151fe11192f2a8fb221c8d1547b8b424eaaa3cd2a511c951de6598ccaa8eb441c4994e999d323abc7be52df92624b7c96e87ff20dd51ce96f89df25b551c68888862a8df3bc491b546d8a52148c7bf545f8dde517aa35ccdd0476336aa34cab709462ae2a2ecbfd28b9519e7c79254a8cb05d44995463917a2392a30c7890efa1e1c497945f92860ac44a0515d9fa63e6c8ae545da4224a447d053619f46334467590311f3e33346739360a8b71fc44409148a63344f44f29318a8b319f4953545780b2017c4a654559aae1e6c6ac5453a0e64232a28c21322c9485690a894aa87b152ca1e53179ee64c5aa27ccdd0472336aa26c6812469)) (q (ReplayFast.packedGroup 6 0x17fc49655499e424522af5c9370c6e57aa78fd2b31e3e48d2827d04f126d461e43690a9249d539e496847722e2539a817d2f7133e4bd2af5c5992b2957be1968293265d57b6af68938a1371e5484d55ed8b1e17e4823509588764b5aaf1c0f7125547cea5591f3128142ae85590a9123a578c9a88933212a24b4af695ef129244f485095eb205e24fc42889df1262461caa480f527c624d2aa4c931264200f4aa4892aa30f461c4978933125a143c0eb8938aa934aac96a919b1d9e11fc7978f7b2162230c4745187abc657b49a8891d215257bc89e88510ef60ef446f55efabda24b4af18933212a42ac854891d26a20bd41798293070e0e2caf7893f0a1e1bd42c79187126224bca79877b263e1f0c95592d523363b3caa484791e5224d47bd8f3b232d461e49682f305ea247485490ab1266578c84a838b2bde143c149893f070e57b48c392431cda4d4416e82eb05e2163c49894f3263e4aac96a919b1d9e503c4b681db2a7224d499a934708ee120c9fe894b2bbe4b348f4937b1d0238bc82a55ed925a578c4999095215642a448e82f505ba0bcc9a695ed12920e1c1bd95ef0bf6277449a893101ea0d74991938b0226043408b9082abe741cc3e1508386ba0d6449990a903b624bc3bd943b232e237c4a590a5118a20b441581ef25ea250484183492be3515c97555ef92724d1497681d7254a24bc3bd88e4abdb180c305893503a624e2af5d0a92779490e4969243126551e685483ad282b231447350aba15624b28c3c37b230d42a6a8890a8a15724dc9218932a4af24e42879319927218dc99a5243923a578c9a89243127e0a4c4a4886f0bea4c6492b8883215621441de88dea1571dec858892f03b647b2921c91d248642ac37a9414a157578c84a82f126a2247492190ab071651e431b85ef070e1eb499a858f126253cc98f92ab2a71490e4a4886f0bea4ef2a0ac91d26a242aca3c850f0bde18dc3e193350ef6075c49754799272074c0eb8935125e1664a8355e9a41235b2af1c91d2bc53d367a686a11efe223c97d55e3abc624b28bcd06722f1578eaf189492bc257a4301893503a624caaf4d5e3129221bcaf095e9077a2394a3c958aabd3578c4a495e105e60b74af4894910de4a9449b88c326a2428444188c1242a505492181d3126550564a490a1126e220c7ae913d1e9e3dfc7758ee7262a5044a3c892f08f250540e98932abd3252443791872bd2231445e9050abd30ef44a4886f2bc223943bd892f28f3075c4995179918a23b4aef55e19272143c3059046abc724b4af195e11272143c99891790ca2252aaf2c50f25a95786af0892f03ae24caaf0d5e12bc642ac3bd95e5126e0ef4a3c55e7925a10942ff9548abcb24b449a85992a0d57860e98932a8cf519c88455e3abc642acaf0877b077a50eaaf0d5e1125e075c49955e3abc242ac1bd82dd05e641441d688c511ca1dec49781d712655786496837b07160b741798939215a143c4989047266217ec2f78935126e0d74af090a5230606347f555e18c7a24e2aefc94b22f24142a0ed41d25a95776149893eabb74b940d292eeabb324cc03292eaabaf2f849568be2a79b4f3449b4f35a0c63cd446f52bb92be4aeaad3d5a7125d57569e388b6aba7330ca568f9eaba33dfcacb8eeb2629573e4a582c503de4142adac937287a56a2842c92f129a4214ada55cd90fe3d947bd8f1525f1572e8c69050a3bf0b044a65543aa86250c8db95a5203e0ae482a4ed79dae477aae4c937234a4c42ae3d1fb05aa231482855c5ab7a4b32ae1d2f913d64ad2ae0c22122b954ce1479532ab7f10948e855bd92563fe495c9325007638444a654d59c5e5352addcd172ad1490e9218934ab733b5431a52259da248927d9c0ab1f65490e967924309063dea755ceab1d5a4cf2adbc5a51efd56d605392ccab6740fcab48d172b634a6481e949319c156be0ed892eab5b21fc98d55ab830206ec97755a9926e18dc8d293149f771dbc7dd55a792f64b32ad2c943258626e496455a390f61cdc850531da34a4c72a8bd5170c59568615f82bb275a3e347bc559f917a18c2acec50308ea4b529ffd3ff127d54564a481c72a2a4cba840c9410cee4202acdc85b28be4fb2713ce271ef156667b08f652359565e7ac8ee71efd56569898f2f26293ae691a8eb925e5564e3bd88e2a777252c48693ba9d433a8c7509058ab1324bc2849588ab2324b44a187430a1e4feaac7d0ab10da4b92ac6c9430ef64c12ac5c77b125d56263bd92d6a4e34d7467490311a32339494c8d1724e2338494b8d1524e649ac6b58d6d1aca43749045587ab0a4d8a8e0c35f051e0aac10f91c0ab0b2b7c26a8adcab0735a4ac0d2051b455486495900b002a383a816d02d2a4155fe39a873f09725402abed44f287e4e52a6dc22129b5513691a944d2af7088c4955579a8d652240908f7caad3346493890132ad155d6aba8caaaaef11e47bd5571aae2250aabac69b195155ce3a5892caae30a9c15c901eaa63250c4a092a12a6155be8c1817f1fd555b67f5812925dd50764ea92d2a95752aca0e892aaad7022c7bc55699ad63ebaab3c50925d955965af943d16b9514e4a588bd28a5558e1de90ab11c94fee96a93fb23353b3e96a8ecf233555864a1877b0a124afaaafcbe10b462f8aaaec59f261d4c6698c8948aab724dc98a89e72621) (ReplayFast.packedGroup 6 0x30dc6078bf52bae2ea45bb89d7164640ac9f38b6b17062bdca529363204640b45b38b7f173e49b45f68c0121e649d49468c9f1986547c5d1926f17de3014903935521ea49fc93292771f4e32849ad858d0b2a36a419490a30cae2b3c7728ab925a63adc7519021193a437c7d090eb292950fe4a589351f924bbc86a92ad2bfe22f488a84e9108e238a751ceb10bf6181c49885ef126e24d407a866328260dac4a590670c16371c4eb934d208257f4b34892b212e3f9475181a525de453c048808b1bae588445e9115284250fc42391db2b2625046798d6728d64e52772c92d095e12ac7725679839e24d2772c94b117a24bc4a59067236a4234427883b1dca4ad475d929f221a456c760862cabb724b430389310bf624d407a86570cc6504c4a590670bde24dc30589d7269a545499193212bb658f40ed81dd039e3f2449792d3117a445484692231e52211c7e7901d0f063dea8a7c1dd126956ee6728ce1207e40f4add4e6983a624d2735c92d0bde24dc1b5894b121654ac4eb93310bf624d40e989329cef1e0c43888de9d63344c89c8d10aa6724b4a99863d129554ce32c85ef126e181c49885fb269a25241b592e5249e58cc31e893706d655bc196893f2a66429475883a71d4e39dc9d4956d03023de482a8e6b1cd2588485d914f125e25040348932a75344bc9d45533926e0dacab7832d127e428c8289059069a4edc42e894122721bd44a182db05724154a99912f2ad955be19489372ade521ab3bc93906d654ac49b85ef266559d690a92a5211959b6196966cace7087c9635361929619249b056718b1e17b4338531d926e220c7848f030bea4c72b37c931263e0cb4b36c6f5127d39c683390a311424b92883d10712653db646f8f6d11c942f649c9335263218fc7f5530191ca27c44734f17a5ae3c5ca9253758dde1bd49f68941055e250ab34c42912593b86496842523a24b5483d9413129654e449b848d125e127484c858b1dc2125c24f83eb0a0a24cc377880b2cd2441c293892b03a616649868875234a487c7ca88c3261648f49ba86c126021e7477e92b50d7e0a4c9d986791f6e08ac11392b91f5a42f47388f78acd732cc94c8cd119c9555e43a922d234959a6a9c89372cd2074caab566982ea07248ba81d703a624dc49784772bf5599e85188a3265d599649c890b268d598e49088deacc324b4b1e892d0bf65642844c5e72111597e39b892ca70b4e14a6951e583ca4792b2ec6f1257d596e49689490e6e4af47979044acb3252449196578e8a44f2a76d09929d9432649b90c9133e443aa85c92b1fe63814a8556558c6e16648f08f759eea18cab29cff312c24c92713ce851cf6389a9fad07b28264fd2b28c93123065392b27c93727be44d271ec931007a38f2a1ed43d239154360fc94132a1a3fd29fbc1f92826411c99989e927ed593623b892cab37566c49f564ba0f607ec99a4e9fa8923a7aaf2c92d0e8a5792b24c1d31269591e1ef894aaa4f3f04034952725ad59161a3834523063df49e68e9b2645590e490877911c54a8e1b592a2ac83120ca76563f8a0624b2b1ec41f085224ac01e893eac774b8c9a8919aac73265497756378a0619c2b1ac949065a44c2a10c94b26a64ee4a105633a6a21d244a154d192823aa475a94d0ac630a4c49f842512594dd621b9374a657252c84689f9265558be85492ceac5b589449b4ea39262521c7be92e51d46430ab15d1732569587e3b99500ac47250c48e9622ac4b24b48d292bcac47250c3bd9192a87b3e6ca1e5193a326250aa88c86d2a2152c67e094b0aa23544449881c72c0a16ec2db88752c46589449f82932c3e250ca0982032c5324848235625831e24c40e392472c4a0a3c48f892d257a24cc0e9961d266a4c6431e893712964a14b13d545226958969239620ac4703d4499562192861dec8ca561f92620a4c1968943263e4ddc8295617a0ce0dfca95836b26465326a648936aa2324c40e396050b6e5444b0b924f1266247cb0ec1d32c3754ac99a5619a82605d4823508790561bbc3c2923b25ae420484354b18f1202ec96b4fbf9f7e4af2b0bd617128624a4b0285bb0b6e24cc0e981db03ba411c99a877b256252c430f88552b25585eb0285b707d60f7c4a5890b268d475e8eb8f7cac2b3a8c9915613998a52b46615611908e583e88a960d9e4e4672b05c80b127d5826a118936ac0f38bc89a5605ac0a24bc0ed8932ac0b58140e98932ac0b24e4281892ca45b230c916560383ba24cab00d1891ef202acaffc8bd0c7a18ba9bfc94905124dfaafec931083a107c49f8e3d865a4c7aab5c0912ad541ee83d892c9f5324bc3c49500ab8f0b9cae35533936e54ca902d2051f5138267048b88aa3f38245c3551daa3a2e1a7dacfb52a3d40ae815951ea0f7144483d89389e9b1aac7a6546fa42a51baae8cf592ba155fe25e957ea3df47bc4984e799d0a39e2719ce331c794e0e2c79382abf7488449a55a3ab462522ad5d5ab12695676ace892caa0f541c49a54b3a96625229edc82d27b54f969f28942a73324349cc508fa42a423aaa5d54b12715396a728930a6434c844985473a8e624c2afcc59f25a157de41588deabeb4bcc75c8efd2219420e45e862eaba7332c66695d319893a0685192e8a6f718f4aef51e990561bbc8405539927206fc8ba540f9056490e48388e2a32f)))) (q (q (q (ReplayFast.packedGroup 6 0x46e439a8d671286371c6788acf238e406c82081d703b2073457b8dd7186e408ca52921f24ee40b475b930b1f4e2d9c810843719422dfc86f8b9f21d649b48198bed17d630045fe90f3242249d4948928d1f42327c64e8cbd197249e466a8fcb22fe162c2a891f12ab632cc4a58ecb19a2437480b8ceb206236a4808948b2ad24a4c68b92672532483467290f127464f64707900b07e245c28bfc94110561bbc498880b25c241bc8bf883110c13ed69a681c9037e07144d090bf1266233c46c88d320ca4dd40eb892ea17f24cc85f81d7125d555e0468089231942fe0e2892d217e06fc49b8933126a174c2e681cd2aad42fe0e48931038a24d49a689a1125a1094499880b25c2163c96d85b9217e075c49781bf126e14a429193eb0b62149c2c9858b092e1244246849d237e471c8208bf3181a2dd443688751b8e46943b981d9039a07f46eb8c371fb22c84a52921f2a02192498584ad1d963b0480b91f11d6231bc8f9955f17525474567901b15ee408c7da8b6b17062e8c9378bef180a409c9aa90f524fe499493b8fa7194232ec93c902d16ce2dfc5cf926d17da30048799275251a327c65b8cd51d6e408486f90eb20662fac5fe921125223e8464e8cb319a233ac7e6892f2bce250c4a590dd1ace36a4770901119e64d0ca45844525263ee49339001241a383c87850bf838a24d40e4934d126224b4212880b25b606fc49b8933217e075c49750bf925a16c449981cd2aad579e49687432bcd4dd649a892d126624c44058477084a46e48a296330e8641ec9ba90bf12854fee96d85b1262942fe83d893510ea21cc23b893703b20734471877309ca5264afd85990c561544291914310ca42fcae45065839224b40e28935126624c4212880b037e24dc4d0934d20ca4b84294942320de075c0ec81fd125e40742cc88c12a0e21d48d291b92c66216c9bad13926ea52644714e6b865a24fc49689430e8624a4735850f2cda4fecb3484250652588485d8933125e2504a79896d2c32075c9c393352a5618dc31e863f1faf24dc7f0cfe1230546460ef8932a29f12348b85087a3822502b0ec32d127e0ca44c790a31cd624b449980f503a607740ed892f123e140c99a961d2c324c6431f863d2ade3a3c84394b912823f861a292eb1d663abc82c54b98dde20ac8ed94b910c9421e497892d210e11d44958065128220ac3c291db0c3e48f2843c92f125a3f04843915b1282134c266806522e23f82978c8730a5a4bc29e4c41d2b3954ce377882b10b539ae48f892d13ae39ac2fd89350c1654cc998893503a624caaedd2a5117a52e646294b9129554ce31f95329cd724b430389310c164d3473592e5065a24fc9279633214617bc49b85fb126a275ca0986630cae16542c6893301ea59e4aed892f279225048a7817f0302521c1a2962120aa464411a957b1fae449c89c8fc100ca24acafe84750cfa4b4c95a8f2d27e546469568181128224c449980f5282624b4b199055046a0a9c4998941068a24fc4969191246a57f4b34892b1fca57640d08eb31d5e056cacf9058a32324cc4a08345125e24fc49691390dd2464449595fd08ea50b28a7c92d269a275c2fd8607126217bc49b8e6b0c164b9492794130cc616542c693c91282428c19683292c66576c49789332cf224d407a8657127e4bbc8a78fc91cde58849bf9207290e0d1475f91390dd2215480e907d285a57f475c892b054e55aaa16c93312820d1449792d325f23cb475d910d26525184a1691fda5963ad4975507da2723f244a0892f125a1aa4abd92d31fae3de4ab58f8d125619f47bd84930932443483e4ebf926625041a28e6f1f9224bc49880f5127e24b4b198ebf28c23ae49699235256a55ec796942d25d63ad48934eb9926625041a2893101ea57f4b34892b1fca0194ab595d9289208d4759815b25960b6497a933d117a13543164ebf926625041a28fc9125e24c407a893f24764b5c99492eb1d7e135475a8eb3224e55ec91a92f31d7257f48b9910d12564d0c90f8eff0d1e022cab58445254e21941539367119a4cf480391fcaaf71a04abd5207925e16342ca893f126e24b47c7810d21b2443cb1ed63d25a6551424d8783265244343749235256a3c6c33d868f1eda3dfa9e4d0a3065a0ca4b1995db125e24cc49a80f5127e1bbc9e4892b03ba58843c2882b051e476c4328fcf118223144a5920725de3f248c7911325ea132c268883924aa21044a78f8f1d7219d47bf5207929605fc0c09255231a4bd2aedc93503b624ca735c92d0bf624d449981db125a181c49885ef126e0dac73589332bb60cb4661866518da17ec5fa89352bae275c591902b16ee547c9f38b6b17062e8c5d4926f17de30149039355181e43d493f893f23e64994b3c8c3724ee3e9c650935b1b5203d432b86631296419c3058dc7269a4104567892f15ee52949b19023205a2d9c5bf8b9f24da2fb460090f324ea4a3464f943f1dca1d0c25989cd0e7e1cd4abf89431ace2ae49f8921f1d6e2504679902121be43ac8198beb17fa48449488fa1193a22f47589679126a03d41b5894b06e2419c8da908d286e18bc31688471e624bbc8a78ef311ce3dec6eb91111f1a3b6ca108f591eae485c8e0957d2ad53b969a6892d0bf6419c2f7893706d639ac33189330c0e24c449a80f52bb659e4497943f065a24fc8f9866518da) (ReplayFast.packedGroup 6 0x3eec7bd8f9308fa24ac030919113a611dc7e4894b2b463f3c45e946111ce4b3485485b52bfe3b1c7d992c70432089449f86ef1e3e4adc4258f251e564cb28c8d1911286120c236891d2c8624e40eb8932a05b3dec8d2902ca4e3419c4a494e31ce24ad2816c88b23d540d64a488072cb147ce8f99034a6eb47cc9ba55d3a3e6574aa51d4a320593ac67589270aabf557ca5191f328e9482eaaf94a3241542beaaf94a3215d49a6a5192689f63557c8f994a31f614806a519200a043528c8104f9da3e63e72943d1f32abe528c9434f9fa3e63e7a80cceb120314056aaf94a320293e8e8f98fa2a6bf3ac49af50e1a946557c8705263aabe528c9315265a3e64992906d55f2419409e813955f26a9478eaaf902723c55a0eaaf8beaad0347cc64e567f9d623452704ce09174140ae8158b6cacfb38245d1567baabe2fb2a4ad55f17dd3a8e8f98c9eaafb47cc65052179d62345a7abceb11a313bce8158b6a9dcb3684afd543f9b52508275ccccf19663ee66758fb8a0fb03cc0808f7c9d7f4aac7705477aaa251da903ce4f1fd550b6462882b11c5538ea71924eac0f137c56f55fb9b52404279dcf3b2bf545364958e2d2299590e4a186f10a1e590c3bc90ba9c4f389cb0355a39226252443695a31ef61dbc45d942c9cdf571c927542d905623a285dd30922da3cec7bd56439056590ab35c92b0436040495c539592961924445932aaad33ac465e8cb919aa33a48188fcd2ad24e5468b96132cd558861b58feaa48b4914498500fa04e40ac70491f32946557c5d0926f17de30149b19023205a2db45c18b9d24da2fb4600928124ee3e9c6508b6716fe2e648198beb17fa4a0c93a928d193e52b49aa928b1f3a4d6c4958eb72042437c901920d252a4a447d08c9d1972333c6758fcd2b66332c6598fa323e24a4c80790aea00332cc7dccccb2b673ac4ad955bb85264d4495a552fa2725184a9754eba6e653aaad9cce72b65547e8e394df126d575e81590271c12557c8f98eb1174249bc5f78c0523c64a2c9328b7716da2e0c5ce926d17da300494092771f4e32849ad902916fe2e648198beb17fa4a0c93a928d193e32f466989312bae4a447d08c9d1972333c6758fcd2a3e32cca498ccb2b75575eaaf95d6a35726ec1eb551fa05638248138eb123e6557c9aa8ba124de2fbc602928b24ca4d645bb8b6d17062e749368bed18024a0493b8fa7194232ec6698fcb126240a45bf8b9920662fac5fe928324ea4a3464f8cb7199e33ac81895691a2e4a646738ccb196632747d092912baf484494a8c0d241a4f9c86f9202a04f38245d490269c1340ac7048b6b2bae24dca8f94aba7ce2dd2aebd02b1c122daca8f91bf16ed557eaaf95d7126947ce8f9893f295646ac4a053038f424c0a770d321212e521a878c8a5248e493a9f6d54521f545a68b48938a7b7159c9559320ac17097cb0593daa7f7247c2c790489ff345947fc917f84b609844a655d58e965752a6ec933220e2644aec502ba056528e591907b164140d675889352abe2fcc5cc903717da30048799275251a327c9ca8c9d1f424a449019211206a528a8d5d1ab29ba24aa9b8c9350b32541aa0cd41912554dd67588cbd19a63f2c49a955f17e64e546748c9d20623e84ab492911a2e484494c8bfd19ca2fac6679033196e2e646558b91171e3d94a055009a4e635aa8dec93508ee4b3a841c649210557ee7938f7aa0cb230447154239e4e4762a45d07b228948ae49a8523245542062cc921f0c5d3ed67da9042a017402c00b8e0eaa3b55448f886cd1ef5426e6ab909b1ab152b665e8cd319aa330ca568cb6a9db45c4a768f7aab07404c9048d6b2b0542fe49990bf03ae24ba85fc1c5217e24b40df8937126a1664a834fb5a3fe376285fc1c5126a072449689331262202c21281bf126e26849a690a9217e3ed4a8e908108ee579c8dc91452c661cd43a5873f20f6140427e88732916508c83289071196252c4c981cd2bf6166487e921f220e148c495930b289618ac3178ef91d8246f42a8931120ce4ba48048f471eca4dd4aec9057064e4dc442c92b2a6e31b5c9a18fd526e211329bacec1126605842c0858326de4dd2804cec11296502c80492eb11364db49bad343048a091cad251bd9262202c970880b243e4c2c3158f731d82218437491bca0cb4d340e481bf038a2684a8e8935125a24c484095e71286508c85f8fb520ca4dd48bf8873084a11dc8a2907b237258cc40589372bf616644608fcf203a148c2a89311129645c47bf93fb22f23e347af918d05564fb44325423a916071449a951d134242a40e4892d126624c48408873084a4d3485f8477228a14048dc873f0e961cd4b1981bf1f6a202c49b882d13ee208c41588cd2846419496d941310aa441c29385230b6224ac7bf93112bb23d9483381cd25d2487c985862b1d82415c9a18327088e4acc9b58fd4a917075c499517f934207140e49081269a06fc85f88d111b623549ba9064a10324cc0eb892eaa3b24cca8e81d7125d54769a681bf038a24d4496893708ee57ec49681c912624d3485f81c5126a11dc7da81bf1342579c43a887310da2fccaaf85230b624fac7588937126224b4212893312821bbc8a2850109fa140c63791f317522dd48df951d20f62c848158b6b17062e8c9378bef180a409c9aa8c0d21ea49fc932882b2102)) (q (ReplayFast.packedGroup 6 0x3f244998ba900c2076cae390471fea12dc25a84a70a1e143427f863d0c6e2b3c55c89371dca03dca8c90a910da39bc4a492cd07be07048a68e810dde24faa8ccaf92036408ca518939123e477431e8ecb1ace2fcc86e8c6d1056375c495951911be4c04a0b930f259a231430f861d15be2e4475b90211f0637147ef93bd214242e480b8563127e33147958f8f007a32acb3595d7286257ea7c1c637126e18e431e83df2a5607048a69051127e0ae43778f8321462014898828f1c4e4152772c48308da20ac48f8fbb1ef6274c77290a90b7221b496e93c11292428c49f83df2a560a4c9744ee5926218f448f9301282e4c3c46285290a4642e4a418f7f07be54ac9708f691ece414416392faab8f24cc0ed847d125601845d4848308da20ac49c891f21123eec7bd8c37268e46dc8c8847715f2274c7e494130b1e24c407b95c7259a3b9425b84b5094e143c32d942d215216d4436894907be453449f86ef29e224dcaf5954720ce3c9c79592712b864adc4c78eef1d8e4ba2a78c86d12920f7c854836b03824b948c390a3051e3b1ca78862f2bfe38b446295caa85b24e47e4847d08da274c23b8af9232246dc9a39089186e120c415891f1f763dec5d4892b126601840ed858f126203dca0995c7259a3b9432d850f094e12d4a0b942d126e57ac2cc94fd211647ac1ef8ee7111e45347bf893f0dde4802a16cfc908fa11b44e9847715f246448db9347211230dc241882b1272247c7dd8f7b175224ac499806103b6163c49880f72826571c9668ee5096e50b47ef93bd2146548449f542d9272163c49893e72112247ca0b882b11be3f2423e846d13a611dc57c9191236e4d1c61b84831f763dec5d4892b126601840ed80f72826571c9668ee50a1e359c2538ab9159e196c27f84b5096e16542c690dd07be0dac0e0914d127e50b4377932c9dcb24e42c789312826247c98c89371dca3d364a4886d0e6e4fa489e4ee598da24e448f9319181e2fcc2c78b77126224dc9f38ef3170659f49379495180a43d493b8fa72afa409c9ab926523ba45a476593350c7616542c6941310563eec86e8dd712560f7ca9581c11c7a24fc66186ef2aa245c49ac8cbb19a63a0446f9301282e4c3c3bc88c50c3e18746b3905115be2e4415c9363173a408c93694a32cf62d9c6008b7f21e62e6493a9033251a5a0c7518bfd196e4844667929119d63e847e696811966332cad98ee527d222dc7c18f2b25564bcc33c92b89dcb24fc3778dc7202e3b947c994f11f0638b495590551ef24ae4739924e9d0354ac1ef958f230e428c14794f11c5a41548c68e8726f54c3e9808617261d571e498848308da20ac49c891f1f763dec9a391b7232211f449589d328c248cc7e79065215216d443688731cde2524ada893707be4e1c31b9319234a00f495591eb096e24fc8338f2b2b86571c740508983a224caad1cfa319a2574c67295b119c2485c94b90132cfe35ac9048d69240939be4a483df06d6070473753479272247c4e9894b268e18f425b84b52b463fd28dbc939123e20ac23e892b13a6120c236863f2a1a4cd47fa84b70b1e24cc49880f71f763dec8db89491fbe21b4851880529fa24fc49b9521807a4c828dbc47d125624e44e9891f0c7e3fd4499806108ee3f2499a84b7096a568c8db92cd090611b441581d11f763dec2c7893101ee076c28784a723220f7ca9089372a9e16648f590671e4e3cac441914d127e1bbcae192b721463bbc76392e92152505c8448ee71e993bbe2cc86332caa3bbc7a6514d925600f48a693b3257208648c65521a3220f7c86e848308da20ac49c891f13a618fc7fa893303a23eec7bd8c3708fa24ac2c7893101ee076c5d493350a1e359c2538ab9159e163427f850d096a12dca86847715f2267c9f381c11c7a24fc377952111be505ca16932d8b5e48047c190a30fe63dfc7748633100a3b1c8984f83a40224fcae18f1f0d261a3434a86d50da63dfc4a78ee91dda13747c152019e9e3d6c78f5521927e24c40e085b510e6563c8c390a31d8e2194ae186330c5e3dc4349868d0d2a3dfc2bb894ea85b330c49f955118da2fcc5bb901b2046528c8158b832cfa49bca4a8c0516ce2dfc5cf926d2cf6300494092771f4e55f465d8cd31272247c8ee8dd72602505c845930f117a188c607859f0c423b2c56f90f317223adc93a8b9920424a3481990df2bae3a8cb419203196e2ff49068ccf2422499c675929125263e847cf96811966332c67395b129d640fc90b967f1eae404c9048d6b1ad2481480b8dc7100a575479595c2a40b36a490251b7a3224374636893913a6247c31f8ff51266074461b81db17e6409c5d4858f16ee11dc57c9335094e2ae4567901b2046528c8158b832cfa49bca4a8c0525164994241846d10563eec7bd8f9308fa24ac49880f700c2143c6b3858d09fe143425a84b72a1a47746eb8fc928c20ac491980b9236e50b47e7906519e216d4436887315ba548476589491b8e49a49009017170243ac5cf9037206659ecb418c0117fa4a04941927724ea3e9c946957d1d4632f493c932d126e3034aa3954f2b6a223c79593871efe00f42a1893f19864f64ae193751dcb212c772532d90da25241ef90a9126220ac495899f0382493cac794e305aa428c194893f205e1bbc43294f100264952ad1c48308da20ac48f893303a2) (ReplayFast.packedGroup 6 0x4b345678ab91ace163c5f9893101ee4e14a9e8e392a823dec4459395235a3c94427884b256938e67e4847d125646444a080631272274c48f8ff50b1e24c449980f7270a330c49f8c370b1a120c23693bf056247746eb8c6d08ee2be449b81c124b23e1c89c826104b638e4aeb90a3065253fc11195bd02264e449758f89105a20fc43255d79262070449993232a3a45ac70a92ea9c73247c71c80a52bfe16d48a088e7108e46d2a8ec345068e4e2a925c933125603dc03192cd1c66492cae2824325d53e1e6078ba916ee406c81194a320562e0c498893727ce2d9c5bf8b9f24da59ec60090f3204e59f49379495180a4a2c93290f524ee3e9cabe935b126624ac07b81c124b233cc8fe90831efa402c6d48f872842408486f8ebf19ba336ca8e95d724b72e440a88b8ea10725041a3822122c954f645e82b107be54f42cc90832a823b1c26e8f7b22a2222c9d6925b0bca4bec75e929eaa7b0ac41ef8e33126624ac49880f700c624dc1b581c124b25354aa1826104b654f4851832929fe481c11192eb272256f2b22d19112820ac449c8fc908fa11dc4e9891f126624ac031894b07be59142c795ed29e23fd482584b7096a54ac31b95af259a24dcae0913904be582c49f94f91016513442e885b1ec2209c7b58f7f2aba492493880f702724ae2ae0c93707be0ac449580632592550c14993af29aa24fc0e0880b27824b8488385292b82388ab22c94b07be46444a082b11f9211f44e989331256018c49880f7270a24fcb2294fd0dea1d0c49b836b215638bc85282e323f938be8518931126e07049c2892b1dc24aaca43812f246a3fac1118e4f264942ae0e0836b07be3a0485592e4ac8b24cc23e892b126203dc6e38dd712723f2423b89d32322247c8ee8ecb202e252c1ef89410562018cb2290a3064a0ca44c78e2f2272096c777863726323fdc25b84b5259a53fc7198223257256f409793911f124bac1a9882d10c93bbe12d82611256018c499893101ee38144a583df056224dc1b5920725d64e4492592cd019e0b844a690a5029e3df2925ce332495481e49b892b01ee0d141218f7d2306481c9924e2f9f9211f449591911282018c499893101ee38141588939123e2ea423b8af913a6120c23691fd2c76471c31b8ff72b5e569c9668acf17e638bab1dc931131e0ca41ef82b11256018c49b836b279a58ec806907b2a8547f64998941068a47f2b1dc93706d624c44c78329064a0f7c4958f7d23064f347708feb201a4aac7279325043e55148c6963aac8b3f2423e892b232225040318931126603dc9c2893f1c0a371c6eb893908da120c23b89d3123e4774765901712960f7c1588ba915f2591483d84b7096a129cad795a7259a2b3c55c8bf31c6638bc89c826104b654f449b86370b323fd4aa0954f23d63dec7938f2b1f264ad495b88510ffa3bbc1118fd51d8e3ecc963936b21521e3c3c588deaa7b24c41ef836b03824c8ca9e951922d538be15883df1c66359c4958063126203dc9c28cc3127e437449c8c6d1fb64b2480f9543051e3b1c1608e2f1c5a029c7f9803b129a4fbc73c86370b3255043198f7b029636a4aa88b8f2312404273cc93706d645ac73c5645926624c407b894b07be24e44a0904726324cd449b952b03824f6c740932322de0a3c8cd810d2a8a591497593b305de4b3474294d526f94ece4a092cb22ca3ad49d950d1921643429d9c22127655a46aa29140ad1f088495c55fbabf656cab42d2031f424834b40926719724a4cb4250e1a526402c870545da8ba5a02b46c371051644c2b45cdd92085514e4a5890928a55a26ab49010ad0f3cbc7bd568599aa4d567d18cd12ba6590e6759642a017402c495547596fe408ca518b66ac873f34ad9533393d24ccab03d6071ef540b68168936a7b33e5c7be53b3a3de4e2a996d2972cfd54868f58f672a9d3b9e93a908ba51a3a8aa7ec9391242495aae5cb9128162e3a800c93f198647c480056298a1e58a2938c86d12920dac0e0958eaa8f2b7c7d98adca9e324e449090aca003333c800542d858a477a702c9311c0a24aa713d0332d0557ee66596811965571e9468fa11d46571a8f7c931038247ba9c6c637271959ae75b9020aabb148caae4f83921622f4980530f9d0a41528c4d01b2046528c1478ec723122b7c61b8eb72042575a743cab709422ae2742ce851d0e577a740c36b229b07048985519815a029c7088f7920aa54649924e33814638caaf5d1c92bd539be7d09680ab873dec8b895c2aa3339cc9744e0580724e1c7028ff29dcb00f4955893f22e2466aae3d6812ad1455e95291569d7f43ac819968317fa484493e928d1d4655a4b408fa128374a449478c3724ce506c8dbd20324193d360df836b2b1d594eb29892aa32346440ef8932a32346440eb8932aa9b55344a44fbb92920a4cb1a508991861dbc47051919056464423e892b13a6120c2368939123e422483d8ff727ea57b4499863f126203dc7dd916926323dec4a589371e9a0f7ca9581c1236e38f44629479127e418c47390f125ca493c85182db2b86429475f51b7929624c431f907b07be54ac0e0905920a238f416d893f0dde45c48db95c325563b841a68864ab8724fc8cd8f2d2b8546de85193e922614d1ea99893ea113120c236882b1272247c8448fbb1ef630dc9a391b7232211f449589d308ee))) (q (q (ReplayFast.packedGroup 6 0x4646a528eb6a5334a6490b55c1a042437a70dce1b03ae24ca70dce1b2b82077c49955c1927257044a4847d125646444a0806313a6120c2368fc910da24cc9de893f1e6a44ac4a187450a1e5784b2c904510ae4de2895c94100c60ac48954f35929221b441681631e6a4e147bd89310e6e201c7ef4e1b9272570448d8948ab8357040eb8932ab83570470d91dd1d0a24e431f8c6d08fa24ac8c8894100c6274c23b848308da3f246eb93351fea5434b2584b7094e143c28684ff0b1a163c5678ab9128624cc49882b103a203dc96693851c0a38ec49f944125d6394c70a8ff9043e42148bf924b1b8e21b48ec8805116d492e4a089311256018c49980f71c0a42149c28cc3127e30dc4a182b12b5e2fcc9668af9249626dc4a588bd277e30dc6b392c31f0e4eb4aa093951ef5492e4a089311256018c49980f71c0a42149c28cc3127e250c15895af17e64b3457c924b12964efc4a089430562359c49580631fb654c47c385992c014216499892b01ee250c158806307be4214925c261249542164a183df1256421401d8f84a88331b47e484772322250423e892b00c624e44e98e850c7e386c99a8ff51266074461b964b0a1e250c15895af17e6409c5d4858f16ee2be456784a71572406c81194a320562e0cb3e926f292a30149459265126203dc9c28cc3127e4b3471d84b5096e54346eb91dd19e6120c236882d068a0d1c0b094411b522e3c5b38b9d16fe49b45cc967b20663004b41928117fa49dc9418fa724ea55f4946935b1d4652b47e5905b12960f7caa78dc710da3cd440288b71ef63cac7c992b51c3244e4b32505b905a3f2423b9191128211f449580631272274c742863f1c364cd449981d12c96143c4a182b1259a120c23688bd23aa239c2da905b2bfe3dec05580b11d8e3e4cb398f78aa9f24ac031894305624b3471d8933126203dc7028d6721ba0f7caa781ed03823b8401d90852497096c925554f9256018c4989385198624fc7028c37126e3034aa785992a8248448e48f7b205a4a449c38f932aa23b2c7d0803b1c3232dc80b968127de333c6598fb92021386e48f89389c3324ac0318e191c3602b470880a71ef2087c95d95bc9d0b3a148c8894113a6120c236847d1f923fccaae81d7126555761db891710da24ac031893912663d9c2c7893101ee4e1449f88050e96557445b4f67ac524344b23d647128555761c8838f122e504c2c7931f255647641ef89430dea56428ecc91710da252c8bb94630c7a22f443d884723b246727f9cff303ae24ca7f9cff303be24ca7f9c9391d0a245c43689d31266076c7f989312bda163caae8807096e12d445b924525c214a47b38f7f1f8f23048a94ff393a63a144998939122e21b423e892b23222504031846d1f9203dc9c2893f100a1d2c45b8ff31286143c7e34ff39d0a245c7e4847d125646444a0806313a624cc07b9385127e1d2c4368805116e419c49c846d05623fccb14850f29fa1bd4a09858f266a45a449b81c11e320b8c8bc90a511ca3b843b590b11e5e3b9278cc94112663c649758937125647f471793b29e3324dc1a28e2f2a393fce8c8894105623a1448b8fc908fa24ac03189d3126603dc9c2893f0e9621b440288b703a224e423b848308da3fcc823904b21a23fd425a894b0c6e24dc0e08f1922724f44a7f885d256a209c7ea8f5f1e561a1c9b390049fe7245c495894100c624cc07b9385127e1d2c4368805116e419c49c94130b1e3fcc83d80d3019e4c648b489371296070492c920725d658ec12d82e11dde4cdc1108e551c2558ee495894100c64bac49b82b123fa58ec9d95207926e070449580f724b2018c1a283472a3a481cb1d4ff38b1e504c4a082b1122e21b44958063126603dc9c2893f100a22dc8338ff325d638cc8bb94630c7a22f49cc887b104e502ca8b4e339256250403182b1259a504c49980f725d63854719858f1c0a245c4a5966504c2096c9258149028e3954728948720b24c8caeb88c5071a24dc83193b5104e4e32b32c93301ee420c8fe92c9203e0e4c1ca82c126464c7c01d91ce9fe7419c49580f700c620b41a38f3522ee3dec4a58883126e070492c92071e31552e0e481752a953a1674281d7126542169668e33128624ac80f9543058238b484280391fe551fe45d88e4ac8b44448d14e6da5ca39b48984e859d0a59129e0ce5b22d557060ef89329d0b077c499568999e62504747946b28625a22b1dc931064a24ac83e963aac8b24e44e9964528263a1431b891f1fe93a167e4847d08ee274c8c896451d0a24c44a08939282658a44a182b121a2252c4958063126e0dac48f95ed27ea12d496695c12272097c49f880b2782217492492e110b614a47b59236acc349f484555c5956e551455c4e859272504cb1489431d0a18dc48f8ff4ac5358a449c4e859272504c868894b126e0dac0e0892b1282018c15883df126605c44c3891f27ea411c7fa92cd0a1e3a14a6a8e331e324df412d821f2b89434686889389e3324dc1b592cd29aa550ab22c93908fa24ac8c8894100c6274c2368fc91266247cb22894329fa143c49b95ed126203dc0e09385127e1bd43a1905f1e325984792931f2572428ca3f564592723f2423e846d090611dc4e99191123e24cc6e3892b1282018c15896452cca18f445e907b096e12d4253850f0a1a13fc7fa95af2b4e) (ReplayFast.packedGroup 6 0x5ace76c8f7aa9c32524b5485fd125a386c43694e1259e4c3477589332d66246c0ef90631182168485c87411cc54fa69f48fdca9c3076c49956b39292246cb59893f29f25382b59d6a9125a252448d85fd10da4ef2731c9491182230c73190b8acb325242fe886d261a143cb2c87452c3242849f489370b9e4af2a70c9492d5217f4436882b104625044968e1b29c24b3c9868eeb21715ac62cc930cad5f51841dd88dead5b220c2ce8f7aaccb241cb3256ab917a4182b54c93503b624ca896c9310c0e44b2b53d319126d4fee496860727f549169228930ad4b0ac44a0891f105647ea922c80b24893a6e9978e9b249d5a8ead99010a92b17b471955efabde2522aeec80b2bba52529a3d0a3065a4d1ab50d69312955a7e49290cca9db3dec23c94ecab3b4aac01e959cad3b06ecb28505b9f4e416ab4dd0112d33405c7655697a1a2252a820d0672a564c6aa1fd43f20815086a1090409d973b2c8205353a6a64102b4ac8c5205d497e9b9903d202635ac92f9204a40f097c9038940ad2722f431e908ca40f44e490351898c6e4d9a903c91b240d38b671690f89cf31d2c49f4fc5917a3f12a65d323263e395ca6553d9a7b2502aaced59d12554776aaf9015199a339c7515041a082591c8ee5519973a59f27d9cb6720553ae665d92752522334c8458e6f1f9632dc75c50ab9e7e3372751d3731d45577e49c89dd22d139f649c8509266939ee73d8e7d2bbd497e6b4925f2411388eb258faaaba73e8cae94f81926a03c47c0544d8c7e4162a7cc1db1265458e2f79318a4ab49548b1560b925657f496956879d9e5a1a8cac93f26ee465297dd4e3127d4f2e9e589309f1314249984e39a22222e48d6553d926e06ec1ae94c2acf739bcb445495a146201c99753cba9064f2ab2bc9490c1a595a822d045202d3a8e81e8faf1ad649cc92fd32d24be40eaa2ed45d19654d3e898899925d14dde9bb934eab231094a9b9590a42f1554ae450399ef2526c86f526ba152428c45192e4abd357a49af564bac96560280cd01924d54d7e9af926a9f5f40647d7567fa6be3eba81dd03b2cfd38267049038acfb59f481c526f9c1249ba7abd67d24dd40ae8158b849de73bcc5c25681a0562e0a814cef3170540868109028a5134a24b40503fa07e3d5a81ed03d242d3e967d28ea2a07340e4a4a526fa4de525281bd0372cf549b6936967aac2f0e04b0b56899d165a22836d06d12913b860e08ee0ac0f581c4964f4d87c23d32ab7c98f2add531e41394c69c6738cc49c5367a6ce24e2aaed55d12693e1e48f8f86ad1b5a344a44e819d022522aa5d54b127143c685490f0a4af17ac92b567583ca59d28d5d1ab20b1590639f96409d3f3a2474f55fd883657f2a00d07b2801475641691d4ab4f51843c55033a06624e2a98d531125d5506aa08938a5e3209c97853dba8264f6aa71d4e3129140be817894aaccf42a4b334ffda1523ff2aebc7fb1052216aafbc7852bed545e5c8815b171d38ce31b8ff49c272ff45bf96729ddf18f4aa0563b9aae56846ac520790564332802c94105622504034825f22c94d9e2819334a363252428790350e8a182c498913d01ea46c495592d4a9ff560c49f54eb8be653aa81ac9490c1a40d2a75c92d29d64b5439d91a4a7673cbc99555bdab7a547a717ccd3295a3312772d2971f5647fa8bcc9430562097cad2557da3b6250298ed31d282140c68188f569f4f3e9cabe4f198e8658cc49f94fd865a4b9ab21cccb2c855236a46892aa83b507449651ef84265942770d0971dc2521c8f7555d8bd64882ac1c9430e861414b1154eba3a227648a251f796be2d742a391f6a98724dc8c194c31ef956c6ad894eb2b053fce2508f7aab7b3e4495dcab715723a1c2478f7a9c2b2e6470a9684ac0f105c9d392d29dbf2b7476f9606a92741ecb124fcdab82480a8d7cacf235d4e8655b8ab9092a4e82946d28d2af93f2e7e58fcd292633a286fc94119e6437a708c69f19513ee69df9476a7df3f048b25469a8d23dec55b84a5157159ce5cc8e26accb44448b152979f46574c6688ce719c256c494b9583a42e59fcac14e19aad240429d3c499274d3e4e808954fa8623e3c9f553eda34a4fb282dd35b1d7d5a1661b95cb25225a12946d2771f4d3e1e7c389429c2b385490856838baa24da79aceb71e6940ce99889dd26694e7640388b6a0db3dfc836939cac0341cc4a1564bac9635a2a98c96d259948de49c86090b1e43427b5c85b10ba49249708f6b104e48dab2ec7792cb93f6e8798ee6a3b347644a154038e62500aaa0cff513ae4cc27c3c7790de2533a8ecc743232555a64a08cf3291255a2a51cb5f287a2d728e7ccdd19b651ac11e8233239d408e81194a2a49759a495a5085a5e6272495a50dfa89e55a2769d2ad0c7a567aafdd5fb126a076c4994ed19da23b4c31955fb9c3624b27d0cfa12bf64042b35d66b21bd591e4938949120e2474b234ff99eca32aa70ace2717f951dead994771ef5430e7c79108a20724c48818987218551061a383452305543649f92b52a1a4bca71dd01b2046528c5b38b7f173243ac5c890df0c4e408456f8eb6ac974cb4904550d939255ec95c4e858d264ad27efc62b26f3415c9755045a01e4042af0cf2b12053cd68108f34a257060486454e992860aa4a744f35a526437c8db9266a04b528c811902515f2)) (q (ReplayFast.packedGroup 6 0x2504158962f259244e4a66893f22a2209c4118933123e5aa44a5863d117a49148da919d2d9a3d2c9868eeb0b423dfc9dd93ad0fe6566492795631e1e489678a92f2a48b211c0eb90d0a11b5a4c41589412c5e533449f908d12624914212892ca11b5aa48468f4b259e386c4964f4b83b624ca846c9432d2620ac4a082b12c5e454449b8933123e5aa443a88cd2d9a419ca95836b211a252c7a593ad0b42489477b562f981e24dc4a1882b12820ac4499806919e6209c411882d1ace247cb5495fb07ca0fac1ef96971bae31b44a594130b1e215442888470c7a22f44988b77222a46d48ce93e7038253e479390292c5e441c97596cf27aa3dfc9dd959926ba239498694231e1e3c54979900529a247ba9aed0a90b624b9c19493aaac5f2ea47ab8bf3180a409c87a927f24ca252c45e89332d524b3c77b962f10ea21b42cf85a125ce371c7bf8f7b277e0cb4194943f2b323ce4661949f195633745ce935924da4d7460090f324f63e9c65d8cd319d240c4b3f8d6b20264a646728ccf196e422c93a81d1186d5a4e49996a92d2647ecb6d859903b64c328fdd6a91c3624b2b6dd6db2d2624cc0ed930cadb72ea4b6d858f16ee24c449b93e720523d5c8f18c0f23f651ecb548943123e5a4c91989330b6616845f98c0521ea49fc0ef81d703a2375c46f88e718da30dc46088bd1186185c311862124ca49dc4a58ecb266a2b7c5c88fa709d64d8c5ce8af924da408c6008b6721e62dfc93a8b992116389c65e8bfd24f248449488e6f125a53a47759107259244e48a8941312863a14b518f7b1f221dfc3a08f1526fa2504a66893f100a57548fc92352aae1074b348e2d2a615a8e77589310e6e5a8c851832d116e21fc7958f7f1eb64bcab51c7371dd624c40e0910727b65a8c49f920128865752b51d6a90b5e441ca0994cd1c7a250449596ad249a1fc445b4e85997a32e466a8fcb06d6250c86e89310382441c6b38dc722663a047dd9017214624fc6618da922e2333c6758e851ef61dfc78a9689246a460cb3493869d0b24c44a18fbb198624fc89990dd1ace3a14aa8841d2cd232cc4959097199650c4b514e859d023eec851893f240245c47428f7ea3f75aa4b49893303b64b3c70d892cad2751ecb6d858f126224cc48f96a910ea5a4c49b86370b325b3483391eb03be07448fd88c3234a24b28fdd6a911c6478479b91a512595b3643690a92d9a461ab49d6a910ea21cca3d96db0b1e24c44a18933123e07048c390672a560dac88a894b222222f4b49859f23f645449d68f4b244a3bdcb6593d4a44b07449124f4b83b624caa3dd6db0b1e2ddc2ca858d1ace250c5d48933123e5aa4afd83e507d60f7c6eb8c6d129618f445e917722d23f3c47391fb1b8e5814275887310ea50fc5f98af9204e508c77b947b126e30347a59111292244548d08f4711163b8c79895cb1dbe3deca34926f26c6301481190f52d0249fc5ce926524da3004879927b1f4e07444b68c372caa567c9118f45259a49d426c91431eee556c84592c319ba32f415f87a5057649e48fb894f27022b3c5b38ebd291a49a45bf8cab24c643ac65b8fb11c4e33545fe8fcb19d248449488e6f202a574c6688ce7250e40fc81e903b20123eba7a5c9371e923d2c9e98ee92ba2222cadc547bad5257ec4a183e5123e0f7c4a588bd11ce0fac8b496051f9e21cc43a94231dee441c85484eb23f645dc31e96db0b1e24c42ca9413126607040e8896d2bfe567c9ea8f37290a3b0c8889075222a46d479392e71ef6428c19683291e8a3b6ca3d8865127e4b3497591390dde4b0c4a095a7057e0aeca208791270243649b693412cd247443539068a847252c45e863d123e167c2d09111222a508c8ce56db9266247cb6d893703ae38cab6dc9432d2e247cb6d92332592599c8308931123e44e48665061923e250cb4b96a92db648cc96496d920c24adc70d892ca56f247c499930d2aaa077c95b8ff4a0c3472c0c99061254644c2b6dc933123e5b6c49b81d71c655b6eb54886d10e642a4b33893112865a5c48f91cb2db24b24b5288c5117a252c1b59187125a06440ff8e1b1fea18fc30b8ef70a4644ec8dd56d9a14644e442d566792865a5c499891f2d52599c0ed81df03ae239c7fa8617261a386c4965667ad5221b4b338e331fea24dca9581c1230d5a5e1f583df2d2d5b5e0e88932adab24c440584251ed55b0eb61892cada724c407b8e3cada3074449956cf83a224cab66c98f25d15b2e0e88932a74b355c9d28d58ad93158c90d8862a73f4e7c4a456c785264d448d4545ba8b62522987d6a90bfa57ec8fa92b70b8d48862f39220a9ab535498755db86d6576ab62c931052658c4922893eab3721d42cc85a1126e3d34a295667a152072490996672b3550561d89414a30b461449b4ed7a286407a95bc61711cd4aa6b588936a0e341c449b51a9927e5aa470d8fc100d201844a0892b10561bbc20e8677235247449549069256e3ccc3bf8ed6a2074aac88156c3a57a27348a256c1a15221b499755a5928648ccad256bfa20e149c98f56bd917a18b2b5dc5090f854216842893ead73167c77b56b7926217e4293842124893d867b08f7ead6b247c4a186f52ac14deea95937aaaaf3d7cb548f7111d649344a5955712555ab6498876f0efe5ab449b93db23a25ace79796b2a9c324cca7081d71271) (q (ReplayFast.packedGroup 6 0x54fc83850c3ad5221d44398f3d1266250cb17935122c20a4c49691a9127e0a3c14489b7123e18fc31b952b29aa49acac781d706524e0486093472a6225049d482b92ae242949fe9139290e430c42e5381926e18fcb54892d1c364d448b094130cb64af49f0917d2a8a24ac86c93cd0226429416c82c1058a0ae48c68f852702542a806cfa51d96250cb179351136e0a241478293127e24ccb549161125a46a4af18c372d262fcc813886d1b8e21d44398f3d21ba386caa39363159e330c6b38ba9123e167c2cc93eb126e303c9f3836b03ae49c4ae2935718da0ca475b902524ca36a4a4f8b671f6649bc5ce8c0524da43d4600927721e63e9c93a935b211652b48068ff522f6163c57c8b772b822dfc87592031c4e48345fe9267252a4a3c9498e6f19724d54808901703be375a806c937125a18fc9fc8fed2a8a460c8e890a5083a40348c64fa5928658bc9a889b7052624fc49996a922c224b48d496a52bc65a4c43a88731e7a386c48f863d1f4a3bdcaff8631220e3b0c0ef81d721a245a4a09858f0b1a165427f8ed724d6563c19493ab25d620b47e78fe31e6e3e8c4a74ed7928626dcb0b83c31dad3e8e49693a7083247427d2c63d2772250cb1789b705120a3c149893f12665aa48b0892d2d4a578c61b969317e6409c4368dc710ea21cc8548f3d21ba551c9b18acf1986359c5d4891f0b3e16648888937181e479c9f3836b03ae57149ab90a3065231b4868917b1d6e40946d4949f24ca163c57c95c120423ecc9378b9d16ee2e048759203180a49b4713920d21ea30045fe926724ee43cc908928f25263e9c93a8fa51cde574c7d1935b295a32e49aa8cd1202233ac673903f03be375c80b90431bb247fc7d5901f10ca20ac4118cf31efe4a64aba90131f3e35ac9b9964aa03f24dc9dc894321ba359c89c86ef203e250467983cb252e3fb4a359182a55307040e392a89e7b3cf4b54892d1c3624cc8b0909d292a076c986509d9e7a252c45e8933123e209c0ef88e6a92b5aa44a1962f22c24d44149893f1266252c31e88bd1e7a525484e891f2b42208c7bf95990fe639c40ef81d728c6434478a885525e539c6b548f3d129624cc48f942303be518aad0c94b126622f479e891f03be239a84ed5e327a9525679e96a9125a386c499916103b64b3a79ec9432d52252c45e96a50c7a24ccb179161051e26dc48f887310ea3cf42d89495213a24dca649111292244548ce88232b42407c89c8e7103924c648a196d12b3d39c68548e7110c953260e893d4a92b24cc48f89310b1e075c7fa509dad523cf42d8910710da21d443990a91286252c45e96a50c7a24ccb17935122c20a4c49691a9051e26dc48f81c12bc618c49ea94852222568488a91e7203e39c41949139275642744329413105a4baaaf1c1d112653cf6b5489432c5e45849a88293136e24b4b49886d10ea21cc854894b117a5a9431e8e1b126646a4147891f2d8a488477b89370b3e16840e09111222a46748f38e711e4e56841948f7b203e3cf489c909d10ca504c41688232dae3dfc316959920ae4214af192eaad27076c499562fad5258bc2fd892cac5f24cc48f962f2d2624c42c781d729295a4eb49962f29925aa42cc89431056250415896971e96533496491fb2272491498654c983b624ca922d107127e5aa42cc8637126620ac4a08069104e208c416891f21522334b669067248a0daca649185209e565c3f98f631ed22174a0992eb2d9e4e1c9c696690652434cabd92b2a48b252c92291b49e9758bcb548f4b2442386c49656978c6e20ac4a08827104620b44a1891f2d5257ec1ef96971296504c45e94f92922488429293d529ba24aab17c9432d2620ac4a082b1123e58bca6692c9127e44e484689310b1e5b54496508da11a441c4a1969310562504158962f2592096c1309139299a24fc6d49151181e24dc4998069104e208c4168d671752247cb5493e723f64eec86e94e906d60af416296cd1e962fcc9868eeb0b423dfc9f587f303ae47bca09858f2d9e2ddc0ef8c371bae457c31f83cb1d9645bc46186230c422b7c5c89363125a3b16661893f2aea31b48148f57180a43d493b8fa71976334c5ce926d180243cc93a908b196e333c675902726ae49949ac8fcb2d5245ec8b88af920462d9c5bf8b991c4e2ff490892911cde32cc66595b32022405c6e395d51eca4ad4842966912564e04a86516f925a247cb5489332d264234883882d1056208c413894312820ac4b1794cd127e4b2489c826104b64eec8a882c523f624dc1b596cd1e964c3477591ef2826077c47280690b1e457c1e58ecb250a07b431f8f7f2aea330c0eb8c6d181e2fcc81396cf186e4d5c932935917524f9c5bb90291eae301487a92771f4e32ec6698fcb1bae4bac2ca858d0fe64fac2d090dd1b5233cc6b384ff22de0ca4a4f9057173a18b49368f37180245c48799275211632dc6678ceb20623b146729299202635ac80c9011202e371caea96a31eca48947bd4ec5927e3b148e7868f24964e1a8b7c36b038224fc9ed8e8122de4f0caea515fa5d624dc0e089331fda457c8b5935d02ae385c1d1938b1d2e449a8f7c93303ae3dfc3f9891f213a3fd4b54893706d65b340e08933128201a448f863f1fda04348b5935d1d025754496535d926604b4a43815725d54eee84691fb126e07044a196931056) (ReplayFast.packedGroup 6 0x517441594f910aa25046798bf31b5240c45fe8ec52422513c9488ce51cde4a6465990df2026332c8088d6b19c2388c930545dad52250cb17916126a20a3c149893f126624b479e96932d6e4f8c78a94d5123e3fd449b93fd2baa375c6618c6d0512578c61b8c0f1752551c9b1917b15f2408c2c78b772d023d5c9f38b6716fe2e7c9368c0721ea49dc7d388c10b3e3dfcaba8cbb19a618845c88b991c4e300c8799275211632dc6678ceb23c64d5c932935b1f961fcc9f585a1117a3b2c46190dd1ace36a4a2e95cd17e60e4c5fe8dc72422405c9488fa0abab077c499545d83b624caae6c93f2aea330c49993db2c9e375c46f95cd1b8e405c80881db2b662fcca2e8ccaab9b24fcae695d4a7fb5aa48b0892d1c365a4c49981db26193c56b498f1527fa209cab84f1583ae24ca9fed4d5128658bc9a88289051e0a4c49f89332d52458449691a9123e5a4c91996b71c364aa4af18c3727c63cf486e954726c6330c6b38ba918da3fd499a917b2826163c2c6859509fe2be45bb90232d023d5c8f193fd0b3e168c2cc93eb126e303c9f3935716ce49945bf8b9f24da301c87a92771f4e4d6c6d49571105a20ac41194f910a24bac4a08cf31efe2fcc0ef8f152aea30046eb8393065232ec8798dc7293e415c6699275173218b47e5908b1c4e3b1c65b8bfd2a62333c9088ceb252239bc8188cb3199656cc67390112532405c80990431ad637648ff8fab2b0235a4904932d19c251aca27918320aa388486455719266247c0ef88e69e2b504c499892d2d524f8c70d8293127e4d449ed91d12c9e239c8a988e5105a21547bf92eb246a56ec78a86990d261a3c4a78ed50afa18b2b27c1df12654ff6b54892d1c36076c98654d5ad52250cb179161125a386cb4996b7255224cc9f1891f24663cf49a88293235224fc1478289136e18fc31e86372a56535449b81d703b6077c98692cf1dd6168c30b93f91fda239c8a993011c0e0434089882d104e3dfc4a087f327fa196c95e92d52c9e026c9ed957126ba45fa9fec943218254c49d482b92ae24ff489c9158ad6f5aa44a1962f125a386c8b096931266247c9198293127e5adc49589310b1e3e9486095af261a168c71989371fea54ac31f93512c62474440592e12d8a14a479e91a9136e5b5486791392106550c8ae809926715a4e4a1962f052624fcb549161123e21ccb4989312d8a163cb18880b0a464e5cb52945f119a2304add8f6110cd4e5eb4989310b1e247cb5489432c5e45847d28e33126e3fd4a95863f125a4d4470d963125aa140c149893f10164b84b5b892b10e63cf449991a9136e5b5486791392106550c8ae9397275e54c27d2c1d712655a4eb549161125a5a4c43a8e1b1f4a230446192211dee430c0e089372b5218dc8d295212b2d430e9108fa5118622f446688c52d5221d44398f3d128658bc4968293127e26dc8b0891f21860b54a2f937b2a7e49acac792f50652519c43252219f4a189461b9220a1873e9445e8ecb2d5221b46e388d11bae405c46188c1128658bc8b08293136e24b4b498bf310ea21cc79e90dd1c3624cc5678289051e551c6b38ba9123e578c61b92211dee441c861953f2b1e0ca46d4949f2a9e404481581d7204e49bc602928b26c64aec8128fb3173a49b4600928124ee3e74661893f18da3fd499a917b1f4e163c2c6859509fe2be49ad8b771c76389c5fe928324ea422ca569000a0572d749f395b4a0033f2c75b8cc3127e5704901920d252a4a447378cb926aa333c9498ceb2b6642bc8008ccb19665544aba8f7b1efe49341f98e0ea443250cb178acf05120a3caa393632d5221d44968fa511864aec8128eb7117a3b2c4368dc711a2375c80b88c122c20a4cb498bf3204e21cc79e90dd198624fc6b38ba91266247c2cf85990c2e18849f58f7f126e303c5c8957527ce075c9ab926f1f6631b47fa917b24ca30145ce858f15f236a49ac90f524da2ddc71d95c1202249dc6008e2724063e9c8798bfd241a32ec93a921124ce334c8459291252632dc73793549f4b5aa44a1962f22c24d44149892d2d262fcc813886d1b8e21d44398f3d21ba386c144828f2a8e4d8c49991a9159e330c6b38ba9123e3e940e081c9126e303463686370b32471c9108e332632462475b9025220e504c2c78af920422ddc8158b7f1eae2e7c602926d21ea300493f90f324ca49ec7d3935b29923b2cb68882d1056208c46d88472dae4bac67995651bae36a46d091e10c62502cae090172022548475f90ab23495b46b5489432c5e45849a88293136e24b4b498e1b126e48842cc86372d4a21d44398f3d126624fc48f96d123c218c49ea8ec72a62077c4718f37234a54848e88f7f083a450c49580892a855326b549161125a5a4c70d89372442166431b887510e624cc48f94c9222240b441196d71efe4784a90888920ea240a816d6a91266250cb179161125a24dc31b8875136e5a4c70d92210b3253244398f3d123e5b448f0863103be3f3c79b91a5205a54847c68f7f2286550a7d2c9432d525a94b17916126a20a4c4db892d2d2621cc79e8e1b126646a449f891f2bc63e948068ef7220e430c317863127aa077c0eb8ff5266a504c2c7858d0b2a13fc914882d10464bacb0b93ab0652563a914cec310ea21cc49688e31e6e3e8c4a786e92a7e49ac4328efb245154fe833836b23d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fec4968e1b261a5aa44968e1b27f647d4499891f03be075c99a863f263254ac30b85a12552450447290b1244e128495e53f5ad4e24cc48f96a91262075caf656a7a3ea143c4964ff7a6ee0bccb2e55918aa64c429fdc92d2d5221b44a493fb12625644196891f1fee5a9c9fa907b215247d44998e1b20a6083417b8f6722d24cd498c894b2a560f64973937727f1414e436894912620cb485494e32d82419ca959377266a414cacd96c7263d564649f892d2d5221b44a49591123e3fdc83d820d22d2252c1ec9319266a54ac82591f505ee4fec498874327f156468fa96a9123e21b44a48ff727f624c4b53907b12665644a9581d726695646436894921525b34ac782f51cd55a9e83d81c104125a9a9fdcff720f65aa443689492152247c9fd858f2bda19c41068209125a5644a9592fa9fef3fdc496525790463dfa7fbd1f51266247c2878ff71296075c8b456c7a20e03d477b4ff79fee5aa44368949215247d448f96c707c2271492b893703823c64b144f87865a24fab14d6a9123e47d47fb886d12925b1c1ef89c507c2495c28793352c520f649fcd6a910da252449b81c123ea143c70d8933257a4b548be93f903b624cc7c3894100d25aa443689490b1e386c43a887323ea247c0e894cea7f3143c48f85a10c2e4fe425090b111c6215495f54cf838224cc28796191dee441c9ed966f270e0ca4a67905f2882233c83a8fdead8f24cc0eb96c69ccb1bd43e156c7a3ea143c7fb96a910da252448f9257266a45a4a9596a910da42a44a489370382538c49f91f52d9a4ddc93883292c52143c43a89331cd65b1ca798e65051e4e02b14d1f51266075cb144ff7925a24c42c791f51266075cb1451f5975224cc48f96a91286359c8fa907b1fee4fec06a892d0c7a18dc4988b7718da386c2fd894b1d9624dc607904927ea43749f390291eae48dc9f1962f1292596c9de8cc527d21d0476f93631fea167c2d086170c32184c7bd8c3717222e749368c0721ea49dc7d3914929f22fcc7998c011fb545260ef89329e6740a47ab91e326ae49949ad8dc51292375c831930111ca405c413885119e63ccc3b993eb1b52452466e8af9202251d49ba4ff5923e5aa48fa8943125a17ec49993fb1c363fdc9fa923703b64c329f4d3e9129158be49996a9128647d49fd8931125a17ec48f8ff71c364fd491b93e30c6e24dc31e894b0c7e034c06789812a564aa41ef962f26a23fd49868ff10c2e4a6c731874b127e0cb49f283a322d6475402b964f2602457a731c10d26a2252c1ef96a9125a386c06980cf130241ec7dd924f1d0224fc8ea94872d861cfc852954505c20b041ab8e7322d64c0402b91649feb076c499562fad523fdc31e894b07be24c449685fb1c3654ac49993e327ea412431b89370c7e260483d92d522fa4f6c9c381db03be25b41949183261a429430b82e1260247f291bc637126e18f44a5892d0bf624c431f907b10da2524a9583df03825b347dd935105b624fc8be93e1214a3b8449551f59266075c49691f5246e5aa4b1789490bfa21b4499891f0e961d0449f8ff50b3e168473181df2d5258bc4a4886d123e239c98088e5104e25048bc94229feb58bcafd96a9129217f4436930d03b624ca8fad62f12925aa443685fd23ea3f74428891f12663fd42cf90b91182077c8314ff5ac5e252449995fb2d5217f443681db261947d691b96a91286247cb17894910da5384afd85fd126647d47fa90d1208e252cad29153125a44e4b1794e112925aa44a185fd23ea57ec436891f095a1d2c3a08737127e097c4a0882b26024224a0b95d710b64c3c30b861f1ef61fc497f8eed1efd454eb5489490bfa3fd48a9930d125a4304ad75237a46e5aa44a1891f2c5e252443694e12bf617f449993511fba428c403892d240e214488d89370b324624ad7930ca237504cb54894910da44fc49f892d27c64d4485095fb264208a401e892b223642e47cd88c120c623a41d983b521a64014b4e96ad2619481e48f894910da17f4496935123ea3fd486091532b5e4c328a9c59f0c2e454c85c5237aaaa250cb54962f129217f449888071fba4d4448f886d0b1e48dc4a595a52272481c7b5893f084a24b2b17c93303ae5aa4b17859927f958be5d489432c5e0a24147954726c6247cb54892d29aa45ec57c902322c23fd42c78b772d023d5c8f1941318da3c5445e8ecb11864d444db8293127e24cc8d4969324665adc70d92a92bc630dc9f18f3d21ba330c6b38937181e4f9c9ab8b6724ca2dfc5cf926d180e43d493b8fa726b651747cb88270ffa4bc449595af17e64c349678c010b4616843108f5b21e657545c892751bae237c5cc908b1c4e52b45fe8fcb24224a447378cb9199e33ac6d4938b0726371c80b95432cd23b8484b968928621dfca3b9010aa8724dc4a190dd2d5224b470d893f1ace474491a91390dde550cb448099230643229c5d413127e4f6c9c5923522721bbc8fe545d928658bc1498cc318da2ea4144828f2a8e4d8c48f96a9125a53548bd8af9204645847fa858f16ee5a047ab91e326a224fc49991a92d265adcaf18c37181e4d5c932893727ce2d9c5bf8b9f24da301c87a92771f4e4d6c79e8f15117a3b2c46188c127c643746b393fd0b3e168431093eb1efe2e443f99575173232ec7138cd3180643cc93a908b196e333c67595d51bae) (ReplayFast.packedGroup 6 0x558c4628f4f1f1240cc73e8855126255849bb88a91d0224dc8b1892c9e9f18fc7a756ab92165aaaa3cc93302be05740e98f831d1a06541ac96a9125e0d744cc90a9123e3b7c80e947911be5abcb55877b1296250c1ef92550b1e4c8ca2492fb06f64bd449682d90a0647f48b191cd126d4bee4cc9323263e38041ae94491ca224c4b54892f0ef6250c4a583df0f064bec7be91cd23920d9c7508937269e18fc2f8931d12594bee3bd8943129625040ab91fd25f645fc1708e3725ed49561ac96a9125e42a448f88df0ef6250c49996ab12960f7ca3c81d31f063a341ae9255125a5aa44978503216a59dc305934ea4ab252c1ef837b052624b449f954124aa513274fceaf1d3e3df27c1c91f1f054e8e90f8f7b118618b27c1cf8312964e8c0e58e5303ee18fc1ae8e8d1d3239141bc8389070e0e0c85183592d5224bc4cc90a920664cc499a8931290e58d44998eb31d523ad449f815f02b6055c76f92f51c8254344a196230ef659b439c872f2ac6540476890baaa1b250449f9413032a0664497835f13320b04893918d2af63e34a86953510aa381491a957f125938164a08931255638148bf894d25960b5c7c24e059c0a57f4496550d927e2504893957b28c21e0c3b992cb1ef644e48bf8f1f125a57f47024f83a746072c0fb863f1c8a0de41c483870706428c746819503320d64b54892f133242a44858f83117a5aac81993312876250441689310f061dec3b994872c6a24cc4a18eb5127e057c0ad85950b1a211c42a91271dba18b4abd8f7b1e3e45cc955950d1e3b3c747908902a7470d747468e991c8a0de41c38383031a0d644cc90a9274641644858e9d2c56394482591351c0e24cc75a8ea912165aa4497815f02ae3e0ca1d894128c21dec965894322fe38fc71a9150a09726641ae818d1d1a0de472283831d324e8c82c890b1d3a3e6c32089332096074c0ad959f22d24cc445e96ab0b9216944138847120646aca48562b926639141c1835d1d1a3a641bc8999031a4e8c82c890b1fd6190474e90a3032a073c0e9815d02b645a4998962b2b3e22f4b5591ab0b92211c4814e9d9efa521c74e89311fd61904b3853a39d663df4a438e9d12623fac48f93a29c8b5aa4497850312593a36b54892f06ba3a347228e4d126641740ae815f272205440a7962f2c52140c4965629832a074c31f9629214658ac7c790bd123e40ca85ec379070e0e0c851863f03a60d64b54818d032a06644cc90a912624e1ca7292ab127e247c7e38edf266242f44a0858d0b2a477ca9a882710aa3dfc8a4957f1259452649f892f256a48d434786992af644348909324a3bf3b7c4a096a9125e51843bd8943125a17bc49b90c903de37fc8bf949925c638748ef4ff5899a13a48b892d2abbf42a41ac8fc7127e22f4b55943b0c5a209c42388550f063dfc90f88870d26240c78e92b4ac570d64b54892f133242a44a5890b299e22f4b55943b0c5a1e0c272921f20664944498938729ca4aac49f858d0b2a2154b15562993320654991863f03a65aa44979629123e40cab14c503125958be1ac8e8d06ba24cc82e815102ba074c722818d032a2664b1796a9125e42a47f596212a560de44a593231216533c45e943b2c52577a76fd6a9125e247cafb562f83a618dcb54892f125a17bc48f9366a46f26bc8bf82c522a14beea30877b0f0a45444a192fb128141267ef892ca7035aa4497964707be3e244a14fdfad5224bc30390b4a0bf4cc44f190469c5f32f471754cf8c7a5aa4497890b287622f4998962989ca18b2a0cc91f208d5886b108936a43324ac7e4847724325062917c9350a5248ba78cc9310a4614a49e5552780ca24ac2819526a5f70b148bf504b839e24cab57d0a92d5d490e3b99215118648b40f192431295566e4a487451eb9416e932905aa7f33c7479492d29ecf166449b81e51fe1414eb4190b19ef63cc4a8056839e3a3ca495e5075a43e41d478e92bca143163c8508930a7d3168497f50a1a30653bc86c51b18836010449553a38c6e59c29fac931125a1d2ca7993f4a6674ccc82350358c7e0794aa0566b93364c3294acacf125a484494a8c0f241a471cb359202a6d34da41b24faf99ca480c94c920d1f5e499c6b59293206a49ca7e8c41b084a24ac49f80411fa159fe93791e326ae499460290f524ee3e9c9ad936320463ecc5ce926d180243cc93a908b197a334c7e58b6719e22504567892d196e333c67590312b6659fc6658d6b1966404c73792992522339490893a317fa4aec7138eb7173257045c0568f92560404b475035a65a574c6705659a0ce16842cc8fef28a557ee2d8855126214fd68be9320a39b47344984f4faa5641627eec9490bfa21b47ee8f5d1e9e3dfa7e6d211252a303c90691bf1f993dde8be931e9e7f24dc2cc8f3f1eee4694a908f7ea62716c42a89312ad4f4d44b1891d0aba324dc2cc88751182230c8d295212ba152a62cf94a8a7f74d44b1892d4ad535aa49fd85fb125959ee6e3894912963b2c1ef83e1202e35946368da92cf557e692695f8a3eb23c44a553fba7f647d449996a92d4e4fd4afd9659206a24c407a891f2c32252449691b10e8a4cd485093e92d064af281ad3fb23ea4fd481a892cacb34fec8fa93f52bf624ccb5492cf220e596449652a9917e23a2b2cc91f206a596449853f59266076cb5396a927ea)) (q (ReplayFast.packedGroup 6 0x529457b94311efa3a6480895171d4a4bac7e094b12b12456ca9b8d6709aa132cae28eab2ad6403a9d4cfc9126e0dac1ef892f2c4255bc9d4812d05720e9c1eb8eaf1d4a3ab49758fc12962456c26a933cacc759e44994f2d92821e1496b5537925e1e0c23c92d69f8724b428185ef1f853b3e9a882932c6246e4767893f1ef6202ca9b8f2d2b7539761628e5c9e3b460ca248eb320b13e0e1ac90a9032a3e0c78e9647040e598c1ef894b1dbe2504a1d96ab1e4a24b2b31d0a906b25aa449789430ef6598c4168f1d2c8e558c28482071f0606540cc88bd12963b7c4a08933125a560ca93893f25d6504c9c08fdf0c3e24c489093849e3b0d648548f1d1dbe2502a03c92f0876501aa9acfc125d53f4e4978f071e1611aca805565aaca3f4c49b93e7126142de08890b7126148fe3c1923e9e3b247cb54892f1e3a140c4964f1d92663c740e991631259381e374910c9e3b3c744a58f83032a0d64b54892f2152381c31f81f72a6a1dec28489211f12558cb3188c3206620b4a0992eb2bb23f0449590ef10aa45b2819d6a9125e14244909033105a3e24a09877b0b2a1634428885525d6576492a8fc1125624fca6092d921de448ca3c5535925a3c744a5893706d626640c69535221e250c70381ef03da07dc31f8f83032a5aa449785031c32504c499891f0b1e16542c6893124aa510408b893f25d65764af88fc12a4e24ac7c587830ee611d4a15915b0e6a581c8864e19923e5502a9ace07126e3c744a59535123e40d44965535a826381c0fb8c6d1e3a252c49b81eb186e303c0ce8bf51f062e3c1ac96a915ee24bca5293632046069c5ae8fb32a32301487a92771f4e409c9ab9265173a2ea49368c0121e649d48458cbd24f238bc4998b67128643746b381ef03da3b2c0c681951bae0d744cc90a9123e3b7c2c790d9270633cc5bb9259264637fc6618b7f070e0e245cc8dc71b52389c80b8bfd24224a447378cb92d12333c7be8ceb267640c4a9a882d108e4bac6d0805f1c3154d61af89431c52463465c8dff19e643746b394a506b254d480e96af0f0645449718e1f22fe24b456794892ad2004400c92bb2b4649749054e079e3a252c49b836b1f0606340ca835d13320d6489a8feb1c0e5784a098e57128624cc2c789312306044ca2090a525d638fc72ec2c128ad395ea098e072d5224bc854877b1242558cb3188c5105a41648288e571cba38fcaf8d5f112655786af081d3126557860c68f1d129624dc1b589991fd644d40ca835d2bc2411c4968943123e096c703894b06d65aa44978fdf216a182c498810d2306044c852893305c20b6471f944128ae48dc9ae9130a08f44e478e894b126e0dacb54892f0ef614244908f892ac6411c462905105c6558430f892d09724ac2af0c18d1e3a252c49b836b13323fac89a8e071f0606540cc83592d5224bc1af90a9123e3b7caf0877b0a123e24ab1953512662314416905920a239ec72b8e5d1c7e187ca2b912125d624ac9508f79125a38a4a7890f9025624c2af0d0a906b23b7c679891f18da063478e894b126e0dac4cc8feb181e3b2c7c18b8f033a2fd481396a9125e2bdc6eb835f06ba250c6b390dd2bc224c45bb93e7021a460c814946b214a2e74a8c82b9180a5294a6f90f526c624b4567927f204642d475b926516ce182cae08b7f1b8e3eec8759017198640dc60090f324f63e9c9ad894b286236a4808893317523afaaf0cfdf12593c761ac890b1f0606548548edf12823c74a1d96ab1266074c4968f25905a22f431e890b2d5224bc2818eef2826211c97595d92c1e3f04842d42f12553c7685483591dbe25044858f83032a18f4a1d96ab1266074c78e954112593c76b54892f0ef6250c41688bd0c7a242ca09858f10a2211c42a92eb2bb23f0449592551e3a50bc281892c9e3b3c748428f252bc14956498832d24a951e649f917321093e0e0ca83592d5224bc1ae899921523e0c49981cf03a60574a3c8e8d121618f445e943b0f061dec4a1882720ae4eaca678edd0c5a163c2ca858d10a2211c42a93a309ca24c498f91692556583c1ef9255127e577c8b985a52b764ad449b88a91d013a36a3c83592d522bdc4978933039e52949b190231752074c6368c3702ba3e0c0ce8bf5032a375c1ae89992152252c48f8edf104e527c746838507be250c28490ad1ca2458c4964e51a4de30145bb9681173a49b4600928124ee3e9c991931f1c0239444989027251649944a58937181e47349f390f302ae2d9c93a8b7f21162e6465e8e2724f22ff490892912cf6355c6ac82cf05a22534496804329fd42b64a1891f0b1e42b44964e8d86ba3e0c499815d123e074c0ca89991d1a5124991858f20913a3649981d3123e3a34ae795411259573e746835d1f0624cc0ae891f03a6065431b8f4f126e3acc8e68fdf12593a36746818d0b1e24c4ae7863f0c6e3d3c759953cab9f06547c1893302ba0d74746858f039e51e441390571046573c73e88c51d6618c47be91cd1f3256dc49b55cfad5224bc281892c9cfb24cc0e9835928f23e0c4a596a90b1e247c73e925510a242a476f93352b9e24dc8b1892cab9f26640ca815d264639444a5815f02c20d741b5902f2b9e473475a81572a19495649896a9125e0a4c496850326ce458c3058e81126d39f67c189331296247ca3c81d32d5224bc4a1877b0a12) (ReplayFast.packedGroup 6 0x24ac7ca96d3263e4aacb1c4ebbac8e0f7c8b4894a9f2b247cb0c56399f06479c7348931038e3f24b54892f125a11dcb1c92ef255a561c7ca891b1216583c4a590672a560dac75d89372a2a3f0a7cacf8323ce39a449881c71f925aa4497892d08ee24cc86a847512564bbc0e9847908d6140cac393352c3245a48b1863f2a564c8c4a589370746583cad581a3051e41548c68f9526f6429446293cd29b62504ae188a32601536ea8e94daa74b54dca924ed3914e5452843d18d2972421a8e6c63d121619c275dc9370c6e462a734ce6903a624ca7e1d6a9125e46e47e185cd245939a6ac396a9125a24bc2819418aa831cd424e91b8a3cf262449954198b1e5062af4c1c507d64cba76ac4e9228a4b547878f231da9561eac3898912653a8e94c93731d464cb46b3927328aa57a2a0dd41b2322570284ac92f0f0a4252b31d51724b6521a8f4c9410f0a47a2b07d60f25c9561e49685fb2b0e252cb31890b23ce55047348932a3cf18f44a55663ab0e598c49686070bde24dc607860b0bf6275c9a686570cca31b449894132646044c08b931f1296242cb54892f16ee4f9c8148bf5204e371c57b8acf125a3e0c4998ba92cf23d5c61b8c05294a22f49ab90f526c6499493b90231f4e2d9c5bf8b9f24da30048799275211632f471792791f96479c42788351096211c75d91cd03ba375c80e95931f9e476ca1f8d6728c21e0c4a08cf31da64aeca35825f00863adc8fe95c100b24e9475f4ebb92665aa449789311f063aec49f95ef292e0f94abe4ebb92623e0c49996790b2a1634a0993db2d5224bc75d951d281a42ca75dc9412c06476a859cf9712665aa4497892d1f06547485994db2af624ac23a96a9125e24b475d8f1f246a502c39f8edd2745479e8f391b52c1f26dc9734ebb92665aa4497892d25d607747e09527203a239c8ad8ff529763aeab31d587129624b43038b77126217bc49b93e7205217ec5fa90270c16371c60796a915ee24bc4eb8acf269a3e0c8518329065a0c9449f8cc31226598c32b866512662ea463696791eae30dc60294a526ae43d49b1926524ee408c7d38b6726b62dfc5cf926d180243cc93a908b1c5e3f2c45e81dd1bae50fc7698f7d230642847c0817f2556583c80e95931f9e476c6b3878319e64aec75b95c121d6389c5fe9211252239bc65c8ccf19d640c47dc8edd02a22e3c99d801b291a4772b07cf8f129622f449986650cae244c49f892f1046209c423885510563dfcb0789412b324acc95a8f112afe487c79281510c593b4e4a588bd186e2ea449985950b1a504c4898cc3127e2fd449795171732389c5fe9211252239bc65c8ccf19d63e7476992ef1f9250dc42388551056583c8ce8eb51f8254dc9f94eb5928224cc49f92eb02b63ad43168edd224e134c8b8957b2be950de4978933117a3e7480e95931f9e359c3c18fb91e163b749f9815b2a693b4e497894b122624cc45e8f9d28264ab47699437245a056c26692eb1f8254dc90f8fb92c1e359c42395929f3b20b41a2957cacc7561c496966303a624cab31c94b12263bbaac3c92d0bf62fd43038b77126217bc49b93e720525aa457b892f159e4d343058f8307be0dac927828f2b0e408c5b38b7f173e59f46029027181e43d493f8f6f2bde598c61b92771f3a52946d483250652330c6e389d727524bbcad58f81255a463482a8f7d074e4dec81a94130cca580c4998ba918da545c9368fa7173230049ad8e2721e62ff493a921121164a447378cb9199e3a6481788bd267a08d44a0940f8f0a503a74ccc3720522bdc497958720462d9c5bf8b9f175249b460090f324ea422c49995171732389c5fe9211252239bc65c967d180a43d493b8fa71c5e375c1d3943121ba3a9474c8ead25d6336c7e095372b8a3adcae09203241a499c94995d3267a3b2c80b901126aa3ac46b38cf10ef6549a99ec8bd2bfe135499e9461054e503c4a05035923e4cc40e98932a75324b42fd8bf50c0e2ddc49885ef269a182cb3189d703163f2449b93e720525aa457b892f159e3e0c1ef836b249e0a3cac3902316ce2dfc5cf967d180a409c60790f524fe30dc93b8f9d26fe52947b78da926a20c9419490a32bde330c49f90dd1b8e24b448f93a90c7e07dc81a8c6d282616342ca96031f4e24cc5d48dd726b649b460090f324ea422ca588d9f2c7a3df4a8b8b991c4e2ff490892911cde5af426596950572463c1e582dd2a3e3b2c6b39044ad7b24cc958911322b6359c4a08fc12d120d14975901702b65af476556959f924d4449f893706d60f7c497892d09a65a5490f917325f2443496995bb274e381a886d21f22e6132c26884d31f36107420c86a912564434ab583a725ea4a7c7f19303104e20ac11f90031faa4dac36852f9927e4be497984191c0d5a5649784d11f9224fc49b892d1e061e0ca9b96951e363aec20e841912564434ab586e9074e4bcc97a868f1dfa3bfc45e8903281e401c9a1936f11393aee49f92d3246a4be43748ebb22195a56a1d969511c958f649985950b1a247cb54892f127e24dc4968f8f1d1e0434850963d219152c649689372d5224bc48f9035126616542c694131f9236a48518cc3127e4f9c56783c707923b2c80b94b11f1e3a3c08690a121924aac969849b2a8a1e0c994910d0dd2210495a923510ca1a3c7a99256a9632ea44998fc9125e))) (q (q (ReplayFast.packedGroup 6 0x59347f6930ca7df456c88993eea0ef41dc793931b23374aac851856b263d41de96a9077233557ae7fb91832bd539864a189211cc1498ea529262a3b3182cac35199925a5aa48cc4ff78bfa561a82fc93123fa460c7f251dd8c3e4cd2a8bd5171265385661b95cb24de301487a92771f4e409c9ab9265197a49e44988b7727ce2dfcae08e14a84b2b7ca128adca86723344119432ab8f590c808547f8ee651fa841c0652105561eac389350bf624b28facd5921ba47d272fce5f2c76437a8c8d01b20462d9c5bf90eb23225702b21ccbb1966334cb21527da052406c8118b6716fe2e7cb3e8c0521ea40dc60090f324f63e9c7138bfd242249f4a0d95c6a91b40a480d902316ce2dfc5cf967d180a43d45cc9037180243cc93d8fa71c4e2ff4908927d211638bc65c8e6b19d640c4813927f24ca4d6c7e5948d23ba2b74931955f2ba6339c751533192820aac12f821122c939ae6688ccf2c2632cab4dcda9287e553c47a969a9f0745b4a80563ba1ba58ec4a5556f925e4ca43bb956ea7bf231c31751d79292521c8eb55599292521caac8f7cab0f2524ac389432b164f7cb2389492b0e250cb54892f0a123e0cb10934d1cd64cc4a95905f1fee24b48ec893f052253f27fbc9310c0e24b282fd3df2c8e58844a4958712865aa449785091cd64cc4a958933269a417c7fb89310c0e24b27fbc94312923e0c7fb832912824b9c1a394d72329417e9ef96472c422524ac389432d5224bc2848e6b266218f47658dc712960f646eb90171b5218e4a95863f20be303c49b8ba9126635947c18af718da4d34b37893116ee03d49f38ff7128224b456785fb2a4e47645fa9679127e30dc19692e72c664afca0286f92562134430f861b27422394ac98b911ea2553c8088f35293644bcad552b1925e142495891211f924e127fbd64712923fdc9a392e6acdf181c4964e6b9292561c4a18e6b2326543cb54892f0a12540425c892ca3271cec4964e6b93ba504c49993df2c8e2524ac389432d5224bc284934d125a39ac23a892b2da6464c49f4e6ba69a5aa44a49587128624bc284941313ba24c449685fb0bde24cc07a8e6b2c4231b4b3c8c3717ea2bdca52936320463f4c9ef9647257e59bc955930525ae4fe4ab78fc11bae24dc499893101ea504c4a189492cda4c8c5d4964723b21bc442a893f12823f3c73b94972882527c72892ea9cd7077449953df9292561c4a196a9125e3e0cb10934d125a181c2f78931126e4f7c735951525ca3dbc833894b2ac23bbc4279114a7bf24549fbd54b12953986b549561125d5886b10893503a624caa8ac8a92a2958862fd892ca7d33b6ca8087731ef53b6e76d9223243e4fa2ac5d6a92b15399e30590c0ac3b24d430191bcaa9724dcb239529122e3dbaa94d647126e245c4a49529125e5aa449c81e52a9624caa94c9171292591ca94961d2a5224cc0e98938aa53245c4a4832d127e591c49b81c106d6493c92383292a52399c48f893903ca4bb483d89072c460b6c85296209ccf54a47338e61126624d448b8949065a24fcb23893703820dac927924702ea04b449c892d08ee140c2fd93f727be43eaa94c933123e24e40ba8933126a245c4a4832d127e591c49b81c106d6493c9238325065224e40f292ed03b241ec48389f72c460a3c8c6892d2a52429423b88c523064f34a77961921ae59a4969954510ea1e0c4705619a48e4bb483d892d2c4611dc2ff93faac43521c8c181852c4154a6b2389072a52588a84bd097125555be4978f7b0eda54027b7cf6f1291458e48d91629cd3250412f8e68ac3718f49b351dda036408cb408b9d24da3004879927521162d9c5bf8b991c4e2ff490892911cde32e4667926f180a43d493b8fa7204e4d5c9328cbd24f238bc7e5948d099e2b7c8ee559dad52567449750d5925a5aa449785031292246c86a8931038606ec8b18936aaef11acabb5687a6365a1c8dc50d58b1e5aa4497892d1292246c9a681ff21814f263a593c89cd3250415791289e6b406c8119681173a49b460090f324ea422c5b38b7f1732389c5fe9211252239bc65c926f180a43d493b8fa7204e4a2c9328cbd24f238bc9aa94a51e69479eb54892f125a479c49f8e691262071c28195871f06435419682932c360e8c1ef83eb129618f499a561b9266074cb0d50d5ac8e246caf751e7926639a449881c723ce24b4b54892f0a06561c7c190d52ade586476992d525564c7ca098175266624944a596772c1d3b4eb238ed2ac3355bcac3892d2d5224bc28190d5126639a449881c723ce3e0cb0c931f25564b549a8874b25ce57a4a959334aadf24b4b54892f0a06561cab7964707be0fac4a5863d266955be48f893303ba24cc49696a9125e140cac3956f1296074c8b4556f926624b4b54892f0a06561cab781d322d155be49981d32add4f76782961ea7274074473939311c555be499892d2d5224bc28195871cd224c4b0c832921464354b6181c723ce3e0c99a91630c7e54acab78e8f214a52e44a0834527ba24ac9e493510e96493a9eec2b9126e071c8e095d9231a4f7478e912aa1ab24cc7348931038e479c49696a9125e140cac38f831f9211d423b81d321aa24ac75d8f9521460ca448f933522d2458c31f952b129624dcab78f812b56421c8524f95ab0e24b4b54892f0a06479c49981d31cd224c40e38ebb08ea) (ReplayFast.packedGroup 6 0x55ccb6196b3116d418e83186031259418e7af906f0f0a25043bd89430f061dcc48b9063269618f432f865d12964f44a4c9377234e24fc89f91e707263b3c49691bd1262386c8838f76a34f52643bd89430f061dcca308293234e24b47c68e1b2173596c7bd534ba0c641bc3bd8943122e4d2c85c893f293a0a4c9bb892d233244f470d963725aa24cc85194d6a17342e49a5906320de1dec4a187830ee6245ca97913f125a46641c98e1b1d9e4fd4499552f900a245ca0a8f5f20de1dec4a187732a5e2194b4f8933126207640e993491f8e45dc96791c72d624c344a585a10b46452c83f8feb20b244ec7ee810d069a3e5ca6150b983ee418a9ecc15b27b1418e7af891725da4d2c952906303b224ca9a5d34b1c3624b29a5c9370b324c340e98932a0df24bca70c1d712654e7e9cf893503a624ca9cfd39f29c20f841ee906f125e0f8c48b89430ef624cc7b681d3269642e4b2691c6a697180c496539fa9c20f8c4a1874512593ebea8b946b1f5d471e9678eeb26195386a708e1b125953864a594e112860fa48bb83eb122e471c9cf8fcd0b3e4d2c98651c78c0624b2a70c94b122e41bc497877b076e50ea837c1d7126538e629a8e3920dd3d7e7af899712693d7e4998f5f123e31bca70886d129207145f9920f16ea24c40df8937237e40a4567892d238e406ca53931515ee408c5b38b7f173e59f46029027181a43d493f9265125e241c4a5891d1286437485f8dc711aa375c76590171ace232c4698873269a48ac9f58cc510ea07348c88c37206e1664aae94a524ee300475b8fa721e62ea4ae0935b24ea389c8458bfd197a48448e886470c8a522c7fc93112b92125c24e84d31fb2540498585011d82253c7088da92021384661b92911cde32e47358cbd16ea24c4b4296430fea3bec70892fc9ff330dc9488e6f197239ac65e8da920225a147fc9642a917250c86e8d670a7a5a146d49010a3a324dc2cc892d21021274aca91eb0aa63c848e84f5fa9c221b44a481bf126e071449694a72aba5384496886d129206fc49b88751ebe469424e948b241e24c485f893f10e642a488385270b6224ac49981d7039a264c0ec892f1fb2407490f882d105648f4975894120ae08548534f5f9ebe4c560eb8932ad4f49ec82d4f5f9ebe24b4a53934d257a24bc28296a729c221b44a490bf127e250c1498f5f125a529c9a692bd20f6483c49891d1083646c4a4581c5037e24dc9158873220e16c42ad855f0aa624cc98893152ab6419c90a894b213e44e489b92c91f6e39fc7d6894110564edc89d88c5075e238a7d6c92b042a01941558fad1ef15a9ea70886d129206fc49b892d294e0714aae548b9ebe53844368949217e24fc0df893710ea24b4a53920f12624d34a45892f0ee61dec91f962512865a9c83d94aea917075c4994f5fa9c221b44a481c5269a483c498892d294e06fc49b90bf127e21d485493771ebe518446c948b2aaa24bca75922712865334964952f10b62504b6c876f25d2419c2cc9216a44f24dc49687af244e1ec491854eb926e24b483d80d512861ebc91392318ed648c4246859d29d6154c84f9310aaab53847af937710da252485f893f03fa52baa45d4e110da25240df8937038a24b4a53955d29c2483c4988f5f26ee21b44a490bf127e06fc49b892d294e4d342ad948b2aaa24baa45c92d295e48fca454f5fa9c221b44a481c5269a483c498892d294e06fc49b90bf127e21cc43a90a91ebe57ec83789332906504c9e59473220e149c2d8892b228e238c416882b29ba55544a0892f042a576485390571fb253dcae48f21243d451e0ec8932a797156caae5483a9c2483c439886d129206fc49b95fb038a4d34498892d294e48aca41893320de21d49e59147097612c42d893111e42075ca8055fb9ebe208c47181d912653d7e49994e111a2375c9bb887310da25240e2934d241e24c449694a7037e24dc91593eb238e46fc85f893f181a2fcc6e38acf16ea42a47af919913b212ec2568c6f1286359c460906f279651cc5d485b12bf6556c98a90671d9647d49749017064e075c0e6949f1b5224bc57b8c371e6a404290bd2171ded3d7ea7088cd10da25240e2934d241e24c449694a7037e24dc4398875118646948a2893724561664460955d290641bc7bf855b2b923d7c43154a79c36265c49a545ba42a078c91654e1a9c2071449a892d28b6386e23b8e1aa8b753840e28935269a06fc49b85992619595e0308065125e57dc4a054dd905a20aca6e8940a37b24d48de92cf1c37386c49754e1925a5384b2b8931037a070c49b9371125d3f364118fccacaf538449781fd1292245c9a693bd127e201c89e965726ee1d0439b8943293a516c49b81b9126a5874a5389330a4614a4495946d20da252c954882d105648744a08e69055641e4472918d1f1a230c7bd52a983b2237aa36c91703b23db2a2dc1fd29c224bc4a48917269a4ef449f8807227a4ddca4e87370e82516c4cb8917126a58748f6946d1ef6208c95454e183fa53829bbd37726a2250a7e6c8271efd491ea71924f127e491cb114e13a042384c7e6565d928614143a2965ca9d753ac4965083a1062502b37c73f28b15066a0c89389ccf399c49c53c9925a47649e45401a55650044985195926a11dca5453d982a24f627bacf750c5d535e2b2893122024f6aa7ec935025e)) (q (ReplayFast.packedGroup 6 0x456c49595fd1da9589e31f91d903a6081449a9627239a386c49f894b261a474c94d8f7b09425b0aac5d6490f0a562c4a187830ee6518448f91d922024304101850312924ef49cf893f20c620b490e892b08ea596c7bd81d323a5592648f91d922024304b1b85032d52074c0ec89352932386c30f9328a313247c88086372c6d4406a09858f23b224c488091892c9251843c2952f123e41749de893f2706562c4a1894104be47f4a28893721424dc2a28c94112625104a289650a143247c0e99586a0bb5924ac5894320ba24dc8f39370a0bb140cb24958b1286476482e87830ee646242c789312202247cb5490a127b64a144a59169117a18f40e981d9126a239c70d961127d14a168ec928523ce24d470d91d3261a3dec94d84a12289428628196492b16250c8ec8ebb2a5e1e144a087830ee646242c789312202504c48f8329214224d470d91d3261a3deca8e8e8312964a147f08ff0a8473c749754e83923e140c8ec964928c21e0cac589430b1e24c48c48773214224d470d91d31ef6547498685a326e20ca475d952f0f0a2504880941322d222f47419423250a3d9ca7e9441022e044c086918326ba417c10292eb1d3e48dc16c8eb307ad3a0e48f882703b2239aa8ed06706d65a0cb5050a1ac92562c8f38942a3a7474c49a505dac921e0c3b9918923b2163c49894130a06417485089372a3a0cb449f8e8322e211ac9868ed92d8542868ec8931234a4284196893f1d0647b48b850a1a3b224c48808503263e4aac850893f273a4512850d1d922e2073c8f6505dac921e0c3b9850320ba24dc8ec8e83126a386cb12505daa5e59243c28941231247642c789312202504c28192592a3a0ca4741905d126a4bac70d834522fa4282a8ed6490f0a25048ec858f12624404a09951d1f8954beb24878512821e0c8c491d90b1e504c281891f2d523f04032892b08ea456ca978ed4a1775a84942929aaa5f019449584751f82476449891010a065aa4afe919b2a924fca7e2d6490f0a25048ec858f12624404281891f1f8a07340e7892b266a11d430c930cac93247cb54964923b2580c49a8e1b2a5e4c32b24d1d90a06247cb5488df2932215442888c32c9242ec70d930d2652074c8ee50bb8a063f4c8ec893503a64cd430f932908f255dc85d91e72a9159268ec85030c2e54bcb249334a31347642c789310a06247cb5490d5126a386c9869189037a4cd4b4f861526515a7e28191d90b1e24c486a89351c364c348c481c12cb61dcc3c185a11ef546262c7893121aa24d470d9189126d4fd68ba9371126d54be70d91d90a064ca4a97862311c954be0ec861526cd535e2cc86490c5d3fbe5bf8b8116ee46fcae0529ba53616647f74f778b4252fa767c1bf29c544fe83d92eca97f52fc49a5091926a386c84850e19f924bba92fc94321ba359c92f4f87922e418c46f5691926a24b470d907b03ca4c34b4885a12cbe3deab48c92d126a386c98696912579597e9bb965f0e6a3a047c38948a9eb06f4a7a8936ab4738bc4a0948919d240c475b95c1240648345ff9211252239bc65c95692022568c8709430a29f386c2f5941da83a453c8a25541aa8224b28d3c943123a5632a4cc8e113ee2392723d0fb1c8e44d29e8c60312595526aa4913c9f8b24cca0989912bb145360ee8932a2f724e44a491d922f64c64a95914d126d59ae854966aaa0b4c6c79792bca81b24cc30d915b22263f044a092eb281a415a8bbd07b25a9577640395dd129138e64838e38a9a724b470d96c110ea4ddc9fd8fbea59f24d470d92cea97752ec96a5627ad5224bcac594af0526250a8e0d0312b45447e70d955ca9c35384b548938ab2356448a254019c3624b285bcb5d216e2d7a7a1cf431e8e559285cccb91cd54d2e4838fcea5bf1924acf53e9a7d224ba79bc4e51e6d3b6e2388edaac37586c49c5189a31224d2ac3d587127150ce46288e49feb1dec46f52afad5224bc3bd92ae9ff724d42d18ffa9fff23147ff527da32249f28e8c9db23a13cfe30d8f3e9e6f3cdc7fa5237a46e250aadad1d92b693b6e7838eda9ea33d44a19535d82524d72b64c55d2d913c6678c92de9d07073c49953138ab24c4ab2ec9172cb93e761a18f9ca43311d490c4f4f8c7a3d3a75dc3eb1d75586e8ec961aa95352a449a51899fee5ac2ac3d58723113b867708930ac6f4764b1b566f88fe59bab07d60f129141e683c89429dab139476a55878be2561a998d2cb26623a0c7bc50d5838e43540e18938a73b00f44958475125946f683d84e52a0618baa04d07b0a0645d2831d06f126a074c499506f9ebe41bc3c18773122e418c83d892d0c06386ca0491bd2126441cb59893f273a597c9a5539da57a4e7476c90b8a81341bc3bd894320c624b470d860320f63d7c3c289410f061dcc48b9409257a589449b9401127e201488f93e1116e24ac83391c103ea063cb135401a0c641bc49686031c36502483d92d528021dcc3c19625126e4af47af8785128253840fa81d5031e534c8bb8f7b12965414b2d5409a0de1dec4a1878512821e0c3b99461122e4ddcb2f95731ef624fc7c6825f25c607540cd819d11ce50247e2534b8f061dcc7bd892d1c3616848494e3da20e065c96754d39c363c2c76c93a5261a171c7e08405032e066ca69539d925a4af496a8ed92bfa3dec4958f2f273a38f2b59d07b100a) (q (ReplayFast.packedGroup 6 0x24fcb69892b08ea57f4a5d91209e833dc48f389349ee35aa4ad98f7110da252443a90a91e82586c70d91d90a063f5caf68fbf27f60fac7af952c9faf56cc7b8886d129247642818fd71d7656cc7b8886d129224c47a091d91c365444a998ef70a06586c95e85cb126e07048be92d51fae24cc85495252bde24fc9f094f312564c7c9c393e31e5a0ca4a2486171f3951269758eb328923d3a7ebd5b32d523dc443a961b1c3647642818fbeaa675aa4ad98f7110ea586c8ec8e1b0a063efcad9910712623dc443689490a0654cc7eb938f127e0a4c196917aa71f56cc7eb938f1ee221b44a4910723b25494b0d8e1b0a0624c48be938725aa24cc7a0863f27c224ac79686370c7a54ac49b96cd03824f8c086919b1d164294a5c82d905aa417a7ebd5b323b2140c7b8886d1d762522a99c9311ee221b44a490a903920facaf7893f2b6624c47b8886d129207247a0865d126618fcb0d91d92a4a386c28192d527c245f48cd892b263e4e1ca998f2d0652250431b863d2a563f5a7b8c933220256ca7a0d5b312664404ad991d90a064cd4b0d8e1b10da21d44a48f411e123dc40df962c9ee35aa4ad98f712d6a21b443a850323b224ccb0d95251c365b048e58fbe9ee356ccb54886d129221d428191d9266a586c70d83eb1f7d3d06ad991d90a064cd44998e1b10ea073487851cb92924fec14992d5126224fc95594f3263d5ad6ad9850323b219c4b5a858f12615ad6b5495b321464e3c436894910ea21cc28191d90ce224cc99a961b2a4a386c1968329127e5ad42c783eb239625048f4911310561e1437791db125621947a0917d01ee3dc49c381cd21e2188c9a595eb2b6a252c74795daa39756cc436894923b2140c99a961b065a24fcb5a83eb0652428c70d91cb263207dc8c093e112554606ad9850323b219c42c7886d1292460443989332c36549470d917d01ee4e1caf583452bb2415c7578eb32b663c24436894910ea586c70d91d90a06589495e9683126e3cbc25096a121764904acf9058a633073449951cb90ea472c499561bab66476470d85032c364c644368f13129224cc9f89335255e44b4196893f0e6a472e0e690f0a25b428c89652afab66476428193f10ce24abc2c78930a55f56cc8ec850326324fc499a886d12924ddc8c096c107d64aba9f8d3f1263221b44a490a92c364ddc31b89372396428c896952b2d9944b649885270b1e44b29f8d5b3263221b44a4850323b23aec957d5b326323c4c70d89430e62487c9575319ab664404499561bab6624cc88095b32c364c644a491d90a064fc499a867126ee386c8548f1321e21cc439a8943127e0fac909858f126143c6b549501119e4fa2b0dd5b30a0647649f88933039a4cd298cd31912654fc649993f12c3624fa796d6a92b663f040328f2cac3756cc98c89490a06586caf6893121e2070431b8936a1e356cc880874312864c644a491d90a0654ac75d90f0ac3756cc88090a9263225249bb90bf2a594fc6ad9892b263225249bb91d92a4a140c88090a90c6e24dc9f895ed037e54b29f8c93103825b4a9c7d5b3126607649c793f112920f64b0d894aa7e34c6449953f3ab665aa449994e50a061d143a0873712863ea49f993f11f822504975825f29a251429c7d38f129224cc98cd5b310da44029c7d5b30a064e3c49895ed03b224ca9c7c9332b664764a92850303b24cd4af6938f03824c6449b538f8c7e386c8ec8637271e39e4b6380ef01f2168ca614e79ab6618dc49b952b1c36476428193e325aa39e4b3583552a6939e69bb83a3249e0cb473c53e3abfa4aac770892aa71f56ccb54952b0c7e386c8ec85031d160d0c9c78f4f1d5e4f8ca9a92eb03ba3f0498688dd25ad4f8e70d93e31e1e563aa9ad6a90c7e24cc31b863d2a563fb430a893723063c748ad83432a693c3eb6381291fd95496ad9941304064302791d6a9228a3c8ca928f0f25ad4ab69bb90a920ce227c92752efad522bdaad9d6a9125d3ae68148f57173a49b46038c03250249dc7d391e3251649949ac8bfd25064a5475c53cf8bd624daa5dd4bb22894f5e48393d6a7eb5aa4497910127e95aa649996a903ae24e2749d2d31fe7123c7f9565d8bfe4b3a920d06706d64c6aa70c86d126a538449c81d31265501e0e98938a9c35384497878510da24d4434886b13f642a44969407248224cc49a90d529c24764497965d0f0a501c4958e93279e56cc7e492ef255a2bdca529363204630dc4158bf5204e580c0ee81d32bfe48f46eb901d23b641946368e672b0e4d9ca0c894b1d962ea495d95770c3a47d4ab28937181e2ddc5c88fb316ce4d5c5bf926f173a2e6493295c7180a389c60090f517fa43cc93b921124ea3e9c948908b1cde32f471790b924f233ac7e596baab6720ac49787852652580c49953cf926a073c4994e93a9c224bc3c2882b126a1cdc4978fd31ef6453480e56bb9752163c5bb936320462d9c5bf8b991c4e2ff490892911cde24cc07a941321aa2b3c8f38eb71b8a41dcae090172406483493392932ba65aec749931f27b656749e796869d27428cb4392ab25723a4caa795b2ad771bc4b5d55b39ace56cc6d49010ac07580c8ed81d30c3e4d9aae3cba924d94fae6d48f492aea4facae35101923e140c8ec91012c6e43048c489372c921dcc3c1958b037e589aa22d177288a45128e6cfc100ca) (ReplayFast.packedGroup 6 0x3b2cb45940f23fe33cc7d59299202635acac08d6924124cb467091cf289e43ec7f58e2b20a93b0ead992ef07d60724b1081752b1e4bb45678c6f186e17ac60794a526c6408c9f38fb316ce17fc5bb8b7f173e59f4ae38c0721ea49dc7d385b717e630048799275211638bc85481d910da5534661902726ae49949ad85ad2c0a24fc6e3887310ea375c87886310c5e55447438ec3099632dc75b9191199e5704a0c8ceb17fa48449488e6f1966332c673903f253e3d3486e929d0652598c6d482f52a9e480c6b396432022405cb4591ff1f5656c47cf929324ce2ea4906529f92963c84483841908464a7cb068f00ab1f4bbcad990a907d60764436954d1986588463785eb181e30dc2db8bf3204e4d5c93294a526c6408c9f38fb316ce17fc5bb8b7f173e59f4ae38c0721ea49dc7d3935b180243cc93a908b2c0a24fc6e388751bae072490a81e521e2252c78587352aa2241c9df8cb7199e2ea4ac79663287e2e647138bfd24224a4473795f3ac86359cb36877b2be5563eac781a922063c82b02d2ef2b6642a41f581d910da5534661893f1b8e21cc43a94a526c6408c61b8dd702ea072483d85050a0658146b38c6f25da2fcc90a90272ba24f9ca0492a51f662d9c4a589071ee6303c9ab92652d9a48b431794852576133490f85ff277e55445678b7726b22ea45bf91911eae2e7cae38e27180a30045fe90f521e6484493b927525223e9c8458e6f2172590ca1f56cda5de56cc2818c6f2c0a2fcc8138c3703b221d443983eb039241ec0ba92ed2ba250244a589071ee6303c9ab9265254a503c67993e7242a14146b390a910da5534661893f1b8e472c6eb85a10b3e4efc9eb91112b1e5b3488b919d06520a3c793943f159e571490f8f7b27464e4c7a88f311e72415c4169575289633745d4935925d649f40998b76a90b56cc4a58907254a4854318862f1dee3ba4a42921f22223c9c88b4f73ab664a9490a85990bd642044458631093a17947b99116aba356cc1f581c920f605d428192ed242a5814854886d2a9a24fc43a89370b32447c2f596c7245a57448d29509210247aca90855720ce565cac78f9b06524724a149540a39756cc85483eb03b205d40e489410f0a20ac8e5832d127e1bbc0e98935269621b443a8873129654a42cc911f0bd658fc83d850328124bb490a95d12a1218c477891051e7e467ab1fd6a92b6621d499484d32a763dc2a94d5b312960fac0ec8175039224dca94929d1e82476c8ba88c505b644928e5c1d902ea07248e581d31269472ead9882b0f0a0fac9a5958f2d8221b443a894b26ee472c7a68936a39756cc83385990bd6472c83d963f25da48540d5922d2a25559ead9907b2acd453e8a7892c9ee317acb124ed5ab6624b42ff84251da94ece83d962522fa3f9c77089369e433c849fc93b325a53c869fc8f2126554e6e2f585ff273555ce9bb9573249d54eea9d95b2a48f491cad9509ba1ba426c4a154199752389a8ecc3eb273e25229d6d3ad20f13d06ad98f4123b2140ca0c89331ee2074c49a4f41926656cc7a089491ee224d449890d523b2140c07a952503a6458c49b93db29c225048a6874b127e5394a2093f3273a48628a6d5b325de24c47a089490a063dc449a914d27b65384679886b03a631b40e78c3722c6303c5fa8ba916ee24dc9f390291eae301487a92771f4e52949b1902316ce2dfc5cf95c7180243cc93a908b1c5e409c9ab9265197a49e47e58e6123b24cd431e894b21ba375c567952501ea371486a92bd1e123a1c83b8eb7232257047138bfd24224a4473790b919d640c4ace893f198655446598ccb19ce4dcc9499267241a480c5c88b8f02c25032aced5b3257a24c47a089490a063dc449a93db29c225048ec952501ea4354ace931f2432428ca825373ab664a648098ecb202e252c49f8cc32aa23e7c9b9932d241235b49af925f0ef63992a06d5b3257a24c47a089490a063dc449a93db29c2250443490a923b2074c99a952501ea503449f93c9125657642bc857f28164f1cad6540dad5256cc8ec85032b3a503295ed5b32d5224c47a089490a063dc449a93db29c2250443588692152074c8b18937039e476499a952501ea435495e90c129ca5674a20940da4325032860d5b30a0647647b889351262435407a81cf229a3d044a481d322c624dc9ed886b257a53844a08869266a18ec31f90c12a4a24fc9e4892b100a1654820901d2bb23a2482b501dab6624c47a089490a063dc449a914d27b653844a0886b03a6458c49b91d9218203d486a882d2882407486c92ab2d0d4af6ad996a9243e42a449a92bd0ee6230c994943921c14af6ad996a9243e55dc7bd92bd2a023b64467862a9d1356ccb54893f12922014495886b243e53844a090a9126a03d47448221276a3f24abb8f7b257a3e8c78b95011f524fbc76c88cf11b244e431588651d823bec9ec4fc9ab665aa4744892b00ca24dc49a90d50ee64074461932910aa3f24ab6968f28724aac9e293d8a7b74404ad94e619ee224d40e995b31e8225244a187451ee224d48a691d92a4a24c407a90d50a0643048b189371cc24c7c9ed959d2bca46e4a91893e9cc35aa4ad989430ef6140c7e98f4112921d14730958d23b2428c89e931b10d63cec42a88e29e8324ccb5495b31e82250c3bd91d92a4a3dc449a893121aa140c07a95832202))))) (q (q (q (ReplayFast.packedGroup 6 0x3faca4c930d25a252fca3087850f061dcc9cd8b7727c6250467992bb1fe64eccb319487070e2dfc8c88eb71e6e45c4a8c8b9d1c964b8cae395c122b64bfc6028c0128323f0420090f521e62ff45d492eb201649dc93a92110482482c8578fa721164a4466d92891c5e33a482d8cb923815876ad9892d2c0a4dc44a594332a9624dc1b581e502ea0fac0e493f5126a441c07c961d25a2597416d83871ece429499b81271c8550cead981d92c0a24b40ba81c907d6252c9b8893703ca0dac49a943328c21e0c3b98e55214a449499b88c5282a4de488380f925a2460c7b35379ab660764413882d2c0a57dc4a081cd125a4dc449b836b03ca05d41f581c927ea034449a93792d660a3c14982ef2d2224fc2ff93d127660ca497293231d2e045c08992c522ca396ca2b56b3ab660764b0295f7128224b49b8893526ba0fac0ba81c925c6097c49f93b32266180cb599090a6f356ccb54907b26e224dc49a817526ee597c7bd921f0b42456c31590911f8244cc9bc4e55ad5256cc0ec81c902ea58140e6892d28661dcc3c194612bee0fac4a59371126e07941b593f501a2036c83d82db05c20b0415c961d1caa4164a0a882d1ffe3f04afe915b2cbe487a7ffc93723fa4b2c9758fff1c2e0eac8b590c521f63fac7158e4b1ff557f6ad995f7128224dcafe892c9cab56cc0ec83eb2c0a24b40ba81c927ea0b6cb0e82b905c21dcc3c194612bee25049b8893706d6079483d89351caa3e1cb1a929d1d0244cc49f8325264a4ecc1a28ead069650d49628e5d1ce6045ca6c90faa76741ec49681c91c8e4ecc7f9960aa86b25041a29434a76741ec49b892d0392391c9d98ff30bfe3a4e9f192d2a64b5aa449a91712a763e342d091d322b6463496884b31f8239cc73a92ff23fa10047be892b002e4c9272ad5b32d5207641f59605125a05d40e493f505b658743b9878328c257dc83d9371126e39547498fc12cae597c842561dab664dc449b89350392441c968961d1ece04a47404e93ab660b040ec96052bee25044969371126e0dac0f2817503924fd406880db20f63954afed65700b224ac8b595fd1d2643ea72ad5b3105a0b040ba892d039258149fa82e126e224dc1b581e501a2036c49a92cb25d6385c72a916b285a3d9c87d94bf1bfe3f92a19d6a92b6657dc4a0894b26e224dc1b581e507d64fd406d907b2932237ca1993292476188c416912520b24b44a5f909105b60b5c170910724b244cc96591fd25d64e4482f8e471c2e37fca16535dab660fac0ec817503921dec48e943303a650ec9b8894b126e4fd41729124a70f4c849c3810d26b958160e6892d2c0a074c49a5605a1520fac43688752a9a24fcb02958f126e17acb6195b32d5248fc24e9500ab1f4bbcad9960521520fac0ec886d2a9a330c49f8dc710ea563c63791cb294a4d8c8118c3702ea07249f38fb316ce58847618acf2d8640fca038bf3204e4e947858f090e6a5544743849d29ce45dca79917d27c2303c5bb93e3263e24ac9ab8b7f2322545c0329265173e571ca0c951926b2301c6008bfd21ea43cc908927724ea4a447d3908b1cde42e4745894b120e57ca745ce8b07d60dacb3e929ca74b5aa4ad981d92b1e5814b1090a907d621b4aa6893f1d865b0ca038bf3198621d463791cb1bae05d40e49501243e3ea49d287850ef61dcc46788d311b248fc7e08d6725763dec7f98c0f0b425b1c77b862b1dd22ea4b1d8f4d253a436c19493fb05de04bc82f563bad522b3c439894b2c764444a69855d237540fe43a921529f643c2761d6212c0a42a41f5886d2a9a24fc43a958f02ea0724976921521e253ecb61558f923e3d02b3ed5b305de0b6c17490a5117a503c82f562190da42a41f5817503925884b3e88c5254a22f4976894b224a0b6c94e567dad5256cc977962118de30dc2f58c0f294a4d8c81193e71f662d9c2ff8b7716fe2e7cb3e95c7180e43d493b8fa70b6e2fcc60090f324ea422c71790a907d60764436954d1986409c9ab926526b616b40e4937f2c0a24fc6e3887310ea472c6eb81752b1e4bb45678ec3207e540490f8fa90f0a1dec3b988d311b2456c3158cf31ace4aec7bd8ec11df246447c68ba928322ff490892911cde42e467590312c763d3494e91cf21460ca46d4828f2a9e40e4808969b202e46ec4328ecb1d9a193c8f8563bab664bbc6798c37294a4d8c81193e71f662d9c5bb8b7f173e59f4ae38c0721ea49dc7d38c0121e649d48458e2f1d6e57048c8941917fa48449488e6f217233ac8188f8d204e4d5c932935b1f9642a4436937f1b8e21d44a5963b2cc650fc9018e5f1f5e523490690551ef2521c7709267043e4b1c949801f2ba6402c673955f1d4558ee4368dc710ea5b0414790552c76437ca1f503fa5de56cc1f581c92c4205d4ac792ed159e31bc61b85eb181e52949b1902327ce3ecc5b385ff16ee2dfc5cf967d2b8e301c87a92771f4e16dc5f98c0121e649d48458e2f21520764436954d1986409c9ab926526b6581449f8dc710ea472c6eb8f0b0e6a55447438cb72322333ca0c8ceb17fa48449488e6f1966332c673903f239e252c48393bf2be65b0417a8d672c8650faaf9d5b312964efc6eb95f3287d473ead990a907d621b4aa68cc31966332c67380d101b6371c4398dd703923d3486e836b253a0ca46d482f52a9e359cb219011202e) (ReplayFast.packedGroup 6 0x3fd67fa95b2a6934d24ad951e9a3d256caabbd5772b653f4eb548fd2a12b5aa484a548da5de5234ad9556fad5255baa07d40f2b653b6e76d95b2a7274e4cad95243a48656caa0dd5b325de506a8c8d5b325de4642829d6a920a541d683a95b2a84b5094ad95295a5de4a52b3fd2ef2cfd570697795c0a0434bbc8105023a5de408aac1d5832b65579eaf395b2a6e34dc4ad9500fa5de403a840d0812b6553b6a7695b2ac9b5934ad94fa9ad523ea2916d22d2b65588eb1195b2a9cf539cad95585ab0a56ca8dcd1b92b65564eac995b2a94b5294ad950fda1fa56caa80d6a92a01541ea8395b2a2035294ad9548fa91e56caa4ed49d2b65511ea2395b2aabf4bbcaaf51dba3b656ca91cd2392b65487e90f95b2a1ff43fcad95113ad52444a865d6a92195439e87395b2abef1e04ad95329ad524ca284cd0992b6551fe3c195b2a2ab1db4ad953f58ee656caa87c7852b6542c63bd95b2ada71404ad952d78a0a56ca8d3c5032b65464e4e895b2a96b11c4ad94f83890a56ca99fd6a9267d4d7627295b2ac0b134cad9566d899a56ca8add6a922b550eea1d81d3126950eea1d8e1b125950eea1d81d3126950eead981d9287659b4b0289430ef6247443a894b117a3f3c9ae96a92b66252c4a193292a023e0c26694b4a6bb56cc4a18505125959b6ad9943b2c0a250cb368505125959b6ad996a907c221d443690a9128624743bd81c927ba3e0c923966d06d65b0449b93771ee33dc4496543b83a656cc0e4817503b258144a1877b29322474a1d894b07c24d7496894bf232614144965193ab66250c3bd91932c46469c49f92d72da624aa96bd5b32d524ca426692d7080a102495393f92161464eb5491932a1e54029aed5b32d521dec8ab86232ace4ca2b02d5b303b207241f59605125a4d749fa890722aa51fc45e943b2bee239ca308941105a209c0e9893526e224dc880893f065a0a4c12f9129295e4b8c495907b285e1e8cafc924d0b3e3f3444391a32cbe3a043019398a49b24d49689091249a3a04a3e55f9926a20d4afc9110a85f56ccb54894104be4dc449b89350f0651847bd942f1f1a16847e0933121225a32880d5b32d520734496960503a64dc449b893503b24fd448388bd11ce209c41695f7128250ec3c1946128fe44041f58175039251bc976907b01b603447708f7b243e3e342d0915b0c564b44a5f90911f82441c975814b02b6056482b8151290e4c849918e0122fe4fbc9658e971f7a41549974ee1a5de56cc0e4817503b224b4b0293f5120e57dc0e6943b28c222f4473882d03a64dc449b83eb220251bc976907b01b603447708c6f186e2ea4a5293632046455441395651f663d5c5b38acf28fe1e0c95d8eb72b822e045cf95c7180e2fcc600928124ee3e9c8f1928b24ca303c8799275211632f493c8e2f126a33cc4a093b926ba359c6eb8f0b0e6a55449df917725a64fe430185ff1fe63cbc6e38b77232250645fe9211252239bc85c8cb319d640c4b42836b21b63eec08b811319865224ab48ccb19ca338494c932d202648246b58d69240a560480b968b23fe36a47d55685a34620d4b42943e9dc32504955841d084a24ac07b8f2d1dc24e1c7f291fd04b645aaa37d5b3039a24b4b0281d326e224dc49a81d927ea241c45e88e7104e50ec3c1947f22aa0fac0ba81c9242a0794a3793e9237a16842cf8f7b1f9a44443f99599110e4bf29f4d6a92b664bbc0e6892d2c0a074c9b8893703ca48545f98935159e52940ec93f5120e51fca1d87832576455445e88e7104e55945d4935d1ace44046378c371bae05d40e493e91e1653ec7909551277e5b0c955841d084a180c4958b771b8e3b84b6991912832545c6618eb9287d4fd60e993f4a83b24b42f9842528394fd6b5495b3129624b4b0283eb03b205d40e4893526e24fd449b907b01b603440f2836b2866245caa58fbb127e587472383291d2a44cc74b82ef05b60ba49f79125266e2314a4c87851daa4b1470693c12645391e97795b303b207340ba83eb125a252c0e4960527ea41ec9ee961d26e224dc1b59433122e3eec661893f1d96375c6e390172a9652949b1902327ce3ecc5b381e5181e2fcc49a90dd26ba359c8808c6f159e30dc72382db05ae0b8415c8e81064a598c6d49519173a301487a92771f4e56f475b95c117024ecc6cf905920222314a4c87850f064c947539183279a3d9c7f994bf1d253a9ead996a90f0a33cc4a08bf3204e4d5c932935b126a24b47538eb328d64bac8f991cd0bfe2dda9d9d6a92b664bbcb3181cd294a4d8c811892d2c0a4dc449b93e716ce2b3c15c817503924fd483d93dd2b7a3adcae08b81173244045f9893521ba4d746b38c6f186e4ecc7478ea51d5e50c480892eb1f824b5c8ad95371752133476a8f7b1c4e2ddcaa88eb8a7bb56ccb548f0927b94ecead996a9064a24b4b029371126e0dac0f2817503924fd483d9183290e3fac0c2918d1f224ecc784961ea7675aa4ad99605039224d44969371126e460c7b3930d02ea4fd417082d706d6079483d93b3264a1e14abf4e47ab665aa4977961d0392252c0e6892d2c0a4dc449b836b07d60764a1989171f76330c49f8ecb1bae371c80b954b294a4d8c81193e71f662d9c0f28c0f186e2fcc813935702ea4fd483d893521ba4d746b3910118de2b3c8529125266e391c8c188c51ece)) (q (ReplayFast.packedGroup 6 0x2ff490892911cde42e465c964326aa55449499425235d438e49b864921c53f3e8588fcf117a2114a478649126e479c8658f0b296d45b68b692bf26123c4c3c990caa10319248404ecfa41225241f0836b1d9d49ce48c9604a0273d04637520992723d0648f8f4112594a661a295d89cd71e8ca1253eb96ee24c49f390291eae301481390f524fe499493c90b927d63852996ccb9217233ac81890dd2ba633849968e6b19ce4a649048d691b52404c9398d6b2772406490296989c63487c88954219f5e5082b39d363204655947bf8b672aea59ca7fbc9052c0956c667395b0a8a7252ca2988bd1db73c2c76d527ba4f63e9a8dfd6811eae301487a9281181e30048df926d16ce3fda75cc9331d72245c7188938a1f3074c49c52a79ef651fc438867b254d58964968e1b23ce17ac9df96250ba221d4a8353eb927e330c9f556b1ad6224d2718c1d303b2581449a512fa25e38c487c8e29226942fe70d92d72a01479e49991e71d72076449c51e7a3ce42fc4a489172c0942fe8f390bf12865a9c96b892cad4f4f7470d892ca17f4fd449991e7217e25047828f0d2d4e4bbc8cc8939287642641f581bf126254e48858e251296078490a918727be419cb2c93ad2ce94666b538f4112595a9eb5391992d4e41ec4999539120e252ab53d1e727ba386c49651e7926624d40e9893923ce24b28d3c91725dd42667828f0920f64262b02c86d25dd442e8858938a3b724e40de817525d942fe49990bf23b624b4b0291a703b224e284cc92d1c3654028edd0bf1266077449a50bf926642fc8ed81d31269476e8ed8e1b1259476e4968f091e0a24cc8ed8f0d2132540483d96a71292230c96b89432a72503c4a556a791863c24786909910565a9a8edc8c323b542fe49c90bf126a479c49650bfac0a24e48d3892ca3b7247c8ed51a7a34e42fa8c9cb7f17022dd49f395c0a7f70f9c4a4504f85ea359a871c9370bd648b4871513d83a624caaa9c90725dd3fde5bf8b9e9c7338e44a54e25a6ee38947fb955322793dd649b85991eea413a85fce1b2225554e7fb880712913fde149893f10163fda916c59926e248b4aa94ff79fee24e4149893f217e24b471293fb232641ec9bb9631237226dc49992e1282641ac9a292ed03a64854a549223126e55042cc9371248621d4a0885d726265572911c939242a54e495294fb1296488c4839392a95338949fd907b1fee26dc49c8293127e42fc9709413125a464c49981d329524bb490a9345287658c4a63885310aa211c7e692db25de56ec7b2911726254b867fb8939126650ec149893f217e38949fd907b136e58c497092dd298f24e44c992ed298e582296ecff712664d14b188e251fee24e4499943b25ba14a492492e1052624fc49693fb232641ec9bb91b92cca252ca9c89370ba648fc78c88c1293221d40e691d0aa7324e44c99538a27b25244368917227938962ff892c9c6338c471290f8a85b50b48525279a4f24d6cb098cbaa5df24b497789331e82501a977d2ef273e24cc49a930d12724764837943b12623fd449693711c3659742ff904d232a24dca5f91d3037e509ca30950f28fe3dec7e892ed2a72527490a92a524a224fc84795be9fa324cc495894100ca50ec4988529220e24b42ff8e1b273e41ec06880db27f65114a738fd10abe156c49f832304be48741938215236247f4960882d264e431c7be8e5911ce218c7248011001a393495291092979509e986893920de24b49b88937037e24cca1d8931126a17fc70d8ff5273e47644729427227e4ca27fac933261a264c49c506f929241bc7fa8f6d11be24d497793d1125a4b3c8488eeb1eaa3dfc9d88f5ca7a3180c496506f926a1684848892c9feb4c3449c92ef126624d4a3f8f7b1fea25249cf91d920de4f44aa487f11f9a50048e34ff5929205d44988601100e5522986cf4112594ca6994862326194e7e9cf89391e8224b29cfc92d273e25244a190b11eda3fd4abd8935259e42443018f551dd6566c7bf557b83a624ca9cfc93303a64e7c49a8e1b12594e7e499943b12624e7c4a190b111ca55ec49a94bf22ae559aabdc1d31265559e4c986230b324ca449b81bf2acd4e7e4a190b111ca4e7c1f088bd12954e7e9cf8948a77f17ac9df52bba57624b2a4ec2932939550649685f32a8145968b2957b2989479e8f38f40a59f24d430192ce9fef3fdc8cc93faa94346fca505093926a386c84956a791c227ec471511fa23e24d2849c9350b32424a993c92b00ca4c9a875d02721d640dc600928124fe389c5fe92832d4d4efe70d96c2ab6340c4ad854559ab2355c15d82cb128651544a5509ba1364efc4a551e7a3ce246c4a451db9056476a7a1d10126c6408c8108b7f24222ff4a0c95c11e86572c5d48e12abb303dcaec54a1a94224daa0cd0eb283149ceae99272a35f499c8d795c1236d4bbe9fa92eea7f750049fd527399c24cb49398d6b2032404480b93532d16437477253d5926a4f54b5c4eb9923e3d0449651e7a3ce250c49689291e814bbe46188e4ace72dfcb3992eea7bf58149ef540392864b5c7859402a5df4bbc75c5263a5de498cad954bba97656caa7ad4f52b653fbe9778feeaa835504ad955a3a5de568a709d2ef1c2548fe91f95b2a37b46f4ad95195a32a56caa04d4092b655aa6b548fbea3a34744ad9545ba8b656ca70ad2ef1c29) (ReplayFast.packedGroup 6 0x252c9ff906723265a9c80c8ff72386554c8549601127e501c87c8f1325ce250c751892cac03109449653ff925a5a9c8c99019129622f4a0789412aa621d4a0f89070ac215a47fb8e1b232a109420d8ef7222224ac2d091a327fe5802a5ad1932d4e52d47bb4f13a326591c7899604a57f24dc9a291c31256590473a821f257e39b487d908b026a04c409690f725723fac7018e4f1c1650b47be51b3a7da4b4aa03d0a9280d507e8c988732aa55816b0291c4a04f409cb07d6a717e5464eb5389349fdf3fbc8c98936a54f236446b92eeaaef55dc8b892a6ac2b24c484596152c1d5a9eb538932ace7330c49f8da916ee59caa03d407125959ceb39941ea1bf40647af94072152554c4a5893321be442cb538fe8a1bf501c85490df26e2501c85490192aa6252c86f8fe9126a386ca1d894320f624cc8d391b31ebe24dc9a28fbb226624c4b2e94bf220e149c7f6914112563cb489e8e492ca639d47108ffd26d24cfa89ecc0f2032501c854943b128644f45d48acf126e479cac28f5f234e554c4a593451f762dd4b408933236644cc86f89312ab2527c5ce926d180243cca508b6716fe2e647138bfd2422598481391bf21da49ec93c89351c3652fc7f48da920f652cc6eb8ecb202e43746b38f7d214a0ae4ade941b1cde5a24a8791130c4652627f4c9351c363fa4b4c93cea1bf5a9c49954079266501c86f90191ebe493c83392132a9a24c4b5489350bfe386c917911f2bba24dcb58921521ca38e44a5918b0b62554ab58c937126a17fc70d910b20f61664b5893dd2b21577688f940721be40647af924f20ce484caa689312bba5aa449a85ff1c3648bc8f38ecf12964a9448395532436442c43a85b1233241ec45e940f235a468c4a0864d0c9e5a0c83a905304be54047d4956f0c56456c46c92e31d82218c3d285930ab63e7c4a7511fa80e437c7af924f20ce484caa689312d5224d42ff8e1b245e3bdcb2e8875223e3b3c4a58907254a442c83d85a1117a46548299644a54b4854952913527aa4f5a88fd11f126d5aa6b538932aa372e3ca8b951aa80f40648d3886d126a501c4995093922e5812909c9331286484c80c92732d4e24d2909c9432162484c39d8731217e24d4b538932a427437c9098931212617fc49a96a71265424e4a1891d212624d470d901912864b5cb545093ad4e24ca86fd01921be24d475189432366389484996051fee4fdc4984ea3926a386c9bb901924e64b5c85891b327ba3a8c484894b1d9e24dc9b888751ee13a8e70d901925de5aa443a85eb280624dc767894aa1bf5a9c499556fa5ae42c47e995772add52aeb4094ab1de5413e8278d64a89f513c86f56a9a5de21d4b5454b79262481498f51afa35e52daaacc9350a525972a38c9350bfe57748ca9470a03340644995097a556470c7678f6f127e523c20e90972ab1539e2ff94e6ab63408c94e4f9f89164512ae9cceb2ba63e7cad853ffa7fe24fa931d699268a3fb29ffd0f927fd478e8149519173a49b4603913d18024a0494690f31dce38bc85c8ceb206232e48f1928b24f23f2c6b392632ba64d546738ea31aae3564735955ea027404c9f550dfa1be4cb2a10d0df20265082b39d0132ce53d067a091daa41348247a0906aa2173d0488550eba02643aa931d01324c5501e7a09406a9eb53d490455a3a026568aa2dd45b24113ebe8098fae9c2b404c70a4f5f9ebe4822a46d013291959fe809967e9cdf404c737543fa1be50faaa6d54d2411403e809900ea9f753ec9045215a42a4822a32d46524114a969529208a53b4a74904555fa026557a80bd0df202d4a4e8099292a4a7494c904520fa41e4822909d213241145d67a09174a1d343a490450d7a1ae4822970c1e3241158c60b99208aceb036c904565981a248229efc201241154e64c99208a333073490456a783a648227f3cfe724113fa67f49208a26b07849044e2983e64822b4cc1e524114bb67a092eca40b05d4904501983b24822789c3e924114ffe8d993fea1f7470c49b93451d0204b487d5309a91e3df2ac2d58526c552dea5b924ea57f0d6c4a454b786d225228d7c2891291509690483e11291422e1928948a91f0ca44a4534586d625228e1d1c3241143e61968948a38b47149045023a41206fc4a453fba7f64822932c387129159061478948a1e321d487853eda3ce4fb2a01d40312855896b128934a7af4f5c4a550e3a1c624d2916d22d12695766aec89329e473c8c96a53bfa77e24b2b2ed65d126957deafb96409f6b386c4965261a4c2437c7da527fa02649fc932528ba0264a2c93250eda02643b49325357a0264d5c9325365a6ca408a9b1d363204549ee809927aa51b404c9465661a0265982773d0131dcd50ee48e92eea3cb4794904559190ea4694ac850e5a41248540f1922d21c94c1e7a092ad20ce42a44a4924f29c624fc983910b20f6588c904943b126238940e98934a60f482490a8949287624c4854906729c624fc92792ad260e38940e98934a60f3d0448388bd12861bd4858930721f24d144798935291e238a9d6d4531db64eb2782cf091e0a479c8408936a4eb222c8404fa7925a12349df5403a80642fa86fceb91b8d5156a2a90dea27b482489e8bf2a4ef404c9378c0521ea49dc7d39029173a49b460090f324ea422c717902726ae499493c936520462d9c5bf8b991c4e))) (q (q (ReplayFast.packedGroup 6 0x4ee680c93b92126470a9dcd01927725804849942512664fd68c991e7126e4fd4b0095390b324264a2d92ec9f2740649fa88c329314ee6b009019212650948e191932d4e406484996011bae4ee476590171f264b9487c908b291e36a449f90111b42367caa79431069a0d4c43992f125de24ac426907d216e24dc9b8892ca16f583c81396a7232642dc80593651f662d9c495901910e624fcb00894321ba359c6eb8ecb202e4d14b4c892d021a386caac8b7716fe2e7c4998ba92a724664885925b21ae3d5c9369409186e59d4b2c910126e23fb45cc92ab007230146008acf2516303c9688e2721ea43cc900928d1dce55dc93c8f07257638c467995a2a5cb464c7c989432032375c9dc8ecb202e424cb0092e5268a5a649388e811f764bbc4fb8da9202236846cf884d10920d441a7834d223a3d04499511da32638949bb90192c0249c4b4c93df2cea596417782e905b6414446288e12a1e2504499911d29de4aaca659323246a0164a209164a5cb464c49b92e520f64f7c4968e1b21be17ac49f96c3283a453c8d292ab10ea38f498f52e5a0324b94849d09323254b9649b92e52d4e4dc449652e5a3265a9cb0090a925ca24b483385eb21ca442c4994f93a32640646eb93b91d96405cb00943b10ea3e4c93896c1126e4ddc8c9892d1c364b5c7b84f93a3264064a1d887324e65804a478da91f254ee680c9553280e24fc9dc94652b0624b2a32d1932032241caa99407127e519437a90b110ea42a4a4990a3126646648f2966d20e6448c3e192d7125947968c990191fee58048f294d725da24dc17a95b0a147428cb0088cd1f9d4ee69dc920512654ee68c990192aa6501c49f941f120e4ee4b008dd7292636a480892611f56503c4a08cf3117a5594953907b26ba479497652a7a54e466449952a7ad4e464cb079019254e3fdc567892d2b0a386c4a19493117a523cb0090a9235e359ca038cc3127e21d495d8c3722023adc8108fef260e438c9f393452b625704ab98e252c823dc45bb8c0f28322ff490892911cde24cc5d4949f24065a9c813960f186e2b3c496958522023adc810901921c652aca8c8c05251643d49469279173a571c60090f31dce38bc7e593e72c0243746eb926f241a4e4c9338f8d2526513c7bc5307a32640647fb930712655596b53919320323fdcaa99407127e250ca49940f125a241c45e8cf3291e580486e8d67198621d495d941f2772238c4998ba910464664983949f2aca438ca0490cb24df464cb53960f186e49bc602910126c63ecc5ce926d18024a0494695511976334c7858b67125a2b3c871873529ce3adcb128b771fde57046079203283243cc9068bfd1dce499c9088cb7251e4a4c6678e6f2ba54b7ead88936a81f406485189072c02503c41586ef1f9f23bc4325493a326406443a90a91fee580493892e52d8224dc1e29377125a4bb470d85eb2925580680c894b2c023f3c4839193126e16644a592df0c9222f4977887510e6420493a9361235a3ca498b4fcfa33224cab00c933233258044a18fcf25ae24b2b00d1932c1e252cb0090191bae50fc4999199186e44049b193e71f662d9c5bb8b7f173e571c6008ba91eae3014940928d23ce554c43a92bb2152507c4839353202e3fdc8e2954d127e4d2c46c945321963c2c84d892d159e386c39a8eb723223dc47138c0f17fa43cc9088ee7252239bc8098d670dea1e5c3e15453a326583c9a5882d12964064b00955321523fdc8e2954d198624fc8e18dd7287e24cc8cc9307186e54e45d491e710ea4aec45e940f1282507c4838b7727ce440483d9503235a514c9958edb290220f46b38ee321362e3caec892d159e5b4c807534ba326252c80c95531fee470c4999199238a4c1ca9c941f120e22f49a5928320f646f4a81859f27114a0e8c990191296241c45e95931ace554c7fb91c3126646648e293072a72507c9419503235a3d248885283a04e464cb0790191296580448388bd2b26359caa990a91fee4714aa68cc3127e470c6eb943f12664664983910126c64f9c7d98ba91eae301461b928b16ce2ddc5bf8b9f2b8e3004940928d24f2479c43a92bb281e33cc4a0941f26a6405c4968acf1c363adc8c895c11c4e2ff49418ee71c5e3f2c7a49665222246b48d1864f0c9a19246079211252239bc85c901319d63ee46ab90310b4259b416d87a51f5e456c31596c11d923b04a47894f293e475c9d391e3291a402c20192fe9e93409cb07919322024d8c9f38fb31296580480c8dd7287e2ea47ab8c051266466461b928b16ce2ddc5bf8b9f2b8e3004940928d24f2479caa9887525762b3c8c88e2717fa4a0c7738e2f1f963adcae090a91fee4714aa68cc3127e470c9bf88bd281e33cc4a0941f1b523d247c795cb252a4a4473790b928aa33ac7dc90311f1a3e9c7bc8c0f2c825084b608e9b26115806b009199126558068c991e72c02252c80c955310ea250c48390b1280624b27e7d1932032250c858894b2aa621d44838fcf22d95806b5391932032252caa988752152241cb0093ff1fee470c8e28e252a9a4cbc9a4893f026e4eb483d892d0bfe539ca228fd31dee4a9cb6453ada32640644a588bd281e2504aa988751fee470ca8193ad265558068c9901912963fdc8e190672aa658048e28e25230d58068c990191296554c43a8907128642c4a01892ca7ff) (ReplayFast.packedGroup 6 0x498aa5ac943296a24c47da892d1fd24f9c968950f12824dc449b9019234e3c4c9079263268a4bbcaa59093255a24ac499893712624064aa9920f240a03dca5b944100ca3a44a11550fa032543ca7694990c46444a9f3d4b5126224b49b8893727ce250c78990df198624fc607901927723fa47da90dd1ace44047c98f032aa2441c4a0950f293253b48898ba90c52189c61b8b912cfd53b69b889371e2641ec7a08932a20f441ca5a892d26e224dc4989019234e4d14977954b12863c4caa9920f21264ab47f4892b29da4f7c98f8fe512663a448c18f1d253153b6a5a892d26e224dc4988fe912863c4c7a089329f27441ca5a892d26e224dc4989019234e4d147c989431e26483c84992ad1fd253b44a0912f29cd53b686f893f26e224dca8794ed1fa641ec7a08932a9cf441ca5a892d26e224dc4989019234e4d14977954b2aa6250c789920f21264ab47f48fb51256539c8c68f911cea39cc90f92b91f8201748ad94092c624afaa73c931203224b49b889372aa6469c4a18f13241e4294a738e9124ca460c83c93df1fc9539ea5b8932a96b52d449b9371125952d6a5a89431e26479cb4c8933125a437c49f94e720f63d7c8855093a12624c487e89372d3248e4a12902321fe41ec8858932a1ff43fc9238942a1ff424c498923921fa24dc71295b12152465c87f5247a12624c487e893724724d148119425203250ec8c390a91c4a491a91cd27f2471424e80c9093284a43a48f4892d2032424c8e19407127e3e0c20e893327ea48148a2907b245945169bb91a51c0245128f4d0192126470ca1290e9280e24fc8f48cc326ee42a49dc8f8322024d8c49b8c0f23ce4f9cb4c934524e24a7495d8b671de63fb4ab9908b291e413c83d9623212a437471296412cea5964679892d159e2ddc20e8eb716fe4b4cae08b9f27da045c8c195792a2e38244998ba9205243aa874d0192126509487491c31bae4404977955328763b2c4a18d67202e437471489372a965a649a2892d1fda3eec9ef893f1266459c70e8ba925e1459e20e90191fda41ec7148f831f26424c8e1916725a245c48a092d31fe651fca2c52f1a33230dc80c893f25e2424c8e1910729125afc7f28e912306527c7cd960e9c534dc449650e9a1d23fac7149507125938a67c18e2927ba43a49559407229e24fab07d60f2ce55a9eb539470a9cf539c8c95263a4c6464a872d1932d4e4392871d6a721c549fe43691929f6b3ed48c94edb9db6464a939d27323253fde7fb9192a4eb49d48c94f059e0a464a8dfd60f237d45b68b69192a10342048c95403a806464a813d02724fd49deb079276a6af409c9ab4f759eea464a85fd0bf2325426684c9192a77f4efc8c94e259c4a464a875d60f21d53d0eb078f42a1e343c48c9514fa29e464a8cad6a7232948beb53922eacff583cb3f56c1ad82464ab5fd6bf232549c69389192a5e34bc48c955e7abce464a9b8d6a726e1465e8cb9192a30f461c8c950fdad4e43f2a83d6a72a0d486e90d9192a4735a9c91c5167ad4e459a88cd119232545068a09192a1ff5a9c87f50cba196464a873d6a721cd3fae2cc91929fcf3f9c8c954898a4a464a70ec527232538062f59192a6ef21d48c9564d90e6464a77bd6a71ded386e70d91929f073e0c8c954a5ac1e2ff2736d60f180140a6b078c049d0317fc8c9566f8bd2464a968d6a725a138a687492ab20f63fb4714922c9fd35a9c7f4892c9fdb580480c9093284a470c7f650e9ac0240648499425238624dcb4c90e920f63fb68858932a1d340648499601126e4d149569425238643a4a1d89431f7624b449f8fed28fe59ba7f6d1932c1e24dc9f3901921d250ec4a190932c0250947f68e811c4a2ddc81491c3268a39b4a52936316ce2dfc5cf964d25564ddc9698acf1f76330c49690dd1ace4ab484a8cf312825a648f38c0f27724aec9f68eb70256380408995c122ea24cc5d48e1d2cb23d5ca448c0521d53fb6b5391932c1e40649569601212650948e18937268a43a4a1d89431f7624fc978955321ba375c76590171ace5a649f391e7181e59349dc908b291e04e40978b771fda3fac567902912662ea4968951b2b0a46642928b9d16ce30dc93691012ce630047a388c121e65264773947f1c2a4aec75b50e9a32640648499601126e4d14b2692ab284a470c854887524e2461c923812f26ee590487492d32a8a24b2956d1932c9a4aacb009019212650948e1892b007a24b449f9583255a24dc9a2969929ea3ecc43a9271230e04bc9bb964123653ece813960f23264ab449b93e712562b3c49691e72b0a3ecc5b396012d3240648499345181e00f449f958321ba257c8e193b92876359c97293232116523c09c812f16ee3fac5bf951b173e54645cc8c05206e43d4600927f21e649ec93c8933175246647138c3717fa440477392111c5e4a447378cb926aa4a4c933920d2406570475b95bd257657dca2a5323a326406484991c32c0245d4aa99699268a50947408e2505de0ba416d932320a242948c188c52932543c8418932a5cb481449954f5ac024ab449b96992032424ca1291c320f6442c49952ad92564aac956922d240a24ca956d1932c02406401e893f2556424ca1291c320f6453c9fa8932a45b464cb53892d0bd6580480c9093284a470c90492ed242a3fa4872922d255a46e2907d20f29e9)) (q (ReplayFast.packedGroup 5 0x46668e1892d2c0224c47408933233230dc880936316ea5a045678f0520324ddc95d8eb720423fbc5cf95c71cda252c45e9541181e43cc77395e712863c4c7fb90e3204642a49bf8ba9237e3d5c8149027251a49e4a9c8e1b245e375c6b38f911ef63e3476d8f792a063d0c83d9291222639bca2a943eaa835804498892d084a252caa09080a1c7470c49689332332252c45e893721c64dc49bb92749e0b470c4a588c71e09500e8e1894b1286242485894029f23470cb0089311f223c4caf389429f233e448e196011262252cad889431c4a202c4968e1b20323a048ca84252aa6507c49988bd120e3d7c8c390a927ae4854324864f0c9a442c49b907b2132479cb618f2329762364a2293a72d4e3f8c2c9894f23323b043155113a3865804498892d084a3a0470d91132a764b5284cd1c32c0224c4740907b1fce42647859170ab63470cb0095e71261470e8e195b1203249cca1d9425280e24fcac1892c9e173c2c78690caab63470c78995b1241f24b4af390df127d56c6ad88f13238624c480c920f24e650ec8589377123a42a4a03893f0dea24b485f874325ae3c243e191a528ca4fe416389372d324d148529253212d56c670d892ca387470c70d892ca387470cad89175296a49fc854894327ba507449892051265470e8ba94b524fe42a44a191c3126224b470d93dd283956c68ba94b512863c4cad8892d21be4f7449f9377234a24dc9708932a34b24b48d293bea5c3250ca5a90a924fe45d4ad88f1325c24bb449693dd283a24c4849892b01ee4ab498f948f21ae3cb486f893f253a4d148c182ef05d20b6c852940f23f95076789892d21be24fc712941d25bd4b86ad89175296a49fc85489431e264854b4c92e1126e3facb268e25232e493c77b90671eb244647ba855329755936ad889332d324b8449b8feb242a52d493f9175212624ac49892ad01ee4c7c86b964d21e2523ca1e95951c0224b2ad8ce1b125945d68ba89431e2624c4a5a90a924fe24cc83d8f5f1c4a56c449b966f1e26493c885906721ca24b28bad07b296a49fc85489431e26483c8ba8e252d82461cad8813720ce24dc976919721ca24b28bad07b22ea52d49bb964d12863c4c9079407198624fc84992ad277249fc85490dd1ace24ac880936316ee5a047a08937181a3dbc9769209242a516c61b893301ee52dcb0a948f2946527c5b38b9d2a322dfc81495c7173243d4736928d21e63b9c5d48c3726ae49e493b8e271c1e402ca528f7d24223e6c9488e6f2172590caba95511efe3bd4a234f6fa40a24ca7a0d07b12863c4cb4c8f41126545d64a18f13241e52d493f90a91fd624dc8ba8f6f025a) (q (ReplayFast.packedGroup 3 0x24fc78489431e26437c4964f099e124b5c4964f099e123ae4b3789372046406485491c312962444b238ff7127e58048d1906729c63c4ca01892cac03406475c91c312962444b008f1327f6564c858884522d958068e19601241e24c2784d1c32c8e3c244a58797243e55bc496566f9e12470c4a596472cde1e5c90f956f125959be8e19601126259bc784894b1222591c8d093952436439a784d6471e12455485f892ca033470c4a590192aa5591e7fb893f125a406486f964726ee4bba7fbd1c312964064aa991c3129624b480c8ff721c6408cb0089311d0224cca9c95e712863c4c21291990e6a3f9c8dc94fb25d9) (ReplayFast.packedGroup 0 0x470c4a588bd1fee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002000000000000180010000000000000010000000000002000000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000000000180010000000000000010000000000002000000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002000000000000180010000000000000010000000000002000000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 61, 112, 172, 187, 188, 241, 253] 0x2002000000000000180010000000000000010000000000002000000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
