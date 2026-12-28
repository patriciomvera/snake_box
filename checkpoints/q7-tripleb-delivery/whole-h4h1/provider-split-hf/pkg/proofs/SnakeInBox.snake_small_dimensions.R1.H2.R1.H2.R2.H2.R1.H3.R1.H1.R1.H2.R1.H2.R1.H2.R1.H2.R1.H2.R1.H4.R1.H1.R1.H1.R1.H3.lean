import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12620c09803)) (.fork (leaf 0x14224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123896)) (.fork (leaf 0x1aa334648c5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb4561234)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252)) (.fork (leaf 0x1da3946686d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe16c2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe05b924c)) (.fork (leaf 0x1ba3344e85d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc4d82302)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0xfadee25c)) (leaf 0x3ec3f87c0f71cc3585b076)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 118 [114, 102, 54] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 3 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1422741081d)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdb5af24a)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xbd5732e4)) (.fork (leaf 0x1e22c457831) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828)) (.fork (leaf 0x3e87b0f41e638869072) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1288a0)) (.fork (leaf 0x1de3ac7186b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x121812)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19224444809) (leaf 0xffdf83ee)) (leaf 0x5a034)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 57] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 117 [119, 113, 53] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x124898)) (.fork (leaf 0x1d63346588b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb8569236)) (.fork (leaf 0x1622bc568a9) (leaf 0x126645274))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa)) (.fork (leaf 0x1f63dc79873) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x10f1a5) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe37a)) (.fork (leaf 0x1e63ac738e3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc8589310)) (.fork (leaf 0x1722d454839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2022043f841) (leaf 0x12f82e)) (leaf 0x5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 121 [123, 125, 57] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 113 [115, 117, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdd5b3364)) (.fork (leaf 0x1b235464859) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc157b2f4)) (.fork (leaf 0x1e62d459893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa)) (.fork (leaf 0x1ea3945a875) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250)) (.fork (leaf 0x3e8770ec1d63886506a) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x122894)) (.fork (leaf 0x1822fc5b8af) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe3fa)) (leaf 0x79072)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 108 [106, 100, 44] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(up h 122 [114, 90, 58] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 53] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (.fork (leaf 0x1ca35462845) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb6565234)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xed5d3254)) (.fork (leaf 0x1de3ac5786f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12781e)) (.fork (leaf 0x1e63ac728e3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc6d8623e)) (.fork (leaf 0x1ee2dc53837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xfbdf03de)) (leaf 0x1f63cc758bb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 119 [117, 87, 55] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 113 [114, 117, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d88b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b1360)) (.fork (leaf 0x1b235c6a859) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xbf57723a)) (.fork (leaf 0x1762d459893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xf4de2258)) (.fork (leaf 0x1ea3cc6a875) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe6dc6250)) (.fork (leaf 0x3e8760eb1c43285506a) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xce595242)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x101dfc260)) (leaf 0x6704e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩,⟨(up h 122 [121, 106, 58] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 5 (by decide))⟩,⟨(low h 117 [118, 113, 125, 101, 85, 53] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd95ab248)) (.fork (leaf 0x1ae35469893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba56d236)) (.fork (leaf 0x1622bc56831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf0dda256)) (.fork (leaf 0x3e87a0f31c434859072) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe3dc037e)) (.fork (leaf 0x1e63ac71863) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xca58d240)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xfedf63ea)) (leaf 0x4e01c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 105 [106, 107, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩,⟨(low h 121 [122, 125, 113, 105, 89, 57] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 113 [117, 121, 49] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 4 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdf5b724c)) (.fork (leaf 0x1fa3746a8cd) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f23c)) (.fork (leaf 0x1722d452895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xf8dea25a)) (.fork (leaf 0x1ee3cc738d7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb255d2b8)) (.fork (leaf 0x1d62ec5588b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe95cb252)) (.fork (leaf 0x1fa3b4758cd) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd1d9c336)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x103e003fe)) (leaf 0x640a813024043084)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 110 [106, 102, 126] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 6 (by decide))⟩,⟨(up h 123 [121, 115, 107] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 118 [117, 126, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106605262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd4da2246)) (.fork (leaf 0x1aa33462845) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb5563234)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a8a4)) (.fork (leaf 0x1de3ac738af) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe0dba24c)) (.fork (leaf 0x1ce394718a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x11f88e)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef3dc)) (leaf 0x2023e47b8b9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 119 [117, 115, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 113 [114, 115, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xda19416825)) (.fork (leaf 0x1762744d81b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdbdb035e)) (.fork (leaf 0x1ee3646b857) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11d80a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf3de0258)) (.fork (leaf 0x1ea3cc728b5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe65c5250)) (.fork (leaf 0x1d638c5586b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcd593242)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19226444809) (leaf 0x130830)) (leaf 0x5d03a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 107 [108, 123, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩,⟨(up h 122 [121, 114, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 117 [113, 85, 53] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd85a9248)) (.fork (leaf 0x1a233448851) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xb956b236)) (.fork (leaf 0x1622bc56891) (leaf 0x13b846))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6)) (.fork (leaf 0x1ee3cc71873) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf37c)) (.fork (leaf 0x1e63ac718c3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x120890)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2022043c841) (leaf 0xfe5f525e)) (leaf 0x7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 121 [123, 113, 57] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 113 [117, 121, 97] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x20230440841)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12689c)) (.fork (leaf 0x1b23544c859) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e88c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0xf7de825a)) (.fork (leaf 0x1f23dc798b7) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb155b2b4)) (.fork (leaf 0x1d62bc5582b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce19431843) (leaf 0x129822)) (.fork (leaf 0x1da3ac728cd) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1035ff3fc)) (leaf 0x610a212422843084)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 108 [106, 76, 44] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩,⟨(up h 123 [124, 121, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 118 [117, 114, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19222424809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd65a5348)) (.fork (leaf 0x1d236464889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11b806)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x125643274))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254)) (.fork (leaf 0x1ee3d479873) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d452825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe25bd24e)) (.fork (leaf 0x1e6394718c3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc758730c)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c)) (leaf 0x3f47d0f41d83705e07c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 121 [122, 123, 57] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 113 [114, 121, 97] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 6 5 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (.fork (leaf 0x1c23646a899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc05792f0)) (.fork (leaf 0x1762d459833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258)) (.fork (leaf 0x1fa3d46a8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d62bc558a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe75c7250)) (.fork (leaf 0x3b8760eb1c43285506a) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xcf597242)) (.fork (leaf 0x17a2d45683d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1025fd3f8)) (leaf 0x72064)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 108 [106, 112, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩,⟨(up h 122 [126, 106, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,⟨(low h 117 [118, 119, 113, 101, 85, 53] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12581a)) (.fork (leaf 0x1e635469893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbc5712e0)) (.fork (leaf 0x1822c457831) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256)) (.fork (leaf 0x3e87b0f41e634859072) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1722a452889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c1380)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcb58f240)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x13224444809) (leaf 0xff5f73ec)) (leaf 0x5602c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 105 [106, 121, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩,⟨(low h 121 [122, 123, 125, 105, 89, 57] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4c821) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdfdb824c)) (.fork (leaf 0x1ba3546685d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x12e82c)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb355f2bc)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xea5cd252)) (.fork (leaf 0x1da3ac6686d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1318b2)) (leaf 0x7f0fc1f03c0700c0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 110 [106, 102, 46] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 118 [117, 102, 54] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14620c11803)) (.fork (leaf 0x16224446889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd45a1246)) (.fork (leaf 0x1ca354668c5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb4d62234)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12a824)) (.fork (leaf 0x1da3945686d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe05b9370)) (.fork (leaf 0x1d639c728e3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11f80e)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0xfb5ef25c)) (leaf 0x1101f7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 118 [114, 86, 54] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 113 [114, 115, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14227c1081f)) (.fork (leaf 0x1762744d88b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdbdb024a)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xbdd742e6)) (.fork (leaf 0x1622b448831) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12c8a8)) (.fork (leaf 0x1ea3cc728d5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250)) (.fork (leaf 0x1d638c658ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x121892)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x15226444809) (leaf 0x1005f93f0)) (leaf 0x5b036)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 4 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 19 1 (by decide))⟩,⟨(up h 122 [121, 114, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 117 [113, 101, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd7da8248)) (.fork (leaf 0x1a233464851) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb8d6a236)) (.fork (leaf 0x1822c4578ad) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826)) (.fork (leaf 0x1ee3cc718d3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf24e)) (.fork (leaf 0x1d639c71863) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x120810)) (.fork (leaf 0x1722d44c839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2022043e841) (leaf 0x12f8ae)) (leaf 0x85)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 121 [123, 113, 105] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 113 [115, 117, 49] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4d897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12681c)) (.fork (leaf 0x1f23646a899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11e80c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xf75e725a)) (.fork (leaf 0x1ea3545a875) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc838e)) (.fork (leaf 0x3e8770ec1d6388650aa) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd0d9a244)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x142854))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1035ff260)) (leaf 0x2102202402803004)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 108 [106, 124, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 3 (by decide))⟩,⟨(up h 122 [106, 90, 58] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 7 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 85] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd5da4346)) (.fork (leaf 0x1b232462889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb6d66234)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254)) (.fork (leaf 0x1ee3d4798e3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b452825) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12789e)) (.fork (leaf 0x1d6394718c3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc758723e)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xfc5f13e0)) (leaf 0x110a1f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 121 [122, 123, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 113 [114, 117, 97] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 6 5 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744d895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (.fork (leaf 0x1c23646a8c9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xbfd782ee)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf55e3258)) (.fork (leaf 0x1ea3cc5a875) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762bc558a3) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe6dc638a)) (.fork (leaf 0x3e8770ec1d63285506a) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xced96242)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x13623445883) (leaf 0x1025fd260)) (leaf 0x6a054)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 108 [106, 112, 100] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩,⟨(up h 122 [121, 90, 58] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,⟨(low h 117 [118, 119, 125, 101, 85, 53] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd9dac248)) (.fork (leaf 0x1e6354698c3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbbd702de)) (.fork (leaf 0x1622bc54831) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf15db256)) (.fork (leaf 0x3d87a0f31c434859072) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe45c124e)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcad8e240)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x140850))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xff5f725e)) (leaf 0x4f01e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 105 [106, 97, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩,⟨(low h 121 [122, 123, 113, 105, 89, 57] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 7 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdf5b736c)) (.fork (leaf 0x1ba3546689d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc357f2fc)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a)) (.fork (leaf 0x1ee3cc738b7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1d62ec5582b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe9dcc252)) (.fork (leaf 0x1da3ac668ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd259d338)) (.fork (leaf 0x17e2ec5783f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x131832)) (leaf 0x3f07c0f01c030040)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩,⟨(up h 123 [121, 115, 91] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 118 [117, 102, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd55a3246)) (.fork (leaf 0x1ca33462845) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb5d64234)) (.fork (leaf 0x17e2bc5382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xecdd2254)) (.fork (leaf 0x1de3ac7386f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4548a5) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe0dba372)) (.fork (leaf 0x1ce39471863) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc658523e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0xfbdf025c)) (leaf 0x1fa3ec758bb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 119 [117, 115, 55] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 113 [114, 115, 49] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4d893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b124a)) (.fork (leaf 0x1b235c6a899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11d88a)) (.fork (leaf 0x1762d4598a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf45e1258)) (.fork (leaf 0x1ea3cc6a8b5) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe65c5388)) (.fork (leaf 0x3e8770eb1c43285506a) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xcdd94242)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1308b0)) (leaf 0x6604c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩,⟨(up h 122 [121, 106, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 4 (by decide))⟩,⟨(low h 117 [119, 113, 125, 101, 85, 53] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd8daa248)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb9d6c236)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf05d9256)) (.fork (leaf 0x3e87b0f31c434859072) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc53827) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe3dc024e)) (.fork (leaf 0x1e63ac718a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc9d8c240)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x13866927e))) (.fork (.fork (leaf 0x20220438841) (leaf 0xfedf625e)) (leaf 0x87)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩,⟨(low h 121 [123, 125, 113, 105, 89, 57] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 113 [117, 121, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 3 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e899) (leaf 0x134838))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdedb624c)) (.fork (leaf 0x1c23746a8cd) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc2d7e23c)) (.fork (leaf 0x1e62ec59893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xf85e925a)) (.fork (leaf 0x1fe3dc798b7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d62ec558a3) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1298a2)) (.fork (leaf 0x1da3ac728ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd1d9c244)) (.fork (leaf 0x17e2ec5789f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x103e00260)) (leaf 0x2402803004003004)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 110 [112, 106, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩,⟨(up h 123 [121, 127, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 118 [117, 114, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2744a815) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x124818)) (.fork (leaf 0x1d6334658c3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb7d68236)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8)) (.fork (leaf 0x1f63dc798e3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3345688d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe2dbe24e)) (.fork (leaf 0x1e6394718a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xc7d8830e)) (.fork (leaf 0x1722dc5a839) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf23e2)) (leaf 0x2023fc7b8bf)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 121 [123, 125, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 113 [114, 121, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 7 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b324a)) (.fork (leaf 0x1f23646a8c9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a)) (.fork (leaf 0x1ea3946a8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1762bc5588b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe75c738c)) (.fork (leaf 0x3e8770ec1d63885506a) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x122814)) (.fork (leaf 0x17a2d44e83d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x102dfe260)) (leaf 0x73066)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 108 [106, 100, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(up h 122 [114, 106, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 6 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 85, 53] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12589a)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbcd722e2)) (.fork (leaf 0x1622bc48831) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf25dd256)) (.fork (leaf 0x3e87b0f41e638859072) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722c454889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x128820)) (.fork (leaf 0x1ee39c53867) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcbd9031e)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x15224444809) (leaf 0xffdf825e)) (leaf 0x5702e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 7 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 89, 57] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 115 [123, 83, 51] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 7 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdfdb836e)) (.fork (leaf 0x1ba3544e85d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12e8ac)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11a804)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xeadce252)) (.fork (leaf 0x1da394668ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (.fork (leaf 0x17e2dc5789f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16224447889) (leaf 0x105603262)) (leaf 0x11620c05803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 110 [106, 78, 46] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 118 [114, 102, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9ec2d8492f81a60f8a496c4ff10a61402495c339066e0ff2442c13b110924a61b4845f06e1249e0dc891d07d924961f488bd106600bc465492381f2062a490c27f07b9247e1f4816d0062049a48ec3b107c1246e11c883492330b9417182e907b20f74013806c922f066c0ce8832922b0c4c18a883492270c7c1f5491186620cd441a490f86ea0c3c1b4490d83520df41f3490b85160f7a484c3ed033a02640c3490781f20fa2482c3ef01ee066c0ca8429031d240e01b83e8920303dc0a9814a91ff1e0c0e3878491f30f9417588f891b31dec3be88d907520faa47ec28f08a20a3247dc2eb05ad23e61f28261043e0bdc46a48f78bd6180247ac07f07b5212e3b6884b0edd23ce386814f0e1d23c604083da91df0f6c20c807a91db10fc0ab48538096214c1ed48eb8de21bf2424c72f10921cc2474c78711d12136426879091d321343c748e782de0fa2472c0f1060e0fb2471c26907920dba470c2a70481237e149828e91bb0db4238836a91b71d340cf874e91b31dec0dd877c909b1e2c426878c91af0adc15a883091ab0b6423382de91a70f8c16684650595207e40f88231069234618183a306b9233e1f283c904d20b72466c1910876064a465c3e9119210e409448c982560fa2463c03f04220faa462c83b055e090c12048c387e20abc1d38398918308bc1ec48bf810a021c41948bd825e04c441948bb8f561eea41ec83d0d0d22e641e8684916f20f434148b5907a1a0242bc8570b5922ce42b85aa9163215c2d448af90ae169a456c8570b49218e431859e9157218c2ce48a990c6166a453c8630b312296431859690ab21542c048a390aa15fa450c8550af9227e42a857a913b21542bc489b90ea15c244cc8610a31225e4308516912b218428a489390c2144a448c86b09ed219e43384e6911f219c272483f907e136242ec83f09ad21be264886f10ba12ea446c86f096d222e1e9824e911303bc18483ec910f0f6c024816d00f1221609f882e91070fa40d6888181f2049a43fc291048e0a0a43ec6950d2e03ec1f4483d8cfa20f433f487b8b06092c2c24879817a0f7a43bc35506ae20c2409c4ef09e2216610783e090a7085c02683e290ab15d441d857690c7164c2ca885f90be095c12c83e301560fba42fc3df014e02a41f1825b07dd216e2c184270b09215e2d088430b45219611283e490e715842af8533084214d2408c54900ea152a43ac8750ab615242a5886910ea21b4430855b1022142428c852b10ea2184435855b102215742a085430a6614d4293851710e6141a434c51d083e147a408c54b0a9213fc20d850090eb21d440888610a3621b4286886909fa219c276886510ae216c42f886310aa214c3dc87b708f9214e429848a90ab215424c486390c6128a42fc85f0961216e42d84c090af215c268486590ca137a408c86110da21ac433883f0a5e14c428e851f0a32142428584ff0a0213e427384d91022217442c84b9097612d42548813094d204626484c3098a01dc408487590c221b443585450a8e14cc29a88710a561464285887389ee13bc20b84f090e314d4299851d083a147a437c86f094a20dc253486f90b212a2408c23507b5218628788410a2121b6435886909f521ae435886d10c2217442c84cb099a131425c84bb096a12a440884a690db20fc26d486b90ce13a2434c869107e219426e486990ce13aa41fc4d3107e1352433c4e11072138a432c85710c2133a42bc85b10ae12fa42dc85f10b612ba42fc86310be1282431c86310ca1edc3da847a90cb214c244486390aa125a430c85710ba12f242bc85b10ae12b242dc85f10b6127a42fc85f10c21ed43d9847890c3214c243485f90aa125242ec85710b212aa42bc85b10ae127242dc85b10ba1ecc3d8847690bb214c242485b90aa124a42cc8570936216442d87af0f5a11ca42dc8530901216642a848e90af215c42c87b10f5e11d242cc8530905215e248885587aa1232429c3d108fd2146004844d0015213e004844b0015213600484490015212e00484470015212600484430015211e004843500152116002840d000d210e002840b000d21060028409000d20fe0028407000d20f60008405000520ee0008403000520e60008401000520de00083ff000520d61eb83d307f120ce1ea83d107ed20c61e983d707e920be1e883d507e520b61e7800a90570f140054829861a001a413c30b000d209612f8006904709740034821843a001a40fc21b000d207610c80069037080c00348198402001a40bc1ff000d20560f68002902707ac001481183d2000a407c00703ce0012406c00703ca0012405c00703c60012404c00703c20012403c00703be0012402c00703ba0012401c00303b60002400c00303b200023ffc00903ae002a3fec00903aa002a3fdc00903a6002a3fcc00903a2002a3fbc1cf00111fd60e480088fe706dc00447f1820a00123f7c10300091fb608080048fd703fc00247e981fa00123f3c0b300091f9605880048fc702bc00247e1815a00123efc09500011f7602c80048fb7015c00247d980aa00123ebc05300091f5602880048fa7013c00247d1807a00123e7c03b00091f36002801d000d1f2e002801b000d1f260028019000d1f1e0028017000d1f160028015000d1f0e0028013000d1f06000801100051efe000800f00051ef6000800d0005) (ReplayFast.packedGroup 6 0x277e3a5875293bb1d243a949db8e7a1d0a424c71d10912766385871693af1c2438b49d58e161c524e9c7090e29274637886fe939f1b5c37349cd8db21ba24e5c9270d8d20f632a883c9393195c41e49c78c6a191a49cc6330c8d223631a86489147182c30f4937926e17e2450c9370bed22562a788ac915722ac44a85249157148429d48bb8f2622ea459c7930f2d217642e85e0907f21742ef493790ba24dc2f148af915e171a42ec85d107e22cc45588a11146163a42ec8af0b95223e45785c891771e5445d484d8f12213246cc77911b1253e3bb894e90971d6c42548138eb2212a473c75711cd21263928848926b1c8c49a49278d26249a458c691116124fe347893e908f1a34423483d8cc620f245cc661117122de32f88b6916b197445a489f8c4a229e30888a98bfe21f62f4889d8baa229649885c0915b15944964931912224c445688a50b0e158c44e4931926216ca448c54d1267148429b4893896a224a428c4b3112522ee45d885112661e82428c8510f5122ee45d889112661e7a448c8510f4d212e425876b11221d8a425c84b0ee5239e473876911221d82473c84b0ee1212642488e70e5921264248734926b24d4473872a926b21243994927924e24d443e869e926b24d43554927924e1ada458c8b1115221f434e48a9926a1aa2458c9270d6924fe49f88b110fa1a6a458c9350d4d24fe49386b2908f211c49f887d0d3124fe49a86a4908f249c358483d907a211c49f866e908f211c33d48b9917222c449f866c9163211c33c48b7916e22c449f866a9163211c33b48b5916a22c449f86689163211c33a48af915e22c4450858b115122be49885b6925b24b445788a7113e1622496c9310b69224e449892d1026223c42e888d1271271612683e0938707dc4a683d8938305fc1f78179068e0fb24dfc72102ba1c7a438c3a507da0eac1d388710311241e1c283ef0712241c0ca487f90fe0f724dec3e10582114c15f48ef91de23d246ac8d507c926ee0c583ee93730af41f049b7851e0f7a4dac28507b926ce03783d8936308b41ec49af85b60f924d6c2d707c926ae19083ea93530c8c1f549a783060fb24d2c06b07b1268e03683d8934301c41ec499f82360f9a4cec837003d266e08c83e693332114083499783120fb24cac18707d9264e0c283ec932306341f7498f832a0fba4c6c19307dd262e0c883ee931302fc1ef498781720f724c2c0bb07b9260e06b83e2930303541f1497f82420f9a4bec11d07cd25ee14083dc92f30a0c1ee497784fa0f72427c84f079925d609683e892e7049c1f4497187360fc24b7c39f07e125b61cb83f092d70b741f2496985760f824b3c35b07d925961d083f092c30e741f8496387320fc241cc839040921a616f83e492770b641f2486785aa0f924a6c02b00520f9c0fd83dc914322844a685690ad615842af887310ce25342b488730abe15842b5823b0a96153c29c893b0a3a219428f486787b202342a4854f0a7224ec28e80630a3d25364a688670a96152443488670a92258c4a68961127614ec2908893125a204c447885d1272223425984130969258e4338549129a0f6429a853912c224ea434c5330a7221a449d49618a3a018428f495f87ca0b5c22e82da92bb043c08b882e92b70fbc0e083ef014a248a4acc06700ca20ba460c3d905ca083446049578bca0a642f348d191a20fb24aac07d07b5254e1c2895186de11ac1b349399272131a433c8670aa5236646c8780929f23643bf494d90ce1552409c81309e524b64968502925f0f8c02480e1125d252e3b28767129606cc1f7494b8eca0e1c3b349498db604cc36e49478c6e0b3c31c49458e1a0ca43874943853e032c41a8941908a20ca49fc667112e199249ec6430c8a18dc31c862b0866188a437c2f705a9226e07c819490230f9c0918411023d21c607583ea90c30f841f8839d058a0af2436c0a301420f8c17983de90d70fa4084816b124921d61f680e70336061a44bc3e5112e039417d83de912f0bf41ed489984ee09e44184855831e0fba491c1b11245218e139826d1061215e1f082c108b60af242dc6db026e1b7249bc93710b6215c43188a30b22215444c889710ea21ac43688610ae2157c2b9851d10e2204428f851d0ac2157c27784f100d208ac1ec481189ee142c408851f0a3a15842af84ff0a0201cc11983da9023146428385170a5a15044088556912f225c293889b10e614f244cc89b10e622642a0855910ea15ca42dc9310b7524de2e785cd126e16f442d85be926f228c2c688ab116620fe49885b89147228c41f88670ab224dc44c8542907f15bc43385530a92152c2b685610846157a433c9370a7e14f4438893b912a148a49bc895112e14a244ac895126e24ec433883f127221ba49dc81309e924de496850492730fa449c893707b613140fe84c292730f7c2628039098524de26189030989211e33888470ce524d635088450d45249e1f486ad022a1aba473c72711ce1ca2448c891124e0fb43af83810eb922461f38891124e0fb43ae83830ebd22461ee875d03561d7a493c75d121a1d7a46cc8d90efa24743bd48d987da23643be89270ef5236646c83f092671e6c427879c90a31e8c42887a49133225c2968899125a21b42844897912e24cc4098890926724b4283481389de0f842788813118e0f62498c5af07ca)) (q (ReplayFast.packedGroup 6 0xf82510c3ef144206b43f2898e944328841f747d98fb2260a53fc04111e1245636d89150db929f61f481b1006a25ca53dca5f03420dba53cc1b107d1243648681ab07da0ddc1ee4a7787ca0f24528485d8cb6297432c48899112217453a85da90bb21742f94a758bca179c2e984310ba129ce0a086ea94bf297c1f44a7187c20aac1d3820d138a0b944b44a6f847a08fc41a4a6d84e229424cec0b7133929ae15683e094d3089c114883094cf028c42a4a6587de248c0d880f9124f11144c8493f8b7e22a41ee85ef0be228442e8889e92070f7c431890a9093212448183da8f830e8c4b2488d85ea219a4e3c9c7111a18dc31c862f0c4610cc31047bf8f7e1f04442496587e2258c2328964916f22dc49f483f907e17ca444c85d0be922c64588889124e1b22531c8b10d89298645886c294bf297c1f78385036a0f7a52fc1b307d1297652e83e105de03741ec4a5d87ba0bb41f0494d87ca0bdc4a6499d80ba267252dc38507de0fa407c81b3137527b6154820913d926a64d483ea92fb25f41f348a9911e22a24aac3db0082255252cc3a712c1295e155896294ab0e8c1f849358e3624d2461c3f106ae230a409c31707e1281650283f0938700c447a484f875a213a432c06310ca0f6250cca1913852296452881311ee28442e84849909207f41ef48f187b6255420a88f0942b0a5450a4a018f961f242b0855f1402023c1ec89eb07b5294e17a83da94a30f94433845512d5247648e83e0949f0fbc0ce809f131926864d083d8949b04541f44a4b8fda20ca524c62b0c7d22761ec8535113924f6322893d0c4218aa4d9c637136618e24e2c9c504960f7251bca370e81216601788ee918f231c42c4a47906622fc01788f4948b0f9415582e312bd290e1f282f313c9271604d89c507d9290613883de92db0eec4b64a3f87b602140218954947b17942f380c9019620ca48dc237123528ee42f825510a928e6044808b07f5212601c83e8913b22ac4568a1f0a91229e4218834929b087c4344893912617441ec894d0a6a229c1ef88f7144a2272457c8930ba60f7c1ee85bf142222bc2ed85ee94332864424488f9126223a45ac889116924fe444893e9163222445849cb9112272a41fc893107d24c644988ae93f327e4449893090bb224c42e49db93f2224c453487d93f2224c43e864c9027224c4fc889c914b224c4fc88a4915b224c4fc88ac9157224c4fc88aa91472284451494b9296204a425c94b1095239e4a588e69387270c4ed4935943224d251bc9c30e7528d6110822310ed28ce1f288e105ee09c4418822710cd21be43783e4946324f4306861693670b4c16888349343268420789b2935326ac23489a8945f0c6c18e8830945b0f6c02f8954918f231c1f04a2b85660f8a4f5c5610476157a4c0c3e3038202944c049bf93f2224c45288f7113a255c2e948e58d960fa437186e5126f252436786b90d7d289e36f86e112921ae44f04a29909a253c4748a2890a3042c0ad844102ad228644988a110a2174443d8a27126d214641f893690f728442de49c38e6e25fc39c48938b06224c2c18585138621ec1f049c381360f72449c3ed138a16124a5c94b07d127e64fc8893138621424fcc3dd13f2224c4a683d903f221424fcc3e710a200b4449488991120fac4fc88e507cd2866390871f143226fc4f583e6943328641ec4a298f3222ea513c8af10b91fde1f789bb10aa1fdc4fe4a2592ae16fa511c3ef01f228860d689ba9247248c1f74a1f8ac202342af499d806200844ce4a1d8702286e48683ec904725a441189b8943328641a0816307cd286619f83ea942f04d4419487f87ba0a44123887f089e26d250ac291106924b62f280c70bcd23361f7809d033a2332439c9570ba6227a455c8ab10e624b24a6c851129a224a509c6bf0d9d28462f280c30bcd25ee38681550e1d281e50381bf140926361f7885508722632490c92112f5283e2f2829f0bcd28360e181bd1409282e307861692231c34488870e903b208440e89a89413044c086882e91cb1a24472868a940f0ee40e283ee93d71c7c4f5872091131a24444868a93fb06644fe4a0592c211c44b84a03917e020a500c5610abe0244049883293ff1c1438849f98d1227e434547f38fe60fea40dc977103625e2490c459124127f60cb83fa93f7185c3154839841220e248ec3b3123a0faa4fcc88901da0faa4fbc26704ca20c24fac17702ea20ba4bfc35907e206041a983ee92fb25f421b897e938327040b8817b07da0e944b1485990b20f624f9c897135d27c61f380eb034e267a48ec91d03760fb24c2c3dd004a03044c249ef87e20e8c1a4896293db089c41c49eb82ca0cf41f549e9869a0d3c418488991120c141f349e78e221c4c47987030de61bda4f2c3e504c20b8c4b549e387de070405189ba93c31af436648478d7a1b4245ac8b5108d236631d864c9267184c31348918c2618b244ec89d0c0124c649885dc9153170c2ee48a79262175a44fc5c30bad21f643e889f0c7921f643e88a70c5121f643e88a90c2921f644e887d0c052276452889d0bd9229649888a50bb124c645689310b89250e14d80c9128523861f2826f05ee08a416a483b84d60d1441d8253048a238244ac3cb078522ae4558894925b22ac2a7892d1122159a456c8ab115a24cc2a8484b90962362409c81311b1) (ReplayFast.packedGroup 6 0xb8c45d4909839a0f241f8496192c211bc4b14a2d87b602144aa48bb935a115c4b548b98c7e22e24d7c8ab115a152c4d7853490d3087c43449a3804e056c4d149fd82b227f247fc8ff117523a602188f4916b22d41f24a8d84162a3241aca630da520964128834942f0f6c02d8a16941f283c4744a6f8ac229bc2af48b5915622b42a58535129b0b944a64a739156227a458c6e313892696013815b1349285e02388f494931c1c3884a29855628d45144a6d854a29b2507c62307c6283c5248a1695432a842f247e58bca1f942f349c9939222c241ec83d1161272e4e489ca916720f44e548ff91fe22ca4dec9bd14e51fc64de86fa938b26f437c483f907e2712444c889138922e632988b8923b17c448e4a7b83860fbc1df81c707c51efe3df83ee94d329a41f2486f90de0f92434c86907c926be4d783e4943b287453d47dd8fba1fc243ec87d116928e61ed8a39145921661ed808710b121a6152886891ef23dc448487d8c1a21f2464c8c9121206c41f449099192242407c83e8921316fc3068a5f11920f944848969027a0fc41f0881514f2110409c813f027623042a588ab127e247430b83db00be0f7c13882ab074e28141ab835106aa28341e4877507ba265438c864b07b6287c2a583df04e20aac1d38a0d0792251c179886714a2224c42e862100920b240a5890b136e20c44248817041223bc45389a8932b0f8c1f483db0092017c1f6835706a225fc1d38a5f035e293c4ca83db1546240452349959352231c104820d13d621dc1b58837143a20bc04b8995033622fc47889a101be1fca453c085010e229a42ec9311112271430d893d0ca222e4448863f0c9e217453188a3138e272445887450eaa24cc46c88b50d82239436a89bd139a29cc4ec8a27134d23061ef835706aa0f8415583c9146522be457891c936324fc48e49b98dc2269a4b4c90907ca0f841ec820d05ca0cec09e83f1102a0e9c1558a3512d226e44d888c103de0c044898876935f087c17a89ae92130f9448483c9027a0fc2484c3e707ca23241f0813d07e2205448483e707ba0d241f681a707b2056c013899b07d1246648c896a92130fc41f08815069225fc1ee83ed034e242415583a7140a0d441aa8a0d118608341728a3514e2215c4b4882310ea222c4158251112a2a141708861105a0f02542c3dd04e22a1444c83df130a20e44198853058e20644f98980955325fc0b988149207044c44249938fba052a524c8f7108a292451e49d987da1cfc46d89d8932f0fb44cb84251325223644c82a514d329a444649ed842627b2434c2e5135e1184434481587e20f2452b4831906220544814a53874e0fc2464c8c907de0d441f283c907c204f452b48c9827a0fc2507c6230c7e285c50789b292b318dc31c89b301b603644a04a0f941e23da508c5bf07ba0f7c2e98a1115351efe0e083e9149e0f6c024816903820fa407c87bf110a25640188113119223ba489c33b040e04e44894aa7954e017c5294aa790ca219a53cc3c914be0d244a8827114f11f863f0898c90c721dc4318950954b194445c49af854a0b944d74a7994f20f7a4cfc5ef1239266e4cd899e8f830fc41a487c09547010c0aa814a9543250c2f34a9f8dbe269a54ec3f1074e0ac44b1499b824a266a54dc89f11ed2666097899895330acc53b4a9791ee186254ac8f712652a4e386870f12f6229e19a88a68fa31b7c4d386f6919323243e8814a908317942f38a3d10821f92425c3e514db0bcc53649d98e021bec4ec49dd8c9e21724f3c8f70c3218aa4ecc70513b2279c50c893513ba28dc3a3875111ce212a437ca6910dd2a4610a89ec90df0bdc437846312752a3e4a486b8951b0c9c4d44a5787e20e9c52b4a4b8c6e206431c47f382b2057c3f948a58ba20f7c4ed88a494530f941e4895e8feb0f941e4886e909b25ec41989d18e1a054c38748a591ee28945414a278d960fa436086cf144d1f9614d829f106923a631b863e929f253c4744a8395061f9445248938fca2a0c44949bf95061f944df4a7394e62742475ca7311d527e63f289f893b71f944ed487d8fca2a0c43e48ab8fca22aa47bca8311ed228654188a10c12187a47fc8ff109923a647f88e8934f29cc37649c59506181a48eca830c0926f653986ee90af215c4de491b843e246c11849bd937226f448e89c48fe726543f989a70fea2652425c8ff109628a23f3c3f1074a295a3f8c7f10fce20ca3e8c7db0fa2292a545c8bd12f92a260fa8834950f0f9c0d3899a945706f40e08a2b07e123fe47f8a8707de1e0c1df878491ff23fc1f14a878f06070c3c248a39506181c451493d8c6224f240fc85f03860d7c4c648e386f6238a40cc2cf01b60f8a460c2b9118226c440c881e950b09d405a83de950717ec53585fc94630f8c311862f14612a0651b874692a709c44a9498391b222d244ec63701b218e2524c0db0c1a18e430b8a48915b1f94456889c8fcb1474432851e94d729ac1f2490d94c21b4a4f5c30f062220c2456c8ad115627ac2a548a782a60cc4453495f87ca0b944af48b790ba18fc327485d90ba22da45ac85d116922e642e88b8939321744e4483d90ba20f2453c8a71065287650e890d07cd239636a88e49417190c49e8947141525e62f282a30bcd285e320860d1265216e36d86dd10b6285a4dac9b5089e25e24e2c9a7138a))) (q (q (ReplayFast.packedGroup 6 0x59c1f7811103821f1c1ef87d502e2288c42f82f712160d841e48a1107c204f40a08a5692db2a5c51288a8942304e41f54979827a0fc44bc83ef06a204e41f5814107ca20541f0497987ca06c407c813907d604f41f88141006a05b44bc8a1112da0fc41e48349125e06f45158a5512e124be3e089ef14d624ba4b6c3ed12da2334508897902720fac09e83f1028200d44b6897f06a228d45158922946b04f41f883c9036225fc1a88a3512b60f8c54c88fb131123364bf835107b223344c58a6500be066c0a48a0292db20541f0498993120f72508c979027a0fc41e4813907d6050407083e3142225b41f68a6514f629641f04979827e00d44bc48ad915a267c48e8a75113d26264c483de93bb18341f088b713ba251c3118a9494870a94521497d804625f253ec99f10f622aa499ca9510f624ca49fc3e9021224fa449c3ef035a224a439c8ab10e6152a4aec3e912ba29f24d5c3eb075e26aa489c035121527de1ee837f13ed233e4d78a3093ef07c44fb48b581ce26623e3c7c707dd24c61388866915722ac4cf891d14ea29ca44ec8f9027a0fc24e6c9a70bb6247455185bf14e51fce2a587f30a6927e64d389f8938b1b944e247f18dca1fc24dec6e51379298e53189cc907b298c36a4a6194c22732472ca610da9277632089dc907f20fc30d4969907e1872450c83f11412226444861a935f222430e4891911222824dfc9bf112124ce4df8932915326fc30c48ad915a22a2447c8ad111d22ae45588a892f310a41f488810142282254cc27115311f9e3f383f092db25b41f8490192020f924fbc3dd05c627da47cc3e511f225e42e9883f135e25a4472861d0c9620f4552860d141526be45589010a9523e64bc83e5079223e23f3c3c90fcd23e62e9883f115e2394325883d154a23e44d7889c92f325e435d83e50c960aac498826105c622d44478889119e0f94155893104c2244c4a683db00be29144848850948b244c1f2893104c20aac4a683db116a223c444864b13ca290c5228a270446088441e8aa511f22a8c1438877118a291c0e58a2f02720faa467c901119e0bcc513883d154a23e44ca8aa311b20a2429a8a2911c5244e1f282ab1262098445a888f1112192c29a891307ca26c41f289091262098417182f711aa21424d8c9b107b5244e45d8a4311b2289c4ca8912948f017c2208a469363017c4848850926316fc498888907ca0aac3258271116a26c4472861d107a2a943068a0a922720f455288f98c3a28c24bcc9790b7e24c44448a270c9622ca4bcc979111220fc44785d3115622b42a5853511f204f41f849a79156223a44ec61d0c3224f24bcc64b144e22ca3e3c0a514c927664ec864291070f8c31089471105292e52587c712f22272408c0e71021289e45089c70c1a186a4ecc6230c5d2396450861d138d25b61e4835112d923661ed854b143e27e2451c3e50fe70bd443449b5936a0f7254cc2f31531291e0ad810b02ad240613483c91175278609e83f092e329ec0de8970937326e436589e090ab0fbc04f819d10a921e61f8831714b126264c48878951f1b2c1f489cd139e2a3c530488187d2059c44047eb829a1fac46483ea95470f7c2e88957150522964528932914f09c41c2837290bb0fbc07a819b112527364e686cb0da5227e456889e941f283c4ee4a838bb6267a4a9c3c906a2254a4fec15f13f928e606f8a38910718bc32149218bca179c14e82a107f924fe0b3893e942304e409e814107d60fc41e487c093670f241f8494187d21b2c42d89ce913b22744a089b293e30f9c0b0802713e1250e2f385e50c6e18e452582d3128523ee1f2826911f527de12489f6935f26bc508488785ee225c179888707c52a261ee8a8907ba098c50a892092ef21dc1f84a7d87d205b407c8a7c932f0fb44198917132d27de1ee89f712ed28be1f88a2f14ad278e1f780f913c529465288882914b22b445249bf937e2a0c1ee4a6f81f225ca405c80d1016287c53783da907f20fc2f28889126216fc2de842f0bcd202640388089237246c1ed493f927e0fa245dc8bb07c9268e4d183d8929b25341f24a8d951a0faa514ca2907c929b653683e492df0fc44b7846d12c524ee49d83e4933b045c4ce4a9186322a424cac99512d11f1e3e387c314792a6e3e687c9147925ce0e0814a91bb0dec13188dc92530d2449447cf92ea1f3c4b947e786921f9a452c8a5153525864b083f091270fbc4c7842b1315265e074899694a304441f44a9995320f92434c86907c924ee49d846310cd2626216898892d325a44d849e993d20fc2441c3e902ce220a50dc383143524a61ba892892bf0f9410f895e932b267c4ab89b0953717441ef83dd0b7a255c54d4a0587de28144194a2187de03e45104a7987ca0aac4f2491b81c229fa474c3db010a23a24b4c88f07be174c2ed89689417185c518863114151f564248882934b26943ea89a290ff0f74130887e901320240f9891a925b0f6c2a58a1f13b528f62f285e7147a0f744ab83df125a29e24b6c3f1056625b246ac86511a9281648b80f5131d24fe097893e93a723ac4e9493f81e625d2439c93110e6267c456893f0bb523461f6837f0492234249fc5d311f214d2460c3f105560e9c4b04a79818a20ca52cc3f1055629624b4c87310f6267a439c8a9133e21cc48e4a7f87b6021453f48bb8556) (ReplayFast.packedGroup 6 0xbcc54c8a43154e25ac1ee8a5d004e069c4f889a507d629645548a7b0fc127061f383e902120f9409e83f102821f9c1f683c905560fbc4bc83df04e227040d389f110220fac40a887911862aa41aa8a7b10de293c1ed88bf123127064e083e907ca04f41f881410fce0fb44be83e702121c6439f83c907de227435d89790ba20f7c32583dd0b7a255c4808a43135a21cc1ed854b0c4627dc48b8a31143e2a9453088e5102a21e45548945145229ec29a8a05149e21f421c87d5108e039c4cc8a4902861bca472c3e512f2192c09e83f107ba24042a583c907be290c4fb86bb0ba216f44ab887314622a9447283e7113a29844e0871907de05043f383ed11b61cfc3a283e912920fac37a88f30d96284a4e0c3e907ca04f41f881410fce0fb44be83e707920aac1f7897907be09c44e088710f9226b41ee89f107d62054461835510de22ec1ed487187de06b4502891710e2281a45dc085123126b61f283c905560fa44bc83df04e20b8c4d683e512f20f7c53c88bb13fd1f463e8880d137124d649a89431421274e4e9894a93ff225c53f491987b60f9c1f2815b02d6017c5458919112e28b2508ca130e022842539c5d1101e22cc4e78a729163274c45889fe934b0f9c4d28a8b87ce056c013810915151f861f78099033a1f844c349ff943227fc51e4a119422201c3e14a73939a29cc3808a31154a243445888eb1272286451ec935150124e638089ff127225ec4e88703147a221a540c3ef0e8a236c54048f3916223ca405c3250e0123de47b88b69497293440849f78c460f8c2e883dd0b7a27dc5398a4a91ef23dc40589be8f871c0437983eb13fe24e43e18a92908321041ed4a118de6284450986f307d627fc49c8805122123ce47987d113e928165278a0494930fbc46d8745142221a450c8a81126a29243e881c1149e216a4fac9f5146d22a655185d107be276c454480b90162a82454c8a9144a279a44dc3ef035a226a420c8e9108228fa46fc3df05e2237a4fbc9cd0ba20f7c1ee85bd12ae29cc4f348f1926a292447889f693d727ac453488f911e22824a7c83f114125a64b488a0911f223c4b449dd94fa25a247bc8f713b9252e4ff8a37943224d454048fd91fa0f7a54eca9d07e1221e44387d095032a0451b894a91cf248419987e49297252c473894e950704f454148f391e627524ecc8ab13b1249e1c2892707dd223e447887b154529f64e689a714f9239e3a888e6907b1b0441e494b8eaa252a4dec9bd13ad23ae47589d693ab26f44ea4a97952e24f2453c343114d24ce49988a49007200c400496d92da276c4564a8387b22a0c1f883e107ca0f244fc83f105560e9c514814112c52a7618e8a9c915722ac55149f982720faa406c80d10f92a0e1f283df12f20f824a1c70111e627fa453c375114d22a6454862a910f221c50949839306250c43e48ad8c56283a47fc27906220da24fac8f3149122061f481b10066044c44049bb916e24da3e1c7030f861f42493ca5f124e296a4c8c991088a26ea48fca5f120e247c4fa4a6782ee299a420c8971225203648a880d10812a8e4478aa2946325a4518494f929e23fa43dc87b1159239e3aa88e690b30f6c02f885890e30694438487b90f62a0a402c703100a1f42455c8ab10f627e251bca3713bd27de383871293af1c144eb49398e0a1c4a448c8911271271e44889c6914322844e3494b8eea252a4a7c775129d1f6617b87d88fe71fcc1f2495f92be0f924e2c9c507d5200640089f6915f22bc1f24a4394860f9254cca9907c926fe45489be926f24dc1f448a9915a22a2427c3c705ce0de442749f993f2267a434c8eb13a922be2df88af115622b417988690a951fce53987f3113d21a64348534936b26d440d8824911b22341f5480985ca083419d8808901f22844e3860d107d257e4af88ae921f0d2c487497992f204f41f8497982720f241f589ed12f20fa41f582ab0f8e0fb41e4888d827a05044f749ed827a0504460497992f204e41f5497987c625e41e483a713da22344b2497987d225e41ed488d87920d5c1aa888c92cb04f40a0896493db0c744f649158f9a1f2c42d4805900a201c48a480d901a203c48a47c38f861f1442d49f187ce009c0b080eb13e210f454349d993b218aa4e2c209063226a24dcc9b90ded29f62ed8a7c8fe30aac1f848878c46221a4ecc8a910f62a5a4bec3e7021204c44be495992b2276254fca9f0fe126b643289ac926f20d449b4a4b916e292c4ee4a118d7e2842443ca97110d23de54b88f68f8f0fbc0e087c693cb24041f84a11907a2842520ca5f035a29024afc95f05ee14d44f285bf115925b62e883df139a276c4b64937916224dc4e248878c562772478c9450e021c0a520c1b114820d9a441c8830c1e282a472c6bf11c9244e42489128fb3225c17987d911e121fe1ee82e310fd211e3608846922b24541f3894907d1216e42d83e88fab0f9c41988bd12f927860ce89e0954722b455185be92fb056c4be49e1813e26424e6c5d1139928464e286cb0d9d21661ed816b10b120461f3812f1021224e088816707de03e40b888931422245c0d687ce94230fbc0e087c707be28444f087d5027a0fc24f0c9e107de0f6c1f281c10f8e0f7c5088167035a05c44f1888500ce00c444388e907b229dc15583e093870f6c03389c2942309c41f247d587ca)) (q (ReplayFast.packedGroup 6 0x21940b3897907be295c535895307de03e44d988ff07da1fe45418a6f028205443ed87d7102a230c55488dd145228cc3df89a107b625543fd87df02be1fda506c7f914a6295c535895307de05040de8a0d07e1295e4d987f914ae29ec1f0814114b1295e52b88d707c1295e1f48a570e32292c46e8a8311fe0fb449486cb12a626cc39f8a0112f61fe41f18623008a1f1c1f0813907be174440789cd116628a4432864b14661bcc1388a310a6a1f6455283db0a9625b453c896b151e021449b85bf14ba268c43486b91432284c54087d111e1235e51189b30ff2050452c4a5793661fe41f0814114ad24a63f883e091ff23fc4e083e091ff0dd409e89b3147223fc494830f11ae2232494c9b3125222ec1ef4a918ff2204c4d989790fe2295c54883df11c225da4a9c95307be25e41f049ef8ff2235c4f74953827a0f944a989c107c123e61ef897907c122ce32588b311f21ae2407c9790ba2203a404c3e510122702468c3eb14a60f943f883dd05c625e41ef826113820fb44688803060605041bf824913d208244d582c3105220844da496d8c9625e42e8896d07bd227e1f289790ba20f7c541889f125a16fc130886e948725e452183de939b0f943f88979139a257c4f2854a90cb0f943f8897907be09c4541886500be1fd41ed47e78fce0f923fcc13907d51fee3fd87f90ffd213e19c884e92bf25e44af4a41835a2902544ca89138123464e088d107e127664ec88a8938b27144e04a7994f20fc2546ca8d138128a651483f090ff21fc4e048039006270247cca8311f20fc24e0c9c11505287650e83f090c7218c1f84a2394460fc24f7c9ef07e1254e4a983f0925324a41f847f58fea0fc246ec35507e128e61a483f08ffb0e941f84a4b86ae0fc250ec141027a0d4440a83e094832a0c52f8a41143a254452548d791ae0fc23ffc7ff0ffa28e2455c3db0a96287c455486390c60c4446e47e58fca239c197892091cf1f9447348299052209c4b3481187de06c442e4a1b94360dec40883e6917725e41f0481182122042511c13907d6288c45d8965074e0f82511c3c907c9247e1f480f9123d22ee1dd83ef077a0fa407c86cb11761c04541874508ca29ec4bf838f14460d241ab835507da1cfc46d83e50c961c6449183df0ba228cc42582f304e20f6c2a58535143e29f44ed89dd111e24c44218a9b10aa067454b8621131a207c4838aa511521f8c4db890b13922a3c31b8817116e04e41f586f31222264a498ca7b077611941de897f071e288c1ab835506920fb449183df109614d45198a8307b60f9413882f31262219438c83e902ce192c39f8a99117622fc52d83bb15062a64511835708ca0d541c78a7b077a25fc1a483ed12460f7c51983db117e0fbc1f480f9027e17444258535111e152c4ee8a1f14fa24c4432871902ce192c46d873f07261b2c45d87010e8a28240518621110622a455289c9151e04e4379886b11ea00bc419884d0fa6274a504c3df14661c641f487010f7e282409c83eb0de6270a52dc98d14b61f741ed82c9122623ba3eec1390de62a0c1ed88bf0ba2223c2a589dd14fa287c1f4816707de236c07c86cb0e021d14310888311522a944e48a8f10d6052c47a802f109a1f744e9c9d30c6e26ea435c1390de61b2c1f78043028e216c435870d0d7226f24e1ca8307b622fc1f481670d960fbc4428031138623a40a3885b124a1c3435c87c092470fa41f78923110202844424993926e274a3e9c7d31325288e1f4897f077629ec511885f14422a641c78a8307de11941ab835506c20d9453483db117e05b44338865108220cc0178a5090cf0fa41ed816d07ca0eec54183ef08ca24c443383df10da00d450b895c95330eec5418a99126a24142e883df122a1f2c1c9838f12fe0eec1f783bd07d203e436588bb1506119453d87cd1136263c4948a5f06ae0d541f688dd07ba16fc3f588b50d720f84306894714da1fcc457894f107e192c5198535141622cc552854b11ee273c54f4a9995320f82498c3e505e624c23e6c3bb07de066c1a483ec926b24d448283df077a274448a88450f961f341c58393071e25fc1dd83ef07d203e436588bb0e020edc1da8a7b02ce29343f688bd0fde1fa409c814b0d72226c4c6898f14760fac379885301a2297c464836311be1c643e082ff11fa234c14b892b14292936526890507be25fc1dd83ef07d203e453d89751196297c424834906c60fb40cd8a3b12160bcc1f2492b925620723e0c7c10e7e0fb431085d10a96269c4e689dd1122220c4e589cf116224343258aa4926b0eec5418a9907c124164bf83bb14f624141a483ec937b24344584a9f8e321cfc1f6890d0e022a7a446c13911192a7e5098a9f137a286449a8a8093df0f244f748919122271c4a3860f111124c61f283c912611f96195832d0fc922ee1c8838d072a25924bcc97907c9257e4e6895f0a9527061f28a99027a0fc41e48141118204e41f54a9987d20f944bc83df04e20f9c1f7813d07e20aac1e481410fce0fb454c83e5027a0fc40a087e707da0f2415583ef07d225e41ef827101f204e40e083eb102a230c554835510aa21bc1ed89c111762a2a4e0c3e512f20f7c09e83f1079209c40a089c102720fac461881506aa21bc2a587e707da1bcc1f488930e321cfc1f389490d76192c1ee85bd14861b2c5394a9987c6) (q (ReplayFast.packedGroup 5 0x23b452588dd10de0f82493c95114be249c3e780a312052a464768a9107c127b61f283e113da04e41f549ed954627b24bcc97907c123b61f08a8311da23044a983db10760fbc0be813911a22674442483b92f20f7c47683ed10762704460897f02720fac4d98a9d13d523b64a988c10346254c460817115060f6c0b5805f12a6044447683eb143a0fba460caa311820f843f88953027223440a08a8307b626741f687fd12c20fbc0d688a313c62212460caa311460f844a9813907d60504460889292a7254c09c86f292a71fe44a987e707da0fbc0a0893b15520f8249dc8a312a61f9c1f683ef12760704527493b82720f8409f8a83114624ec4a98a0d0ff21f9c1f68859106620441ef82f905e6217452f85d107de23e45518a41108a216c48b873f028228a429a89c114a629644278a7b131a028c43f8a8311461c64455854b134e233c3258aa50ff2294c4d789c71166270431188dd13a20f6c50f896d14c626a42df88630d961efc41a8809138926a632587f914a627044e889a90e321fe440587e5116221f441e49a9935208244bb8837027620ba43fc3dd10fe286c5448a8d0f7d24ee54188a30e32254c1f78a0d10b21fe43f383ed122e1cfc1ed814111f22a8c2a589a7145214d445589af138e287c1f0860d12f227044598a53102a24ec52c8a0b027a230a505caa914160f7c2e8864b11ba29ec511881f113e29e45528a4f140a188c4ec893307ba16fc419885b14be283c4c189d11062298c41e820912b2228c5418859028a265a4acc6f31352202640588b08fcf05043f383e094530f843fc897907be05045144a419146290442e4a29902a04f451449e191460fbc0e080f913c1228e1f083e507c6288c3fc8aa3028229624d9c13d13652a4609e8a9093df04f44f74a1d827a28723f3c13d0fcd22ce09e88b2954704f44d94a4b827a292a46ec13d11b9234609e88d090c704f44314a23827a288a458c13d11612a7609e8a9c94f304f453c4a59827a2962460c13d1181258609e8960902b04f440a4977827a25da529c13d14a528e609e8a388ffb04f43fe47f1827a1fc2505c9790ba21fe45058a7d1546152c29a88a3101225624b6c62312d923e613888f8932326441f74a0d827a28344f28a4307b60fa44d983dd14ae2a0c1f18a7f112e246c1ef8a7907c1290e50689b307ba290c1f04a5780be2a0a4f2c13d141a0f744f283e0941b04f41f08a0d12f20f7c3fc8a531382295c53583e912a60fbc4d988ff07da2a0c0b388d710ca0f8c022813914de204c4b78a9110f22aa451483db145a1fec1928085019e038c4d4898d118e27f44d04a6f87d2283446b83e3008a) (ReplayFast.packedGroup 3 0xfa445183ed14720f943fc8141102a0f82451c3e5114627b4449897907be23b41388aa31382283452f89511496237443783e0941b228c38c89c113da0fbc0e080f911262834541891714ce1b2c5488701154625e41ef82710ff2059c2e889e113222814426813910b620cc4bf86f3127e254444286b90f7a20dc089891f12ea15243f68a7d12e625a406680d1028218dc3118a31102a272c307894113f622e448688b10e7e243c4f749c193820f82533c8a314ce0fba541ca83114625f44f68893154625e41ef827107de03e40e08167124e25e455183df04e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004004000000000000000000000000000088800000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004004000000000000000000000000000088800000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004004000000000000000000000000000088800000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 83, 87, 91, 206, 218, 235] 0x80004004000000000000000000000000000088800000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
