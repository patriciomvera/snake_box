import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2644a893) (leaf 0x138840))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xc758730c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x6a0940a805)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12c828)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12689c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x119802)) (.fork (leaf 0x1e2304588ad) (leaf 0x2b3))) (.fork (.fork (leaf 0x114a27) (leaf 0x106e0640a)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd3da0246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce38c33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0xfbdf025c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4708c1)) (.fork (leaf 0x1c62ac538a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1298a2)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xbb56f238)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3285509a11822c4100a) (leaf 0x110619268)) (leaf 0x1fa3c47686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(conC h 9 (by decide)),(prev h 24 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(inc h 21 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 3 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xce595242)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c628c31823)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0xf75e73cc)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844f899) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe2dbe24e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb5d642c6)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1338b6)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x110a1f)) (.fork (leaf 0x17626c4988b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1015fb260)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf3)) (.fork (leaf 0x15a2a452825) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x108a0f) (leaf 0xee5d5254)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x11318d) (leaf 0x115623444)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 20 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 23 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225442815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e2a453827) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf4de23c2)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe05b924c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb355f2bc)) (leaf 0x1131b1)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x10960b264)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd65a5246)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15a29446885)) (.fork (leaf 0x1da2b45582d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfddf425e)) (leaf 0x1c237450861)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x5d03a)) (.fork (leaf 0x15229451885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x11361f43c)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 19 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 25 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 2 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(prev h 28 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x126645488))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd1d9c244)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf95eb3d4)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023f47c8f1)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xe5dc4386)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb85692d0)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x15226444809) (leaf 0x10de14266)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x17a2844e895) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xdbdb035e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4688c9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15687c))) (.fork (.fork (leaf 0x14621c42883) (leaf 0x104e02262)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ca2b452885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xf05d93b0)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc3d8023c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x13783e)) (leaf 0x400788ee1d83a068070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 20 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 15 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 2 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 24 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1141f5)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34466))) (.fork (.fork (leaf 0x10714b) (leaf 0x120890)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xda1341680d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xf3de03be)) (leaf 0x3b03e0700d91ac35064058)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdf5b724c)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xb155b2b4)) (.fork (leaf 0x1e22c454891) (leaf 0x2bb))) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1328b4)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b22844c889) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd4da2342)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1021fc3e87b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c)) (leaf 0x10d1df)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x54028)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xbc571238)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13583a)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 19 3 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 3 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x112a23)) (.fork (leaf 0x16e2644b817) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x122894)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1021e420839)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0xf85e93d0)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219431825) (leaf 0x128820)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11b886)) (leaf 0x1171b3)) (.fork (.fork (leaf 0x13222442809) (leaf 0x10ce12266)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1422744d895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xdadae24a)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622bc5588f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x20220430841) (leaf 0x1035ff260)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2a452885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12b826)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc1d7c23c)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x11762726c)) (leaf 0x400788ee1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 20 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 2 1 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 12 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13225c49887) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14a864))) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x12d82a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12781e)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb4561234)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x10a60d418)) (leaf 0x1e23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd7da8248)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1822f45089d)) (.fork (leaf 0x1da2b45282d) (leaf 0x152874))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x64048)) (.fork (leaf 0x16a29451885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xed5d3254)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xbed7623a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x114621440)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13225c4a889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd2d9e244)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1021e430859)) (.fork (leaf 0x1762b45582b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10817b) (leaf 0xfadee25c)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023e4788e1)) (.fork (leaf 0x1c629c528a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe75c738c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xba56d2d8)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x134838)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xdcdb2362)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc788ef)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1578fe))) (.fork (.fork (leaf 0x12621441803) (leaf 0x105e04406)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x9211404805)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf15db3b4)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x11ae2e26e)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 21 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 2 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13a2644a885) (leaf 0x11d633270))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc8589310)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11e22c0780b)) (.fork (leaf 0x15229c51887) (leaf 0x1488e0))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0xf35df258)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xdedb624c)) (leaf 0x38c3986b0ce19031c61086))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb0559232)) (.fork (leaf 0x1e2304588a9) (leaf 0x2b7))) (.fork (.fork (leaf 0x18a29442883) (leaf 0x10760740c)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b22844c895) (leaf 0x12964b494))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd45a1340)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1021f43c875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0xfc5f125c)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x4c018)) (.fork (leaf 0x1c629c51883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xe95cb252)) (leaf 0x3a0380688ce19832048050))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x11161b268)) (leaf 0x1e23b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 13 3 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 66 [65, 82, 98] (by decide)),(prev h 24 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 21 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 3 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(inc h 27 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1101f7)) (.fork (leaf 0x1ae2644b887) (leaf 0x124641274))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xcf597242)) (leaf 0x3783f05e8ba1682b04e03c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de83ce)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xe3dc024e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb6d662ca)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x15226444885) (leaf 0x10c611266)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12581a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878))) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1025fd260)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x7e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xeedd6254)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x11e22c4380f) (leaf 0x11662526c)) (leaf 0x1e23a4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 20 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 1 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 26 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 23 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 17 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 67, 7] (by decide)),(inc h 29 2 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xcbd90240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13a2540e815)) (.fork (leaf 0x15229c43827) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1021e434839) (leaf 0xf5de4258)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1be2844f88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe0dba24c)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x11a884)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x109e0c416)) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x124818)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1422744c895)) (.fork (leaf 0x1da2f4568a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0xfedf625e)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x43)) (.fork (leaf 0x15a29451885) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xecdd2254)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x113e2043e)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(prev h 25 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x1f23dc748d9)) (.fork (leaf 0x115197) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd259d244)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a2ac5182b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x10117b) (leaf 0x12e8ac)) (leaf 0x10f1dd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023f4788c1)) (.fork (leaf 0x1101a1) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb956b2d4)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x10e615266)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fa3b46e8bd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xdc5b1360)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023e4788e9)) (.fork (leaf 0x1de2fc5788f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x12622c42883) (leaf 0x105603404)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1201c02803)) (.fork (leaf 0x1ca2d452885) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xf0dda3b2)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xc458123c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x119e2c26e)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 60 0 0 (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 2 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 26 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 126 [118, 110, 94] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(prev h 24 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 2 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a2644a885) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16e2a453887) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xf45e13c0)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb255d2b8)) (.fork (leaf 0x1e230458891) (leaf 0x2bf))) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x108e0a264)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd5da4246)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x15229444885)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x12f82e)) (leaf 0x1c237c50861)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xeb5cf252)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x112e1e26a)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 19 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 25 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 6 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 2 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1161f7)) (.fork (leaf 0x16e27c4b817) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd0d9a244)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xa213424845)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14c868))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0xf8dea3d2)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe55c3250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb7d68236)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x15226448889) (leaf 0x10d613266)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x17a2844e89b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdb5af35c)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x102181) (leaf 0x131832)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xefdd8256)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1a22444788d) (leaf 0x11862926c)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 20 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 26 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(bitC h 63 0 0 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 72 [71, 70, 104] (by decide)),(inc h 29 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c49817) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcd593242)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1422741081d)) (.fork (leaf 0x1622a4538a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xf6de625a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe1dbc24e)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb4d622c2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x10ae0e41a)) (leaf 0x1f23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9350)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1622b4548a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x130830)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x78070)) (.fork (leaf 0x15a2a452885) (leaf 0x1458da))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xeddd4254)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xbfd7823a)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x3183305609c1202344500c) (leaf 0x114e22442)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 20 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 14 2 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 11 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f23a46c879)) (.fork (leaf 0x1422644b889) (leaf 0x128649490))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x123816)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1021fc3085f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021f43d875) (leaf 0xfb5ef25c)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023e478881)) (.fork (leaf 0x1c62cc528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xe7dc838e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11c888)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10f617268)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x17a2744a81d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xdd5b3364)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x158900))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x106605408)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a05406805)) (.fork (leaf 0x1131a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ee1e43b857) (leaf 0xf1ddc3b6)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc6585308)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x11be3026e)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 2 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 12 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(prev h 24 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 123] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12c8a8)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xde5b524c)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x119882)) (.fork (leaf 0x1e22c456831) (leaf 0x2b5))) (.fork (.fork (leaf 0x116a2b) (leaf 0x107607262)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1d638c35863)) (.fork (leaf 0x1762ac5182b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0xfbdf03de)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x42004)) (.fork (leaf 0x1c62cc538a3) (leaf 0x143856))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xe8dca252)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xbb56f2dc)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x110e1a268)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(conC h 10 (by decide)),(inc h 24 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 21 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 3 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(inc h 27 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x16e2644b887) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xced96242)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14b866))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0xf7de825a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1422744c891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xe35bf24e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb65652c8)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x15226444887) (leaf 0x10be10266)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x17626c4981b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xd9dac248)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x101dfc260)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7c078)) (.fork (leaf 0x16a2a452885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xee5d53a8)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x13e2444780f) (leaf 0x13683c)) (leaf 0x1e23b4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 20 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 26 2 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 7] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a624c29813)) (.fork (leaf 0x1ce2a453887) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xf55e3258)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x17e2844f88f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe05b9370)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11a804)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x109e0c264)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd65a5348)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x19a31446885)) (.fork (leaf 0x1da2c4568a5) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0xfe5f525e)) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x60040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xec5d1254)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d80a)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x113e2026a)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 19 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 25 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 28 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x114197) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c336)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac5188b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12e82c)) (leaf 0x3b83806e8da1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x10e1a1) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe65c5250)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xb8d6a2d2)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10de14426)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xdc5b124a)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10e21441803) (leaf 0x105603262)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15a29442825) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0xf0dda256)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x1378be)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 2 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1181f5)) (.fork (leaf 0x13a2644a815) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc958b240)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x12223c0880f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021e43b839) (leaf 0xf45e1258)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdf5b736c)) (leaf 0x1b234464849))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e22c454831) (leaf 0x2bd))) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x108609264)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xd55a3344)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x13225444885)) (.fork (leaf 0x10d1ab) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x5602c)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xeadce252)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xbc5712e0)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1358ba)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 7 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 25 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 10 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1141f7)) (.fork (leaf 0x1ae2644b817) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd0599244)) (leaf 0x1171bd))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1021fc2083f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xf8dea25a)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822844c891) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1288a0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb7567236)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x10ce12422)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744d88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdb5af24a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3004004087e0f81e038040) (leaf 0x103e00260)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2b452885) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12b8a6)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xc257d23c)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0x1422444788d) (leaf 0x117e2826c)) (leaf 0x400788ee1d834058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 9 2 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 20 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 26 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 64 [63, 62, 60, 56, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 72 [71, 70, 80] (by decide)),(inc h 29 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xccd92242)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc21741081d)) (.fork (leaf 0x1131a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d8aa)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12789e)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb45612c0)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x10ae0e264)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd85a9248)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3745e89d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1005f925e)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x6604c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xed5d33a4)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xbf57723a)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 2 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 22 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 17 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b22644b895) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd2d9e33a)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1021f43085d)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10a17b) (leaf 0xfadee3da)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e4788c1)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11c808)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1348b8)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xdd5b324a)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1822c4568a9) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x14621441803) (leaf 0x106605262)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11221404805)) (.fork (leaf 0x10e1a5) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xf1ddc256)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc5d84306)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x11b62f26e)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 60 0 4 (by decide)),(prev h 21 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 12 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 6 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 30 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x16a2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x120810)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c51827) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xf3de0258)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10915f) (leaf 0xdedb636a)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822c454831) (leaf 0x2b9))) (.fork (.fork (leaf 0x14a25442805) (leaf 0x132834)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b22644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1021fc3c877)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0xfc5f13e0)) (leaf 0x3bc3806f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xe9dcc252)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xbbd702de)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x19a23445885) (leaf 0x111e1c268)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 13 3 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 66 [74, 82, 2] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 21 6 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 70 [69, 66, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1111f7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x122814)) (leaf 0x3783005e8ba1682b04e03c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0xf85e925a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xe45c124e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11b806)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x19226444885) (leaf 0x10c611420)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12589a)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021e430841) (leaf 0x102dfe260)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x7f07e)) (.fork (leaf 0x16a2a452825) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x13e23c4380f) (leaf 0x116e2626c)) (leaf 0x400788ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(prev h 26 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 23 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [67, 79, 7] (by decide)),(inc h 29 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x121812)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1ce2a453827) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xf5de43c6)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x17e27c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xe0dba372)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb3d60234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x10a60d264)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd75a7248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c236450899)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0xff5f725e)) (leaf 0x20238450861)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc3)) (.fork (leaf 0x15a29451825) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0xecdd23a2)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xbe57523a)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x11462126a)) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(prev h 19 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 1 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 25 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 22 5 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 17 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 28 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102109) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422644b895) (leaf 0x13b846))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd259d338)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d86a))) (.fork (.fork (leaf 0x10317b) (leaf 0xfa5ed25c)) (leaf 0x1151dd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023f4708c1)) (.fork (leaf 0x1141a1) (leaf 0x142854))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe75c7250)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb9d6c2d6)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x10e615428)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1422744681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xdcdb224a)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f4788ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e))) (.fork (.fork (leaf 0x14622c42883) (leaf 0x105e04262)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10a20c02803)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xf15db256)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x11a62d26e)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 0 (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 21 2 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 2 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(prev h 26 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 24 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 30 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1aa2644a885) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xca58d240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0xf4de2258)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3dc778df)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x63e))) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x108e0a412)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd5da4346)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x19231444885)) (.fork (leaf 0x15a2ac5282d) (leaf 0x150870))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x12f8ae)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x5b036)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12a824)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xbd5732e4)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x11361f26a)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 19 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(finish h)⟩⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 25 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1181f7)) (.fork (leaf 0x16e25c43817) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x19231c24847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xf95eb25a)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822844c821) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe5dc4250)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb8569236)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x10d613424)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xdbdb024a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x12621c42883) (leaf 0x1318b2)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xc357f2fc)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1622844888f) (leaf 0x118e2a26c)) (leaf 0x400788ee1d83a058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 80, 88] (by decide)),(inc h 29 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16e27c4c897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10218420821)) (.fork (leaf 0x1d22a4538a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0xf75e725a)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xe25bd24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb55632c4)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x13222443885) (leaf 0x133836)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62744d81b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153876))) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1308b0)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x73)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0xeddd43a6)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x18a15424845) (leaf 0xc057923a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10f18d) (leaf 0x11562326a)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 20 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 17 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 98] (by decide)),(inc h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 28 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22844c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ca38c32863)) (.fork (leaf 0x1d62b45582b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0xfb5ef3dc)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e460881)) (.fork (leaf 0x1c629451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x107169) (leaf 0x129822)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xbad6e238)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x10fe18268)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ba2744a81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12681c)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1622b454831) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x110a1f) (leaf 0x106e06262)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x5a09406805)) (.fork (leaf 0x1161a5) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xf25dd3b8)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc6d8630a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13225449885) (leaf 0x11c63126e)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 3 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(conC h 7 (by decide)),(inc h 24 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(inc h 30 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aec52a8abd154a3cac5488a771b2e27b44ff8f25141e287c5194f2b95562aa453f891d15013c9678d8f1f1de2367c5558aa914ee29e45328a6714be292c6cb89ed13fe283c50f8a2f144e28a40528469118d365e5338a6515562aa44f289e7014e11ac4634f299de63ca45534ef395323bcc54d4f299e523c8c7938a95152e29fc5408d971462293c78e8a771e43299448c8a669e3b29545304d97950229fc513891514513c9e7918f27146d3c8e7918d9f14413c8e7918ef114213c8e78f8f2314013ca678d8f289e3f3c6c78f89ee9e373c6c78c89da9e373c6c7068f17138a271c4dd89bd135a26644c988fb13293ca67948f1f1e463c9c6cf8ef114fa29545308a7b14ce29944f78a011422288451b8a4f146228cc5138a29143e283c4ff89ed13ca279c054846f118d3c9e7938d9f14453c9e7938ef114253c9e7918f2714053c8e78f8f2313e53c7e78f8f1913b93c7e78d8f1f13953c6e7068f1b135d38364d38eed13513ca67948a5514c53ca67948f231e4e367c7788f191e3629445298a3d147e38344ee89f31406284c5118a35146e28a45108a11140227bc4ed8d97135e27144de84391189365e4d38d971351383678f8f1b1392272c4de89af1c1a26a2794cf291b3e3bc47938f231e323c7c78d8f17147228ec5138a231426280c4f889f313ca27744e489cb137626c400a899313313c8e78c8f2313bd3c664e98eef13a93ca66cf8f291449367e50b8ef914313ca67788f2914293bc65038ef114113ca67938f2914093c9e7938f2313ea27dc4f289df13a6367c4ea4f299e523c9c4fc4f299e523c644f14f299e523c744e84f299e523c844dc4f299e523c944d24f299b1a362c4c84f279e323c8c4f04f199e3a3c644e74f1d9e423c744db4f219e4a3c844d14f259b1636244c74f239e323c7c4e64f199e3a3c644da4f1d9e423c744d04f219b12361c4c64f1f9e323c6c4d94f199e3a3c644cf4f1d9b0e36144c54f1b9e323c5c4ce4f199b0a360c4c44f179b0636044c34f159aae237c6aa4f099e12307a789cf0918393c467848c1a9e1f3c2460c4f0d9e12305a785cc151e1323546094f078012250c0054f05801225040054f03801224fc0054f01800a24dc0034eff800a24d40034efd800a24cc0034efb801224840054ef9800a244c0034ef7800224440014ef58002243c0014ef3800224340014ef18002242c0014eef800224140014eed8002240c0014eeb91c2235c4794ee991be23544784ee791ae23844774ee591aa237c4764ee38f5e002a770c7ad00153b7e3d5800a9dbb1ea40054edb8f4e002a76cc7a500153b5e3d1800a9dab1e840054ed38f3e002a768c77d00153b3e3bd800a9d9b1de40054ecb8eee002a764c77500153b1e3b9800a9d8b1dc40054ec38eda002a760c76b00153afe3b4800a9d7b1d9c0054ebb8eca002a75cc00b0ec6002275bc00b0ec2002275ac00b0ebe0022759c00b0eba0022758c00b0eb60022757c00b0eb20022756c71d000d3aae38d80069d531c640034ea78e2e001a752c715000d3a8e38980069d431c440034e9f8e1e001a74ec70d000d3a6e37880069d331bbc0034e978dda001a74ac6eb000d3a4e37480069d231b9c0034e8f8dc6001a746c6e1000d3a2e36f80069d131b740034e878db6001a742c6d9000d3a0e36b80069d03001c36a80049cff001c36980049cfb001c36880049cf7001c36780049cf3001c36680049cef001c36580049ceb1acc0014e738d62000a738c6af000539be2ba80029cdb15cc0014e6b8ae2000a734c56f0005399e2b680029ccb15ac0014e638ad2000a730c4cb0015397e264800a9cbb131c0054e5b898a002a72cc4c30015395e260800a9cab12fc0054e53897a002a728c4bb0015393e25c800a9c9b12740014e4b8936000a724c4990005391e24b80029c8b12540014e438926000a720c491000538fe1fe80069c7b0fec0034e3b87f2001a71cc3f7000d38de1fa80069c6b0fcc0034e3387e2000a718c3ef000538be1f680029c5b0fac0014e2b80060fa40004e2980060f9c0004e2780060f940004e2580060f8c0004e23877e000a710c3bd0005387e1dd80029c3b0ee40014e1b876e000a70cc3b50005385e1d980029c2b0e740014e138736000a708c3990005383e1cb80029c1b0e540014e0b858e0022704c2c50011381e16180089c0b0b040044e03856e0022700c2b5001137fe15980089bfb0ac40044dfb855e00226fcc2ab001137de15480089beb0a9c0044df380120a940054df180120a8c0054def80120a840054ded80120a7c0054deb80120a740054de984aa00126f3c2530009379612880049bc7093c0024de1849a00126efc23d0009377611d80049bb708e40024dd9846e00126ebc2350009375611880049ba708bc0024dd1845a00126e7c0050456001a6e6c0050452001a6e5c005044e001a6e4c005044a001a6e3c0050446001a6e2c2170001370e10a80009b83049c0004dbf824a00026dec0d7001136ee06a80089b73034c0044db781a200226dac069000936ce03380049b6301940024daf80c600126d6c061000936ae02f80009b5301740004da78002016c0014da5800201640014da38002015c0014da1808200026cfc03f0001367601e80009b3700ec0004d99805e00026cbc02d0001365601580009b2700a40004d91804e) (q (ReplayFast.packedGroup 6 0x1c0c22550df894a231c0248267016d42ce7e282d521661f9a86ed0db065a239a86dc85110be239419488d0a1b3239486bc84b0f66220286ac8e30f263fb4423505783c2079446c88db0f2e415a869c20d11b53f4e7e981a0a1a3433417a90cf908e238a866cfed05fe238a865c8c31b5a36cc01150c98182231a863c45311894316360821b11b1378e6d68db31eb623126e8cdd11bc6430e6d68ee4a18320fc47150bf8d7e236a85ec17f119d42ee471880d1e9d42e60cf88d0a16f161446450b59e4a012c84288daa1671aec46d50b19192037c07188c3215f0e9429150ad91ce22b4408863711413ede1728fb711c542ae46588c70176063c08e50a991b60864853c1d9041542964718791107d428e05b88c6a143165c2e4509f835e06940d888e711a2213c4504f4f9e9e238a84ec8e7109e18bc45488a0a13707e446c50998fa61f34775509785c60b942df509582fa233a7fbc5031fed424e1e483cd11d5424646583d9211f1f2c2ae508d91a62304845c5810cc942263eb87d11dd5421e27388c8a10b232c3e185810ab9420e0bd88cea103238c4558f42a0eb41d4664507fa0ea331a839d0731a4d41f68398d28a0f741d46655079a0ea333283bd0731a5541d66618eff198941ce6918f051a49402e29b900aa04b40946705071a04a337a837d02519c541b68128ce4a0d733cc13e8cf4a0d3238c459883f20cf1fdc3fc906582c22332831c8e5119a058c0ca8350a0c3234c1ad88dd11ce161431b8666a0bf3c0c156505d91a622fc1ad88dd11ce161482dc62f0cd541661ad88e6a0af237435c87bd20ab16143f350538bf62342828c403082a3b9a827c183119d4136398872f11ca09bc46d504b84022362824c45d013e2342823c8d3094a1992822c83f10821fcc7668eeaa08707fc46c504188ce3b9a81fc1fd11b140f63fc82f111c940ee46988ad207318dc3354f4591c622cc7a2503791c622fc42050358fee1ffc819c35111c940c6465856112be157a817c51101da233a816c4a50c3a1992815c0fd059a046a814c8e51ada220c6b7901f1ad235646ae8d62a04f23340c381311ec5409666d8f0119b9408e46483a509a214aa810c4ad0cc9407e175901d900a23327e6c5431f99406e30b860702ca04c446850198f32232280bc84511c540563f487e71d9a3b4c7755013862e1e7441f50118b0e2322807c7f50e4e1b9274cce9b084e3a6446781af201b227c473500b8a623baa804cf31081a101c05b80491185401e421897d107d400e78187bb20053fe60d381a51ff140162c588dca00719dc3b750018fd223727ffc0cb0952231a7fece991dcd3fee39c8ee69ff3239c45287f7119e20441b3884711ba1e4c4644ff78a1e3baa7fac7850f1e3baa7f9c1a503763d727f8c5330a763baa7f7c39111853fb640d8813119e0c0c4734feb875e148a7f4c26704c6231c1ec88da9fcf13b42698eea9fcb23943fb88809fc722044724fe189be13347754fdf91920ebc7eec5250a46393c26f8eea9fb7232c07381189fb30c8c42f88e69faf232c0908fd581ee3f4e07e8ee89fa3232c054818f02453f3e02988da9f9b151c07c8eeb1f973c147744fc991ba1f4c3bf87ee9f8f05944664fc585ae1f144654fc3881a16fa7e0c8d31ebe19927dfc0c9019a3ef633288d29f77238c422897510853ee610188d89f6f1ffc17888cc9f6b35fc6c74f359e6a32727d9cf3519353ec679a8c989f5f3cd464b4fad9e6a3252797cf2f16b53eae7978b589f533cbc5ab4fa79e5e2d527d2cf2f16a53e8e7978b509e533ca45734fa19e522b926cbcd9715953e7e6cb8ac89f3b365c5634f9b9b2e2b127cccd9715853bce7798aa49f2f3bcc5514f959de62a827c9cef3153d3e467798a9c9e4f3c9c5494f8f9e4e2a42791cf2314e93e367918a729e3f3c7c5244f8b9e3e291a799cf3314593e267998a2a9b3f367c50e4f879b3e286a778cef114193e167788a0a9e373c6c4fe4f2d9e5a27aa7c1cf2d13d13c6678c89d89f033c644eb4e0d9c1a26b27bfce0d13553c5e78b899a9efb3c5c4cc4f7b9b0226127bcc8e110453dde47088209eeb23844034f7391ae1a127b8c8d70cf93dbe46b867a9edb23842d24f6b91be0cca7b4c8df06613d9e46a82069ecb23540f44f6382d223327b0c8c3004223d40114f5f895e23127aec66b11a53d6e1d283b11eb300944614f578b2616647aac181119d3d3626d85be9cdb39b473288dd0fde1ee43d98f4c9ea706940c04f5191c63d3e3fb88469e9b14042858eea9e971adc3ec87f09e933cc4038844b074e230a7a3c8e31e8b1fdc41f4f4391c620444204f4191a2116c42b85f69e7f141c28b8eea9e7b23640ec821903f13cee3fb87f902c93ce63088f37909e21f279acc911dee324a797cb4d1dea2d3a78ecb6d027a2dba793cf2314f23c9c78e4f239e3e3c8c7974f279e463c9c5274f1f9e663c7c5174f239e3e3c8c5194f33944e28a4798cf31118e102c4624f3180ea230c20888c49e5f292c52a8a5e9e3f3c7c6cf8a1e9e3f3c7c7788a0e9e3f3c6c78f89fe9e373cb478d89ec9e5b27944f38f259e4a231c1e983db118601444654f25809a015446183d711953ca66cb8f291599365e55f8efb15813ca67948f271e462aec5558a551b2e29845268a4f147e28c451484371189365e7798f291e363c7c7788f231b3e) (ReplayFast.packedGroup 6 0x35c46be8fb5037235dc6bd8d751ade3a5c47390cd118e232c466916522a2010c02281b7036a459c0988f2522aa230c78e8ce716322cd45af8a811a0a3504474916d1dfa01dc12380bd0536025c3a18a671dce23248098e7b02c6077c46280e307fe3eb61d28388a0272e245af8b3516322aa47c78ef3156e365c7948f8d151a3e5c55a8f9f15c62bfc5808b15165e2d247978b6b17062e6c4648ccf1dfa32e462888e7219a357c64f89931efa383446d88c322d231ec46688cb17762f8c6a48f071a6e3ac468d82f305d2356c4718d65215a35a45d08d631aba3c545da8bc717be2fbc5ff8c111e1230cc6258c6118ee323479a8cab202605b40a9816f118a29545748acf147a0e9457d8add1f1626f45898af714b627045958b0f14de3c645a28b2715123cb47d58b411f2a3c6c5b48fa915663bc45bf8b671f3a367c5cb8b7b15b23ccc5d88b9315e6290c5e28bad161629645ed8bc3164629ac5f68bd7167a2a145fe8beb1f4e3e4c6078bfb16ca2abc7898c0d16ee3e6c6178f1117222b546238c2d17522bbc62e8c4317822c1c6398c5917a62c7c6448c6f17d22ce47d98c8517f23e946548fb118162d8c65a8ca71e1e2dcc6608cb318562e3483c8cbf187e2e9466c907b18aa2efc8368cd718d62f3c678906f19022f9c6778faf17ee340c6528c071a1e32c47868cbd184e41d461d8cd518a640946348ced18fe33fc7d68d0b1946345c6578d21197641dc83f8cd320e233ac67d8d091a2a347c83e8d351a7a35146a68d4f1aa1404e46488c3119a3d8c46283ff216220d4809516d918e23348a88043008a06d40db88e918a235b46b88d7d1f6a06e46bb8d7b1aea35bc6af916702623c9464f89931efa383446d88c322d231ec78e88e519ce2aa45408d051a82352465b911522b2299405e8f0104ea3cc4679829b1272092c4718d65215a35a46b1916d207a055444187271dce2324809c8c511860e94809844f010238dc84a8fef1b26366433c9042a2db3e3c7798ab71b2e3ca47c68a8d1f2e2ad47cf8ae315fe2e846688a55118a3cc45c488cd17762f8c7588d1b1e0e35646ae8f1511922c041d28b15137a113c59789c101022d2478c8a3d1e5e3cb47c58b6b1e36296c5c18ef114de2e6c6cf8a89176a3ccc7ca8bc714862acc5ef8a591f3a2fbc5358adf17fe2a1457e8c111f262c4c7848aaf165630cc7cd8b4518962b6c7d58c6115f22da463b8b0f16fe32345938b971e6a2d045d88cab1f522f145b38bdb16f62fb45c98bfd175a303c5e18f1317ae30bc5f58c4717f631746068c731e2232246168fb3188632a462c8cb518de330464290791f623364653906d196633c465f8d0120f6343c66b906f19de33f46858d171a4241dc83980d901c2054477480f1212941ce5c48be31e0e34dc7588d1b159e446456a816d15ea2ba45858aef16462c1c59e8b1f1f4e2ce45b28fa516ee2d8c5c88b7317522e345e08ba517a62efc5f48bcf17f22f9c6058bf71e1e301c6158f0d187e309c62a8c3b18d6314c6408c691f5e31fc6528fad1962328c65e8caf20ea32ec66a907f204a334c676907119f233ac6848cf71a2a341c68f8d1320fa347469a90731a7a34c46a28d3b1a9a350c6a58d52a2d73b6476f836311ba1fbc4718793119145a661086791845459e61b8c3903da07d44745165a2aa457a8b1c8db1e4a0124355866f118543a687488dca2c3198476c8edf0c3623941b188dd0fde238c3c988c8a2bf09e48aec24105354566463911522b1456e4638247228a4566772806d0179455e133826911ca259c4415155a29e44e289fd13f2269454e46891151dca04ec0ce5151918e428c05d80772229453e11088dd21d22362899d1411db23b7c770913311a6198432c913106ba23743f788e30f2623228a6c41b2297109c773513391a2033c331836522660d9c1b088e311ce450c89889691c8639a4467864d0c9e0df4259914b096238c47199138a2972374472866308f218843118883119a232c41881850fde40440e95141a282239477087510eae3b6444187550e9a3b7c8a588d306ce0d84471914311ba20c43f8514b895a23128a4c04b228f01c485151458482091c88a51439146239a8a0d14106ca234a8a0c4ad11894046094901111a544fe46d89530d5944f62a380ff11a144ee473889d12d2228a89cc7eb11b944de43e88e4a26b1aa446d5133834e06a4898c89d11cd44be851912d80e2230a895c44d1189441633589590ccd44368869104a2533cc403888c521c212944635127919213741d58522a24b21fc4725123919623fc08e51218c5e18dc4688131119d447e46687f71e99447613982771dc9446e2f288cea233059c466511791920ebc3cd85229ebf3d7c13380bca22b023c04a8ee49cf73be473d80a9012a08cc7725113826205042e35111919a04c40b3510f8d1e1a5c475510d837618c4468510b91a618542528668a213129413390a2a20f06cc0de88d3220b18e4467510380a602da880c8e5109e22947f250ff86c2234a87ec8b50f7e21e287dc09d20923b926cec8db0416367410950f98c0243de3178668a1eb067c46850f391860e4c4a7838aa19b433440f88cea1e31fc44b187e8a1df233c0a08180a1db1aec36190eb8416236a874c7ef12e21faa7a6cf4d1199439e29280ed21cb03d477450e3891e231a870c8c5075e))) (q (q (ReplayFast.packedGroup 6 0x3ac468d88c3132645a47be8e0d227e453c64f8dc11dee3a5c83f88e71aee43346bd8d5f1aea41cc4718d67203e40a478a916d199e23746a790e91b4a40646a888d918a234b418d8d4d030e0a2c6a288c514aa232458088cf173e33cc69e83a51a6626f483b89c11a423c647968f1b1de2367c79991531b9a39ec060808d012e299c6ee81fb1f7208fc33c84291b22021c044800d006e07ac01a8f651b5203840914ddd9f1e3bcc55b8d971e523c7c52d8f23151a3e5c55a8f9f15c62bfc58a8b2f16923cbc5b58b8317362ed45e38bdf17de2ffc6088f09186629bc5448f9515663e7456f8afd16262cac5a28fab16d22dfc5cb8bb1178a2f6c5f68bfd181e3c4c6178c4d18c231dc6468f35195607c46ee8c39147a311c5218c5d14b231cc5358c89150a3ecc7c98ca9155e32d47cd8cc115b641e457c8cd9161e41b45938cf1168234047d48d0f16ce345c5bd8d0b172633f45d68cef178641bc5eb8cd717d641ec5fd8cbf181a32cc7888ca7185a41c67d88c43190a31646374e7b91b6230c8b48be31796234478e8b1916023e3c7798ab71b2e3ca452a89931efa383446288c9074a26f44e08f191e5a3c6c7788d9f1e663c7c52d8f23151a3e5c55a8f9f15c62bfc58a8b2f16923cbc5b58b8317362ed45e38bdf17de2ffc6088f091866314446c8ccf193e33a463d8c671e4a011405786a714ca19e4537909b1f722a246ca81f11f2a00d461c8ab3006e312c7ce800d18c22b7c19a8c7715fa3dac6468b13033a3cd4595814319562d145678fab15b22da457c8e7aa2a7230c46288c9074a236c46388d122a644547b580c1066a3c94022800d0d4e00dc33c909b1f72365401a516d91b6231c1218249222a2364060866f22d941ce46687f9102220c4467813102c642c4462507f86ba238c4188da4a2db3c943534ef79db23b7c770900f06ba238c6d288dd0f2623226e0c26904ce239444188cd04c2096405980ab00da3b946e088dd1b4a1e4c4644da58fde23726e0c8e511c6407c4718243119623441ae88dd11ce1fbc80c88a105fa0c6c0a28151030e068c0ce81231ed6370419a8337001a003c09681c1025636940df516b91a645844658959118e033433088d12266450476c8edf22d6239430b88cd228e3bdc029915122ca43a446c5147918e01248a34ef791a6198476c8edf1dee43a446c4ef791a2234c8a0913312b2198432c88c7019a45ac4728617119a3b6476f8ef722da23743f78793119145b6467916522a23c948aa88c3118e238c124829b11ba24f413a87ef11ce45643a187451dfa01dc1748ee70466077c46288c9074a0ffc20d83890722147c71f85e69def3b7c76c914111a619844ac88c7019a458446891330cb245ac4728617119a459487491551dee238c0c38249053609d48ac807705d2406a77bcedf1db2455446380cd22823b8477b82490536237449e87ef11ce20dc4504ef7919a234409888c71196033476f8ed92282455489e8bf31802234c7708f071dee092c14d893d04ea239c450916d03423dac19a800d06da0daa77bc8d1119a04c446380cd1dbe3b648a0916522a22394465913d17e63bdc3fc88c5119241fc42090b122da058c05481a2a0ff1e4c46e500f9142239a77bc83f11921e4c46e516d9dc235b46b88d7d1f6a23440dc8d771af635d46b788e7219a357c74b88c7119603344668edf1db245048b29151008601140db81b522ce04c47929155193e236c461916918f63c744728ce7227a2c6459a8aa915023e3c7798ab71b2e3ca45dd8b5f1c8a2f2c6828d411a923b8c6338c5122da3bdc13d8cf3053624e4123914522b6092c4718d65196e299405e8f01118a295466890ad1ad23e34798874709562e846b18a8d0e923e5c1be8ab509f63e7c5718aff201e3b9c8098d5d1e2a41fc4648b01074a41cc227507f9e6233444718cf31dee327c46d88c322d231ec5c488cd11ca232c89e8b19166a2eec5af8be31db2350476f8d491dc6319c7708f071a6e3ac468d8eb902b640f45678883107e2b7457e8b17165e2d247978b6b17062e6c5da8bc717be2fbc5ff8c111e1230cc6258c6118ee323479a8cab11ba353c89c87930f2a354434f8b0309f234b46a6838b16263514710836f165634f44758b451a66399c7d5907715d62da46908af71cf72dfc5878b97164e2ec45e28b4117b63ea45f68b6717fa2dec6078b931e262eb46178bc3188e2f5c62e8beb18e62fec6448c0d1f663c446548c2d196a310c6608c5920f231bc66c8c8520da3ec46788ca71a0232cc6878cbf1a2e41ec6858cd719fa41bc67750139ab240f46ad500f8cea403a839cbe317123e3c7798ab71b2e3ca47c68a8d1f2e2ad47cf8ae315fe2c545978b491e5e2dac5c18b9b176a2f1c5ef8bef17fe30447848c331896318463b8c8d1e6a32ac4c98f7d1c1a26f44e08f191e5a3c6c7788d9f1e663c7c52d8a6f15123e545598f9d15be2bf45898b2b168a3eac5b48b7f172e2ec45e28bdb17da2ff46078f13185e311c62e8c7319123ecc6548cb5198241e466c906d19e2340468788c3119a3ac468d841d1c6e28f41c98a4301c629645678a6b15b22a1457c8f93161e2abc5938f9b16823ea45b38b7b17262eb45e18bd717d62fec6068f11185a310c62c8c6f190a3ec46538cb3197e41ec66b906f19de33f46858d1720e6348483b516d9ada) (ReplayFast.packedGroup 6 0x1984469861106ca2392899d1411db23b7c77088d1226639148b080cf0cc641fc7188e630a9a232c89e901111ba3c7446489610fe239cc35c88db06ca3dbc466916b08e611c48b688c91196038c06f88c321e60eac71088eb1c22149a748c36711c53dbe47288db1c8a18844b38f6f118e12c46ee8053096612d474e80bb06fa0dfc3a487350e6639dc77e874704f244528b6c1231212048278ecf1d11a241fc2a688cb2022458433180cf1dc23b7c7838ee31db24504899913d11b20d9c471916d03a60d94472836111ba398c7188e451d7223244b087f1044239cc8af8e91119e061446688c50c42259c7a78f470df6112422288c70962377474b824b096612d474e829b06fa0dfc77382750a961cd477c85490e663b9470d8e210d3e3fbc039804921453a46067915f0cc6074c47188e711ca39144088f4f1082433c466916b1d22092c438903d0fea11ec239847108da0a6c462827504fe1d0c2248ee71df23b946c988c303ba3e8603c82329b27232c4688d930246048448488db0d4e19e41198145034606846cd80a11ed6028c144833a9e3b45847708edf1db24504468913320fe1534465913d06ce35946b683651ae235f47da83611aee35ec6ba8d6f1ad2404433180cf11c645b40e98bf111ce23946a788dd16ba2c6459a8e3118062aa47228be3179634141458293052a33cc6678c9f1ede23345c4916b1e3a0614814847908f611cc238846d1602231452a88cf173e2eec3f88ce9110629fc5338f431ce61fd47c78f8d087e32e47798a8d147e2adc7cb8f8b1b2e2ad452d8f291f3e29bc5718a8915fe3e5458a8ab3165e3e745a48adf1e5e2bf45b58b1317062cac5cd8b45176a3eac5e38b6917be2dfc5f78b9717fe2ec46088bc51e122f6c5f68bfd181e3c4c61a9013119206144678d9911c620446b08d63118a40a47a184491a5e2eec5cf8b0111a23c747708edf22da2fc4628854d119640445ae913d16322cd47318e310cc6300c7228be317963b646a08d491dc6319c7838d371d62346c6ae8f151aa235346a28d3d1a6641dc6908fa11b262b3c0918ad915f22c3c5938b411f522d9c5bd8b93175a2f0c5eb8beb17f630347888121121230c457988db18f63134585916918c22c8c6168c77167a31246468fa718ba3cd45b28c7319562ddc6448b911f662ea46548bc1196a2f4c6608be920f22fe466c8c0b20da3c3c6788c2b1a0231146878c591a2e31bc6858c8519fa3ec46778ca720de32cc66b8cbf20f53666574851115d5364e46480df01c60e4c2938e211c4f14344754fa18a9a232c46180df1f413dbe3109157118d3e864618ee11dbe2344471916d17e2239462888d90a9a232c8088b5d227a2c6459a8e630cc6300c5f18bcb1db235046a48ee318ce3c1c69b8eb11a363ae475a8acf02463e847928049009e231c53f88db18f611e423686211f1e1aa435386b519d2220c53388cd17123bcc3f281e31d163e3478e8185156e34bc6108cb91ede2a344648b01118a233c5cf8bbb1b2e19fc3418f9710223d0c570837d07062ad46b08e9108922bfc2a5868709fe3e7c6b18b150a9213dc56e8d5d165e389c2938afd1e2a2d247b98511162635447978c3915d22cac6a68b6b15ee2d146a28b83161e3eac69e8b9b164e2da46998bb516822dfc83b8bc71f522e5c6908bdf16ce2ec45f78b7b178a2ffc5c98bdb18222eb45f68f0917862ff46198bd7181e312c5f58f1318c22fec6178c77181a311c6468f1118ba3cd46168c731956310c6448c591f6631bc6548c85196a3ec46608ca720f232cc66c8cbf20da41ec6788cd71a0241bc6878cef1a2e33f468551239196448c090516380a6458a83ec8dd203236926d4c8fd01753d9612c82611dc941fe76c8edf11ba36948b0907f0f26232273dc3891185454e7988071118a230c211839f089d45b60d381a50352239c46790739022403a83fc36711c53bde47390cd201d44fe1b3913f1191377644188e4a05323240c4913f8f26238a8b5c4b10c4e12d44308628a2c323448998bcb2282341476f8d491dc6319c76c8ee111a630044ac86610cb2231c5408b5f17762fcc0668aa922c2232c59a913d163245ac8ab826704ca09a413088cd11b631ec65b913f009201c40608097222a237489c90e91b4a299c13c86bf11b233cc8a290192052453e0fd88f91f7140a67588d1b11ba40646968f071a6e35046a788c90f26238c6b388cd01be2394441901f02c20c2c6af8d711afa3ed41ae8d771af635d48148f151aa235346a28d3d1a6641dc6908a55118a058c09c9027173e2c046678c9f18a2236478e8ce917122f8c0f78ee920ae308484d914f1bba0ec44ca8f33137a3df477b8d9ea29f233406f8d2d199e327c62888d91a9e23744668f1d11ca220c6748d7117122f8c6be8fb51a823c1c69b8eb11a362324580879311c6359c80f835d204e058c0b08d77173e04e41858d7b118a29546af8d75074a40a44de8f151aa235346a28d3d1a6641dc690914f21363ee40088ddd13023ccc7bd8d9f1e2e3bde7788e0d1e3627046e0cf191e59453e46c88dd0032415c0fd81ef1dd144fe46888cd1e3a231c1308cb71db2099c77088e504d2220c674826518f6236c6b88b8904b2232c89e8b19166a03345548bf317762d7c5408c0117c62f2c6be8fb5228234146a08edf1a923b8c6338f071a6e)) (q (ReplayFast.packedGroup 6 0x230c4658049023546ee02488caa373116c82951b784421fc44b09154a36b3b7c77551b391ce0c8446851b1809642a2866d0cd06ae228a8d7ce351c72414a8d6c8cb09ba0f3c7c751aba15e2322876c6bb11b6012c87651a980da3b92876c6bb21da076446d51a788aa116c77351a589d2400a8d1c8db009e42a28d0c4e5099e42628cec1392339467e06f88c2a33b036488c519b871a230a8cccf25079e0f6485488c2a32f06c432488cea32b160c46e519389c2136c8324de19bc237a405f51918b8e23328c7c3c50abe3e3c2788ff09f1f15744654f27919614c42b14f7d918a112c22986f50df638d47734f1781323b92795c3a511893a3646184611c323b9c1c78e8d07253c66098813d119e2044796cff70bc93bce52a8a5a9e533ca46cbcd9711923bcc78f8f331b3e3bc478d8f2d1e3238344e089bd13760ec44624ef39de63c8c52a8a5a9de73bcc55c8f97156e3cac5464e0d9c1a3c5c7bd898313023df44c988f713293bce7798f271f1a299c5328f8f14fe2464540518d919246344658b5f0afe2d728c6cb5d20222d7a8c5d18b11a246344698bf303522fc28c5d18b11ce2fcc3218bf0a31b2fcc8868bf0a3172fcc8838bf0a31332dc77e8cb8a30f461c4638ce904d2339a8c3cce9209a339a8c2cd191e06346a8c1cd2f11ba406469651819a6e3c1c69c4eed9dda23448c088e51ada3f646b551819ad635b4776901f90b22342776cd6d21ba35aa8bfcd5922fe238c77688e5203e356a8bfcd591ab63bb43fc88e49c2b357c6b08e1522d743344734e159c2a45ac471517d826205928bdcee5223a09d48a1512791921e6c893517984ce09a489b51778272058a8bac3ff1dcd38867108e1111d545ce464857b222d45c66108671184545be89090bc9b9f373c6e68dc922b1410e06f811a9b27233c6ed8dd902f140f62f188ce9e8f3c0477350f38b2a0504467516b9abe0bdc6b04f6f8b8e233287fcd791af538566af8fed1ac13bb66ac8fb71ab53a5e25288c4a027239439591369d630684468507f889e23128b0c8cf119a3cc421b81630bc6167c09e88d0a297230c1c9844f1c6e452a899d13322c2182c30088e506ca234a85fc21f217d450689c89610fe145868998ed91dbe45848a088d30c0e23941b188e31c622322722c8cf106610fc2f14f1d9ce623aa8a0c8dd227e3692718c8dd0f2636928b0d1330cc2234c8b0861106ca23928b0cee11dc63b7c76c91330a6e151c2a285410bd223348b088d90cc2234c06788cb202238c48a088c71e96230c78e826500a6086485181231e6201dc03680e3118a23744648361074a258489887f11c8a457c73985271dca23ac7098275089e092c14d4f1d919a44cc29b88cb2022151c78e81211192231c08e80450086038c46d8f4b118645a463d89931efa38345408f071dc23b8c76f8ed90a8a15042f485ed22c2314433088d3019e2aa45ae8c031c6241fc5f18b890bd62dbc5338bf316322cd42f78bc91afa3ed48a08d051a8235246338d6d1a6e3ac468d836506ce0d8473188e51ae2238c6b288e71aee44c480788dd1a9e233c5d09013219a35ec7228e9712c206146af8d75096234bc3f88bb903a635bc25986bf0d6a06b40d58d6906fa327c4758d630e923bb41d08d5d11d226f478a827b138235443a38f191a9a1c847968d451e3634f47788d331b3e41dc7998e151a413c7646d91330a6e151c46688cb2022231c7a588c322d231ec4c98f7d1c1a2a047838ee11dc63b7c76c85450a8217a42f6916118a2236433088d3019e2aa45ae8c031c6241fc5f18b890bd62dbc5338bf316322cd42f78bc91afa3ed48a08d051a8235246338d6d1a6e3ac468d8f1d119e2e840c28bb903a643fc1b28367035a06ac4738d772262403c6b888e31aca23746a790cd1af6391474b90131abe35d42588d6f096612dc6b4837d0702358c3a485911aba163c78a89611aa234bc3f88d4d0d7e1ad46a28c9f11d634f477683a11a6626f483b89c11a423c647968f1b1de2367c7b78f3301c6045470a82690d461a7c8518f31071138567c68f271de62adc6cb8f29151a3e5c55a8f9f15c62bfc56e8afd162e2cbc5a48f2f16d62e0c5cd8bb5178e2f7c5f78bff18223c246198b0116262cac5a28fab16d22dfc5cb8bb1178a2f6c5f68bfd181e3c4c6178c4d18c231dc6468f3519563c7c4728ce911061fd44198cb90a4e334470985151c2a28fc5748c3914862bdc6238a5d161e31745378b2718e62a245a08c891f2a3ea47d98ab316ce32a47ce8b7b196a2b645c98cc115e62eb483c8b0b178633645918bd720da2cf45f58cf11f4e2fec5b28c0d16ee3c445c88c2d1752310c5e08c5917a631bc5f48c8517f23ec46058ca71e1e32cc6158cbf187e41ec62a8cd718d641bc6408cef1f5e340c6528d0f1962345c65e8d0b20ea33fc66a902519d93dbe47288cb0246010c02288e904f61d1c78087211106419c059807700da457c7724f1d8cc2234c731c36706c2238c839d07311cd3d2e46580df0092048a8b1ca3d085228fa83fcacf01c62b428b0c8cb20224584463907f0246014c8b188db0d72237283fc8c70cc2234c06788cb1c62038c06f88c911860eac83f826500a6428c79888c511ba0d9c1b0896111c6239c89887031e963914293844f1c2623aa83fc8c911a6236c1b388e311ba1e6c35c87f0a2c3) (ReplayFast.packedGroup 6 0x2f4290dcbb72435484e5da921aa43b2ecc90e52119762487290fcbaf243d48165d6921ea4632eac9185233975248c283ad075246548be5d292329f0b3e149175075974e3e167c28b8aa0f72e3c7c2cf8516e141e67c28b749e5f2d24797502596963cba7d5cb471f5541be5a28faa9f532d0c7d4506d96823ea27d3cb3f1f4d3e9659e8fa6a30f461c7d2518d96723e927c2cf852319461e59d8f859f0a2c72905cb211f0b3e14582520996123e167c28aeca30b2bc47c2cf8515a53e6e7c28ad69f3f2ad47cf4f9d95663e7283bd0771f353e665578f9a9f0b3e147cc50779f0a2ac27cbca8f1f2d460e5468f969f2b2a2c7ca4f9395123e528bfd17f1f253e465428f929f0b3e147c8517f950e3e167c28a689de73e145364f1f9e3e3bca7c5cf8b1de53e1652b8f85148137067c28a449c1b38346e05239a47237027dacd7d1f693dfe4c08f7e9e2b260c7bf4e159c2a3c548bf5181a302460c83b8d17230948369069208a41f483c9055189a312461a906d20d20d9483e907906ea3134624812520da41a3362907d20f19ad46268c48cd4a41b483483c520fa41e41ea8c4d18920e9483665a920ca41f32cc907518999624622785cc051e15485690a9204a42f485c9085219a432484a915d22b244d48b6916918aa44b48945e69228a45f2e8c9174f2f9e5e481a7d5cfab24413ea67d492229f4f3e9c91a4fa59f4a48da8c6d18d166e3e8a7cccaad1f313e465418f909e373c6c7994f859f0a3e2278dcf1b1b3d3e167c28f869e373c6c7784f859f0a27ec7c189bf1f013dfe7bf8f7b132d407e86e901ea3d3092c8f488d8a5ab1fe4746cfb711c9452e8a588c4a2b709048ad51c3a386232289fd13f11a5411682288e29e733ce44724e1f9c3e3a328f3d1e711b9415e82b88dca1bf12bc86f5109895e44227afcf5f118d405680a88dca0c30d94830505d86ca4172922d24511953e8677e8fa0a25f0f6489751d9880e47628fec7bf23f9463e8c788caa2ef45dc4665055a0aa2372731c3691cc542d602490b4a1f343e4469511f8c36447a87ec61b21f9455e8ab9178a0434084469502ba056232a969cf2507b94b4680c82bca19b3cc403d4e219cce38826f0cde1118d436e86d90cca1e343c446e5105a20a234a967c1a311a14b360cd88d0a59705e446752c98bfe2342963c66911a53bd677a8576a58b158c46552c38ac2232a960c55f11954afe3f888dca57b199c46952bb8bea234295cc5f711a14ade2fc88d0a56b046c46552b383f62362958c89b11cd4abe24588c6a55b177c46752ab9082238a954c5fd11a14a9e2e088cca54b179c46752a38bca233a950c5e1119d4a7e2e288cca53b170c466529b890e231a94cc87911c93bbe77783c0a52f3c0438f52958d4e236a949cf070f614a4677f86f2a51f0674468528d86b2239a945cf030edd4a2643d88e4a50f058c4664f779fda3dda942c12111954a0e08f88caa503048c465527f8232232a93ec1d311a549ee29488c8a4f30c6c4715007a00e238a93bc525119149d629588c8a4e7148c46452718a4e2322937c565119549b624488c6a4d712144635269891a231a933c3931185499605d88c6a4c7112c46252618b7e233292fc0bd118d497605f88c6a4b7083c46d52599dfa08ca92bc21111b53de67f68f78a4ab02e4463525388a22312928c0211185493e3f688dca49b1a3446c51c19dbe4702925c8dd043e08643f3878911b13f360808fcca49304dc2cf88cea48f234472b8e590bf9491606f81189bef232c8e2811901fa03dc6fb8ee8a487238c3fd92418f0e433a7ecd0dd1fb2234291fcefd0dc948f60d281af11a2213c4734f39834a06bc4688f3911cd48ee3ec87db11d5470676791c0a2d723247fb85289fdb3fb48b54e0d9c1a270a91cce0d138146368c68b60a46f46345b15235a31a2d92919cbbb177d48c65dd8bc0a45f2eec5de522d97c62f9a915cbe317d148a65f18be4a317462c5fb5227a3162fe2912d18b17e946268c48cbca30f461c6765223a31a2d9a910d18d16d1487e5dd8bc2a43b2eec5e2521b97762f1a90ccbe317d5485e5f18beca42b2f8c5f75213a3162fea908d18b17f9483e8c48cbea41b4624660520ba30e33ba904d18719e146168c28d20a307460c6995181a30234f2903d18d16d548168c58bfe9ddb3bb46b74d979b2e2b828bfd17f1ab9385670a8d629e533ca457f520391ba22ec7184feb9fd62322900c53f0a6a3baa7f6c2f71fda238a8ffc2d905b63ba27e7c8cb0f821ef47e7811aa3fb232c3e087bd1f9e04628fdc37706e223aa8fcc8cb00a60b5408c51f7a22a067a8facfb705c620fa8f9c8c704ba025405e51f191ba1efc2c087e69fb7138c26d88c3119601247ed51ef919a01dc7e351ed89ea13647755019a03223728f5c8c90a4a393c29151e98e0a23128f3c7bf232a1f9a82ac79320a94796464879323c7161429151e19192404446e87930a45477e3c991dd9022433a8edc7e711b946d64658f8f0abe39448da512f918e3c941ea912ea3b323347988405233e05828ebd0991c614756391914ca3a70e9446151d1875a0e8c47551cf918a232429285cb08a547367fb8eeb09a2149a8e5cecf1dd5472676791c79cb63baa7a9cf53119d471608e88caa2ef03748bb51c38a4614ac3c291c19cae3baa8dfc7bd11b546f627184db09ce)))) (q (q (q (ReplayFast.packedGroup 6 0x22ec46684a5118e099c25788c921be479488b8e310f26230c1d888d924f636a4038917722b6470485190631e060074774909b1bfa412a9aac8e311ba12bc25288c704ce4c44466914721be230a9a9d0bf0432476c3c888d8a6a33964956534f91ba238c98888cd094a231c13384af1196451c86f88c2a69b010c95a534b9186466c4a99266a0f3239c83c933ca693204481e53479fda4a8a9a2c66f23f54d0e8978f8e9deb1e0c3c68eeaa3f73cc40388e7aa63704cc88c5175881e45d2988c33f06c64c428c3c8c90f2e3faa83cc8e70f6a1eec775909920023b1c80752d799e64ccc67a508f87aa423a7bdd0c11d8e405a988d31111a21804471905d11914d06775909926814296471870321493e0e798807124c14d06406900ea6230c8447384a5118e099c47188bf26220d9446e93410c2616047ae8f83118642d446e858111c6232488b91e50f26236422490a925561f0c44892029f07238c46e931121bd4cfe1ea9084a6671d149994ddf9bbe413a86fc8c9074a47929a0cd65064212b425288c704ce238c45f8fb51f020d0c6b98eed1a9e239c46e917f1c2a0d946008327064a34fc9888ad1095e2aa46828a8111962cd49a088c31b52437c99f9147032e025c0cc90b7261a0394009801f002e036c5c38b1914ce2f2c4648b01222e479452a8ee91f0630844dd879311b2314421e844903de49ec8409145147e334461b904b119e0a3c85f821901ea33cc6508c7b15d238329a0c8e326224d04464517f9a921f746a34e0da30a38347c98f9d15b245fc7cc8b0b20f63e947bd8f9f15ba2bdc5888d971e522bf45898f2f165641bc96b9079164e41b45c08b7d230e2e5c5c98b91240e487490f92311e1248a48c5922d25b24c6a801c7fb0f0e400a98dcf131e223c3c6178c2d1856311c6218c3f18ba316462a8fa318ea31c498d4e5f9cb60ddc72f837123f648ec77a534191ba0e948f251bd92e6400299fc8cb094a4cfc463531191924c4430088d1094a231c27188c31b52065c19f91bca6230d8c46484a5095e238c26d88cb118e099c19f905d1fb646f498888d0a67f36a4024819725694cee1ad83652676239a7afc6b911b536a625288c704ce12bc6d48f5ea67718bc99d533d915e426489c533b915a3d72926c8d90e0623643378791074e493299cd015219d4cde29b8eeaa66b077477253338e863b9a998c07311854cbe4688fcd25514cb66f28ee4a6571064773532984f609fc474532798ce1a54632531d9892311496e931ca26b1ad489a53258efe4c8e40690cea6432034424531f918e014c8fc931125694c7662e8c5918e631bc98dd237263348d46548ca725c23e1c6858f889d133a2477351b38c5a18dc8d9531791ba1dfc6d28ecd25554c5618e83252627239c31788d0a62304240cb9264a61f374c772524d8d724932986c06b00e63b92985c8c5075e44aa8d5c8c909d246aa78dcc5318d93bc66298c68a0ef309c61d4f859f0a3102785cc271881489e9138f0aa44b48947855231971a48c2917cb8d245d46368c68b72a30f461c5bc5209a4122c7a7cdcb07163d41ee5838b24a4432b545774f9995aa2bd27c8cf911f313c367868f859f0a4884913d22720eb41d483d9079a0f2461e8c3920ba41648269049185a30a3e6c8bfd17f20ed387e2328e1e9ebf12947af517f9de645fa87ed0fd11c938367068ef0a47348e478d4f8ba4723e2a78fd2391e3d4c2691c8ef09e1b48e47864f85a4723e12910d2392441489e91c9226a0eb48e483a507ba47241ea83cd23920f1461e91c9186a41748e49055209a47248228c2d23923093e6e91c8f9aa0ef48e483b517fa47245fa6e0d2391b813bce91c8ef2a60f195c41753058cae202a981c74b0e6d4c063a58434a5ff1f7c36452fd8fbe1a0297dc7df0a354be63ef84fca5ef1f7c1f052f59052209a979c8610e694bc643085a6a5df21841ef52ed85120a1a975c28901154ba6144807ca5cf0b8415f52e585c20822971c2e1025d3c8e17080389e3f3c7c7914ef19e3e29ba7c5cf8b1de137066e08a6a9e373c6c5354ef19e3629c2779cf1b1de53bb67768d749c2b353470a5181a30235127c4cf891a8948369068ef09e673ccc77852e1a41a340296fcf331a013cd663c8f349f4731e47d152dd98ee3e8a96dcc4d18c14b666258c60a42b31346314f099e1230ca90dd21b2429481e90d9206a427484c90352d7970a2e6a8c1cb8317353e5e5c18b9c9e5f2cc4797502596624092794cf2916293e367c68f969e473c8c8c14f7b9f1a460a6e0cdc114b13c6e78d8a589f0335dc6bd4f7f93263dfa7c1c9951efd3c564c98f149b3f265478a520fa41e367a778d20f1a053e1e9078cfca313462467c4d9fa31233fa78dcf1b14853c7e78d8f1e9b833c6c6e04eed9ad23bb270acd511c29460668891809f13343c8c0520d995a4832799ccab24193cd66478f349f47323479a4fb399163eca91bcc891f653ec66438fb0a46b32147d84faf99063eba911cc811f5d3c367868c3c9f0b3e146144f0d9f0a3092784cc111e113c4e6078f129e2330347884f0f98163c3a910d2211e193c2e6038f0c9f0b3e1478552219f0a302290acbe12429481e5ef9214a42f2f7490b522997b6485a90ccbd92431462e5eb9218a4572f54915522d97a648aa913d227245948965e7922c9f0b3e1491252279f0a) (ReplayFast.packedGroup 6 0x21dc9d38fcd1dd6396c72c85052576387c7248ea711d645d439e926725a64bbc25a84b11ef94ade80592b71c7a4aa271dce3b1c7e414a9c6c65b271951062d092a0a87f234480592a89f8b3f1446e543da48e233aa1dd3f720c950e609b85ad1f8d50de26e88c2a48f465c3d99246a86b03647b15197a20e465aa19c26d220550c64718817255550be28988eaa85b232c16680fd238950ae2689098a48b232c02792449fa7470493d4e199c3223aa82fc4e90cee4a2a98dc0d926354e4e468813f272550569ca941520bd491e91e81a5248d417e468905f02623f4aa14c0fd1d61509e9a588daa0bf0b4c82f5425987224bc61b54239842079c611542196da49245b752e1a45a3c3c6158c4518b231d491b8ca925c23e246858f87194e48d46388c55187e3c2ca0092251dca48bc6d78b6d2319505617c9414a83f299c22e8a64a83b2bac9e48ae8a8372c6c7e68b18a0574ad481580f71dd150666798cf505060a047725247a7c2491c84f94179da23baa82fc2bb05ce038482f5141a2822372a0ac2b924f1504e633893118c946963c591a4a823239c7759099103a403aa07cf1506f23dfaa06d01924f1502e6108673184550268988ecd2019501e17d90bca80b1e043c58eeaa8072bac79f8ae8a80330e40f88c36a7ff4f9488a9264a7fb3c949e793f49e6f23943078f36a7f73c541bd8f7ea7f344549f753f7a10e138446553f58902428a9f9c1051f9648029f8d0a31232030a9f7d0c9120e497a9f6c4d109d23bac84c87811b494fae464927524e61e2c7fb53e9a4ea258493853d597224f529f3d0991b494f9612d826b1dc94f8e91e81b127454f8692391caa7bf4ecc46e53dd89ca133c77553db91921ecc3dc8eeb099e45aa9ecc63d10224a8a9ebc1d71dd14f1e5c893c6a7ab48cc91653d391ca4a644b68ddca7a32dec5c953cfa09a1cb4463826511b54f36427884b1e3223429e5c8cb009249129e4cf3f1e0e43929e3d233245a3c3a98ccf0b18b631d491b907718ae31c498c53c5902e433a9e1c8e50c1e213c7f153c199e61cfc67a53bf9fc249ea9dec8e5247a06947f1860f11a14eee3c292aaa7731edc3e48eeaa32f465c47353a7a74e23929dbc811276d4bfe97f86c4a76f0d8447353b598ce081463253b391921e4c9c89398a76319549838f76a75f3c94029929aa75b376485e53ab91ce414c95b8e5d26813a56426884b1fee4a8c9568e391d2a3b9a7fecea71ff94ea66798cf504ea09e477253a78c22213c89253a5826e04c495c53a3826e04c482953a19c2a4e7e6a491ff1a8d4e768d388d11dce04c422b90b8a737117c22b8ee6a733232493d894d24ed4e5e78191fea72b234409c939381ee3ac29c8c7b30f723fda9c7d31f1dd14e368cb927ca7174ab471c92a2a71338547765387a6ca38529bec8db18fa4df49c2cc2103b6308a9c1cb1b01fe2c629c0c1d9009e49429bfc36111a5398e46e836111ce212c3e68e629c4f1424713537d985648dc6228ca918b24b846378f89246a342c6538f86a57f237476f8545257e1ad447550efa022232a7abcf5721de23429bdc8c7222a497a804d009080e231a9bcc8cf229a3b9c2ce92a4a6ef18bc89088d103763d5282fc1d720bd4dd62a385431dd5421e84380e311994dce0ea9258a29f453c46c4f69a4e647ac7b453719636480458c536f9a92351c16f82dd11d14db65b690f316dd4dae6338c6526ce1a549b4c41708423b9a9b3cc6718ca369c34888eaa6cb35248448d46a6c7230c79280531cf619e446d530f91b24acc84d81ef261d4d3646580fb26993fee39d8ffaa6c3020c03f8ee4a6bf42fc8ed535d9192137486f50e5a05e43929adc8c909c6437a9acc8c921be13442749098a6af232407a8dff1c0649dc1d892b2a0c7236c02790a6a66f4b147939336a3632324471878525563b4493d50859e6201c48e992629b53299c04b8a649b4f319c34d8c64a63f30e40f98c369c0342f4700904ea14f429c46d53119b6e439283cc36320f14d3e4669065124a4a1a83cd079269e237447188bb2622233425288c7067a0d6c1b288e7263e16047ae912111924b8e46684dd09c2230c0389286a63f41e49a788dd11c64c4446684a5118e099c25788cb01c6451c461931f11913da67619098a63f232c1ad88e7067e22ec46382670b0a41743c984d109d2234484c931f237a236a83cd34f11ba238c33090790c061554468832111ce22ec4648da189be13348eb5079895e1294463826726222334465914711864d3c07186590cc6198446e88e311763f641ad833f20f2236c8fc8053263e499495a8de91c1236fc6d08f6906724b8c97288db11ce2324095879309a213a41d28da7043a426493b925b1b4a403c7688f671dae3baa83cc8dd06b6238c98888cd119612bc25288c704ce451c461934f0cb219847ec907911914d567298e4f254546f68de8da49ffb38d47fe507991ce22ec3c984d109d241e484c89731b494d3e471934f26aa36a498888cd11ba12bc25288c704ce42142c088dd094a231c133833f2361421689790849b530cf49a788dd11c612944638267067e36a485f8581117623248d887c320a936a619f934f26aa23742c088e3094a231c1338da92363236c86f9117118646c446c4da9867e180c4688327064a186c46e85812622233425288c704ce12bc89787c32586)) (q (ReplayFast.packedGroup 6 0x36c477254ab96022c2aa54cec31c9e3baa9a0c8e711564d029d5d3ab1156239aa53c8a9278552967838ee8a947231c9e793fd228e3e3aa40c7bf11b9515e93a8e591fe941269848f8b2092513a906cca7194a4834a2b50fb94ce2994a0f90fb11a14126533904914c93e767ce9480a7a32c6c29c8b18a84348a490b8bcb240a50849e8549b995248347c3949aa94349cc93b84db1fee4aa44665385a4ee25749384f7191b2236c0ed8f70a847508c9c288c2a93f01bc772549da41a483ca4dcd0b1f115266798929ca6db2db45b7936d0b322342a4bc597253d525646792a512d24a82a03d361280d4cb603680772659524e45888dca9231424286910f1fed491e4bb9246a91f1c8434992969ccf43945744e659cca399c9624f5f85aa3d7c46e4f47883a3d1aa44d48921913fa67f4912ea91b238c3fb9484a9170994851548984c244529fbcf3127ee16e48324f4788563d1c9b054878c5a2342a42c8e30f361c0c8605483a17e23727cfcf3127ee16e47b150e3a4d63a8c8714f2f830a062446792770bae4aaa8ddc6150c2646ec4634e0da0320c44860540ba15e2322963c8d30c0a4b1aa28c7bf116242643f993c29b774a046dd927ea8ab233406f9004a8af515ca2a9450a5c3515ca2a92e0a6335154a2b9318a63b5154a2b931ca6fb5154a2b937ca0234044a2b940b28aa3832907d457241d3c36808940b1e1941d6808940b20e9482ea05901124154616808940b23093ca67948f2ea04b3ca48125239a81648e27c5d40b1f153706a058dc09de7502c7794f99a0223e6278fcf1f1f3d4c26a0593089e67515c7994f85a022502c7c2520da8ae48328c0d4552301488680892209f1351547c452dfa8ae4b7a7c3d4571f0d4626a2b9188a413502c8089208a44f502c8089226a903404456c547fa0222b726cbcd9715f951f613291bf28ed401680288cc9b77381c6dd8ee8a8f700cc939512da25a51e626d88cca877138ca1d547784d2099c94c4ea39c6a3a8c773547581be23242bd88caa8e749240989121119e20448a6903ca8e34b5417588e2a8df3fb418692aaa8db441c47386370c5e233c7f988d0a7cf23743df93e69ea73fdc79f8f52a8d70d9c47191e511b951a610f924b238244e299cd0551d7e4ce2a33c2d71b49519646391a7255d3a668cb81af247a3a6445388e6a8c7012c13690a2a8c31e3c8e1545f918a10141d29262a8bb319c34c8c64a8b7488c7d78ef1a8263bc2a2cc7231f1b215c89b4f21830a4442924c13d24922342794cd9716023ca278fd40b1e3e2a0453f8f211f19504e63d941318f9515e66791e919a1515646e8d411f8a34fa6cbcd972023232456793f715a1502e46289bd13760ec44644f8da6123e329c2d385281623629facf2527e944fe1d79262a79723241d293caa4df1edc4b293b91fc249ba9e5c4dd24e550f646288dd1f8a232ca1e9029030a072c46488cf2796230c1d2913f06ca239289fc8c923fa4e448439270a87b0d9446e88e5287a073c89f9010a8374e0ca0d88d0a023232ca1e9011118a23743de88db1192467c70f886d0f661ee41b39417a3d649dca0b90cea87b231446588dd0f7a236c464919f1c3e21d47e293cb23fa230c843943d06ce238a977c58525dd50f646487b90f26437c938927d272250f2a29c80f2555514690791811a16343468293c123114fc68518fc727e218449d1544f947a4d8451f51939e56230a896c4dd225a464aa26cc2103c6308aa23c8c924f649dc9cc93f7288d47de8fb88d0a88f230c0259446a89723944b29124a18b2324798807111860e948118e5b2695366e8518d9b24bd511618990c0a4df395c93752fda5fa20247ba4e1f91ba232470f879306ce238a802c07120c9467e02983a5233e511a70fc3651c3e23248029445118a072c4728361218a239a8bdc7bf11961ef446d805311924e4493b90b1288d431646e87bf11961ef446d80530f661ee4464836706c2099447190b1288e47ac93b8eeb21323b4485d90012556433c83290c50ea647a4381886300ee01b414d88d92286457c8bd5447875e23641d29446a89302d4540544591ba2324a22879306ce238aa22c8dd06ca2394a2287bf1195511670f88c9200a231446e88e50f721ecca2288d9075e49dc8f58eeb1da20d9c47187032555511670f88dd11ca1ef446d8053119240144629445119e4e44858939924ee511e4618071288d511670f88dd11ca1ecc3dc88c9200a071c0e5944500e2052c461939927223cfc7aa830721aa4b5447154459c3e237447287bd11b6014c4649005118a072c1329444a88f0ec41d293db91860764928544591ca1ef446d87b30f721efc4648fc5214642c4a2288e306be0bac18382e711ce4e9c4688131204e40ac7828eeb27b6133c7a98f3f24f55116464830f25aa433c1b091a311ce230c40683a523d63baa869d0d3125a496aa21c46725754aa60c288ce9f8b3f143e088e49c7b232426890dea5df1efc8fe90b111954d069a088e69c3f237470f87bf06ca239270fce1f06ca239270cce571c31387e70f836711c5386672d8e590a0a499c70c92ba9d4f299c2318a649c3f23743e088cb0f7a236c02991c5118a23248fe80df11860e9407093f70f661ee43c990b121be49c42c485790fc24e44467818524fa24ac8cb81a5213e491c91e88e722622344406880f10de) (ReplayFast.packedGroup 6 0x5304468945704ca45e47b288db2362137477c88c2a363233403688e510aa23242bd88b30c3646c47f88eeb2946530c9bc92b69df3239442b8ef91dce2334036885501d63f8440a92b6a8af239430d8241048e4b543fb94c111a223343f987f5119215ec1248707118e22cca2b88dd26ba1e4c46192ab1fda451c7f8925d01d6133488e8ee520d252c49019317211246d49468f251bc149764618ef91192231c7f880eb099a4974792804b2582236c29b900b1f1a3fd477388152555497692e8db3219607dc7ac4ff1a3624cdaa2bc07111864d7446e54c1919a23242bd88c7222a52fc7b2925f00e223749ae88c2a97f2334463806d297d52d6a5a88dca56f23943e588b30c363e3442a934f119e18b495b54a39dd6402ca5184d71186037c99b54bfa97e231a9bcc8e511664a1c9a7813b119e234440c8f8d0c5a4de2834d1071eba071483454bd81d649eaa5ac8e5094a12b425788d9296a236ca5e94c10fe61f2ca2b88b30c3616049ae88c31fe2447c8a3912f22aa531c3bf91b49fe3239430d88b3094a231c25694b511b61f2c8bc901f095e2364a5e9457298251c43f987f71fe24d7446180710b0212848e1888b21123b6c7758ecf0faa3b3489a92491cca0d841ae8f5d1d5251b4a624e658b0244d49248e650276233ca43911aa38723943e58581238552fe09d808f21923c94a5f51c3a4062322732c581269e04d407580df226a23248f28f8f1cca0f2c8e854c584c23d9488e83012519531e11091f09d53233c40b877f254210fc9554ff18b022394a5a88db0f96186c7f88e571d52230c26a908e9caf393c72b92c49d53129425684af11b22394a5a88db0f9652f4a2b94c11fe23aa44688eb9298e133446454c7a8e21fdc2c084a5118e01c489a9249298e1fcc46d87cb0c364b14a62843d238544d694380eb2269531e09894af226b23243c9927a9d5323942c087cb0c363c9c26688c89fe3239425284ad095e2364a5a88db297a53043e58ff128ad528e1ea84d50acd3e3647287211f19530e2988e4f0ace0f54461807101be4d3c467850311913fc625288c70b021fdca3888db1fe20f542ab88c300e2037c943934f2492233ca6194c50a062322a61c43d23c93fc62c088db0f96186c7f88567099a23227f8c4a5118e3adc2c087f70fe61fd4a3888db0f9612bc25084ab1166186c2a78ff11cba395c29794c300e2451c06f94a3269e45e446794c5084645344758ea922695316950883124f5530e86f88c2a98323943e588c71166186ca3b911f044241544645159a25e451c9605409a25e159aa2bc8c711ca22cc30d88cd1f861fdc7f288c328ee447c11091f111ba16043bf91551db63f9c7c1929fa16a428a88fc93d053552f647294b511b61f2c459861b11ce52f446687f71fca212c46484db223e15ec94f844328ae49caa3acdd7229d52f647294b511b61f2c46c88b3297a088482a88c8a97b52f447288b311ce52d446d87cb095e12b425288c70c360a6c9e7917928ee3cdc80f884b109a51c43fa87f30fee2344a39947511860f54464857b25c60e948e18566a8eb129446387f70fe651c4459861b00e23cec94381cd063251d407580df1eba4b14a3691c328123ac2a5ed4b511b6236425284af297a45642c088dca2cb203c37a9016a2b32394459861b0f96231ca3b88e7294e23448978fe325323a843939473203e456403888c322ca51b40e48f5ca2cb186c758946109ba2322a30cf8f1246159a8acc8e50c3622cc7f1884b253223248ac85672946230c9e583a528c14566472861b11663f8c4258fc91fc152fe943811711924b8c7c754bd91ce23943e584ad094a231c25788b30c3651c43fa87f30fee52f4a5f946d0cbe18dc3179121119e2344a57915922f244dc89787211f1e159c8a388c311924f2c1d2883123863b7c8a191650e8a52ec8a8917500ee4d8c92c5159894a231c3fb9471295e186c45987f30f9612bc80f884b21723ac48ac818729824d3c08592c5238650269008449236153064648071218a230c7fa93caa2b322cc46387f728e23cec8f780ab22b152fe472861b1166231c47387f30fea1f2c7ae94bf1096213442788d128e6530479d940900e20f5446154c1830a23244678811256f3fdc8a692aca8131fdc3f994711e76446403888c309e6159c8e183a5119152fe472861b11663d7446388e70fee1fcc3fa94710f9645e489b912f0e4252fc8069131281220c44078811236a3b9c46790b1030a444495b88d0a97f231c99994bb00ee497ca5f924928e6414c23188d0a97f07347e354bd8af62322a5ad4b50b022372a5dc27929754d269a488cea97709d49998ef91dc949be4268ee69f8723343fb84eb1f8552d625784a5118e0994472861b296a49bc46687f724c23cc420688c30096428a937d4b5095e129446384ad11b2099410c829b127a239c47288b30c3623248a488c327960e9480c946b1eba51b4317912111a21e143c79275207649bc46791512973375c6c98fb903ae4f22937cf2500a649bc7c75149a292231aa5bc885219d45664638f5d207651b4317912122b22342a5ac8e5116612b425784a5118e23641328219053624f4473948111ba36844645159a75a456488a8de521714eb66ed93aca96723949dc8eeb10963f8aa58c8e511664f9aa57d2e31191422e45d908aa95b129420292629b63))) (q (q (ReplayFast.packedGroup 6 0x3fa47c74fff9ffe2312989c31f064e4c4aa35d46b11a64a7c87780711d2f3a5c46350efa8d6234c46e85bb1186437c462529f8fee2394a3588d30b6a237449d85bb1192479446283a51ffe1294461929f118d41664569058a32b465487752c991a2402c8d392c912de4ae29a1d343119551ae3fb836511c9452e46e86bb20a93d7e7af91daa86f0b5446d4fc59f8a2372a3fc8c7209a519270cc8c50dea109c9294e4f9c9e386295fced9257d365e6cb8b129e3f3c7ca3f4ec589e6230c07584ef119952fe9e7827111c93ffe2578fff11a55316a6288e6a943528446453ffa7fe231a815d02b11954fb69f688dc9b4325746d052a59d864a92a28d45111c94dde31b9376a62f4c5c4715337a66e232a99ed33d11b9529ea5388e4a2cb4594471508ba116234aa56d4ad118950e6a389438a8b351644725463a8c6231a98dd31b11994f669ec88cea33b46744664e0d874a23129b1c04926c54d7e7e2935ea67f4cfc465508fa11e232a7e7c7bf1f9d523e429948ea5ab4b54706544ba8963772790cf2111994fbe9f788c6a37b46f446e500389ea400a9fdd3fb118552668798eb0a7d34fa4464524fa49e25e48ed4fdf91722372a18c793200d44b6a0291bca8f31ef494c4ea1909e414a8b9cc5518ae45cc62852e391a6161445791049ef7234c2c288bb220947c647287bd114e44da87cc8d3115a43e2a39c8d30b0a3ef2893c3d124d545c6a11917111b53f0e80e8347203e3f8a80ed471203946268c48d0ca98312b49315481a90250f2797cb6d24922dba9fcd3f9118d4e169c288c8a96b2394459861b094a231ca5a87031e5e239ca6088cd1f861fdc46191271fca51cc8f88f831fce0d747bd51f1894a12bc30d88b3119a1fdc4638fc31186449ca3b90a3009647c446d5473a24e3b6ca39858111b951ce45990e8a24f1efc46e54c191ca53043df88dca2b34b543fb9118a68b01c49a254c1a9823cbc47388e51166186c46e858106c23d728b9cc4f284a41da952ceeb2952394c95254c1a9823cbca5a84ad094a12bc32e9172a36b233c8a692a09deb4e54774517391ca45cc77a87f30fea239c38188c71166186c46e91f121d21e4446d8265236a4564798807111860d741d384d525564c5c822907f1db6453474d91371eee1ccc9798824a36b22cc30d8f2500a646d41ae9316a2b3231c47291f111b609948514ef591ca22cc30d8fe31166186c46394771dea456489388c2a2b34c848ac88da9deb22cc47387031ca23b8477a835d21814d1646183a726895306a5a94c122e547c645988dd0f221ae48f853b99e4a014c7c754c19e5e239ca5a8703094a231c25788e51166186ca6093b928e623349718ea110ae214ca3c88d1253204c496a88cf225a3d7489388c301d640140c488c90f3650c47f0512d8b022372971c8e70e0651cc46688e51166186c77c88db2642230c26e88c8a7732394459861b27724b8c3df88dca5c7239430d88b31fc63f9496a92e311914ee64728ea128f24a6496a87f725c62322a3cc5531eba232470f9478a9833cbc47394b511ca53043fb84d327723a8487e88dca77323943fb87031166186c7f193b906ba3deaa39c4d311ca1fdc459861b28e63f8c9dc835d1ef551ce47287f71166214c7f3835d1ef55306a6088e51166186ca398ea121fa2372a39c8e51fc61efc46e54c1919a129496a94c111a218b44679473124a231c89688c8a8e7231c97188c8a98312bc25288cd11ca197445994b50c3653044298ef911b64c8489388c2a983233446388e50fe64b54a608131119e23243cd83af1fee4e1277ccef911c94c8646382652291530697188c89e5f129446384af11ca3cbc46894c125aa1fd43f987f7119a4c84a398fdf29324484a575499919a232478c92e29fbf231c47287f7119a22cc30d87b7109645e489b872111b6452446184dd119151ce25288c7119a51cc97188c8a64345cca5a4ef98f961c8489b534580e2230c1ea9344a98353042c088dca6a3233c408935126915306472861b116653047f1884b094a231ca3b94b50e0612bc77c88db22e64c847ef88c30f063bd47f38e5122b2233277cd17311ca186c4598fe31096231ca3b87032642230c7ef87831fce45244664fdf90961c0c4598849101a3f7a990c4d509e24c84a5954c191ca1efc46e4f2f91ca22cc30d884f1e5e3f8c3df88dca6433bd49904f2fa96a1294797857b11913cbe47288c90c3622cc46387f70c5e3d7496a87030f360ebc8b988cd25c644b492489251e5e4d22a5ac4af094a239446c94b50e0e092412082472982239c77c88c90af65264a5f8ec5286d526646388e51166186ca3b9498a97f231c46891150af622cc30d92d50fea1fdc46694bf1eca3b949bd92651e023cc40388f2528e6230c97183a5229651844678ff3259d50de464857b118e2394459861b2202529c427862f119a1fcc8bc8f5d286e236c8a488c3074a1374a355437a0164564a1b94089d8b239c459880d25563b1484e4ff181223c5aa4cc8e51166186c7f19017294e407c40888cf118e234488a8ff321724dec0a0813129313be647287bf11b9530647294c10f7e2372a60c8d9296a129425794c0a3633ecca4d8ca728af48d47d8941318d55306124870711ca22cc46494c121821e4c46e54c19192091c12082490e0e231c47288b30c364b543fa87f30fee) (ReplayFast.packedGroup 6 0x46c2794c8d1011e42e2a2cc61128b1387e4368e1e9e5f3c941ea93e511b53c5e03b8a552472458ca2788ce9e5b3cb44674db39de648e47bf8a6714ca43ec6d98f17118d39466d28e51213140966cb90251e5e234479493d116693cbe6cb90251e524e0c5994d979e3e2c046cb536da6da3cbc4665171a2e22364a11916911b540965959024a5f713b43fd92609d673ae475988c91fee4fa2920c8e311621fcc92050f791a6181c87b534584324d149af52f9916a16147df52f59da239ac4678f7710564bd497c92fb0ca2192c7148e4b0a32431c87283871e0613da985c8c511c61c0c95585d126153c7e78f944d95563ffc55453359f163e4c7ca8a7f1b5248e26f1c0331bc64cd49285169a2d251344615381a702230a755ceab24d1532e46d8c7b28ba4832750c8d10c7a3a82a64c8e510aa44daa43c0c91d5309948514e6588ce234289ad06d1f522ccc9c18b22a84b312462e8c5f189e509462151c384ca099c46d88e5221e212c9494f5985a63f527f5c8c90f2e15f426d8fea9b633cc46d84f49895a1bf47a450cb918e181c30d88d11196014c9f2528391ba1ae43de91da9c17181c468525ba4b6382c941520d9bc24832728cf8f1ca24b02906cf0b1952316c8b98c6f18d648d4911920c9bc33284a418c9e9f9748040818fcaa963465c91e900ca0d349ec72c8f6ea4bb15f47c74db1880e4192a1ac13928693b1646382652207440c463543787a250dc4655353a6a62372843d0871d8a232a746cc3f246a316c63750bfa09a1d3c85f911ea03b40747465059a0b20d94469511da13245027dbc8ab0f2646f27ddc1a524f9477645591dca4a7231447186f524a63a6c7dd4fdf91c63f7c37f90c0a0b30b8c47190591f6d42764678f5521ca49ea7dbc2e311c63edc84e90c111921e4c46e52b78f26237284ec8dd213a0b8c177815f1f6e4adc88e8fff11920744a39511d9192238c46286ff23d216143c990cf223a231c133836506b6497c7ae88e71b62224492e829aa23b16144628365208d497685f9000a56f0b8c47188dd256e233c84e925d223a234482e88c8a23b3fcc2c288c8a4bb0b8c46e8fb7256e05640a790bd21aa232295bc2e31f6e232446e88e30f26433c408835b11cd4f16471878527894de63c990cea48b491446d4db19bce376c6d8509d85c6238c46e909d0f26232284ec8dd0c2a184c2d882e311c6231484e937906b6239a9bcc2e311c63edc46380c91ffe433c46588dd119247942c2919f257a236ca61c8912379528e9ab8f54a13b185446382670c26232c8a3935b1185405e4718811115a405a883c1bb220e233c32488e6a983231437f94c0a7e716148f2879309d24f249cc53438c2a3ef2a63c35d11cd434e40c92aaa7131874252866ca2ff239430d87bf1fc53e064738f8122fe4e228d4d1ef2351381e46d8e071c16434aa5fc24911b20ebc4624f5f9f8a3d7a958c8e7201a25e49585097a4c2425c80e88e4a09b4134a5f88c6a8db108c20f90929c1b3ab48a653f99e8e42f2a35cfd5250138269678e09217151c6a38946b094a23126f4ceb11bd24b3aa04cc51284a313a9a2c79711b151aea3588e306ce234a877d01f226d414e82988d0a8e351c42da85bb28d6238c877836311ca231c46d8fff11ba4d147e2836704ca234ca0493f9214605344628e0d28d9502602994092771431646c93cf85f6091493c4dd1a7924fa29a2c8dd28d6238c9a2941506ce234aa0ac58511914d1646e94710b6a16eca3590ef118e236c9a293b927f2236c46393b91ffe505413290a29d97237472d90991dd63b2c6d2541591b6231c13288c7118a053446d93b911c60d8c472946d06ce234aa36c8dd1ffe238c45a84ad06ce0d7449c8f5d11ce51b4317863711a2233c9f282fb275a49e414d9019217e476a9a2d4710b6a16eca3588e321de0d8c47288c711b63ffc3df8869119650f47ae805311a651b49fc934502ba4ad4462835d1272099447392650c5e18dc46888cf032e50548c388d8a68b231c3df88cb00a63ffc13290a2a7f3231c7ff815704ca428a9f2c8c722a24f94135806d27f146e64688857237150262c088caa1df51ac2de85bb0b6a51c487788012811414e427862f20a53a5e2c288dca123407c85c540991c650241b1836706ba24e446988e711ba42442c288c89c1b161446450919ffe237484888cb11a622d44718f5d0c6e448446781871c1a238c31b88cf030e448446e88b528da1ef47ff8e9705f64eb493c88c5203241f425291db1112231c85f915705353a5e74b93450c5e234489088dd116a51b43de8fff1dca374489b9013279e231c04a88c52172379414d90bf218a4cf26e8c8dd203e222485c91391ba2379c85f829a9d2f01b474b534580ee3a5a848c7bd11a622d447185811eba51b431786372242233c0c39091268a407c85c8eb128c20f6489780ab118d4d1647188cf030e234489b9013279e231c897807728c223149679345222a236417d93ad24f20a6c80c94c6a12305ac848811702163ac480f913720264f3c8515091a122423c9a192c5118e230c9f9901f22ad5026471940921394fce9f988d09c1b05ac06c80e101be23244618e0d24ea49cc9a58ecb2792396c9bb8eeb294b0be4a5253f382d63ac407480dd27e542761b388d2a81312b446250efa8d6238c1b188e4a93f01e4a4f529f9196)) (q (ReplayFast.packedGroup 6 0x2044aaa90cf0f262372aaac8d3119e21cc81d858511b954eea9d88dcaaa704047335551919a51541a59146aa3348b4a8c554f91a6161482d4f2791ba232c47287bf0c1e15f46d08e311e4e5142a1ad435119955363cb83ab24e5552e46180e520ae4942754c0531d51417e3c787c720bd472e07e832b1d6141c68389290a99b5004a6653b1a762192aa4ed53b11b954468c29233245a3c3ca7b8c4518b2545463a92251e6a48bc8d8918d18aa3e6c9058c3f1632500c98f81012a21516e91b8fb3282631baa2bcec726da3e1462b8c7128ae516c94894f529393b4e8ed900123d649dc76987b9239555264698fff1f8225ac95e53ef8f7a3f3c46d819127dd551e7c9944caa8b4ed4746500986c2402446e4f959f163e52703c2cd1c0d4586467863711c620442229161203a405aa94c0532a51550e46e8791250555069408191018554fe8a39175118554f663d8e8ca87f234442787f3287d531e88681c92579381e70392b4aa7722f4471953b11ca229ca63553b917a0d8c47155399646540c5c85429864a50a2841d083124e4252a9bcf912a6d526ea4d9224aa6f4894910949ba93648ba7cacf931f2a2a04a8ed41f247154ae91a9290aa5f3e4491054e79e62103420388c329ce236c025952f2a56234aa97d52f0b6616bca8e88e3117e49bc46e552faa5e103446194e711b6012c2038f312a5554be798840729ce236c20688c3009654a4a9788dd28e62322a9ad0a52a672364a98c8db00960994854552f91a6547447188bb11b954b69b78e14a933526446855299ffe54a2a95c0c9291554a613290a2aa4f416ca635009a012234aa82d50511a55496464927324ea3964a025125909a4492a8ec3672a39423684688d29fcf3f9c46e5523928a40caa8ec3632a394236256908caa434864a84551f947a3d1c51f505ba0b6234a85bc8db05a60794875525b9196236c166925aa0b722a482d551d91a6239430b840d1186539c46d804b080e3cc413290a32a3a22a47e090b711b954761ae88e6a9cf539c46e5289a51246c2a8bcf9b1e1e4634a7b922f188a4894a8b53c7a9f24f1ca7b551ba9f23e947d38b3327063e6aa8ccf111e1e53b4a7b931caa2f317ca8acf0b18b645cca89cc751e6a46c2732ce651dcd54467818ee8a447488ca7a4ef991ca213477c550f964641ec58d8b192442151ca01550da40a487c5d08b911b3253e4910907b1f49542e8c595099e2253b2a83cb1b26ea2c629eacfa51e1e53e49ea55058af652d2714c8d3116e4082a5ac8d311ca22cca5a8fbca6334c64785940918b638a2a81cfa529f14a2662a94f7187d525e2679496a8ef2394826947712fe4a22a80ca3d085628faa7fd22d29fb3c3ca7b5255a192246c92a54fb83ba49628c1ce6514c93c3683d8fa529f22e4491992191e2253b474694f71e1e48ae916922b179248bc9c1949b9f3646327cecff70a59532e47187931fbd45c68b894caa41b45c49065173a2e245caa26d44d1f3937866f0949aa5c345c46f092e0a63345c46f09318a63b378498e537d9bc24df2808d44d22e23784808536da6da51348b88f0ca0eb4db4a269074a41751349055185a89a46127c8d44d1f2141de8b890769e6737847994f85a6da51347c24f0ba2e23c2a96fcde125bd4826a269208a44f4db4a2692269e1345c4784518da6da4632812d02526da460a7cbd36d204a3e5aa7cd36d16ed53de8b88c2aa9eb37846524d979b2e2caa78fcf1f15f153ce6cb8b2ca9e34db45bd54efa6da2dfaa76d171185953ae8b88c2ea52337846534ec79bc232a2764cf1f15ed3f9e6a78f80a06344ec3e693eaa9d3316461f8e2998ea38a2732ca671b523992a71cedb1fed4026a5a908aa9c30d8c47254e7a9ce5384804835b11ce22bca7190b71f7d538e1ad88e7115e0d8c2d785b324df238c46491e50f26111c860500984ce103446184071e62428c80491bb216a232c26d88c8a9cf5384209840111ca22d4a73926f06ce0d8439088e329c6239aa73d4e111ca185c3de88b5081a230c203841308023cc4a73904d0e423b9ca748fff088a10dc9fa90a3201242d446584ed09a616dc2c094b522fe3d7481888e31dc20d747f388e727ce3b24763888d252153a630b88b528e62322a73c8e5116a185c203840d1186104c2008f31226e4a642db87f7216a238c1ae88e7109a213c77388d11dfe539c7ff9489a912428aa73c617116a51cc46454e5947a48e2a49c61321195386209840111a653841b2836706c2239447188e729261c84a71c7f722ca3b9aa70c8d308261004937c36506ce0d8447288e311ce1ef4a4987f71bba459493754df89e213547754e8d9bc231246228c5f18e648dc79a949b263a329ca048e8ca3c7478c46454dda10e039446188c9074a478aa6dd087262223242c2927aa9b32c04a1154d79ffe42aa8d4d1a91f8d535688692bca867441495e8fff2865471e3c983a5219e14b4933880d238d377e6ef8f54a9a70744a1e54d199e633d4148827927c9533e51e8917147d399e7338aeaa99b30fc714cc55236337848d851699196014c8e2545b9e36516aa11cf1f289a4db48b88de115ee2c3c593906d16f62e4c9028f8b1f263e745798b0b16463e945bb8b91246648647888c2d11a22f2c6d4922d24723c3c7c88c2b244231147cd8c59231a31d49178f35244a3c2c62a91b198e2) (ReplayFast.packedGroup 6 0x18bc89088cf174223445e58da924264c247848f93289a3c7c86488c312960ffc20792d72a6610ec3818a55147e314491c8f911f3252ac5888b29226a53cc7d594f129de2e645c99211240a48a48c58f131e2253aca7692db18923174a61934f203a0bb493793f316024f2c2748ae911962cd4a0d9422a987234c471908721bd54ce47188d3119a3cc48fa9287210e478a864c8e311921e4c4698585118a539ca4e953b1e624324223870311b254cc9a7901d0692433ca619530aac315546d05533a10e4792864d49d118a539c46688d32242238ca9d8f3123ea4aac9438891210e43248de91172a654a2647288e32a76234c466844520f2110c80391f520663da486450f191c623243c988d30b0a2314a7388cd293a54ec79884ad0dfe099c95e91f5255644844489287210e42c486f91171196230c46c90c921da43c2864cfc51b49527646488c511a65274864847d208e161446e50c991ce0d7486453d5a9ee2c8c9ea554d81b240946cb906f29de2e5c9038f091b323b245888b2720da53c45c9921d24523c4ca75920523163c44a768c49242a421c07093eb2a9a2c0494450c9a1922372944c8d918a22c2c7838c5d16463ba47d2931f29f2310c5c88c59246631d49168f351e1e4a22864d0c91aca238cab08fff1502239ca4e8fb521fe232446288d329ce2e242c287932a923f04a6392bd11a2186ca2388cb166a34149c1835b20d60a6452a8d711a9e3bb49b788c31c4a233c5cf8d99261631449c34ef59a92351cab4835305b20b6c7818ef4a70f30045e58d9720de53bc5cb921124523c4ca7588d11b524c247c9944d1e3e2bcc5888b2720da53c45c9920523163c44a768c4918ba40949038f0925b6458c4698b011c7a46aca1193869c4b252c46688e30f2616148588f31269e437c7699277203a13a473685cf290a430486794170dea3b448ba93b11eee38947158e4d1c8e20aca4792fea6df231446988e326de0e1c86f536f91ce527446488c511a655842c2954911a23cc47e090c9288e186c465804924aa024c6008bcb29ce2e2459a93831b2e41bca778b971aca3ed487f835b1ae23bb45408da926123e4ca268f1f1a9e295406280c720d624f446688e30f2642c46828fff257a531c9b78e1522ee111c21d87030dea28fc46c8c5124723e447cc8b11164e41b4a788b93243a48a478994eb2396233c5cf8d990c664f6c46d8c7b0f7a415435e8b012ab9472e46588d111c61e4c2c288e7119a04c49a7927723ca47ac80e85cf219e472c97a51778c36232c473949d298e238ca3790c125564074437934f250e45dc71888cf032a1744985928d22562364ab291fea6df52746a3936f06a63d849ca9057273d4326473835b11c95586473835d2ac1434e81385cf210e4fa280dc18720354346466830f06321e4c8589064aa87037ca4e8d4706a64e549cf81e12a963d84018936eaa5b351c9cf835327294f6e0ec8bcb11a24e0c6cb906f29de2e5c6d493091f26513478f8af316222c9c83694f1172648749148f1329d648148c58f1129da312462e80df009240949038f0925b64f6c7b08a55160200c4a11952caac70c3c18c9454aac32a04473949d1f6a43fc46488c511a63004a738b89204a3cc44718d652ac223445e58da926123e4ca268f1f06b623946b88eed2ac6341449e906b11ba353c3c985852a0a232c59a93831d52365c46d8c7b20de550c3de91bd29de23646289055172e520c9038f0921a2233c5cf8d9922c64844579922916223c4c59394eb20da4b6ca788b93240a462c78894ed189231747d190d3088e11148f486f514aa531c88f923904c23e449108b0d16463e94a7c8b91246648b478794f7188a316463a90c9118645d49938e8d1c2a55a43f9905ea1932314a7388cd11a23cc402490c9222a500461f8c55236238546a3835305b20b6c9ca8ee91e0647ac9b250d391ce527446488e311ba3cc44658ea911b61ef482a94830b0a550c62888d90f2646f463d88c529ce23348588d4f20d624f468290c128de434c80e87f3250e04e409d95671186252c8ba8f01264e31cc91b95691c2a3784948923518de316462194011eca55ae8ad829aaad3351c9b287d109a23e72ab3c8cb11ba16143c988e7009243240c58195251a42248ff8e3d23d65596019954aa1a3233485888e511a2239c79881b9269e407486890c1088e47a485f8ddd203e3b6c9c9928d272e505aa82c8e511a6186ca82556391ce0d6c47288dd288f231447186ff11a612b4a4e88c929ce233479887930b0a43049559021257a407430d886f119642c49a788cf0b9a511c8a588daa88f539ca2388ccaac3238c473949d1192231446994e7119a3cc41ad88e50c0e541446588dd0f2616148588f5d1f7a18b422288cf2182557e80e934eaabb365c83794ef172e4094908921b1e123b249848f93289a2bcc5888b2720da53c45c9920523163c44a768c49242a2c2c5918fa529f22e44919922d1e1e53dc6228e8d18be5454912922f231a3e6c9108f91247228f451f842d085e4d9a9e3cd9720de53bc5cb90252422486c7848d991d922c44593906d29e22e4c902918b1e2253b46249215160249d4585850d0a122c8c9b38fa5278e3a32a9bd2392a6d556e42587b31bb9556680f83431fc5555e469857b2647186c7ae537ba4b24dea7faceeb1fea4c8aaaad53b119e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23446d493091f26513478f8af316222c9c83694f1172648749148f1329d64b6c63e8b0b16463e94a7c8b91243e462c78894ed189231747d188db2466508c916944f1e1e4ed4639937ca38f230c8e388e2a67f232c462933f2a6a1554471911711b2237446988e31f8a1f0c9ae9531118554d646988e311ca3f04823826711ba1f0c46d914926ba230a99fc8e511a623144718fc51196432446686131f7a099c46e90790f864cfc81a95351185460e81c88d2a2eb3c9423b91509d0f4434772931323ed4b0646592c112a24b12995c4252655510e473835d28853f2e3fb9260a67f239446988cb119a184c7ae84eb25f644349309191267e407446d826d20663f1416782c9258a17c44688fcb2931510e46588d311ce0d6c472861b11c652d44624f9fa73e3bec9b250c9a1920d9c7cf549da32e49f2878d08727d13f8646e84df1fc213343c093e69f3f23744648f9f119e366476488e321e220444629163173e5274a2191951aca54ec7da94e7119a43245c490251e621e4c2c2857d0b1215e4a2992ab06c2433c6018b3508763a1c37f87030192407452a8d0518a250f47c5836511ca35c46a792411f022c0458794f320de53bc5cb921124363c247a588c3080a0ffc8ba8a811d8a4b5c8c18f9311b631ec91c944d264e3e445799221161641ec5948fa929e250845c98f13240a53ac89ed2db1e193d2e46788cd01be01247a59287249240f4950863d0c8e3fdc28688d10f9a44f48e195409f3f23747cf90c9118a539c4668185293a510c8ca88c911c643c4a9d8f310f261614a298365019249f4a4081a511a23a3c88193d29d1f3e7c86488c9288616148ca88c529ce23340c290f12a765274064927d247a06948cb8d6506c2353c7da83651ae23e04a4088e30f26514c2be8b3518063cc480e8e8f0fe650e48338f3b23b251549fb8b0101c205dc76288c3283650745d088db18f6252c1ff91751f1a4fa2a29c8e30dea514a7c6cbc9118a539c5c490251b2e41bca778b97240e3c247648b0f164e41b4a788b93243a48a478994eb240a462c78894ed1892485486480c906c20d9487892d711a22a04a9d8f3123063e3499393091f2651345798b0b16463e94a7c8b91246648b478794f71d1a341414b8ffb24be47048984f9fa1920d94472549da8862324465857d11b9510e46288c911c643c4a9d94e7119a4324a21949d119e20447cf8447019223743c990cf1c3e3da47184f9f9192527446788e321e254ec7a1879311b95276a4e9443118a232447190f12a76539c46690c91e623e7c37a9555019252041b28e3111ba1e4c86788851bba440e826847f228e440c9444f9fa93a2314a738f31119a43240c294431192238ca9d8f9f0f2623727cfc8e3218242c4833549da886231446488e321e254ec465949d119e20447cf844711ba1e4c3df92411b4238c43e68f9c9f3f238c878949d119e2324a9d8f430f262372a4ed0c9118a539c46681851192238ca4e88d102623e7ca86844724e61e4c46e550da93a2314a7388cd2192061479888d1026243c446488e328863cec803879311b9527647190f12a76432446483651e4d510e864836511c9497e468885d24be4e34a2150f1a1920d84473551791a22f24a83922d2a2d432646488d32192161446e50c9a19243c4540949d2a763ed446488c511a63004a738b89119a3cc4a8688cf173e36648b186371d924af47ff84ad1a0a29541b1835d1f1623946b888dd1a9e3e4c82d9557289a23445e588cb166a2bcc6d490d127062c4491c8d67164e3e447c0906d244253c45868b93164648147d2918b29f23c445c894ed246648b478794f7298633cc67a828b0e861d14a9f54c3973e2e246cb906f29de2e5c90892291e2653ac6248c4518be40949098f09242a5454912922f231a2c047cd55338f7a421c85893eb24ea1e2c42587cd22665244949550da1922a0446488c511a6527487894e7119a54ec798818729c23f1c4a288e520b623446d493091f26513478f8bcb061e359c6b882e705d20c1c80e8f9f1ec63ed46008b89204a23746a793f501be42c49c18b0111861e5c3c58d97161e252c1ff840f18a2507459393e925ae547c5798fab27922c2ca779377226a2c8c5cb92bd2aae53c490384ad2a522cd45c98f091a0a295446d8c7b1f4a48741ae923929f248a47c08f9117223c4c910950d29d63e6c8c592db231a3c4491894ed245a31247878c5d29ee508c7468ba128ba4faa9fac8e511a6232c30d87bf21fa3f047c7904d27e9538609888d120b65382864d53b11922314469847d208e161446e50f19192234c878858511b9557e9148f12a1e343c446e5555919a407441c90b1269d43c679888c9118a234ca4e90f129ce238caaa9505119654ecaaf92bd0c6e233c466879321624d3c80e90c1219e111c44891611c614a2646d88c30e4245d28b0c7b90f66505aaafc8c529ce232447195552a0a232c469949d2abe1e4c46e505b91a6181c82d555f888a233479890b1200e557c8b05555a1e2238ca4e953b1192231446994e7119a3cc4aaa834d269e237484385850f2642c4465861b1f7a110c8f150f1950243c446e54e5a6123e4ca268af31f322ba47c8817129c943c646294e7119a23946b98d6511c65274a9d8fb51192234c6008b89204a3cc42c2879321e234141ad82671a9e3e0494492bd20c2) (ReplayFast.packedGroup 6 0x510c7b8836711c53d4e46488cd02623f1c03888c3074a4fa42ec8e65a0fe255c8634f71a8860d9ca218f711cca233c46e93b70f2623229dbd53b276e433a9e1d14d26a23baa97dd2d72845399673288cb119215f446e4e65a8860d847b88e6511ca510c465953b2192239c46e87bf277a3f2497d8185119654ec7b888e71cca2394a2188dd0f7e4f0c46890c9277a3f2497d81310192231446487931b42435471891db219e4f2c93d87cd110a230c7a98fe328964a2c311869f2642236a97dc8e51196233430f92fb29654a2680f91f6a967232ca9d93c311ca187caac94b309a64a22a9acbcb11a236a49848f93289a3c7c58794f320de53bc5cb921124523c4ca758af316162ca483694f1172648148c58f1129da312462e902524263c2490a94232a6a3bf4a57ca3d147e5404a09c41d1dcd3dc6a218f7106c2239a7b8c8dd11963dc42be88c89ee33dc473288e50fee23343f988c52886232ca9d9413019220e44198e1f11ba3f249f394af119e4b044649561200b140c93d54bd874a3e72960c8dd1b4a1f3446593e723b6233480e8e511cae38bc96088c300e252f480292872942492422092a0a583395c46792c1231e3974950841f084648eaa57c7f71196233446e88d1203a06140988f211e7652bc4808f351185504e46e953b2826233c7a1879311913a3e31b866ca82723744628e6511ca1fdca2188cd030a40747b888d102623cec79089011186232ca578f3591921e4ca054f719cca54ec79388c89ccb0d94a214ea794ca3a9c73255559796365c83794ef172e23446d493091f26513478f8af316222c9c83694f1172648749148f1329d648148c58f1129da312462e9025240e3c2496d807314aa547ca1152c5aa5e3e6a6e0ca551b814bf6473885b25f94cde99b88d1034a04c446592c5266e55529eacb0b27a93a2e80e8e8aa5fb239c31e9072aabf557ca754e8b9d164bf47b85443919654ec46994430b0223727d1cfa31e6a504c639554591b631f4aa2544391a6232ca218e8f25860d8c472861b1eba4dc431788d10c6e233c4659087119a409c03888c309ba23229b8c8cb09b62322961c8d32886231446592c311ca186c7ae862f11a24dc431b88cf1d1e061c890933f1f1e443496288dd253e42347e09047127251dc9fa80711186423c79788db275a099414d9483249651a4811933ca7eb3f1c80e93f4a8ef232c46988e50c363f047de862f11a218dc46781871f1e3c9446e947127ea3f8ca3b815f1112454483e82fb24f14dc64699443118a232c96188e50c363d7431786371742233c99f910d258a237494f8e8f1802432446694931f82411c9308f6f1002397449c835d267a520c46e92c51ede397446688e524c2200484c907d1f1a232c9f388031502425c4689113170e3e3c79288c926e250143c0808f012a3c1c7708ee325123dac89b915706720cec35193f705363c8c97292e924ae4454a3a90cca59b520c89b91430d4639cc74e86c50e664bcc363537191a236a49848f93289a3c7c9628e5d1f1a314446c948311ba426483e8fb51ae2359c7f388e511964f9c5e5902524263c246828f8f1e4a2ccc4648b01280a1e045878f070a7e3b84771937129e64b3489b915718ce2c9c83786a327ee0a6c83694ef18fa3794a788b971ed62e4c9088339240a48a479192e523163c4c78894eb29da4b6c62492dd18ba31cc92b951f297633d486d937d24f23c3c52a922d247253949198f9116162e44a1c9502a4af23240398dd31186426c92b8fb9074a370c7b38d951b4600d2961c3631d1d4a7e74788d311964a7c30d836311c93a3e74788cb11c6510c99f88dd1b4223228f9ce2124cd3a3e46e88cb11a6238c94f86191502180c4688da926123e4ca268f1f0c262e24812861b1ae623945e59443118a3a3c6b2933f1f6a300459988c91602445c9ae91e5240641543c98b0f11b2314446183ad0746520ca79807120de53bc5cb92071e1247cc7ff8267257a531c31b863b224222644488897119e2e8491d8fe7219e4aac67a9211203a1bfc2209229269e3f1c6828a55147e3c4c07494e529d62c2c96d8b2920da53c45c9920523163c44a768c4918ba4b0c29e8b191d62508c98a8e66a5872f2c8128b3311a236a49848f93289a3c7c58794f320de53bc5cb92071e1248449148f1329d64b6c4658b1b2586508c79283cb1cce429c16488daa3e7238c46588d311ba4d74461807111921e4c93d90552906445c46c91e500660e8c1d6920311a247cca3188db2296099c7f4915b21464b0c14d91c11e06480495e8449210247d4467934f003a4dec6eb904aa4032344851910d0c6e18ec8908891119e48ec867853d203a3ac49a7931529b600746c9937aa53f510c46988c51d1e4cfc4658f5d1f7a52d47e09047221a18bc89090791d6223747e4929f1b42232294fc26711964b1494f920111b61e1c8a4940b11853a3e469933f2886232c86488cd0c263a3aa86d47505354a2646888cb22264b14aaad2011d6140e681c88d2a4bf50146d24ffb9646540a7c6c8dd213243a29fbcf25209a12048515439964641ec58c92210a7e500a747c8dd119a4bec46484db0f2638c48349098a67f232c99f8e8f0f7e2372881c32f23ed3a3e1b188e4a927234c2569492a67f232c99f87bf11b9470ea5d829aaa6b2f2c8128d9720de53bc5cb92071e12)) (q (ReplayFast.packedGroup 6 0x1614858934f00ee01b481d88c3074a387ca9d8e9926b2437c9cc93b325dd4f369e688dca0233b9ca079074a52b0f1c7b2929528020e1478a9010a077233406f8071269d3f3e132915f21954f369e687f311ce387c464928b203a510c466953b0f26161482d90b111a23f3c31b903b10ca41cc3e690991e324a1c03888c309a252f27e7ce1f11924a2c9e688e70b0a416c46888cd28861e4c858901d2192233c9a7911100da01c403b831911860e9486f935927325304977c58520b62344467813128861e4c85887f32a763a6476991bd10de4bbc3d98fcf2906236c7e090471fe652a479f810904ca4ffc9dd8d9323d20a6a9e6c8e7279a0c649ae88dd2516233c31b881111ca387c464901d28862334a9d90c90f2616147bd8f4321624af4224843f1ffe128425590791c8a4ab49a8924904ce4a1c819914705aa519c95288daa6bb237446688e7279a24949ae88e51c3e2324945901d288654ec86487930b0a42c49a7806d00e201dc46183a526b25304a338267200240cca418fd920f2438495e908511b218bc743883322be450a9e6c8e511924a2c80e9443119a54ec8649455279a230c25084ab20f20e9413388dd20661e4c2c28fc505aa519c85888db0f9a41949f6852d26963b2c7088ec124760f1c8fd535d91ba3ffc70f88c925164074a2188cd2a761e4c2c28fbd216255249a780710162421446186fb21be4d7427486251eea4c1431553cd9c3e2324945901d28862334a9d90c928aa230c1d29263107223742c290b1257a448488c4e1f9192510c80e88cd25160734a2a88c3074a0744a9d836506c2239447388dd0fe6387c3c98585240642c43e6911927da448429693cd1e32382c9f0528b918a2374469836111a64a2c1b288e52a76233472080c91c3e239c3f994b1030a3a94464901d28862334a9d83a50882230c06f8071250e4924a4a85210a06475a752c8c911a64a2c1b288e52962072c0e188cd030a54ec7da8d711c8220ec6b28fe70192387c3818c5111b21bfc8f488e710221fd43f98c031d323a947318ff7255a4fa48a69355109a4d02752cb89119236647648b01161e53cc2be8b3520de53bc5cb9025173e484490d8f090af2162452a8d0511ce458c80e9443119a191c31e88d117964e0c99a9229164e5134789906d15e653aca788b0b25b62e4c59192051f4a462ca7c8f11172253b4919922d1e1e53dc75290f101be01240388f4b250e106c211954125ae099446d8c7b26ce4c72752cb9f171236647648b01161e53cc83794ef172e484431e8bcb24523c4ca7588d127062c9c83694f1172648148c58f1129da312462e902524363c2496d9163119a2134425901f111a45347fb8cf527d25254a11908724922a0494380ad21e943c64618b9f171223246cc8ec916022c3ca79857d166a41bca778b972422239c31e8bcb24523c4ca75944311a24e0c593906d29e22e4c902918b1e2253b46248c5d14aa458c99a944d15e62c2c5918fa529f22e44919922d1e1e53dc6228c5918ea409490d8f0925b63e8c32385891a0a4074466953b21e23a949b984d10a3a4264a4a913b236e4924943806d00ee4ea4a5d942328920a6a9b9c8e72a7643249f48eb31fee426489d9141236e39cc9b988db29224d2ca9ece2125254dce132829b297601dc9b94ea59a0a239c20d914d0b964b5c9f484d1213244ec8db93331d4a0a6c63382652a7943c646188e70c7a234432394432a76432484380e101b24fa47598ff70b96426478390c7227645047748e73263e389c61f8c55236233cc96b828b04f20dd48ba9266a9632324469928b06ca2394a9d88cd0192387c4738811203a510ca2a88c3074a52c493e91951d3152c63f991971cc63fdca5890f122b152c692481771e59390647388c90f26234c945836721014a2e94588dca77720349dd528b91a60d8494587f311ce23243c99443203a233446988cf030a515446183a52a76432472080c91066387c74c91950b1215e493e9197034a48f4a58909f0fb2426426892712382393c72c8e4925753906945953b11a623344649443203a233c0c2945511860e9486492631ffe387c4738e99232a49f40d28e409d331e4c7b48e309c834a2c47388d1109e54ec46988cd1192510c80e88cf030a515446183a52192498c7ff8e1f20fe39043fa87f30f2649f48cb8e99265e16242bc909511b64afc84384d122324d0484c924922623ff49f1913325754afe47392712696384c72d8e37268242647738693257e4a4a84ac8c92192510c80e88cd11a6233c0c2945511860e94473928b24c63ffc83f927d232e3a643c99095223249246dd5095a886014c469919711ce23444278fff2a762324a3787f50fe6407446688cf030a515446183a5210e038493893c9212a09949f85095919e01dc0a48f4721294cbe3c988c31c62476c3ec87db0f9a426471993ed1c9e14b26ddd44300a6234442787f50fe654ec1b3826525562034a1f8dbb250237ac9ba932f2576184471a904124c950fe468860f287d4a2e469836511c955ae10c956aa2bb48dc7635353a6a6432c132915ca8973c4ca7553c3909a212c9e14f71a9060a6a952c8c30fa61f3484c92a51d824d2c8fd8e11078e48ea9b5d32b26d536ee029927f05a636eaa8bd2332a2d4c8e469953b0c6e0d8c46e88e50b024c8aa89cc552a25503ea0788c2a887) (ReplayFast.packedGroup 6 0x50ac46488dd0b0a416c4688939203a510c466953b0f7a21bc46d8fc12072014c9f288cf030e503617d940d24e53d267f8942b11923d242c288dca68f233488c911124f2492489093469e9354ec46484ad1e92239487b88d11c3e238c80e9443119a432471492bd298e18dc89088cf2076061c80d9111118647bc842908701c242c41d286f724ea3aec7328e87a79243167a3904e9e9312b44648e1f11c64074a2188cd2a7623742c292bd0c6e448431788cf11a2061c8888fc723de42c40368f49203243147434ff19c3e0d9c471542b9c3e238c1b388d29d873b0ca154f959f263e549848a3d147e54045338a6501063a9c77e8ff09c3f387c462548b80a6522a8fcd03b232550cea21953b286646542bd91f8a69349248909348a4e3421c9384e1f9c3e2324945901d2886233452a93cd25de233c5cf8edd074a230c06f8071250e4d4c3f992510b0a2372928c3a511860ebc46c88cd2886037c0248071006649440f0941b1eb636f49cf8db503ba5064ab18d6518a2467c63d88db075a0e8c8b18c01171254ec7da88dd1a9e1e4c3de91bd229624f41ad8d051ae2541498e8f7b257a3d747ff84490c0e3d0ca37956711a14c766cb8b3520de53bc5cb90252422486c7848d991d9218b431b86350c6623445e590ff26ce4cd49148eed289a3c4c70a8af329d62c4496d8b2720da53c45c9920523163c44a76931d29ee3c3c9169233172253e47d28b2316022c2a9a9c35b11c93b7697793cd1c3e2324945901d28862334a9d835b11ba23943c985850fe642c476e883326a6230c038928724924e1c72292bca70f4924038944311ba1e4c2c290b1119e54ec31688d1270e3ffc252843f0cb2451c9f792a122f2538c9015387a192473a9a9cedd0e063144419944311924f3494590c9298223743c985851c3e0d6ca828b3511ca1fcc6b88d4f06ba35948358d0525de233c6cc8b9f14aa2e24a9d8fb526a63dec95e8f5d150210fc303886f255a234490185032706426487f93871dd94d4e76e870318a2510c46493cd25164324a6088dd0f26161470f835b2a0a2cd46b88d4f06ba35948358d0525de233c6cc8b9f14aa2e24a9d8fb50c5a18dc46890ff27063bb49a984a515024e1a9a9d2ef2516233c46490c911ba1e4c2c291ce9dbb23249e6928b219223742c2879306ba4bbc467953b20fe4aac2eb9276aad323742c292030f26353c68284d12ad23bac70a8edd18ce3a3463e8c7b26a64932977d3cd14aa387c60088c925164074a2188cd171254ec7da90c92076230c1d294c11a0a0d74835835b1aca23746a788e51ae254143c985850fe61fd459a90b1269e01b403b951f25de43fc77694bd1b324d948f4870311b23144a568f7b257a3d745408fff094212ac303887110de3c644688bcb2406415446d8c7b1b524e0cab48e7529062c0486f93991c2a389c88f9491252952b62e79276a6cb41fc2ee92aaa97b4f34464928b2192510c80e903b11860e94a60835b1ae20d746b2953b1f6a239497790ff1dda29543fa88cd11ba1e4c2c290b1269e01dca8f8f8b00da387ca828b350fe6353c8358d0518022e248128ba1297a13449b28e15295a47a438188d918a242247bd92bd1eba2a047ff860710de3e4c78c88d11796480c82a944d11b631ec6d493832222484ca418f1f1b2e2c049cc94e51e12447c587906f1d9e2c2c7b28b2729de3bac591940120da2e5ca2e8fa525b253c490894f9172650845c892051e2648cc8c594eb2a314226a56870318a2236437a91e9279a232494590c92886407481d88c3074a53041ad8d7106ba3594a9d8fb511ca4bbc87f8eed1a9e1fcc46e94bd09a24d9470a8ba10fea23343c9858521624d3c03b951f00da387ca828b3520d629546008b89221a42244689383222204c499a8d9716024e64769944d20de520c78f94ef161e2e5c593921120da508478994eb26023ffc32c8f19217e447c46d80ab0f7a43bc87a530198022f2c5d0944311a24e0c52a87f52a3e4cd4a268f1f161e2c9c83694f1172648148c58f1129da312462e902524263c2496d88dd0f2654ec7368da9221a1fcc2c290c911860e94a608d05218e3ef47a38e4b1c261874437864b1502480c32994e528464c04585940308623b74a078e3718ce46147868c7d18f61a943508feea11323742c2879311ca181caa48f1911b61ef48de90552112520c85f911f226e407ca6254ada79a232494590c92886407481d88c3074a53041ad8d7106ba3594a9d8fb511ca4bbc87f8eed1a9e1fcc46e94bd09a24d9470a8ba114aa1fd446687930b0a42c49a780772a3e3e2c70f9505166a24f48358d0518022e24812926320fe4aaca568fff094212ac7a38e9b202a2a047c9944d1e3e3a8c7ae860710de23445e59203262e36a49c191112426411473a8edd1dbe3ddc6cb8b012732539478487cf18ce20b48378b0f1c262c2c98094ef164e23ac2188b9720da503c71b8e35242253c48c28eef28422e4c1e38f13240a236c63e94eb26a63c3462792da9d474a2c46488dd0b0a1e4ca9d88e50fe64aac80a8e9b0fea510c80e903b1186443432c93991cda384c7688eeb27623ddc3d98855299220b490191791d464c0498191c11cea3b7421888eb1d0238dc39986a31ddd52f680e9443251640ec46190df11b93c661328219223d4bbe466901d2886232446e87932516))) (q (q (ReplayFast.packedGroup 6 0x238c7f888dd0f264edc467818529022e84867880d28621bec8f48fb506c235946b88fe71a0a31448b28a551502300c5c4902524fa06949de923d11a22f2459a8ddd1f2a3a9c909904d289a3c248a38f1f118644745808b0f29e641bca778b97242248a478994eb25b63b1403680772752547c91c8f911f3252ac594906d29e22e4c902918b1e2253b4624925b234a1c84a878ee71f4a503ca7c91851722545a92dcb89204a484c78492db23163c44a768c4918ba3e8c54092391f2223340368077275241348a38b351a0a236c63e80530432499493f925b05360b4c7338de72aa648847d28f0d29f2319c5c88e9f24663b9c970940f24153b1646988cd030a3d8c0b98ae915e6300c5c4902511a606945e492131e1253cc83794ef172e48449148f1329d64b6c4669443209a451c46188d11d4e06b40d5953b030a520446e88c9150250ac76290a31b363d8c46d8c7b008a05d48d2872122ce28f4a838ee7188e2c9ca078c5d20da48247d194ab29e246345918b93245e3e94902922529f2462c5c88f11246653b49168c431e1e3164a7b8c7528b654549068cf518ce223c34e9140a23b231446488d32a7650aca4288d901922334a21836511ca238c7f888dd0f264edc4679481247a3774826914711860e945408a55034a23447ca944d1e3e300c5d08b89204a2f249098f0922ca50c437d8ea7277a2cd47da83611aca35c47f38d0518a2421c07080d924e22c0458794f320de53bc5cb921124523c4ca7592db223a01b403b93a92a3e48e47c88f992956554c5948fa91f4a53c4a7c8b9317224814919918b245a3c4478794ed29ee31246228c5d18b23e8ca8a8c752362489462a922f187e463498f94011dd23b947838f011dce503c8c2951116363e6a88ec8cd288641348a388c311ba50aca9d90c91d8a4ff446d8e7b24ce469434f8e5b22393fc6a1594cb11b945369e988d09d3b3a748a65553964641ec58d8b192aa64882a12cc5d284a31427d3cfa729f14e26a9d93890b0a237274bce97208d50aea1588c511923fc42c288dc9fe350ac7f884a51e92239430e8e1f11c654ec1b38fbc9e93387c1b188e2a857387c471836711a53fc64628e1f11c63fc41ae88e69fe33fc4600942b11922a0470f8d6711c62e2481288cd288654ec7da8f491a0a0d741b1893911ba353c4728d710b0a3e0482d88d1179636a49c193091b2e3e4ca268f1f21ee3b0c0c38a551602233c5cf8b0f22c6366431b90392646484c593923915e64af44378b351e123eac8368f9116163ffca7794f124422c8c5cb8b931f363e949089205231a53e4914918b245e2e447898f11244a48cca7594ed245a3124787921529ee31147858c5f18b63e8ca8a8c7528b633cc67a828b04f2451c86588c322e24fb2761d087119223742c28e1f203a510c466953b28aa446446191211d863d74432886f1dee41f493c50f79502387c4718f4906c623947f8942b119223742c2905b11a236a49848f93289a3c7ca21938317960d746a78d671ae254ec7da8f811a0a300480e88cd171243dc06f807120764a1c4678b9f14aa2c0489091631b324c8c58792bd24722bcc59a8b271ffe3e44585906d228e488459194f105163e945c98cf329f248145c8918b24663c4491694ed1e1e53dca6150f7a856232470f88e31e9223742c2836311ca0d747f888cd2a76230c1d290f71d0a061c9399275119e3aec3cb850d0a12140c31b903927d64cf484c88d9257a219489994831c6644ec7ff84a125263f3c88788da9d0b232446183a521ee2a0470f88e31e920d8c4728ff1285623742c2905b11a236a49848f93289a3c7ca2193831b2e2f2c1ae8d4f1ace35c4a9d8fb51f0224e46828c01203a23345c490c91d0a12842558dcb087e295451f92391f223e645888b271f5653bc5cb93e511b631ec9a594a5119e2e7c81c9323242254cc59a9229223241947898daf00ee53ac9d493c6a7cb50ac7f888c91c3e238c7a488dd0b0a0e947428fff28860d8c472905b11a24e0c5e5835d1a9e359c6b8953b1f6a3e0449c8d05180240744668b8900a64f94a68940d119e2e7c31b9323166a553488c9249207a3fb493c901923c5372ea158ff11192387c4718f4911ba161446183a51d0a12ac25090f715020d8c472905b11a236a49848f93289a3c7ca2193831b2e2f2c1ae8d4f1ace35c4a9d8fb51f0224e46828c01203a2e2481288cd2192372c46d8c7b269652944678b9f22c6366481c932324262bcca998b351e122c4488c906520de2c9c6d7807722a653bc8368a5527522e5ca78923924222e4c7c89229240a4884789918b161a53ac7888b2329da3e9462494f9242a2e44919922d1e1e53dc7468c6718ca369c348923b1c4e41f49a354a5a03a467447188cd222249cc93a80e120323aec76594a524f1372ea158ff11192387c4718f4911ba16141d28e851ffe510c80e836311ca416c46888cd150236a49848f93289a4e0c5e5835d1a9e359c6b8953b1f6a3e0449c8d0518022e24864805304ca3aa49f294d124ca01dc6e5907f1e2e3e447cc94071eba555c4328b35281a233c5cf954d2232064495a9345053609e4818540da81a238aa03cdcb221a18dc8909407119d3a16464901d28862334a9d90c9257a531c31b9121119e47bc88c90c724c649cc93a80e11d0a3aec74350f79c3e238c1b188e51fe2) (ReplayFast.packedGroup 6 0x311462c8c75204a484c78492db1f46531c86492531a0a533486392771c9639b476893b0a99b510c466934f069a35c474e81871aca54ec7da90ff1dda239c8358d4f11a250ac464948518a223647f883a51186012401992552a960254a968de3299a38529eacee528024cd66cb906f29de2e5c90892291e2653ac6238c5d1d922c3c593906d29e22e4c902918b1e2253b46218c5918ea40949038f0925b63e8c682951f29764cd48d8944d18aa2bcc9ea8c3ea18b233474e818728562324a6588dc9d3b3fc44648e9d0b0a237274ecb011fe2232474e8e0b180250ac5c4902528862334a9d8fb521924314682835d06c624e447388e51ae223746a794e120b623445e58da927064c246cb9455061e0c1c17482e71ace3e046e8902700da01c452a93a911860e949318fff094a2a047c9944d1e3e2c3c5938fab29de2e5c9038f09217a50745798b0b226a2c8ca788b93243a48a478994eb26ee555c7ae8b351f4a53e45c8921f23163c44a768c49242a3c5c5d094cf24723e449108f9b231a48c49168f0f29ee311462f9515244a41d49fd909922f636947c6933d280a2364a41955b109644cc94991310d3a3f3c46d517ba2f61ecca024f17a04a365c9848f93289a3c7c5878b271f5653bc5cb92071e12312490a8af316162c8c7d294f9172201c44619233245a3c3ca7b8c4518be5454912922f231a3e6c9108f9124723c5c51f951f2a8a10fc91f5377874a42f4472865926ee50cc9e4939921ae501285ec78b09d249ca931c8c9119a510c74e90c506c623947058ff106ba239c82d88d11ba2409c03888c3074a24e446e94e128aa0ba403693a914aa35c46a7953b1f6a0c3c6b38f8105ce0c1c9c18d05160230045c490c9257a531c7de90c724c618dc85e861d0c36501c7a38ba115022cd488a8e791d061be470493d311b2314473387bd2a69374674e88cd288623247f8893911ba382c1ae88e729c20d8c472905b28aa0b9c183942b2a76432484380df2162056c6e888c30f164ddc1d29389257a3d749f4952911b61ef49a58e5b1d964cf484c955b109644cc8e1545591a22334a2a91f9263644648f788c3210e03848588f352032503493c911523520be47ea8ee9065e4a3a862cff111923a747059443119a54ec86484ad20424af4a63896b11a204c486288e7128e23747ca82e921a6409c038908511861bdc1d28e650ba64fe2869c8cd05ce04c406f815b1ba2230c7aa83a521a53e5646e88cd2a76382c8108ff1095a4af44b588d10262432488c8f95210e3d4a862c8cd119254ec70590211fe212b495e896b11a2531c74e9443219218dc862830705d20b9c9bb916f2622409c038908511861bdc1d29550a6232344098908701be230c1d29275262203f46f493611cc9431646688c92a76382c8108ff1095a4af44b588d10262531ca2190c928aa3f1c88c91ef1186421484380e1074a1c0437f86f724ea50348629311220646a26e8d08701be42c4461878b074a37427cac8cd119254ec70590211fe212b495e896b11a204c4a639443219251547e3911923de230c84280e1074a1bdc7ca95519e8e399291fc6750e4e48fa971c6071eb93a7674e88dca6d74c9c9b554bb99e652ec67a54338a0e408a8e3c7211bb94316a9d92bd298e431c31b90c49d3b54ec7f888e328562324a4288d91d3a2394a2188cd2192532c86a87930b0a42c486090cf23d21becaa488d102623d8c038807711860e948f2927722c213a42ed9417238e239c0dc8ed31c6242f476d8f471bba431c7ff90bea38f3fc42c2953b26b238c28e1c69d252543968268ddcaa933fc42c28e0b285654ecaa4905b0c0e239ca3e8f19223e236ca418ed58f7a41528d2c8db04ca236c029821921d53a7674e835b11cd3a767f888e31c1650ac46694432a76432474e807100ee230c4649485074a2364a60826706b6237486a8793286216148f486fb234a47948f5927726b213a499c8e31237a519c7fa948311b643ac7838ed503ae43949bb92bd22623ffc8e151a591c623743c988c3288654ec8648f2500a6236c8d291bd21321f348e34e9d9fe2238c705942b28862334a9d90c91d3a232446e87930b0a42c47b1912128664af497188db221255448de8f2511861f348d28ff5238f13448e3516faa764af4a63916ea58f129496352b191224af274ecfff1fe2238c7059443119a54ec46e88c90f26161485892bd22423d8a705c8c51fe20744466953b06ca2394a4088dd06ce238c1b088e72856382c4678637276e405c73188110efe1e1c37d8eeb27864d446ee8e9d2561382e7f881d1119a0734a9d836511ca52041b088e706ce50aca218e0b00e2230c46488e311ba54ec2c293591c61382e47188dd11ca233446485851c621e4c85890cf1ec622140988e0b1fc53fc6469836711a63fc41b088e69fe354ec464942b11c6234c1b288e51fe2233406488dd0f26433c9db88cf030a520479c927d232a36944428fe30906377279cc8e51e7248f42418fe29fe3234c7f8836111cd4f4e472942b119a54ec9e98ddd11a2407c09890f49fe3234c1b38ff09f2b421c0a490b127d2413c9dec78b27913fc646288c911a650ac46694432a76238c064836511ca23743c990cf29023fc48ca8da50f9a22146ee904d228e230c9f68f349fe3234c46488c52a7650aca4288d901922334a21836511ca)) (q (ReplayFast.packedGroup 6 0x50c4471555baab623929e7d3cf11c53aa675488c6a2eb3ffc8ba5497a92e2332a69d53b29a5521ea4388c6a6874d0c4695097a12e23329e2c3a511914186a9d90609d1741343994ec19d823a2a841d083119d5566a9d9558a98f54eca635255a4aa231aa91d52311c95166a2c88e4a8df54eca374e9d91ca1874a3cc8e50e5651e2a15c8c528563a7446788dd278a23947f891df11913fc69e288e506b6239a9e2c8dd1d3a233ca1593c51fe223248efd53b06c6477c4714ff191ba3fc470585851191382e6b88ff11d3a233c9e286371a9e2374705942b2a763ed495e901706ba3c4c9a48d671f02516c46454e991b23144a0094e8a8b73a744678d991c163fc49e286372a764af452a84491eba186c59a84ad1a0a3ffc882905b11ba2c04a2d8c51189e1e5c3458ed2a693382c7f88e9d119e18dca9d92bd087e2334a218319061e20f49a490b122313c4e4648e0b18023a745cf8b89204a4f147f888cf20b62f2c9098f092a7618dc7ae861b166a510c46893831b2e41bca778b97242248a478994eb220a2a046d493091f26513478f8d9915e62c44593906d29e22e4c902918b1e2253b4624921511ba35c495e84ad2856405c1ae8d4f1f6a4d446b38f811a0a12ac2508fff22c623348648a5524723e449108b0d16463e94a7c8b91246648b478794f7188a317ca2b83af0f2e4a0c83f88db18fa108c02994d126423a34a8a8c67244a48bc8c6920927f63c54711923b21d21ee43d988672821515e7058e9d278a3fc4467905b2a7618dc7ae861b166a44146cc8a5511ba35c495e84ad2856405c1ae8d4f1f6a4d446b38f811a0a3ffc6288b0128b7382c6008bcb1d3a2e7c5c4944311a24e0c6cb906f29de2e5c90892291e2653ac5408da926123e4ca268f1f15e62c44593906d29e22e4c902918b1e2253b462488cf22c648e47c89221161a2c8c7d294f9172248cc9168f0f29ee311462f8c5918ea516c81292131e1248547d188cd2846515c6798cf5051609d413c91471b9e3b94a078efd25ad4d4674e88cf278a2374a15953b102221243c988c8a02f3ffc467863711ba238c80b881123d21bec21f90cf24824d443bf90991dd64f0c3d9955b215a42fc99e53c591ba3a744678ff11c1654ec473835b278a2344971858511914f169e288c8a5c718b497153c591ce0d749e24ffb97222c2c7fd53c59d3a233c6cc8ec91fe223742c28d7128864e0c6cb8da9261254ec7da90ff11ce458c5cf8e0b180250ac5c49025119a238c6b290a529964f14a8287931dda23646288d05166a4304835893d20de47a4a779549172e2f2c908921324523c2478994eb25b64d9c7ff84a508923c645408a5511b63e4c91c91bd0f7a51347c8905515e64884a4190bf16222c3414d8ddd25322c9c591913504c23b6c7d294f129f22e4c5c892052466462c9168f111e1e53b4a7b8c49188a317462c8fa318ea3bd4461905f2ad23e7277ad06b1fe223742c28d4f1d3a233ca2188cd009201c492a808d01264454a008c3f18aa46c470a8d4706aa3bd4aa153679c16300474e8b9f171240947f888cf2a762374a1590a511b2510ca6588e30f2643048f495491796484c7848c512706365ca828b3520de53bc5cb921124523c4ca7592db11ce433c4668585216234147da90ff1ae235947768d991d9236a498490c9257a3ef4a6385d10c6a18cc30e8a811f2651345798b11164e41b4a788b93240a462c78894ed189231747d190c720d6353c7f89443119a54ec8cf83a507460eb446d8c7b11864d9c0248071006631cc92a954b246e0254a968de31c2a50048388de0a38f239442691c69d3b3fc4a1588cd2a763a740c388e3119243147ff88dd0b0a1e4c86091e9089247948f59339251a43944738ed106b642fc8a6528da8563fc44668e9d119223742c2818711c654ec3c990c5218211248f591e526721294a218fc512e6458446d88e504da54a483c815520654396a9d942b1d3a23340c388e3119223743c990cf1fe2161486284a51ffe510c9019359110a230c0248071228e44248724ed1aa7650ac74e88cd030e238c46488dd0f26433c7f88585218a430422492771da247ac8f2933923d243542568fff290a2364a2188e706b624f40dc8f19217e239446d954922c246f46ee901f1db64e5494693971dd543164668e9d030e54eca1588c9290a236447189251c163fc4a2190c9218a01c403b908511861bd437d83a5218e3d1c46e90d50b0a1e4c7de92bd298e433c9cc91cf12d6392c7688e6b25964ec49f993591c6246f47e288db03ae4692862c8cd1d3a061ca9d942b1192521462888d9160235944718a55124a382c6008ff128862e247da90c524a623946b9906106b62e8446e88e71fce16143c994311f7a4af4a6390b1219e1bec4b5934f112223445e5833d05da0bbc71893831e5243d4758855b012a03f459a8e6727a9494e4668e9d1192061c4718e0b1fe250aca21953b11ba16143c992bd219e494c4488e31237a45848cf88daa4a7431446e8ff11c16233474e88c92a76061c47185851f7a186c30388d128861e4c858942b290a31446008bcb219e4af42ea8ba117122cd49c18d9720de53bc5cb921124523c4ca758b0114aa18745408da929ca2c2c5918fa529f22e449848f93289a3c7c5878b2720da53c45c9921f23163c44a768c4918ba48cc9168f0f29ee) (ReplayFast.packedGroup 6 0x3bfc7498e9b289a474c83f502396022324a158eb91cb2166ca01902325ae5554461542394aa508aa44d42b29ce16148239489289a4dec46183a526c5442e72c852ca53b50ac30b929d25f2232294ed29d2216238c45a942b0c2e23242c28793099e464a94ed42b0c2e4a7497c88c8a53b4a7488588e32856185c45a947d2a4e232c46491e50b0a3cac4619147118a40b48cf83651d394a76a158617253a4be4464529da856185c8649261253a394c88588e3116a23242c2879323273d148f4919311ce447ca419338a32746847185325a64a238a92fd10d03923d72885c8c5221623242c2942b0c2e4be4a7388b528fa549c465835d06c60d9c92f88e71fc640b42e4884b228e464ca92510b91921614a158617118a539c45a926124bf133c1ae836311ce3f8c8d0884b24bd3f46a15910d1fa2442c9324f5980a64a047ac927e9e6701dc79993ad265939ee34f86a31cf54c6696b9318aa4f50aca9384db1191549ea1586170b021efca9388e30fee3f047c1933b06c2529c4734f839f063f04a9388e3285623447fc80c90fee1efc2c0861706ca556487e93fd28c15566a1590c92ab252642e44f83aa4e238ca1586170fee3e0c462935b11853f06a1586170b021efca9388e30fee22d47ae8fc12856432499d93490b913f06a158fc1292623127e0d42b0c2e22d42c095271eba4434a1588e30fee51f44688fc11f7a1efca2190c92ab249842e49249293242e4a30810d012a11dc8ba912f2146236c0ab88c5214a402446c88e72ad6460c9d65527a856549c462861706ce4232a93d42b2a4e136c4645527916a50ac2c0861706ce0d7447391831742233c1b18d711a9e300449c90c928861efc4628a552a4e3d7481694b51f7e3ef44688bcb221a390c5408d67095636a488993831f024c24aa3948b22720c2c18a818729ca23245808feb170e3d347b78f1f1616236462890251002200c59393bd1646484c5cb8fa91e1248445c99229240a512c8c592db2a12312462e8fa32122543446183a524ea549472c87cd10964cf48aa9137053654f446d93b924ca52e4468808d1b5a236c9dc88c511920e94a928f0728563fac46c88cf11ce47dc6f28f6b06764bac97691151ba643ac7dc909b05a637146ca9273050a4b2c9998e39010954f634e934b0d6a54f28fbceb123ee51840878dd307aa4692a86c8d9270636a45408fbf1a0a5134035807328024ea4a8f8c43247253a4a7e922d24662e447d38f9b2a5e500c3e691552a194246a1586171fe202ac8485139918a522ca158617219222d42c0836706ba239c8c188cf2a4e23448898fbd09563d74721910d06c652d4816893922724074400880328e23dbc93c901920d24f9a93cd42b1fd6236446486172192234488988b50b023efc47394430f7e49e49e78fed289a4a2446183a524ea549472c87cd10964cf48a192cd1ce647cc2b35139916a50ac30b85811f7e239c86487bf2ab251f47f19261111222344438077227240347b85289a856185c7f882612511522e45a83672856185c2c08fbd09563d74721952711a23efc816835d11ce460c46783632192510c3df948b11b63be47e1818711923d347b78801100644b446183d5074a159c93a934b1cba388435a933ca25b522c46d8581116a50ac30b90b5289a428c77f8ff11dce212c444859b22593f0ea158617116a16043df90c906ce549c7df8f5d221a0d744739183119e23448899443205a522c46d8fc306c652d449c88c91fd623649e29019061241f415d927b1eaa22249e4880122fd3f0e80e8fc3202e425c758912f28c14f16a1588d1222649e417d944d2912230c08693c5259e4d8c0579259222952fe4648249297e3fcc46c544da16a3e4ea2d94eb84b20254932545b80924c34a4453498be63f8a88fd47d223d3c4e46484e307563fca80bd04d069e4a62705c8a711b93e3646e88a71f1942be85788c8a36746cc95e51bfa09a09948df8ddca2ff22d48bf4ff39fe623227f8c26511b622d43de91789fe71e5c8f14e9d9d3a236a806c8e7119e403430d88d11fe63cca82ac8dd117641527a1c8a51e8553c630c90469f6b22ec3c991f4a27b512c89e4e159c2a3bb487f505ba0b6239a7f3cfe71f693e067c08fb4a1ff43fc7da54ef8f9a1f4c8e652918e061e6c7a1506f91ba1af42c691da9dab086476a88da9f5747249a54faf919223742c2935923794036427862f20193b56a4188b31daa2372778d08701be437c4614f33a75a47da7c2d36d1f0a315c6388fb09f6b54ec7da53bd964e53ca8b9caf31e3d3ec678d8fb0a16742cc46e517d919a06148be4f0b9e1645ca703ce0711b5403e84c884b201d53560d294d4a4e7232493993bd27d14efe4648ff7277d4746323864523a13ec67d88f331a16483c9118ef11f5d3e268e890c6a30344340e292bca5bf03d47aa5189a3124b7c8c04f339e663e22a7ad2df1f113ebe7d794f4a9e753cc7d54d979b2e41ba763d4f320dd3c7e78f8b109f333c7c5874ec99d922c3a7c8cf911f313ece7d98ec69f633ec49484fab9f5653ba837d06f29dd3ea67d494f0a0db41b4a7852cd9c5e4b3274cce9911914ce699c88e29ca3394446e51cda39a2322769ced311b93fd67fa88e2a0130d6c8044fe192ba3f82923c7b9248d36866d088dca17b42f446452c7a58e234aa45d48b118d4ede9db88e2a863)))) (q (q (q (ReplayFast.packedGroup 6 0x4b645c3906d172e2e4c90892052452462ca259509188e310c62e8c591f4631d48ae94f51a163e1ca958c6f1b4e4dac7c45145a04223942c288e311763d7c46c87931f8a41bc9af942b29ce46f472286130c0223447ed835b11ce1f348dd87d906ca18541338fff094219648849265228a0a6c840930f1fda51bc6ec924308923e4c84c934b1cbe230a840c8e30f26477484087fb08923e72987d02111ca161445d8f5f11b2099c9329145011e53ac3c9935f05960b44a1594e7119e4c3c84e8fd129b6420c6ed8f9321be230a987c8d90f2616148798131027e4a9c77487fb261e4264a3d8e3ca4ab4084472835b11ce0d94471879311761614a1588c5067e41e41928327236649fc8e292bd119e53747ea8197032622448c2925524860c1498690991c7b38f44614fdb91c61e4ca158fdb1f7e519a722d02111ca238c3c988bb0b0a50ac1b2835b28e63d7447391bd232322448c89471219d4d6e810836311c9461646794d521393eae46e942b1f56461446788c5204223949ad88e30f260d6c83088e70cb2477484085ab1c893efea1591a106b6239a9add02106c623928d9d07923653eaea2188dd2042239446d826728562314a7385851f56238c45d935b0f263efc461906923793eae810836311c946168c29442a3773c948dd8fad118619dc1d28fab0a59464681088e511c61e4c45d85852856539c7ae8fbd06b6239c8d088912322490c95590990892442a8c2c8db230a238c46e88bb0b0a1e4c8de8d65204223941338d052856231452a8d7326b63d6430986010c2a2cd44688bcb150236a49c1836506b630044738fe723421f3488b91e524f62364958901d22d54ac686090cf08924ac28b5c8c3160250ac2da87fb0ffa2e1c8b591c91742367c6e08cf329760a3403994fa9eb3238ca1588c526b6230c45d85852042239413394e71f7e41a6471879306ca0d6c7ae904711ce451c8d088910f9a1f4c83492431dd54616810836311c93d7e3cb8f5ea043408446e4fad9f5a230a89fc8c50dfa44fa962d23324622e848c68d9925893e860ee8fa09b8340949098f0926125394aa38f1f16163b1c5948b9720da48445c99229240a512c8c59509189248546e08b232a062e44919922d29fa311462f9515244a48bc8c68f9b2a5e4614574817114793e4e0248f92aa4f22344735021a042549c7ac88c5299623227accf59116a50ac30b88c906ce51ca7acd527095a231297cc8cb00a650b497c8f58a0432314464858528561fdc4719527116a185c1b39020a5f3036c0728ee8a8d751ac4654fcd9f9a4ae2a93d42b0c2e549c97c88c8aa4f549c82d90c92856238c3fb90a9116a185c464905d1e8a073c1b088e722023f14a1e8fdb24c13d16a15905b11c623243c98f4523d222d43fb85852152185caa788e7223e520c76a8ed311b20ebc462505ba0b61614464505ba1520d9c1ae905aa15350ac30b90a925f22322854d42b215247a449c88e31e8a1e4c46450a9a152236445a942b253a238c3fb90a511894a7645a942b253a549c46588d1230e421c8fe91950f7a236c0298fc52152236413287b90f660d74473908711b6232c4648f13099e46843cb88c31dd640047829483216e40aa8c3d1870b0a23228c3d0a911b2461c46250a9a53a1ef446d82652a4e232c02987b31f8a2344a1591a52152086478c81d711860a6c889908723da3c14815511391ce4324a9388b52856185c8898637282a3d741b394d31f96238a889d52711961ef446d805304ca3f1485488c3234a076c86487b90f6622d4a1586172226238c3fb85c9264a3bac730919b1e562322889c8c506ce4324a15861711a2233c8899527119622d48489261030e505492f8fbd208e3ccca945091a19250ac30b90911ede23242c283a52a494a76a158617253a4be44644f599eb2232a94ec8c528564a743fb88e306ba239c1b3893923062004a9388cb11a222d430b88c90b0a138c26791a1208e230c99e8f8d20fa36940249483280a53ac8a7884b28b645e46eb829aa65333cc9948cf4a3074a748c19091a85651c43fb88e3116a185c1b394731191460e462942b119216148c38c511602234430b8bcb2a4e2cd446593831b2e3e5c5c38b97240e4a743fb8d6711c6200c4008da92612341445a835d06c60d9c6a788e71ae230048238f8123063c2454088cf1742551c9088f9924522c9ca25906d25b62e4c902918b2a12312462e90911fe20984425951f2976500ca11509191a2549c46588c52856185c4648585116a4a743fb88e306ce411c8488ea911b60d7447391831742233ca3984ab1eba18ec6b383631ae2353c7c08c01230e314446c94bf1602539c7b78b871006200480e938317962cd4a4490a31b8e500485a8a55266a230c5759403074a396442587cd267a54f489b5091916a50ac94e87f711c60d9c30b88c90b0a0d7447391831742233c46290471502359c1b18d711a9e3e04600925f230e3144a5f8b0111a2539c7b790f3170e200c400952711964e0c5e58d05166a4244811909922aa369414d8781280a212c89b93331cfe3a0471c8e3f289a41f45d088cf18a223646e394011bae295499a914f25663ee4a0e88c30752075ca13544da856539ca2688c3074a41fc9a587091d164bcc3855333a856238c1b3858506ba239c8c1904711a243cca738f6d266616a48a193071ef2) (ReplayFast.packedGroup 6 0x40b4463542598925092a21c8b51f7944fe7e287bf0f7a232c46d8fd5009e4ad2922cfc50f7e1ef4922525d8f7e49729add4af11a544f6784913ca727443431b862f2726233aa57d4af1192161446e54afa95e2324a1588c526b654ec89f902111ca510ca9188dd04ce532c3c990b32069548e47294432a76237413387932166548aa57d02111ca0d8c471513fa04223941b288dd11924084472894911ce0cfc1a0953b118a4d6c256942b29ce44fc2c288d9257a52bca6086ff0f260e9446190ed200222441b192aaa95f4084472836311c53bf61d28033118541de1d28d9f1b814d6e9ad88c8a3632364123821903aa426a73fcc751f4623446d48bcb14aa23145c88e7f246648b4a7e8c3f18aa46c46388fb119e633d49d490770e863bf4a5792249cff29544628e7f1cee540497d54afa95e40428d2c8db03aa4692a75cc5111b2232c9c18da915022cd402491471f2653ac5c38dc71b9a5004a278b912752311c91c921f18ba54bc8c58fa31f3654248c68c43246253fca74535b91ba4d6c81088e528562314a7385851eba238c45d87932322510c1b2835b05aa239c83c90e1257a2364819901d219e22448de953121be230a819d35b28562314a738f5d11c64644a21902111ca0b541ad88e720f2438446c83650b0a22ec95e879304ce40cc98990cf112246f4a9890df11854c4ea1588c50b0a3d7447188bb204223941b2935b2322510c02982d506b6239c83c92bd2626539c87088d9043218eca39861320c2233c9a1879328a6099c3fd90f921d654c40ed81d511863eb41d290c70a5a466c9b08e131c2e38dc72d8431213210cc80092f71c5e4b4a87cd42b118a539c7ae88e326b64644a21902111ca0b541ad88e720f243846288365180243e45e59061174222eca398613166a23449c18d971f2e484c78485b5170e2e5c908922928964b6c3fd858526864af45408da92612551c6b28d731fce1e4c6828a55237a22443e688972556500c67a9173164e41b45c99205231654246248c5d23c6110451f94d8a0f3238c3c988bb20422394133942b20f240d4860844923c546467ae88e30f2622ec2c2935b20422394133942b118a539c26d84e31196230c16a835b11ce46848de953111b24294870907920693d76810836311c93eae1d283af118623640198f3ca6b7510c46e902111ca4d6c8ca88db04ce3414a1588c529ce35cc7d586130c02185459a88d117962a046d493831eba238c6b288bb0f2646448de8fff21c2236462892b111ce3f9c3e681cf20c2531c60092bd119e2e849c98897112233d492190cf280616d43fe9035170e4c9c16882cb271d4ac6810835b11c93ffe7ae88e31176236c3c9935b232a40844729191237a50ac7d58267118a198c1ad88e723423ffc81a92b123c93ffea158fab0c02234481088e504ce18547ff88c529ce236c9ad91951eba238c3c988bb237a0d6c47391a10f9a46ec93291091b5a42045d088cf29d635946b98fe70cc630049c182d105963d7c733933125624792998cc51266223628c8d42b118a539c46d935b232a3d74471879311763eac30986012042239483c88d1064a43848c891bd0642239c3e691bb0fa635946b98fe718a223649c18da90c2a2a045e58b3504ce34140e7833f20c2300495e8ba1112e224467a9243219e3baca0185b50ffa3bec5c39327263e3ba4a6e934d256a36fc0cb9265018a36ac8b353279b2e3e5c9098f09172e4844914944b25b64c24aa39173164e41b45c99205231654246248c5d1f462bcc63d88db14aa23146218c5918ea45748d894f518aa342c61f8f8729fa54ac9168c6f24664c9c5c894af2a0648e4591952f16194646a15860111a24084472832111ce238c3c988bb232a46848de4f5da0420d8c4724faba6b6465446d942b118a40844728fab11c622ec3c981cf06b646f4a398f5d2322239a7d5d02106c623929adc8dd28864d6c4718793117635942c28fab11b64084472826728562314a738a551ae639143098601166a23445e593831fb60d941ad91bd1802239c7f391a10f9a46ec8d993d520c2531c87092bd119e2e849c988d918a222449219037219e500c8f486fb0b6a40d45c382d105964d7c7748dfd263e2c0485791e5266a230c01981dd20954f563e6942b2342180446886150c26408447288e30f2622ec2c28267118a3ffc840926527aa40d48198df7238a42ac86a8df51bde064484e53d5a8561804468902111ca099c30a8fff24ca023c462858523421f348408ba1119e53ac8848c012706238c3c988bb05a20b2c7af8e6711b2314499892b123c94cc6a158601179623443098b3514aa23142da87fd170e2c04857933127a946ce19f9079064a46cc6fb91c51bd637ec0c991849fb750ac46288db1f564d6c722860111a21854309902111ca238c3c988bb0b0a099ca738fdb06ca0d6c47391bd0f9a46ec92a906f206a40cc93f91c523be435486790591bf203f44678891254e536c95e94d71ead41be7d5935b2856231446d8e450c26185430088d1204223942c288e311763f6c3c991bd29ce0d6c47387cd237649543ec87db1aca35cc7f3836518022cd49c18d971f2e2a046d493092a8e2f2c63d8d051f8a0b441658f5f20de2364628914520c2531c95e88cf17424e4c31d88971122399c9098ee919ea40dc86791731e124c7c37d85b5164e)) (q (ReplayFast.packedGroup 6 0x1bec37a90c723c2061446e94c109a213a43c982191e4a42649cc8da50bb23f143d992471fda3cfc7758f471e0a413c099813111a251fc70393d721d5386694388e72a7623144678e19232a4f7c46e88c91c621e4c1d291ab29dd3866462953b119e3cc470c91d5218e0e944645287a50e0d8446488d328862372957c8cf1e6254ec46388c5255e49aca1b90e71f8a4a6489b901f1d5a4e7437a945f1191475646391d529824abca1b90e71f8a4a647069136a50f3b341b088d2a68718143009500a44f160446e5225a44a489ca0f8bcaa05b061c8455437a1ce0f3ca1b50e79e4a0f3c93f55399b322c0487d5379a6f2238aa93c8e51fc6256c6ee539b94ce4e6c53253dfa32a4f7a94cc7f50e524a62892c723224941ae67a906b2a4d54767c5954715e62c2c591907b270654bca8e88d0a433462c90c8bc924664e0ca9c5513988e30fc62e95129f0b3b247c5954715e62c2c59494f3172e48445918fa91726481490b944b2a062e4491992192a1250946228e1518ea4574812921b1e124b6c7d1940f1f0a2994913936d1e1631c478d4fed91b6097c10c81d521d5385662d8c59281230fa7cfcd4f1fce3e7c44c8e14a97741aca5d88e6a1db492488c4ecda04218744634e959d2a233aa4dc8d117964e0ca4d508b91c6422c47388c91d9a43b446588c5295e231c25288ad1fda439c85881cd205a44149a188e522424a1c79890e111b24b1ca2f92ab11862244a3391bd11b60864a9b52c7918a238c46494af118e129484588e71d9a43b446590e721623fb445681cd2686441489092871e62438446c86371742233c96388d127062e245e5902d1ae6300459a8b0114fe29546b288dd1fce4604a41821920aa400446d87bb0f6a4d64a0188c300f24ec28c0c8c511c61bfc84588e7115a232476681cd205a239452a94af118e29fc7f68b0121da232c59a90e7180212949a192c7179644148909181285223449c18637119e2e8485892871e6243846b98d651fce24ec46e8d050df631445c4902524263c246cb8b97242248a4a2592db11b2514c74788c327320e9485e8faf26b2431c46d8c7d2406519c8248dd31b3a43ac79280471dae3b24593906d172648148c595091c6e3df4a728dc11616503c5918ee72a062e44919922d29fa3a346338e9f1d553df65338a6508be3df271bccf525ae224c71b90cf1d823fba76bcd05204a484c7848d97172e4844914944b25b62ba4a01817101e603bc76b8a3d2652319c7c592dd2a8e3e64593906d172648148c59509284a3a3463994fd22ba48b4a7a92331a162e447c395032a562c8c6378b0b18b253946218a6714ca026c8b350498dfe341437d8c51204a484c7848d97172e4844914944b25b6236482493b12976547caa394031f323b5c5938c6720da4b745c9920523165424a128e8d18e653f48ae922d29ea48cc6858b911f0e540ca958b2318de2c2c62c8f91188650046d94e8f91ba236403c93b115d62ba473385071e060b4484c91bd2a6d43b645688c5295e231c25292fb21da3a3c95450e791c623243c988dca7631bfc37d8d052a3e3dea766c8c90b0a2372963c62f258d3e167c595471f322c9c8368b93240a462ca848af316162c8ca818b91246648b4a7e8c4518b2365c5cb92112452512c81292131e12312490a94251f46503c22b8a671f0939be7378ecd2761422e845835b11c9422e464908b0b0a2372845d4af118e231447188b30c3a07348234fed839a3fb2747c8ad1d1d3fb67f688cb118a52bc46384a511c6422c46e4fed918a52bc46384a51fda239430e88dd039a510c464508ba5f6422a7bdd4bb21f53fb67f688cf118a52bc46384a520c223227f6c8e3030a23247f68f7b117623727bdd4af118e181446290470b0a23727f6c8c9030a52bc46388e31fda3dec46e4fed919206140ac8b89028e3fb42ea953b203a238c867879311b93fb646488c5295e231c2528fed0c3a510c46e4fed9fda3004464953b21da439c59a901d11922314471910d11ca54eca4282ed2852399c1778d73147e2e84468938317962c04a578a7f118e29546b288dd1a9e532c7da8d050df64a0447390ff20d60c8477690fb272a4e82940c895297643ec7f350e7a03a238c867879311b93fb64648fed2a76407447190cf0f2623727f6c8c9118a52bc46384a51fda1874a2188dc9fdb3fb488688c511c62394a1488dd05de0bb446487931f6a110437d8f47259616148735429a8522342876d4af118e23142bd94f0aa6f236c13190629d2f52bc4638e970c3a0d8c47250fb9f16551c7cc8b2720da2e4c902918b2a122bcc5858b232a062e44919922d29fa31146cb8b97242248a4a259025240e3c246249215284a3e8ca74951521f654da74bce97119139de46588c71faa39dc87692809d1351647f18e89226d5306a6090e29d2f0d9c74b54438b0a510a74bd4af118e2314a9d8e969e3754ac78d8fb12446341490793c1231140464808fc6a5f718643099501a856231a915d22d24562f2ca8e952e9cef3f548b65127918e1cac89351f191ca1cac8f85035aa7640d2876cf2511b61cac93554c1918e1ca4204926aa06b0d9ca9150b39f5649daa91d52305c623244729021118e1874a3988dcaa470b8c4729021118e1294462516da2da232a821c8cb009e410aa01d403119140be81788c8a3ab1ca48ea502da042) (ReplayFast.packedGroup 6 0x1bec37a8d7111ce3f9c992955b27ba3bac9538e590b3639849f492d720ed556e6288ecd18064a1c5e59127166a232c46893831b2e3e5c5c38b97240e3c245d092112452512c96d93ed285618845408da92612551c7ef88cf29ca3c7c593906d172648148c59509284a3e8c5808b0b1646540c5c89233245a53f46228e151a0a232446c949912ce3ae43d9955b0f9a45048db915f1b82544ca748c391f2639c4461940f1efe3c542718373254e3dcc8798f6d25e21a228afd04d285633d4a5d915f1f26230c27183a51cf6236c16991a4a1bb4fb4a1589671d9a234c8ce93b70f262322a4cd0c927d9523646e8ff99fbe3b344698185119e06249f6942b12ce40a49db4fd5a50e234489388cb1faa3f7c9f6942b1d9a234c8ce8ff90c422a044b38da927062f2c59a8c03170e5234682953b03960c641b283611aca35c446e88e71fce526486e946b254e43cc6f492cf011e02348df88db00a650b497c916d22d2521c4648b011dd23dac7e2879321aa4de46db8db906720cec6ee9007119e2e849658f7f25ce4ba49758e83118a29546e092d1219a429496b8dc7236238e46c88084a37f4fb4a1589671fbe4a9c94388d121ba46fc76688d30192300c5e59127166a232c9c18d971f2e2e1c5cb92071e1246743108a811b524c24aa387bd238e377439388c916021e4c9bc8f99200e3d3c4678ba1164e3a4c4628a5529ca48448368ee7214a2c2c9148b931c7e3144591944b2a064b6c80188c3224653ac7028e66a00750ac1d2900326965074a75546ba856232c843946b0092230c27188c8a9334fb4a158967250e234489388cb1faa46747ef8ecd11a6072c7fc9499254e421ca3580491186138c4644ddda7da50ac4b3928711a243741a18ddca91b46747ef93ed2856259c18c88c911ba532c4624fdfa7da3b3446980c91d9a300c9438bcb224e2cd446588d12706365c7cb93ed285618845408da92612551c469919d1ff249f45808f99164e41b45cc92071e1223744648793232a353ca9d8967118a29547ef8d0506ce0d941b08d65291a3d3c86093b71ae2239c7c088d918a21bec5d093252422468491491e12816512c22088c325b628fc7c992391b8e50047c894bb188e2c2c62e8b231f46540c5ca92052316542462194e929fa48b47fd8b87287a451c7188885237d3f7e462919d27da50ac76688d311ba23243c9896706ce3f7a8d0c8dd233a4fb4a1591a127ba1ecc718519d91c63b341b388d2a58b1ee4775537991c620449bc4fbb91a606147dd4ffb9f223fec96255278fe61ee4a935435919a23447ea8ee9027250d48ce92cf1baa430a9f6cecd11a64fb41b088e6a7db231476688d311ba23249f6879306ce238a9f6d1271196231c31088cd27da037c76688d31c3223744539195250e23447b48e53271a06140d281311e423d8c6ea806f26ae3f143de87b311b650c48f4870311b2468c10c82571bea3b947d5913f060a4774a5154318f7a236c46488a728624b54189939121654d5e89388cb0c42233406f928711a23b344698f2111ba229c8ed8da529064d5c42491f5110a549a9abc7cd224e232c31088cd01be4a1c4688ecd11a63c8445388c923d21c0c6fa83670c42233494388d102623b3446981a5030a229c89388cb23ba433c86a8f55110a4d5ca938fd5068e3ac26fac8d911923c0c17381e11bea505c77e909aa71b3b344698e531ed22374467836723b93eae89388cb119a037c464928711a21ef49c8913f11b649dc15c8faaa7233b3446988cd0312449c46580df250e23449c888cf034a04c49c692df227d394e76688d306ce238a7b4d1271196231c31088cd27da037c76688d31c322374453919512b64a1c468901d10ca21bc7908da51ed20d9c4714f699192233c7b487d90f9a231c3fa87f3102242647fb927b26aa394c44b91d1254246d422c843d087249a470e9296a7db3b344698e1911ba229c8ca88c306ce4fb443788c522c323244718793074a45829f6cecd11a638641b388c911ba238c46188a7232a38c43e693ed1e6a23129c6c8cd05ce038488852df919e0be496f4e199d9a300c9438bcb224e2cd446588d12706365c463862117122e5c4668fbd173e4844914944b11a638649c68b01119e23246cc8ec9164e41b453f8a55118a458ca8e9503172a48148c59509284a2e44919922d29fa311470a8c751f2e481c784818911c622949488c5125b63e8c46c8d6512d20d941b088dd1a9e35c43c993791f02514c7a1901d0fea47a437f939b1a0a48e47bd952f29363c2ca8a8c7119e64b5c7d9828b1f624db47d0940e9c33231c31088cd1d9a4a1c4688fbd119e234c70c881106ce238a70ccecd11a638641b388e2a07f006c00a903e9c333b344638621119a232494388d11f7a231470c88cf114a3b3446983611cc623743c9937924823d0c4328ff71e5a50449568e5308824fa2943c6110c165402893c6230c3e540270cc36711a54e36469891f27193ef64698185034a247c93e54c1918a232479883a5218e231ca2f86f529821bec7de8e19224e236c94388e7119654ec8b690e7286e3f1416988dd1d1239dc8ea944311a5475609888c51e6254ec8ea88c7030a06949578e010e46504a744c8d1234e213c74495271c721fcc7e64fbda32a3864798912711b64a1c47388cb2a76231c46288c921c2517c1d28fbd11b2))) (q (q (ReplayFast.packedGroup 6 0x49b69ad926ca1db43b4466508ba116234a7d3d5031f4e2cd49e88f9aa27b0d9c46e90d911c54bee85092fb119244f4823858511b944f685092fb119244f425288dd0b0a52bc3365035826a3f1aa57c8dd0b0a2334a57836706ca0d8447188e511ce40d43c99121203a3cec88c89011de2230c9e588caa5f74bec9a188caa27b428489e88e520b21fdc4718615094a2374464836728e54166850913d11ca416446e513da142185425288dd06ca51cc46454af8312422a9a1d34311a2428430a94af1199462e9ad8a7ea143231c9add35b21420d9447252299f323b1c7cb8b97240e3c247c88b0b165250ac5c9921d2452512c96d9205231644f4a84952f1d1a3abca7e95071ff648b2850d0a111c640841b388d2a2fb23340c29111120245f2913d22711a550ae8368fa9166a4f4459153aba756234282cc8b51d9a4164823942b21b2238aa15cecd116a41641b39046a0b316144645035a1b22372a57d4af11a63b341b288e4a95f52bc81a88e311ba416477888c4a0b352bc76688e50692237476688e5295e4164a1588c712b240d447182ed203a37b497d9343250a49fc7eb80fd11923ed495b906123d2238c45d90d50b0a422c4678f63026253548c28f551c0637fc9f988c3225240fa951d1112232492495154af91ba3b34a57861512b23a5c472908b11c623147789111119e418446454afa95e231a6f6cded295e231a6f6c8dd1bda3b3474b934325f618544ac8df11be62cd44729195203a0bb447188bf1ec6233c09881cf17964e0c95e94d528523ba45d088cf11ca0bbc176901d21163594471942b14fe2e240e78c01232a35cc4648b010f263ed486a8e67288a3d5484e8dff1c064fcc4619129229e231452a948329961bec8ed90011a0a52eca8f8ebf21f63e7a7b1c8cf0262422c4718f631192421c3c990d529aa3ad26f6cecd1d2e238c4ac88bf039e465495e863711ce0d6c4725539aa7223226f9d08b11c623146f988cf22223bc446e4df3919241844724df19be23a5c4714df1917e04e406c80f71be237cc6f681cf26864bec30a8959232a3b34472939511ce4af488686370c764e4c6f488cf205a4c6c4649523286a40741a28ddf256a40bc77f879311b93bfe77f910d219e4e6473788c3009e46f446d539586424e548839104a45f3b34472518d96162c345818d992a5d5406304860d2a013bce779952f1f3646349179224a143428446e500f914e403aa22d01d28893ad646888cf026250a48c24f21a03a1fdc79053f3919225349f95445a3d251127f3cd651fcd4286850902111a53abe7578eb5280538566228e14a5fb239c84c92fc9d333a6446e5227a44e53c289bc8e51d9a44da74cc8ab1d314fce9f988c89f3f3e7c46e4e6f912239baa93d52711c94eee9dd88e2a7db4fb44724ea19d9a3a828dccecd23713d067668f40a14350ac3fb90a0a1b30d9486c53aba34e4eaa86cd0d911620d9c8608793119143661b38d6523d23b34458836111ce436486488c728f2236c6b890a11712233453f8fe7118a42948b2912511b2086480c8fe31f8a1efc3dc8b35280645844619245009e418c52a81cf1fda41344648b0118064e9c9bc88d11796233c5d09383276145864588ecd06c2239c86c891f1fc6458445888e7264a4b143dc90a1119a43244638ecd232a1f8c8ee88cf29be0614468884f08aa168c9d5905329393f8e4588ecd123e0d8447390a1119a3f8c42788d1296e23248ca8fbaa96f23243c994b71c61537e45890a1119a46544648fbba6f216147dd88cea03322c41b088e7264a3b3486c90c9118e51e446d88cb0f7e3f8c80c88c3079e537c92e88c8a0331efc45890a5203215f4464501991b24c9480c8f3d119200cc3c98fdca0334064a5b907ca1430d844588ecd11ce428446890511fea3d3c48f836506ce3d447f288c529ce4edc99290cf119e22146d291951f7649849ee88c89ea33b3482888b106ca3f941b38f4f11ce3d444428da50b0a23227a7c79311913fd6766836521b14146464879320a21ee43d988e72192231c4588ecd06ce3fd47a790c1099e3a4c2e4859b21822314892cecd0df60d948928ee6a0a3539c46250a191ce23243c9884f2192231c4588ecd06ca0d9c86c9527224a433c86090a11d264142850cff5099e4282864d0c9204250ac4588ecd123e0d941b0836711ce436488088d111921e4c9bc90cf2176233c9ee92611f7652048ca8fe5110a38c2880cecd1162239c86c942b22021efc3dc943d1192525c7fa500f8a06403c7fb53ed9d9a1ecc4299136a9cf101ca7388c6a58b1ecc9624ecd9d9a234c9f680c9119246747ef88dd11623b346019287224e2cd44658ff9170e52349f6942b0c42259c4698793063243046b28bcb11a24e0c6cb8f97172e481c7848def1bd62a046d493092a8e231452a86ff290a4edc37d8d0511b231444678ba106ca0d8498f94e51cce48446b888e71fce4b645808f1f161648a499a8b271646512c6e38dc920da540c6238f9317262e4462e92052466462c916950929fa310c61f8c5918aa31d473f8c711f653fe67fc88dca91b52347ef8ecd11a624a49f68ecd11a6032446e94991faa449c9f68a552a7623146b28f03170e3f7c8ce942b0c422a044b3928711a236a4465938317962cd47668c0311a6429486e88cf1742232458094cb0f263414860836506c2) (ReplayFast.packedGroup 6 0x23944bd88c920da3b34a2f86ff2242230c78480df119e3c84845934311a14e06472886d10d64e02962c5130a0a4b12823d54711ca3b348235513aa26542c70a54bb919a42c488c4ee59dca52eca74549fa93e40d47725047a08e49b2836c6f5101e3a5a764cec9277a2c9c8368b9925362e4c90e955f240a542ca128e1518ea45746228f97240e48547d18d051de63c2ca8a8c711e3633cc67a940926d93f9e7f38da4a8e351c46d24e519ca23e2a8c5ce5123153bce7288ef29e433c846d2501fa03e3ef2a9cce512a7145f68be8da49ef739447bd549b9ca2526aa7ece5129f94cde99b8da4a32f465c6d24e639cc636929b6ce5126d939d61b08da4a26f247c6d2527da03e49f2aa3c3651b493c264088e96a557204474bce9725553a467488da4a49f493c46552a3a54623329adcecd26b53ede7db88dca35b3b348d6521b9ca2486c78452079ca2481c78452139ca2484c7845309a612551a90bce51242d557e728955eaa433944a90550b9ca2542a82cc8e520b244daaa2c57d1c15501646e857d280a382a83dd07b2a894a6e6d28b8928e22e1a7c8cf912535394680f8c029b4b407c46954098e8a4e6aa25c8e50fea4b6a90bd21728953b1e7cc8ec7172e484490e8ba1172636648368af32811517e46286ff2242517a74bce9706ce234a927c8dd249e36947288e750fb651b49959087119d4d0e47293812686419c3fa8f3128c94beea9d92fb118a23348498365244d4bee462922725f60d9447252fb918a489c97d900927ce230c9e588e70f7e540486c87f324523f24805856709ba23229f3c8e70f7e51c49f380df21b2247c3f992291f9240448459029119e18f473193bea0234074808927d2232465c0c6943ea01323141b09226a7cf4f9ca9d922711894f9e4649501118a4f9c2ac8da12012239a9f3c8dd119223143c993e71e7644f48ca950124f6478470791e706ca23928f3c8dd11921e4c8ca88b10f7e1fcc8f38e6d1c623f4c73a8eaea27b23741b2913c9b4323744558da0a7cf23749f3836522794f9e80e93e711ba23240888113232a5404a9d81cb20ca3cc41b288e50f7e0d8471888e728a23cdc6d08531209a159c8cc90e111b14f9e9f387f706ca23929f3c8dd06ca44f2843d53b210e234c97d88c4a10f0d94a9d908711a64bec4625087a10e0d9c4715087a10e54ec849d09311c9450e8a188e69df323944538ef89c17382c9f34ef98f7e44da843d01f11a60d9c80f90871df2239a917d22f11ca465489e87bf203a3f1a843d01f11a6238c843836511ca3a34452884d226d421e466908b210e407c46988cb1cf251ca8a1c80d0fa6450a73cc7bf11b93be61b088d2a11706140c3908aa10f407c4698365118a407c46990872a763be446d8e791cfa239491793811d1a407488890ed1b6223448dc8f411f365194a2c88572a0e390c73493af1c5a3f1475e8ed90aa2386c93f92b5232a150c9ba88dd11924dfc1b3940511ce238c84c880d2776450c2248741285e49da843c8cd01be230c843953b203e234c1b28367123e0d84472922f2702238c46e88e71d1a1fcc9f6884d2026465479a88c4a027234c73c8e7d24fa3ef48cb93aaa27b23944589380a5b7239445293809fcf0d941b383611ae23f9a849c7f727013be677c901f06ca234a77ccef91196424c80f92db11ba44f446888cd1f7a44f446881a5119a061480988cd11a204c47ec8eb1020e444480e953b2701404e917953b202544f64728857245e54ec89e52dba12654ec47292db0fee0d9c4715093a03e234a89ed01311b947c691791f0a5372c045854ef9a03e3be44695047a08e4a6a77cd53b06c20d94473922f1df151c6a38836511c951c6a38913ca8132c2c594500fa01e239a9c0d38111894b6e462938191ca4bec89e88d29dfb0e941d788c311b2037c77e9380a42b485496d9409188d4da68439118a6574cac9b49092aa0f3a347cd929a9d5f424c2b3507b99ea09d4679501391ca1ef4809541fa83e4c24aa38f91161648cc5c8907b2a5e3abca83900b166a3fea7c5d51d1d923e2caa38af316162ca47d48b93240a4864a849503172248cc91594fd188a53cc5cb9211242e512ca12902524363c2462492151f4623445e5949b27063e1498c507ba0f63e9aa39c36511c9407e74b88e3203e22ec46e501fa5f623127e9cfd31b4946b646587bf23593f667ec901f11c94b26406880f259151c6a38836528e223943fb836711c551c646e953b0b6a51c4a3988c89f8f233488c8fc7022224048d688c2a02340742d69249a1da492480852298afa23228c5d18b24513bce8c58ef32141489e91390a0a7574eac8505539a142462ca9c518da31646327fdd18b1ff5549ea9390a0a6b74d6ca604f7ba142462c7bd4f85a3163e1485051f1a3e24282915d0a1231648aaa8ed0a1231654729cdd39b214154be8c5952e9f23462c7c85547a316551aa2cd459214136c66d890a0a8db51b485052c9a59242828dcd1b9214151969ad9464a8bf517c850541fa83e42829b6d18b26d9404e80990a0a35b46b48505199a33242828ecd1d92141469e8d390a0a127424c8505021878642827a0cf4121414a6e9ad929a9d1b1c8c85050598e5642829a1c72521414f2e1e790a09de3128c8504f3b893e4282890c4a7214152be23a90a0a08f25548504f9b88b642829e8c4552141)) (q (ReplayFast.packedGroup 5 0x551c96d88e50fe625eca2588c914aa4a6c812879320da4e6c984945f1a0a47648458fe71602233c5cf8f991b32458c579951d24724634a978b291f522e4c9028e632706546c9de8b91172e48cc908921b2a42485c90a94251d2a18f45e5922d29fa31147d187bd20b222248358fb72a2a15f459a949a9f4731145e5929b1602458c4648d992a3a3a44aa3944b25b623944bd879320da4e6c9848f9924722bcc8c68b291f522e4c90293bd172e484490b902524364854a128fa32a5e3c243818c5123d2341480e87f311b631f483d8efd1d723944aa28b349ca331f446d8bcb18a2236494d8e511ef6097c7d04eb99b32140c75c4efd91920e9477e88c300de01e47724eb99d723adc58093e9270a473472a8b351b3e3b2274ac8e71d22233c408954725b623944bd88c90f263c243f9944b1d2a403c83992ad213211049aa8eb29cc73b3447388d1109e18f473193aaa3b323144738e912a8e4b6c472897b11921e4c836901d0fe63b34a25947123b24924a7788d1109e4bec9d590871d724bf446752fb9d22239c46295472896239496d901d11921e4ca7788d125f6213c4bd906d234e492446183a50fe618fc3209197232a478485893991d323b4c8f5943b27021ecc9628eeb26b6411c8a18ef120423c72843ce9111ce2314aa3944b25b623944bd88c90f2641b48438ee711a2469c42788c3074a407476693a326d238ea8cbd197226e49f271dc8e72a8e2394468884f25b61fcc4bd8ecd28964eac71d91af0f66532493394af218d53be4648e910f26239c462954725b64074a3894ef119e04c480f9195297553be46488c52492230c1d28e910f26239caa392db203a23943f9897b28e2204489b94ef232e403c93892a2a9df2324748879324fa53bc8ca93b31c61492647388c91d221e4ca2f8d05118a551c96d901d11ca1fcc52a94712536037c9249065223201bc03c93a91d2e20cc38191371fce47c48be9383119e2e7c8b193d91796446c8cb927d2a72465459a87bf1c163684802511b919e551c472900f22354f6646788e71d22551c96d88e50fe623249ec863d201d47c674880df28e2551c96d901d2492446474b870311b23f9c628906500f201bc9d48d05289623944bd88c90f2641b49cd93090fe63b3494d902511a22f2497d884f234e2cd48f892b91d42236c63e88cf1742547c9098b0124723e64763941f1f22462caaf922d165250ac9da921529fa2e4ca4f92052802544a74bce912a8e4b6c472897b11921e4c83687f31d9a512c74b8f09101a233c84381311dce234496493d1109e4e949d191f126ea224446d916d208646547e28e30a8bf2314748954725b6) (ReplayFast.packedGroup 3 0x1cea54ecaa390931d2139d64668e7528e23f6494d88cb11ce3a4446488c52a8e2394a2592db1d9a2294431884f109621343f988d1211641b49558ee7106623747f094050afa3adc72b8e31266e22249c55471a53651c446888e71d22232446e88ab2a8e3c9aa38c8c52536232c46488dd0afa3a4447388ab21164aaca3895470df61bd447292db1df2549c76687bf235a40744198e8d11863b9c8be8e0b249e233c72b9440a1173a44464879311b94aae46e94712536232c4738e91119222ac95588cf211604c480f9547245d4aae9558e90a53723744738e91118a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000000000200010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000200010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000000000200010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 129, 184] 0x10000000000000200010002000000001000010001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
