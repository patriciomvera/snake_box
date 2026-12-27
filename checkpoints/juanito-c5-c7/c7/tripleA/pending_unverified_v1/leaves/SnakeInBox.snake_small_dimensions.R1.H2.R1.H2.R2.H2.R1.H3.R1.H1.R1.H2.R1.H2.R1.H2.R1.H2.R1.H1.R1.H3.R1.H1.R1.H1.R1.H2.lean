import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe05b9370)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xb255d2b8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10c611420)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x9a11406805)) (.fork (leaf 0x15a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xca58d240)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x13a844)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023e4788c1)) (.fork (leaf 0x3105208c11021441004) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xed5d3254)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbd5732e4)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11762726c)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13a25446885)) (.fork (leaf 0x1aa2644a885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1015fb260)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd65a5246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13d84a)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x103145) (leaf 0xe6dc6250)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb7d68236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x13583a)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xe21a418829)) (.fork (leaf 0x1a626c4b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xfbdf025c)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd159b244)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12964b494)) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x70060)) (.fork (leaf 0x13222442809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12c828)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f2fc)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x11de34466)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4588ad)) (leaf 0x114197)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x1328b4)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xdc5b124a)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x133e604be)) (leaf 0x1e23bc688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 31 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23dc6c879)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14267d284))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe35bf24e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb4d622c2)) (leaf 0x10f19b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10e615428)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2744680d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xcdd94242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x126e46274)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x5a034)) (.fork (leaf 0x18e25c47887) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf05d93b0)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc057923a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11ae2e26e)) (leaf 0x1151df)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f23645c899)) (.fork (leaf 0x13225c49817) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x104e02262)) (leaf 0x3a03c0700d119c33048050))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd9dac248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x10a177) (leaf 0x130e5a4b2)) (leaf 0x3dc3c0778ea1cc3385706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 1 3 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 24 2 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(prev h 36 6 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x14621441803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea5cd252)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11c888)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x114621440)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13225449885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xfddf425e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12c651278)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19623c45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214424811) (leaf 0xf4de23c2)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc6d8630a)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11fe3846e)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023fc708df)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10a60d264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde5b524c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13766727e)) (leaf 0x2023c458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 6 4 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 31 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12789e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x11a884)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10d613424)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x11e22c0780b)) (.fork (leaf 0x13a2344280d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf85e925a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x121812)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x124e42482)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x4c018)) (.fork (leaf 0x12e23c43883) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12b826)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe57523a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13783e)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1aa2744a885) (leaf 0x18c711620))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1035ff260)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12fe584ae)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x2023fc778bf)) (.fork (leaf 0x14621c42883) (leaf 0x14585a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xb956b2d4)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11361f43c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xf21a42c849)) (.fork (leaf 0x1a62cc4d893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x104159) (leaf 0xfcdf225c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12a64d498)) (leaf 0x1f23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x7e07c)) (.fork (leaf 0x15226444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xf3de03be)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11ee3646a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1a2334648c5)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x10960b264)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdd5b324a)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x134e624c2)) (leaf 0x2023c476871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 31 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023e45c879)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x145683286))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe55c3250)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d662ca)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x110619268)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a22444788d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x122814)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x128649490)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x43)) (.fork (leaf 0x15224444885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf15db3b4)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x11e88c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x138840)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2644b817) (leaf 0x2bd))) (.fork (.fork (leaf 0x10aa13) (leaf 0x106605262)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xdb5af24a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13e8cc)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023fc788e1)) (.fork (leaf 0x18a25446885) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19214424809) (leaf 0x12a8a4)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xbbd702de)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x115623444)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a2644a885) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd4da2246)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12d653278)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x10a20c02803)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf5de43c6)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x120810)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x121e3c272)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb0559232)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x133836)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdf5b736c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x102a03) (leaf 0x1408d0)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 19 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3e47b877)) (.fork (leaf 0xfa1d43685d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe0dba372)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb355f2bc)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x10ce12422)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x11e21c07807)) (.fork (leaf 0x15a27446885) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf7de825a)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcb58f240)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x124641274)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4708c1)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee5d5254)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x11d80a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11862926c)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1722a44c889)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1025fd260)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x124818)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12f65727a)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 33 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x110a1f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10c145) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb85692d0)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x112e1e26a)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19231c24847)) (.fork (leaf 0x1a62cc4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xfc5f125c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd1d9c336)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x129e4c496)) (leaf 0x1e23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xf3)) (.fork (leaf 0x15226448889) (leaf 0x14b866))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf35df258)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc3d802fe)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11e635468)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc5c8b7)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x108e0a264)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb224a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1346614c0)) (leaf 0x1e23bc58871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 2 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 21 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 31 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023e4748b9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x143856))) (.fork (.fork (leaf 0xca12422805) (leaf 0xe45c124e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d642c6)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10f617268)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a624c29813)) (.fork (leaf 0x13e23c4580f) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e8ac)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xced96242)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x13b8c6)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x1922a444887) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda3b2)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc157b2f4)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ae2644b887) (leaf 0x2b9))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x105603404)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12589a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13165b4b4)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 24 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x113183) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xbb56f238)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x114e22442)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xfedf625e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12ce52278)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x13a23445885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xf55e33c4)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xc7d8830e)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x120e3a272)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x119802)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x10ae0e264)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xdedb636a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13866927e)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 32 2 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 13 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x112a23)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe25bd24e)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0xb4561234)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10de14426)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2344280d) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf8dea25a)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xccd92242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x125e44274)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x54028)) (.fork (leaf 0x18e23c43883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x10714b) (leaf 0xefdd8256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x119e2c26e)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1722d44c895)) (.fork (leaf 0x13e2644b893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x131832)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd8daa248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x105177) (leaf 0x1306594b0)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x14624c42883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe95cb252)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xba56d2d8)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x113e2043e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xe21b42884d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x154878))) (.fork (.fork (leaf 0x108159) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13c8c8)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x2702e03c04005006)) (.fork (leaf 0x11e23445883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf45e13c0)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xc5d84306)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x11f63746c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1c2374688cd)) (leaf 0x1b22e44c895)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x109e0c264)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12681c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f8ce)) (leaf 0x1e23b458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 2 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 6 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 31 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 76 [74, 92, 108] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x146685286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe5dc4386)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x11b886)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11161b268)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x620b414825)) (.fork (leaf 0x340580a012223044010) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfb5ef25c)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd0599244)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x128e4a492)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x64048)) (.fork (leaf 0x15226444885) (leaf 0x14a864))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xc257d23c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x11d633270)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x63e))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x107607262)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdbdb024a)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13365f4bc)) (leaf 0x1e23bc748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 31 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(finish h)⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 12 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 37 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x2023fc708c1)) (.fork (leaf 0x3105209411821441004) (leaf 0x14785e))) (.fork (.fork (leaf 0x19216424809) (leaf 0xecdd2254)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbc5712e0)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11662526c)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d638c35863)) (.fork (leaf 0x1aa2744c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130830)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd55a3344)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12de54278)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x11221404805)) (.fork (leaf 0x15a24446885) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12d8aa)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xc958b240)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x122e3e272)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb155b2b4)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10be10266)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xdfdb836e)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x10617b) (leaf 0x13ae6e280)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xe0dba24c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xda19431825) (leaf 0x10ce12266)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x6a0940a805)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf75e73cc)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcad8e240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x13a8c4)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023e4708c1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xeddd4254)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xbdd742e6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x117e2826c)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x19a31446885)) (.fork (leaf 0x13225442815) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x101dfc260)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd65a5348)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13d8ca)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x10ea1b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x107145) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xb8569236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1358ba)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xa213424845)) (.fork (leaf 0x1a625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xfbdf03de)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd1d9c244)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x129e4c276)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x73)) (.fork (leaf 0x1922a444885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x12c8a8)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc3d8023c)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11e635270)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1722dc5a8b3)) (leaf 0x115197)) (.fork (.fork (leaf 0xc216428821) (leaf 0x108609264)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b1360)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13466127c)) (leaf 0x1e23bc68871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 25 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 37 6 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1f23dc5c879)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe3dc024e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb55632c4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x134838)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x19e23c2780f)) (.fork (leaf 0x12223c4580f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12e82c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xce595242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x13b846)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5b036)) (.fork (leaf 0x13222443885) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11b62f26e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2b7))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x105603262)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12581a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x10c177) (leaf 0x13165b27a)) (leaf 0x1121ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3043085109211421841802) (leaf 0x14685c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xeadce252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xbad6e238)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x114e2226a)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13a25449885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfe5f525e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd3da0246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12c6514a0)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15626c4788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf55e3258)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc758730c)) (leaf 0x1722a453829)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x139842)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023fc788ef)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10a60d418)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdedb624c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x137e6827e)) (leaf 0x1e234458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 92, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x142854))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xe1dbc24e)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xb3d60234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10de14266)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xda1341680d)) (.fork (leaf 0x19a2b446885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf85e93d0)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x121892)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x125643274)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x4e01c)) (.fork (leaf 0x14e23c43883) (leaf 0x148860))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x12b8a6)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbed7623a)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1378be)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1da3345688d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x158880))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x103e00260)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd85a9248)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13065927a)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 1 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c42883) (leaf 0x1458da))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xe8dca252)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb9d6c2d6)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd219424829) (leaf 0x113e2026a)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19a32c2684b)) (.fork (leaf 0x1a62cc49883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x105159) (leaf 0xfcdf23e2)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd2d9e244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13c848)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7f07e)) (.fork (leaf 0x19226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf45e1258)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc4d82302)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11f637270)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2364688c9)) (leaf 0x1b22e44c897)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdd5b3364)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13f84e)) (leaf 0x1e23b468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 9 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 5 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 76 [75, 92, 108] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1f23645c879)) (.fork (leaf 0xfe1dc3783f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe5dc4250)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11b806)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a268)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c628c31823)) (.fork (leaf 0x1a22c44888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xfadee3da)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x122894)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x128e4a276)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xc3)) (.fork (leaf 0x19224444885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf1ddc256)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc1d7c23c)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1388c0)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ae2644b817) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742c821) (leaf 0x106e06262)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdb5af35c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13365f27c)) (leaf 0x1e23bc748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x2023fc788c1)) (.fork (leaf 0x3105209411822042804) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0xec5d1254)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbc571238)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13683c)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2744c895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1005f925e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xd4da2342)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12d6534a4)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x5209404805)) (.fork (leaf 0x13a24446885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12d82a)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x120890)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x12263d272)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xb0d5a2b2)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1338b6)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xdfdb824c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x104a07) (leaf 0x13a66d280)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x18210418821) (leaf 0x12781e)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x11a804)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10d613266)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xd212414809)) (.fork (leaf 0x19a27446885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf7de83ce)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcbd90240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1e21c437851) (leaf 0x124e42274)) (leaf 0x1f23c4748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x42004)) (.fork (leaf 0x12e23c44887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xeedd63aa)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11d88a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x118e2a26c)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2744a885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x102dfe260)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd75a7248)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 56 [55, 40, 120] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023fc7d87f)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x129822)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xb8d6a2d2)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11361f26a)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xe21a428849)) (.fork (leaf 0x1a626c49883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xfc5f13e0)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd259d244)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12a64d276)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x7c078)) (.fork (leaf 0x1922a44c889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf3de0258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc458123c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11ee36270)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e4608b9)) (leaf 0x1722644b895)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x108e0a412)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x134e6227c)) (leaf 0x1e23b474871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,(up h 76 [75, 74, 92] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 37 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x2023e46c8b9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1288a0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xb65652c8)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10fe18268)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1622444788d) (leaf 0x151872))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xfa5ed25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xcf597242)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x128649276)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x60040)) (.fork (leaf 0x13224444885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x1822f45c841))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x11e80c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1722d4548a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2bb))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x105e04262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdadae24a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13e84c)) (leaf 0x1e23bc768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x115183) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19216428849) (leaf 0x12a824)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xbbd70238)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11562326a)) (leaf 0x1c23744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x16a25449885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xff5f725e)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xd45a1340)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12ce524a2)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15a23445885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf5de4258)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc8589310)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x119882)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ae0e41a)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xdf5b724c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x10117b) (leaf 0x140850)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 10 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23dc748b9)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe2dbe24e)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb45612c0)) (leaf 0x10d19b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10e615266)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcd593242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x126645274)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x5602c)) (.fork (leaf 0x14e25c47887) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf05d9256)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xbfd7823a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11a62d26e)) (leaf 0x3bc3806f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1722dc4c897)) (.fork (leaf 0x13225c49887) (leaf 0x2b3))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1318b2)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd95ab248)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x130e5a27a)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 1 2 (by decide))⟩,(bitC h 12 1 0 (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 30 3 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x12621441803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe9dcc252)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x11c808)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x11462126a)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x13a2644a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10c159) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x123816)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12be50278)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13623c45883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf4de2258)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xc6585308)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x11fe38270)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4708d1)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x109e0c416)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12689c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x136e6627e)) (leaf 0x1e23a458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 6 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x144858))) (.fork (.fork (leaf 0x102145) (leaf 0xe65c5250)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb7567236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c268)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x15229c14827)) (.fork (leaf 0x1a626c4a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xfb5ef3dc)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xd0d9a244)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12964b276)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x6604c)) (.fork (leaf 0x19226444885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf25dd3b8)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc2d7e23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x11de34270)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17a2ec568ab)) (leaf 0x110197)) (.fork (.fork (leaf 0xc217428821) (leaf 0x132834)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xdbdb035e)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x133e6027c)) (leaf 0x1e23bc74871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 2 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e4788e1)) (.fork (leaf 0x3105209411021441004) (leaf 0x1478de))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xecdd23a2)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xbcd722e2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x116e2626c)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19231444885)) (.fork (leaf 0x13a2644a815) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1308b0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x12de544a6)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x5a09406805)) (.fork (leaf 0x19a24446885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf6de625a)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xc9d8c240)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12363f272)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb1d5c2b6)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x10c611266)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xe05b924c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x10817b) (leaf 0x13b66f280)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39965f58e2d17d9339e5568e2b155d397e72d89e71cbe339a72dce571cb6399272fce5b1cbe26fa72bce691cae268272dce571cb62692734c9991336399e733884b097e2122733c075108e130c4244e65937a27144e64e579cae39444c84e579cae33a44c04e579ca6395c4b84e539cc6394c4af4e6392ae256472ece5d10961224248884700a2213a72ec04d00aa211c246884e9cc335fc7308a349aff289c7188a289cc3398450b8a249cc338a47308a149c53281c7148a089cc3398472d8e5f140628144f689ef1afe268c4df8ce713ca39664e9889913a9339e4e289ce9aff27bc4f68999112e266a72fce5b1cbe26a272dce5b1ca2264a72dce5b19d2260a72dce571cb625ca730ce531cc1395e7298e5712c1394e7298e551299394e7298e231c9e24dc49c892f12622484486890710fa2422730ce611cae396c72f8e5119d227ac4e289cf13d227544e9896112e6260c4c989a9137e268c4d28999133626444c0897112be255c4ac80a30a26212a72fce5f1ca2265272fce5f19d2261272fce5b1cbe25d272dce571cb6259272bce571caa253a72bce531cae24f2729ce231ca6248a711c91b1c462472730ce61138a2742730ce611cb6397c7288ce91caa394c4e089c3135e26c46bf894f12ca25d44c28995134e26a44cd8993130625cc4b0894d19ce248c49b893109ca2122673c91b19ce24726bfce571ca624ec49e8931124635fc48e4e619cc239446748e5f1cb6395472b8e531c9e26ac4d68999132a26144ba896312ca255c4a7893b127a24bc4928015120e243272dce551cb6254272ac9451c4a251a730ce511cc2265a728c9891c5e262a730cce91cc2261a674c9791c4e25ea730ce5f1cc225da72fce5f1cb6259c4b4895712a2251467489469cc3398472f896a9cc3398472889549cc3398472a89429cc3398472c892c9cc3398472e89189cc3336c66c89049cbf394472d89529ca3395472889409cab396472a892a9cb3397472c89169cbb336466b89029cb7394472b893e9ca3395472889289cab396472a89149cb3335c66a89009caf394472989269ca3395472889129cab335466988fe9ca7394472789109ca3334c66888fc9c9f334466788fa9c97392c64d4e4d9932392e4318c969c7f38fc5bf4e499c7e2df2723ce3f16f5391671f8b789c8738fc5bb4e4196ea38fe42c8b729c7b002445e800a9c77002445d800a9c73002445c800a9c6f001445a80069c6b001445980069c67001445880069c63002444d800a9c5f001444a80069c5b000444980029c57000444880029c53000444780029c4f000444680029c4b000444480029c47000444280029c43219442d88769c3f218c42c88749c3b216c43288729c37216443188709c331ec40054e178f5e002a70ac7ad0015384e3d5800a9c231e140054e0f8f06002a706c7810015382e3bf800a9c131df40054e078ef2002a702c7770015380e3ba800a9c031dcc0054dff8ee2002a6fec00b0ede00226fdc00b0eda00226fcc00b0ed600226fbc00b0ed200226fac727000d37ce39280069be31c8c0034def8e42001a6f6c71f000d37ae38e80069bd31bec0034de78df2001a6f2c6f7000d378e37a80069bc31bcc0034ddf8de2001a6eec6ef000d376e37680069bb31ba40034dd78dce001a6eac6e5000d374e37180069ba31b840034dcf800e1b7c0024dcd800e1b740024dcb800e1b6c0024dc9800e1b640024dc7800e1b5c0024dc5800e1b540024dc38d6e000a6e0c6b5000536fe35980029b7b16f40014dbb8b76000a6dcc5b9000536de2db80029b6b14dc0054db38a6a002a6d8c533001536be298800a9b5b14bc0014dab8a5a000a6d4c4ab000d369e25480069b4b129c0034da3894a001a6d0c4a3000d367e25080069b3b127c0034d9b8936000a6ccc4990005365e24b80029b2b000c24a80009b27000c24980009b2311cc0014d8f88e2000a6c6c46f0005362e23680029b1311440014d87889e000a6c2c44d0005360e22580029b0311240014d7f888e000a6bec34b001135ee1a480089af30d1c0044d77868a00226bac343001135ce1a080089ae30cfc0044d6f867a00226b6c33b001135ae18b80089ad30c540044d67862600226b2c3110011358e18780089ac30c340044d5f861600226aec3070011356e18280089ab30c0c0044d57860200226aac2ff0011354e17e80089aa3002417d800a9a9f002417c800a9a9b002417b800a9a97002417a800a9a930024179800a9a8f0024178800a9a8b0adc0024d43856a00126a0c2b3000934fe15880049a7b0a4c0024d3b8522001269cc28f000934de14680049a6b0a2c0024d3385120012698c287000934be14280049a5b0a0c0024d2b85020012694c00504fe001a693c00504fa001a692c00504f6001a691c00504f2001a690c00504ee001a68fc25d0001347612d80009a3705c40004d1982de000268bc16d0001345607080089a27037c0044d1181ba0022687c0db0011343606c80089a17035c0044d0981aa0022683c0d30011341606880089a0702fc0004d01817a000267fc06b000933f6034800499f7019c0024cf980ca001267bc063000933d6030800499e7017c0024cf180ba0002677c05b000133b602c800099d7000402b800299d300e40004ce7804e0002672c0250001338e011800099c300840004cdf803e) (q (ReplayFast.packedGroup 6 0x40fe198833510ce1ea442e503d8876211a731c86b1fca40ea795c7a11e56219a72ace551cc540ee419886aa0730a7c175503788ba10ea81ac85101de406a819cb810ce62e0a818cb93172a089c115886ca05f060c7404f1f82f63c7c42b502d905e21aa815c073108d40363d487a71e0a2132808d011201940a643482b9080d409e1ce83991ae6357c70f50258d8e1d72811c85f04aa220412c5021909e21fc0b2501f8c86191c42a818310a53bc61af835d06c23bc42d4501d90a6233c2fb501b835a214280cc08d012a386a80bc1190222387a80ac40910d1404e4288183035940460fc864510a9403e0fb81fb10ae40363248852a017215c0f9820aa013219c41a88011039401e33e86831f614016381870b1c39400e38d871907b5400642b80c704113ffe04d8f3d1c353ff643087611bb61d727fdc115022e21b27fcc4b71fef175c2fa4ff5908e111445f843c9fcb3f9440588529fe71ecc7104ff18d821b3c7f7c25110bd3fb60908e1e9fd714a44254fe99fd20fcc4354fe9904221a41f888549fcf094c42f4fe59df60f144334cf599ea386a7f1c29910cd3f860e588529fbf0f6c4334fdd82f205f4427853f10993f6e4298cf919e6072a7ecc1e310a93c5678a88689cdb213c0788e6c9faf03c40b04fd5859a0b0c16488610eba3f4e360885e9fa30b0c2034ed187563b444334fcf909e03c40248f7e9f9b08441284fcb9a1a387a7e4c7070dfa38727e3c84b0a4a23042914fc5909e05840b48d0d1ae2387a7e1c0b310953f06427836302c13efe09a80f31e2537f66fe8df706f63ecc4354fbd9096149446485289f770dac2044fb98f8a1f0c7104fb790c21d743af87330e8638727dac1c910a53ece3e687cf1c413ec627984fb10dd3ebe0f5820e9f5b21340be8fa09f5711e4240886e9f5321a41d4840a9f4f1b1c36583989f4b21843ae88f10ec93e8e43483a908193e86426832f026d3e7e0c085c304113e7642384871f37198c21d4f9990d20f9c7cbc40d115e102a7cac1eb04193e4e13383989f2303d42a4884c9f1f05e41af83989f1b04dc4264f8b9ea20e7a7c4c84f0f7a172c2d44f8790c21ae43a087649f0b08dc11d83989f07213409b8d551f030c6c70f4f7f82f20d7c0b04f7d838e214a7bdc40f10d13dc67b88c189edf3dbc6344f799ee2306a7bbcf7118393dd67b78c6a9ee7212c39684ff0a453dc660a8e35182d3dbe6328e3b18cd3da67b4884c9edb21a41f7840a9ed7213c1ac83611c3e16ac71d8f198b163c627b4ce7b114204e27b3c60d0c1e3d5442b4f6590ae20dc43581f31ead3cc67988c2c9ec73cc46174f619e6230c27afcc3d05a630fa7aecc8506f6321a7adc1a910a13d661f284089eaf05e41074f55909a05cc73d4f539c720c227a8c37506de387a7a7c62710a93d3625a84cb1c393d2e0e788529e67180430488531e6621427a4c73b10d20b2c42f4f4790a20ea40d44f2d90d6107479683751c3d3d161e7819c9e8721a47a0c35d08113cfe09c884c9e7b140404e88549e77101c4344e17909e16a42d98e170f7e388279cc40b10d13cde42785af11b216b2741c85510a6176c7414f358ac2047c4294f3383063a02798cc291c6e30aa76ec58f1db93cbe4278d6f1af6059a796c41d1ae61082795c3390f4a2132794c7350e6e21a4793c35d04a13c963a28e1c9e471cbc39c8e1c9e43213407481111cf53c7e0bb85cf109936f64358833106236f46e1cdc310dd3c766f484d71bc6214c0f98f1b906221aa78cc5871c413c5e4348d311e2b0e9c2034f0f9c721ee47874f13909a04d409b8d051e2335a470f4f0f8ce21dea786cd711aee0e7a785c7c50f9e0cbc784c39f115a0e6a783c73d1c393c161af8f0382ea0e62780c443108d3bfe430873d0e5a1d8a77ec6cb04ea218277dc809100a214c1e3886a9df30f9c2054ef7859a0b243ae86bd10bd3bd616584069de70b0c160884b1de3123c42f4eef8a9e14ec7104eed8ebe2182775c5430a723882774c84f020e0582773c3e9104221aa772c84f02ce3b8e0a081471c3d3b8608e831f02753b7e211886a9dbb16440a28e211c76387a76dc29b052e386a76cc1ab10a13b5e210886a9dab210441f88571da7031c4304ed18ff20ed44284ecf90ae05f41074ecd999a3372732ce6517e93b2e7328bf29d9339945f84ec79cca2fba673cce715753b166738ab89d87339c55b4ec199ce2ad275fcce715653af66738ab09cc339845234d7f9afe28ca75dcd7f14613ae66bf8a2e9d6f35fc5164eb59afe28aa714ce2914253ace7148a109d6338a45074eaf9c522832756ce291415397e72f8a009d57397c4ff4e5b9cb6278a754ce5b13c1395e72b89ba9d4f395c4dc4e699cd2267a752ce6913393946728898e9d4739444c64ce999d225fa750cce912f9394e729896e9cc7398c4ae4e9f9cc6256a72ace5512953a7672a89489c47388c4904e9b9c46247a727ce4f121d3a66727890c9d2f333c47c4e9590b619da749c8650bb93a4642d84329d1f218c1fa4e8d90c60f2a745c86307913a2642c824a9d0f216410e4e8590c60662741c863032d3a060d788509cff174473f83bb10a539fe2e885d91cfb07344294e7b827a213273cc45f108d39de30088669ceb083442b4e738aae15947104e7190ba0844132823e9cdf03bc736c17302c139ae1b983791c3d) (ReplayFast.packedGroup 6 0x4432889d1132125442e8858b25221d445657e911499cf339c8734ec59d8a441a761cec322113b06760911a9d7f3afc88e5011a0222a5c75e4eb594323ad2756c9f11d59394e7298e689d433a847524e539ca63942750cea11d45394e7298ce89d433a844b68e9f12663a7274dce9b1d2e242a8e8c2a1239f431442e51cd9da221a28e5ccc919963b32835d06b10cd3dae1a68f6aa1ab154c86a4fbf9f7e21327dbceff1f6d3e0e7c18e7a9def0b0c77b5135a26a213a899c35d2265430625d90c0a39342144284ff99ff221427e8cfd110d140363ce900ca38f082442b4f6590863d92770cee110994716733807ca387399c03d51c187b2219a8dfc1ab10a13e567ca88569eff3dfc42751bd9c5e01b28ddce25007546e60f38854a36f38c407151b58c562152715ce2b0b7d46ce2d8884ea36316bc42751af8b56213a8d6c5ad109d46ae32e8856a353188442a51a78c4621528d2c62510a9468e12b885ea343058c427519f87b2219a8cec82d10d5466e415886aa333149442551978036211a8cac13b1099464e09a884ca3232074433518f8c5221528c6c5211095462e3b28860a3131d8443051878ec62182745cefb1d15461671b8728a30738bc25651818d2621728bfce35052945f620f886aa2f710944354e8d9df63a328bcc69710b945de71c877aa2eb059c42751738416215a8b8c169109d45be0b0884ea2db083c42b516b87be219a8b4c20910ad459e1068856a2cb0bbc4305163881a21a28b0c5b3109d457e291884aa2bb147c425515b8a4e212a8acc445108d455e2208846a2ab02dc425515389e221228a8c5f510a1453e2c0884ca29b02e4425514b84aa217a8a4c2eb10c1451e12c885ea28b02d442551438eba21828a0c01d108d44fe00c88469c4f389c24e513d8d2a217289dc69110b944e6347885c9dbb052c76e51378312176c4294daf90aa36bc6d88628a26b04040b04d55909e42ec0b081470282355470f513385821042898c269073144be2308848a25b1abc42f4ee78d8e1fd27f4cfe91dce2152895c85f04a609441359096a2531e6c3c88e20a24f38cc37551258f8e1f24437506790ce0eec8654efb9df6419a891c84d065e04d2890c60710a1447e72e848b04a1388e7118934a0234044560511da0222b0a88dd011158944665898b16a22f2c4c58c511596262c52889cb3b167d444659d8b40a21f2cec59e5093a1262d3a886d09316a1442e8498b4ca1234244607508fa11e30da846d08d18c1422e8458c70a113422463c505fa0be3282830d0611951421e8438cb8a21340445635107a0222b22882cb131635440e5898b1ca2032c4c58f50ff96762d0a87ecb3b168943ee59d8b46a1f3424c5a950f7a1262d5287ad091182143ce8488c12a1e3423c61c50efa11e30ea876d08d18c543ae8458c72a1d3422463d50e7a0222b2a872d09316ad438e8438cba9aff35fc52250e1a0be328a86fd061195539867308a5ea1bb172c2e68398a1b7181c42650d981ce03e470f50d787320e7c12f8d1b10d93bee1de8efb10cd435633587bb0ef5434e215842910dd4346427805306d60582774c5470a7e211c42780491dd1433e42880771db143364358ddb1bba20c2865c3dd10cd43260638861218f1c4442450c58e362122861c0f7108d43064288e67097242940d450bf9cba014c28f4e0d9c1a388285ece5d090a42a442350bb82ca213a85cc3bf07c142de0f4820e9c2f385c42f50b5882a21ac84f8e62a16735ec70f50b19b3e368c7a750af9e8e342476c50ad8bfa2132855c06f1c353f9620a886b1fca427c41850a98d823fc4108885ea14f13dc27f8e1ca147062c85150a58202211a851c0eb2035428621f8846a13f07d43298852a13b219c19b83d8a137151429f8f5aa1330bb44305097848209144364e9988ba118442680ef1d3142562d4884e9d5717f44244e5f8d8a1b047c74f2b8f3e3cac4268e9982e604d2727c0991c3538a64e289ca9cc339846bfcd7f1c52285c5114e239c46393c74b88f711ea3a644838879121138a67148e5f1d5227544e98eab13da22644f75011a022213455e817f157d4046808884f157e172455e5011957a3c7c55f5093a12621548088857169607b45a45093a12621ac5a58651169140465a590111691424e5a5900f169142466058e331819423e434908f109630cc1668c34a11f30d47a48c32a11b317471c8c5ea11731bc81f8c6ca11331d471e8c76a10f421c42a8869196e3b9c65a5087996e3fa465a505fa0be21a2830cca5194e4184833cfe510d54186830906710cd42160c181aaa10706a442850818962387283fcf511dbd41f63078848a0b7014c82d507b9da2101a83ccb810cca2e0a83bcb93172a1a2433f886ea0e704f409a8325202d3e7e7cf9072a0eb182442450738b86215a838d0171f1941be42f866309161ac2836ce371c3941ae1ef83bb1cc541a62e9819510a5419e65283bd194d41966628cc6a0c70eec1ef5061994a3bec653505f993a3b4464f505d83ca2152826d04d10cd416e1b58164a0b3213407783b120af405c09d50558226047470f505386ce387a828c85103523a041d981871c35413e427817501de059a826c3a907b1412e427817906be059a824c9af09b226c2823c39d1abe0e62822c1691116059a821ca490ac2292a820c55d10dd4086427902102cd))) (q (q (ReplayFast.packedGroup 6 0x389a932c9d5012e274a931cbc30d3e2f02930d18711da3bb27e6cfcd10bd497e337903ca42f485c423525da02e3df292dc8472142230c8ac52419b42490292cc855226e463a911ce5d2445495e3319250a4ab217422f86632271452643091492132350476d5253830a3a02928ce6700e640f2927c185203542062609080a49b0c641918e1ea4970f047ef5249987a48d461f5247990e3ecc6424f9b9f36211a922ce210baa161c8c752439c423ee43ff903a9f37117c7cd4f8989163e2291ac74d246934f669e8f4aa48319bc70e523f86560c8470f523d990e1f2c6425221909a213c0ba91752442465291dc2191ea548e66b983a2a46f3ee4816521790ba1c6442e86630f3a117c90b52358e963872919cd73073d48c642a8edd231d48be6978e1aa45b133c70e522b97861a745e05225974a2e848eb9224a45309bc1998398a44f486c429522597722ed45e78bcb2236476e8848bff17fa476c7518c511cd1486e90d884ca44716948b752219a1a387c18d8d69073d487e3f787f3227140e6430826f207148766b38e1ea437405c8ca52199cf2217290bc6bf227144be017912f108d48566d48e1ca4270f0c86552118666464a907c2a30e2a219a906cfa7241709cc42e4e53909e3c341a89174a0bf2ebc5e450e9975e2f12720cb87172d3a867508b9c9c8b2e1c5ce510ba21639127bccf791c81422e8858e40a22f2b9488b511595ca4452808d01115a543c65338a80a1134224543508f94ce2a1a75bceb7149d3d8651e8a4e9d6b28f452a5061a0c23ad2756cead1d69439e8738ea19d4243e687c8f799ef23d8484790f1211643ae8759089a1123adc8744f6b86be3daa75bceb720c2417a86ac79521a941867149060a16f42dc42b4e239c46394a753ce231d4d395e7118e56a3bf388c8ef50e79c46439a750ce231d4143e671190f89ef3388c7bc4f619c463d82847ce23211d43c671190f0a117388c84550eb9c4643aa844ce23211143a671190e89d6f388c75b505f9c46417a830ce2320c139567118e549c53388c71452098ea61d42903c75309c548163a98436a4071f5436952018faa19ea8ffc7d5086947f6406856ea3f7209428851f984020aba8fbc20107a547d61008224a3e70b6406751f186fe09328f7c37f006947b61bf810ea3d70dfc11151e9879e0f328f3c3cf055547961fd8220a3c7208c28751e187f20fda72dc3f90335395e72b8e5aa3bf395c4ee4ea79d4e477a72ace5513b1394e72989d8a3bf394c4ef4e299ca638a2871d0e31981392e6468e4aa3bb322c7254ea5991a3a92674cc8b1d4943b68768c829cd339a464150f3a1e633a275ecebd19d1476e8798c46a3b33af46234e6597aa399288ecbd52239475e5e9911ca3ab2ea45de51d3974e2ef287dcba9177d38fe71f8b90a21f443c5c85101a20243ea87bd10121ed3dde7bb90f69d2f2b7457a50e195ba2bda673ca9119cd43be54890ee9cc3398453c4eb39cc229da754cea91d65396e72d90e09cab39544e44e539ca6272274eccc3198d3a6e4838e9a9d3f242474d50df920e437a728c90921bd42368468c80a1eb43d47284ce9a1ea3122751d0f5188542468488c409ca342446224e539ca626d272bce531cad39567298e54a1c732cc87150879962421a725cc951c953a966498e4a9c9b324472650ed98ae43b2734cc5521d943ce60190f29d7b30048794e6597d2399288ecbe71cc93b2e5f28ecaa2372f8c7654ec997c23b22884cbdf1d913b1e5ee8ec6a20f2f6c76350e7a1ce2e62750cea11711439e7508b849c7f2dc471f510f96de38fa724cb6d1c91424e5b58e489c8f2da4723510d96ce391a722cb651c89390e5b18e44a1f343e47214e4196be390a750cea11c8143e67508b60a1f72ce487d50f7966e43ea87ecb3521f9439659990fca1ff2cc487f4f71965e43fa888cb2d2221444e59591109ef33de4889510b964e444a750cea122153de67508b28a2032c448804f77961e4402881cb0d22053cc65859102a20b2c248824f63960e441288bcb05222d446658191169ec33d8488c511595fe4462750cea122293d865808ea19d422b8a847cae71d433a8456850f19d422b52673caa919cd43be5558ce69d8b2a9c7624f6f954a3b12761caa31d853dd65508ec29d832a7c7604ebf953a3b02845d08b1d7d404654c8ebe9d433a84808508b95363a867508a7ea1d72a0c750cea114c942265348ea19d422932874ca511d433a8451d4eb79d4228fa75dca211d753ae650f8eb8a0bf417c75b4eb594363ada750cea11d69417e7508a1c9d6727f475950e193f63aca758c9f91d613abe4fb8eb0a0c341847574ead93e63aba750cea11d5941864fa8ea19d42275a714cea113b5395e72b8e289d4f3a9c7144ea1938e3a844d94e559d4226da711ce231ca93b366658ecc9d3723d474d50df91ee3a6a725ce4b21bd393672690609c97392c8704e4d9c9a417a876d0ed21d142368469088a1db43b4875508da11a422a876d0ed1ee942368468f6ea1db316c876508d98b24232879d0f321dd43d687a90f0a123424484750f3a1e63d8287ad0f51ec542468488f30a1e743cc61350f5a1ea3092848d091184543ce8798f76a1eb43d47bc5091a1223dc2879cc0921e543d660390f4a12330148484e4196ba390287dd0fb21c943f687e90f6a1ff43fc87c5111a222) (ReplayFast.packedGroup 6 0x17f442452bb90be121c95d53d38546473a9e8c0f7020221342e1884ea18f4844863885ca79f44bc426526b9ae649aa9e6c60b10914f2e733807323314f260c091b29da33b449e3cfe91e714f167838e1d103e3c6a9e1c6510c8645ca9e0c84b214e46629dfc8610d7a462a908c84d005a48429dec84f009e39b29ddc60110cd4ee60be93b784d23aa29cad39510d14ed62c4858310dd427e72e848b213e3f0a9d9c66f1b423c1a9d8c60f10913c463f18e6b26c535a66b48d6307454b1e42e8463258d35de6bb8f10a75f21441d4901aa75b212c8ad88d322b94eae72e848f22dd4ea635e927f1cbd3d967b288530c0221229d3c37506360e7a92cc85722da3a048079258a74b199489c53a381ca03cc70f53a18cbe449a9cfd1071d8e43a698990e8a73b341c70f539b86ba05f4754c32f07314df6433909d053a4df272cc35d20f5398673385f3260944de0c7913710a93ace6bf8eb314c629847308a49113e292a72bd27b1cae27bc4f68e591d514c4e5eb931317b1431660f90c510ba30849cd920f10c14e6e60f91d11841431660f90c518414e6663f938318f935fe6bf9309a612211c9cc884d147203fc51b5309a612213c51c8555146d4e6651b92f714714c2651b8f91147149ee4248931125e49ec234884c9cc3296c7304ea9a3be3aa294cd299261221726ebcdd71ba640f29cbcda122b14e561d48f3aa72746544438e7aa72322a48b5538f90d23fa41649014a71b18cc922538b9af2452a9c4c9af24de26c29c3c8691fd2458a9bfc7bf26fd4e161338fcca43b35d490e538386c221a29c0c7b526ff4dc442f4fcd9f9a217a9bec2991c3540ae2a0902b21354dee5c0821717054de610a937782123d4a9bacd751c3d3f360258fcca2ff1d248bf537384de09cc8a1537190d20b2479d536f9af2408a83fd07f10d54db68789010a6d701cc7ad536981d64bce82392f30739338e671886ca6cf21a41d48fd0a6cb09bc1cc5363873a229c1cf520da41a0e629b0c7170e22467c9afc32d10b9490e921886aa6bb275428389d29b5346946d3918e9b4b36946d48f4ea6b7217435e9254a6af4d5c42a535980a605aa9abcf19231d494e0739252a6ab213c07790d0a6a73fa485a509f8592217a807d00f213d4d46109885ca69f19a489c534d9dee21729a5c3c11cf94836430920d22854d2642791af11aa46b29a3c4850a9a42529a2cd6b21b14c1e1949306a563213c42584c722ba3974243916f25623f12981c85101ea4c0a8c4c861231223ac8c3534383164d060768e80a67f21ac1dd818520fd4a969528852a67b235c8a8533b909e013c89a533990961214263915ca66f35b493553358316406a999c61b22a1492e18e924aa49f03ac9274f579eae215a998c26706c60e62997cefb1fbd3e4e1968f92a65b3b9442a532b990e32147d9cfb31cd54ca60a3905ca64f2e544528b92a64b2e0410d8b82a6474454845532183e6459a98fc1e922cd4c765669137159d4c6e4ea850113a54a768898a85253a446298ccad715d14c5e5668189159d4a7694e8ae8a62b084c8935313978622ac5e05311864e387a987cf072311437e86f842f1d354c3642880f71eb54c2e42f848b25754c265c0866d17054c1e18f8e1ea60b21440778f5aa607238c8a85245a48a2152980c67522ed4bfe3c587971c4139ce5258e7314914bf60f98852a5f72e541148b929b5f36bc71052f9a1be10c474d52f79f22151442752f5909a236c8a74d5f9abe4bce6bb8e1ea5e33f0c44c80baa5df063476c4e0d9b5e3832976ce5d22b94bae5e1824917814ba60a9901aa5cf2b6457652bb90be1af495d4d1f9a3e468a8edce45176e2f4488d8e4117662f348ed52cfa59e219a972c85702fa45b2971ce351c394b4607d80f725a24252970c61d235d4b7e5cf8bb4a1ab38e486a52dd91ca464296dc3331f254b66021804710d94b5e020804510d94b5661e8749187d4b4e72e815d21294b462428846a59f23748c852cd8ffe464284fd09f10d54af62b492bca59740fc8ca52c99786091c5e052c78cda44e2962c4b30992387295bc86b09ee4adc85352c3a56e3872960ca4b20aa292295fcc3d187e0b3c1688e1aa57b159c71052bb8cc644b295cce5d22dd4ade78388011e354ad6430928d0dfe3872959c1871fc14ac61b4885ea55f06240c18f4ea55b212c70e90a709663faa955c8610e1e4092954c85702f245a2953c37706e2387a952c1e910a94a8e243915aa543140c27c8e1ca53f211c42584b322b636948ac529d9d7e2b5a94ad29510ad4a6e27a84fd10dd4a665c0821317054a5e53e814914f54a560bc916ca08315648204f1f8b9a3c7c42752938b22163c7104f919f220414428529184d209b47db528f8e262182946c8611e0e4982945c84b090a4a2625c915ca50f21847839186a50b2174242848f108e217c738c02d1ce141c643d80fd20e13b4e25c84b10982212c7838ed2a50710041cf5281a25e11747c6527f866621727c1d12f01ce03dc07c8847202e11747c1527d866609bc782527b925e44bc4985279959a41a4567526397862f04931869d24ef133493ac4d31c3949ce6438e6b1909498e5e18bc124c61a6c4375261a4c22182938ca4b02362922783c7431e0d49be04480851c3549b679a8fec9f6738c47d9526b9aca387a934c85f009e3f32933c4830d86)) (q (ReplayFast.packedGroup 6 0x4c9c5d5547f90d20d749b8547da7064dc2a3dd47b10d151e6a3c8868a8f70daca3cc2c11e753b464348ed1115e4e1aa3bc867109a0cbc8b581bf232951d678f88670b86476c8b581b92329484e4338297242551ce426845f08c22174a38c3372325504e03c9412a8df350c8a5509f890a427aa36cf19235d51ae0be9168a8d30dac42f546785863ce2725c84b1e924f0292cd25910a14ac699c92b0a11b42347254ea5a11a3a926bfcd7f14e94f7e6bf8a729caf395c9ef54658aaa211c085855110a1518e1668868a78b4f14435509fa13e212a9b0c71326c14f6e9ed884ca60703bc98152d181de4b42838d07110995096a128866a4a7494c4284e5985963962a2ac5f910a14e063db9380a6ff1f049bf5343a6862142927d24f10a1428e8518850a68f4d1c4274f899f12213a78ed00f1e394dde1ad9376a80f501c42b5393a7262132969cf1f25a5488e7c89222a5f34be4423544f908e12e4a2752c59a7e458aa2bc85f1b8e37147c8945710a203bc080884d108e4b14a2a8848a8c30fac20854579092515c2fc8852a8af515c43088572552212406384cb10be1ce4a3086071099518642b80f1113a211c8b6848703d2517e9d68854a8bb0f0c70d512d83ae458aa2ac847090e5152a27c45d1cbd516e1e08e1e9cbf211c243903c9bb30fb48b1545790d2217c39c885728ae1ff43fb8dd910ce397c2f4945b01e222744239169090e513c89680af06da3ceaa2dc84d0c0e212272fc6bd1cbe2172a2cc63510a9397e1968e5ea8af132c42f873928ae449c337884701e221343038848a8af1c2442454558cde40daa1fcbb1176650fc5d65453997a438aa28c337053e467a792c73f1e49513e263848722b951360788846a0f34c9483c885ea8971cd48a14d579f8a355c8b750dd87324374a254f1f9e3e512e0c08856a8933ed477d9190a88f4abc74054458c0e2122794cf290e6a217a793c85f058a3c9aa21cacd226e2b3a92ed25d10a5510624591aea87701cca1d543f97564c9c720543da30223a489d50c388ce430aa1dc84708be495e03988470916495a9dbc34f276d50e686c901a9c9f023c72754379d9650445fe8eb7a2123b249898bc6a46b0b441679235263b38bc70d4e719ce221729e9c86727a6467a9fbd3f710cd39868e68e609c1f382c707903a9ffb3d241708ffca7c3183c424524390d620d49214eb982e645a29eec869057a3db2796d19f1a6e45aa99fc86b0776061c0c2933f1c3634cc79650f3a3ae2f3c88d8bff179644245fe90f3178e441c5fd90f521da31446298c4b1ebe424298bd2e7262e4f7472b93df14ae29d45378a8f1ede2b6c5788eb31d2e3cc4880910f109627b479e8eaf1d724f845298a6b15163dd456c931d15da424c7b18b8f23aa4c6c7b88a851d6e4c248868ebf171a2b5c5d28ae91772446488e936d1c862e2c5d08ea1176a2ec45e88bcd20be446c884910717fe2ff45fd91d91d46424462990ec9e7b477c7538f3d271150d64ea89d326363ffc42a54339c3e0c64a18c3b722d54db6889911116464454973936c9e7b275479e89d2a85f3934a16cc4f2857423464454299d724f829bbc323075a4ddaa13c7030e1613b49e0537784324ddaa12c323075a45aa99fc18510d60eec99f8d411e59508e10d8846a5cf29f42c68a7aa63b439487e8b231ec64c74973541197fe43cc7519410a83b50745ca5421897a3872a0fcfa510d550763438b92a8371c644244e9590ba217c1098e94a83336848a954178c02214a9b5c85101ee4daaa0ac85111c6502a94cc8cf22a54c969929299108d504e0388e1aa8233144734540fa246356c78952bd94964af4524540d85921042a05c8510a9a131c8a851e7a3ce0332922cdfd2489430e426912f08be430c89154098f1a4b32a03c1f325c949e65668acf24f2176442a540594fa29ec2c6815110a94b7696e88669d5305f47544d9d9b3e36748a95403a046452c8a38e5d207a19b44235401a4d645aa8f0d1e1043d4ffe18c93fd878245aa9fdc6bd27d94fe61b58f3aa7ef0cbc8cf53f598a23a94627908c99f733ec73e53f3991e3d746744dbb972a1a145c94d9b853e4272936d26d149136666cc8d9b212936de6db8dbb236541b6268906ca7e30b041b59394a7df13dc27f9004a7db0d7442f52f79cce4bdc2f88f5aa0db136c836926ea7d7399c25d8ed8a7d34c3442353e78c82190c42983bb10d54f961aa9052a7c7123c4275369a176040c9b44ebba7060e62673cf2322bd439e8e488549aef34346bb52ad9ee6212c96292ad0e664eb2898c35d226149ee435886907c63b7c6b69162a3b7170c197884c9ae345c46b8916ea18b2144080936aa7334e6486291daa44b4e648629224a1eb431487a5309a61249ec87350f9a61249ec87c50eba4f64c248754eb39d66339a877ceb321dd388e93d8e229d4f49ec7534e55a4f63952714d27b1c51422693d930921113ad69848eb4a0c349ec8304e579cae3aea8efd27b23bd3af68628ebc9d434c2493d8ea0a1e7431487950eda73243b275bd27b1d6d3d869848f609cd34e64734508da73242328ecd0c523b13a8e8628ea2a12343148484f79a4f64c247bc53e1a61229029efd309148535fe6bf8a5ca7bb35fc52d536ba6d621426b8cd711a26387a9edc60f109140ae815853f10a14f666cf8df11c394f5e3038848a7ab) (ReplayFast.packedGroup 6 0x3ba68be8a6f2a123a9c757942914a629ac5458ec52a0a2bc47988ee92a0e2bb47b190fd2126540484490eb1d82543c574911921fe4434a818ba51772444c721950d17422ed45e8911b29fa43bc880910f23aa4474808911521164e64722943f179a4424a7f8ea318a23a9462790912a164e7c7209309172a2e4c1159514aa6f2ec4a7a5533aa662182a98d531236554d6427835f1fad54ce38893be9faf213c0248fd69d3f211c7288e9f001a003c43652e39c8a2edca1f943797a23994a1b517b870245eaa73c9d31c9e539c971542f98a250baa98c8cb22c154bea738e1caa5b0cb4433552b9c72387a7ebc84f02ea3f5aa94d0712435549e883950aaa4b3dc4a91d10d2a05548653e929314f536d642e8bab20ee36d2819c17d22d9393e4ea8e4f13a536d65da8db4a7334e647229481176e40caa8aca7d14f6053ca8a551f9d7e543aa8ecf71222654468868e432a065442a8dc9af09b626c2a8cc3bb1fbd545e721950caa2b05344365513909a465443d8fa0aa235434a084e97a9ce274a888d11322222c8488a929721e743c4808529d809245ba6cdcd9b10cd4c66433829f293d41e683c9318a4f349e494e543fa0f250faa14ca17285148be91790f2a6db49e49b65317942e41e49179316a73341e49179398a61349e450b9079261143e693c8a1721f143ae50b90eaa113285c8445061942e4182756ca171d5938fe83c8e3e9c8341e47204ebda45e3af2750d279142e3a82722d0791c89476691791d89ef349e450b8f78a21f41e48875011a4f24042877d0ef24f23a5a870d27921de4382a87d27915ad543683c8b8aaa1748bc5fd4d7f9afe2a3272bce5714b154266bf8a8eaa0f49e456c5505a4f22b6aa81d0791719540683c8b8ea9ff48bc5fe54fda45e2ffa8bece5714ad3b565ca868b172533ee5da8b9b20672f44819525d90a60e941d3925d202e33ec70d54eb81d203f470f5391a722432aa73c9d524ca539a6f9cdf329d542763888717213a2172947c0c7251e3b52987d30f10c13c96792917ca61f20e498754cb9f2203dc4669150a44b154c29e8e20a82348bc5d28ba117762f3c88d8e65282248945fe9481299553ee197817d073d53e68a38fe704be4b5aa7bc25f04d63fea867d0cf1db13fce3dd8ff29a7b34f473e54f590c2312c96a9436a4db49b45254db5973640ce5d89437a45e50da6d7c84f00a642ea708ce111b5d4e7e82f939ea64b395c50b927920f248bc52b8a6f15123dd456c8aed1ec63a9c757942914a629ac5428ebf15ae2ba488c90ff221a2e3442a8b2324ca444c7118e431d5a2e2c7b08ba121e22ed48088bd1222a39948458e45176250de5e694369fb321540c68855011a3f629efd0492712214a759c8b7084d510e08d855b109943be6bf90ef2886215475992e71529510e6bf90ef1d664a5c5494d7f9cae35fc52b944310a64f7c9388a60a887395c6bf8a5727be410c5315279a4f2510c4285079a0f22174992903310bd43be54690ee9b6736cc6da901ca9e7211c22f866b207953c68c98f21260d53be2be912f2325395e50b8e56a6f73a9c7578eb113da49947115319a45e214493c8adf150a3b0c56c8aed1ec63dc48868b8d244a2e2c721911321e244647609318a06740cc9bd8846a9db32fc96a9087212250ba7e0c04f1f8153ae6f08e1ca9d330f47928c3ea9cf142c42a4ee99eea3b0c549929715094c9e5d28bb917762eac9938b9e9fbb3f74774542d9d464244628942c9daf0ee476b5467a8ce21a29fcd3f910d15396027816aa9ab399ca6a54e383162152855c0772155508e3369422a9c3213c9c18353212a122c42f54df869a0d6470f5099a46a4262a6ecd511a923a74871927319d148be5fc8efd17ed3f6e7ed922ea9b7215c1dd85fb10a553660d894c71d01535e77e8ea8a9ab12ec7ad54d386a6387aa68d383270d533e899885ea6d3213c77e817906c64da47e05465890e51a44274f919f22519442754b190964574a588fbc9aa7358c8b78d531f893d4e98383a51ea553362358848a9972e6c8848bb7179553261f39162a63f4c7c42b523390d20d349199014a53b215459092e72539482e42587352415531e1d488670c122122a62d01929870fbc7ec54c18e0a2122a5fc17d06ba4b6aa5ec0c7251e218439a8ed590c23b54a5dc6c122854a3e063928f109152e672e848f1efd52de15c9014a96b21ac6a8907f87c641faa59c58d231d52c639c90a6a7c74f8c42f54af84c221b2910c31b2329394e4278e5306be4882a56cf4920293e9e9fd8fa6a957213480b9392a92b525479c4e17909a00b4a3854a9a95221326fccdf71bf2213c77982c11c2d52a686c921aa87b50f442e53a1898a4e82a53c02d10b952960c68e1aa94706e442954a18b0a21ba905c48f22b93bf677e920aa93f219c19b8fdea19f433c855549da3a21c5c430549b853e21742338848a8c747a40ff4eb99d72215a7e0c84f02f23f029f8d3f110d138564358f1b11e6466a709ce131c2a466a7a4cf4928c6212a891c84d02fa448aa4cc4d910a540968128860a92f4d5c3e28e62a92b10548b55493909a3e3473d80e7260d5246791915ca9173974a45548f88260e7aa46c86122864fec906548b9e9202c48ae54899dc645c2a43cef305864572a42d3830f7a51e442f5483a37235ec7ec505da0ba35148dc5481975a)))) (q (q (ReplayFast.packedGroup 6 0x212438988691faa21441d8959710ae214c307817d202a0e2c1a69056ab3305f442883b129560d3480a540d86ca5032acbc60d10915656ac58410ab2705f47e8958b1e7546b68d6884eab230f8c8b1558b9e923bdcac5558f9a8a40527acc2bd1eb156367979014ab172174199920cab133bf41348fa49c030e5c1c78feea64b214442780ef264a4c12722ce45287d46b684a91ad1c023c62773c85d0f123b9aac3c1b722d53d4e7339473253150a66879194aa0f44bc94c550588be4a62a81c85703e645b2a80d1df1d4e27544e98099271153fe8d48da322a553f69398e1f221a33a2a86c5fd10913dbe7339298a73b2a1484794052582551280cc7110d8e117c7768ed3253140be429885510ae07a442890b70306472481783ad075e4062843c459210d3ba6720905ea687099c1d1537b8c1e219a763cd731ade0e7a73ecd6d1e2540660918853203239f299bd3d3233e45ac8e79336a1d3549c8748ec6a03321541e19018a66f483499b839aa4cb2eb442e8c8f10aa49945918ae118964dec6748c87190a49cc1be93431a163ba280cc3c12032520c9ce91b8a39f3bf41729142a41f483c8e74ec590a2040c1d68f5aaa174e0c9b14e119c2244ea876c3a102b20e6a75ecebd21d939a675e8e68a3b347647344ec79d8e542aa84d5091d8935fe6bf8f6e9ec354247b74e579cae29c275ace5714dd45f68be8a6e9d5b3ab475a5061a0c23d82885d10b2a193b2e76594fc9d933b24a7f4e499c925402723ce472a053b1676295049edf3dbca824ec39d86541a7bacf752a0d3ac67589428a9f353e442f548da04a5232a97d52f1091433e86788509a97352c7a9544ba89621829cfd39f109955de6a595769dbf183c433502fa05e21429ccd39910cd40ce8198856aa335464433551584d25452aa1d54310ad3f067e0884e9d673acc76f54e186aa53829d0c70b274151ce22e9472a8d751ac42b53db805a4f6aac2cefd0da1560e7c8810ca9df3c7ca775391a722219a768d1cd1da153c6a358856a0f73d2483d508788fe389a917ca7d029629ea97dc85d175a4bec67d4f5d90a203bc03b83af1eb555c65748a6b2ae1498e38087091c3948ae9159262a23730f491a8c3eaa1f183c4334de99bd23852abfd57f27bd54de542908f14fa3d843089536a64f2ee49938bac9d833b04a8752379e0e48da884cbcb221253fc5e7911b29fa3d74647922e9c9b441c7269086a063446ca7e5093a1265402931d22d24c54c96052916e9ae345bc1b38d70a86f2ec4a1b50dfa1be211a94cd299109144369759410a6f72c8c42a937b2852395c53795091ede54148708f77221e2eb45298a6b15163dd4a838af31e624394849950123aa2bb47b18f71221a540c5d28bb9223a4994711885d10c24b546258ead264a3d8453e903114f53c8679094f1260e41c2a16d57b2a5e21ba9cfc0f71c2d4d2e42990172696387a75bceb7273e50b2ac0c4db1c3955fe719957d935e26c4a8d84d11c3955ee42784770b1246baa97c453245a454aabbd57710994d764e9935d2a5d55de6a89576aaf355148784e55938a3952abbc0e72955558e0d09562a62727bcaa5556baad65402966c8670f0e4b32732c7350a55447688e8e6526262f3aa17c85f17b250baabad06d22a555ce72e8feeaae32a14a8f51079c8a50fc5db8bcd178e3adc883942da9fe542ca16556f9f22427c84a5409a812219a916c4d5245955b68d9861922a1422639587311c393b9e773885c9c87390c5e68eb7273e53f4844556ba1ca424aaa7ce232a9d55a66478ce89dd33a6c774556790a2040cab2c3b11eb543368668e1ca53b213c080929c9c87446c76593131795485e90b885eaa972c848be8a6f2a1221549738a891d8a54145788f3121ca424ca80954b2852294c5358a851d86541c5768f631ee24434a818ba5177243bc7bb910f23aa218496a8c4b24f2390ca868ba125c62ed48458bd1222a3994a7a9011176243c45cd955b9ec24becaad8eacaac706cc9c9556191be46a275fcebf10c1557e3809286a1cf439c4294ebf8e224092818c14d029e40c475f4e0b87de386a757ceaf28513b9e3638ee71c1645e445f913aa85f4b24a0853f39aca4362aa5cea72a9548be9178bc727e6441c871950b2396419487a8cbf25aa50baaaec85d164245f4537950910aa4b9c5448ec52a0a2bc479890e5212654047538eaf2852294c5358a851d86541c5768f631ee24434a81932721de3ddc8878bab23aa49e4721950d17424b8c5da908b17a24454732901121e23d847568e2313aa274c28485051b69556e7278e22a85f4244a179086aab32a14a8f8ae8a6530fb4994505ba0b6213aaabc84d1f1a227479f555586d20d5c80b55379d5a2754711536d909a3e348c980f3202d52269d194889d7f423c75f950f15d2446487f936d221a54da8c4cf072311553e756954ea96b3524a5a5553a7063ceaaa8d4df1f15553e8458f6121e64452aa6d4292a973abc75889ef2a934c6c7115547a21253faaa2cead1ec1550e0b9916c9daf21ac1f38ed6aa830a7442e5385a70a217aa9fc84f01e24342a9ec9af20da26c2a9dca7d028a29eaa9cc85f06d208647f7551590c23bf41338eed0e2221729ccc3c305323f7aa9bd5031c862e7ca868bb517362f44a9b50eb997e472aa4ed49d0e263f7a844d4ff2a164fd6751909127e9) (q (ReplayFast.packedGroup 6 0x214c927945a9ebb2144434959710ce0ea4426884f260a01bc7ae88491d72506470d82bd065e45ac2fd8853249e0f049f29394a8332144434959710ce0ea4426832f1e59382eacc8855031a382c79c5155a7063ceaa3ed47d0f7a217a819c3ef1a8a21548199154a15b219c1e190ad10a555461db9550ab37219c197959b22d649ac78452b5ab322152acbd597109a183c4244f839e923cea947cf491e754a0e42882bd1f5235148a250b9853242e2819ce5d2b3142168428850a6ab15042459598a6434c8442b555ba2fa2a24a848af11e6243948498ec315da3d8c7b89523174a2ee45e7903121de43dc88791d523ae50448ec951718a2444c75191192a8e2ba45e58ec1176a43c4aad8b9ea29b566431e8855229a077479c5599ab32213aacbc8490c02565aacdc2c906ba1042ab7d56f1eb5565e429959710ae566c42a817d216d566eacd959710ae214442988490e2621a49aa936b108e40cc7c880ef109e501ca78817d10d6031c941885f0916498439e8ed3251e564c6b78f8324b6454c81e8da10cde4ad2947d59710a221a4a78884910a64d549b58847280e21ac42b8713018e4a0c42f92611da61d0c0be90331f22566c7ea928f21123cec6b78f832832496a941d35528fd367e077884f0c6e4b42819c85110d2214c9aa936b108e565c42b88490e26406c7ad8185206605f40d9860f2ac6465481f831b26b6537c9b8885ea6ab566cacb885710a2214c424871310d20ec41d9840108064d5407b80e70346211c819940729e205f4807886b018e367c8138efd22863bb4769928306664b6c9b1923310be49ac80b8f830e624d3eaba8fb4a507039c20083b1204e3bf407b88470346100c1d983a9239a214c42e845f22a64a0c1f5923324de40fc0939448a50703dc423885d08be068c07383b307623fa4429901721b20c6c941926b1cd63ed481d906d101e4d3a6cfd59716b62bec570885126aa03bc42792e7152635fc5788f312b36214c81981db1642439484988690766215ca7889c52a02031c62583a9195a32f476694071d3a438c43592d503de07c480783b101ce49cc8779101221e212407b88471f22068c2018401239a3fa49388713259a3b7c6cf8a6322fa2a247ba8aed1ec63dc4a918ba521f64a9ca5e928f24c2122c395873113de1d0c7698f072afa4d7475790df14a643e49848a6b24f2545c5d08ea117762edca1f92e317a22f348ee8ecb1f362eb475b52a7866621ac0be885101ee211c073885310be099c1d187cb1ae63c4c93592a7205a405c7c1802b1f6a4b5c76991532296350c937535590d2566c200885107620ea47f4959710ae214c42487132066501ca78817d201e076c43580c726aa45fc955937b108e3f3c03992531d02409c89b81b31dfa3da48ca91431dda44bc81f91391ba63c1c6ce9561255d45feacb885710a221a4a7880c710a6501c435817d2066566c1d488490e264dec8bf52ab90a221a41d893552556565c42b94f1018e312c1d48cad2b3632f47668853280e3a7487180c510d640cc0f781f103b605f42018b5b10921c4c9bd9359152644ac9ad903f232a48cc80b512b96422bec57092e710a649c4531917d15123dd45768f631ee2548c5d590ef1eee443ca848af11e62439484991d510ba117c647885110d20ecc4e2950125aa100c20083b10752473442f8bd9225635346a883eb246653f481393df207e545c77e951524f244e43a18a6b0cd2294c9ae8e231d6144ae42e845f10a2214c80b8f69232a40fc18d91911c3e3bec0c292531f6a399c03980a519c2454c019906d24de00dc334912b23ea3a1a9acc85d08be05f4434840310a2214c9ac93a924aa40fc9199058a6b3100442f935900a6214c42883b11af6405c42f840308020ecc1d491cd20b23da481f831b2322387c77d818524a6050c7da8e6719c2454c436926f04be51ba955d59710ae21a4a78885302fa566c4248f7f1e5e02949298e1f0636183c7295355ab2e215c428886929e2031c429940710d6566c81981db201e05f4201840107620ea48e68fe910921c4c9aa92cd1dbe45fc42e8d9f0f3a1b1c95588471dda01cc9298e81226e06cc7b49195225e0c6c1c991391c3e374c6bc8f07204636743308f19235145fe434840110a20ecc1d88333272652ac8c981bf036606f41f58d7307463a0477e8235045e01bc776917f1c35367e389885d0f3a1b1c22f90d51dda44e478c8ed30cd2454c7838d9f1b4646a29aac40107620ea4427950f02e63cbc9aa929d2956485aacdd59710ae214c424871310a221a4acd8f9101ee03bc423884f272e501ca78817d10d6031cacf959506ba4ecaacfcfd51e714e5e428959b01de213c07b88471f22565c42b885310921c4c434940729e205f443580c7272e562c7a190152767217c1a6926109163e0c769915322b24ecc81e5397ab2e215c428886929e2031c429940710d605f4424959b1f2203bc07b8847109e1c4c7ea8f43202a217c1a6928f24c2122c7c187311da63c1c9cb9152ab33425446f91b0ab37565c42b885110a62124434959b1eb6406c3078185206653c40be81b3014e4654208831b29bd566e428884910d20ea49bd886910921c4cacd959710ae05f442894f1018e562c42983b12b323d0c80a885f069a405c8ca903f06364d6c70f884700e6494aaced3832029562e202958aab37) (ReplayFast.packedGroup 6 0xcbca2d885110d2565c43383a927a645ac42485fd0c16214c42b9543109e3d749c1947d2b253d76acb886710a221a41d4916b28b63d74424860b0bfa214caa1884f078201bc79680771c360af42bd936b108e566c8b690b7036e215480d935521b24a0c42f559ba8b62124305817d10ad550e81a81b72a853d7642888692b2e219c1d4945b1eb604bc76c916b1eba45b40db950d10a53d76424860b28b7565c433884d065e2144a2d806f00ee399c7ae8f1f109221a4acb8867075221349b5884727a645ac79694a31c36406c15e933721b20fac79c53379ad60f04940929910a5516eacb8867109a0cbca2d88571eba3c7cacb886710a221a48b4884d0752212484e900122da3d6c07c90af1db24dac423916b036e214c99b959b2aa2217cac9886b24c2537c7698d6b25024a6299bd45b10ae3d7478f916d10922144434959710ce0ea4426909d1faa4cda85ac3eb1e714cde43383a922d64cdc7f487e521694cde1d48f38a8b7213442888692b2e219c1d49305109e3b647ad80f9215e3d7478f88490b96476c8b5945b266e0f04a548f8329be518299bc5fb10a53e0e43383a9233e45ac0c383c11db6537c7c19336a8b73d74acb8867109a214443483a9260a213c8ed85cb1eb603e48578f1f1e920b0c99b4f5d90922144434959710ce0ea4426936b108e3d749b0832f22d63cb4a2d884f2ade01dc0378e1b057a472442b817d2946406c7c880f901ce4554acd885f09164f7495a51c990d22144ab780772b2e219c1d4884d1eba0cbc796806f1c360af49b5884710924d848b5945b109e467c8e4901b1f2203e4073904902fa566c42f95932876537c1a6885d1aca35aca4982350735412670d82bd229a21541f78f38a393213419783a9294605f48a6885507de3ce2ab7d59710ce214443483a9109a4dac42388491eba4d84197916b28b62a4c427919f14c632bc7668f5b1db242bc7c880f92ade0b9c4e291c910ae2d6c76780c5018205f40db93372b3655444298af91e92217c5eb959310d63a7482491550916498439a834d25aa3b4cacc8f9b197a27bc960926521c5472643491c9057a52928e4c85110d2565c43383a9109a3d74197919f2ade0b9c7ad80f91f2242bc76c936b108e21249b0916b28b6213c79691552392081cacd955110be21ac24592611da6382c7cd9540a39321441d4914d10aa47242fd8852a94b2144434959710ce0ea44268f5d065e467cab782e71eb603e48578ed926d6211c424936122d6516c4278f2d1e920b1c99b8e1b02fa06348a68854aadf214442688692b2e219c1d48f5b01f242bc76c936b108e21247ae9361065e45aca2d884f1e5a53c4ab78f4905860b1c99b817d229a215415e94a4aadf213c8aa956ea8b721341978851260a03bc0ba94a320353d76424885110d2565c43383a9109a4dac4238f5d28fa0cbc9e9916b1e5a3f54a2d90e71cce01dc0378e1b1d72215c84f901b1eda21347c883a910aa5664245885f250643646b583c110a64a648978faca13f219c1d4884d065e45ac9e9884702fa528a75cc85121ce01dc434959710ce0ea44268f5d065e3cb40378e1b1d72027c424945b27a63f548b5936b108e427c10282072946406c7c880f901ce3e24a6188549f1318bc7c485fb10be4d2c941c35328c1528e73381a128e6528a84fc85121ce01dc434959710ce0ea44268f5d065e3cb40378e1b27a63f548b5914d10aa0fbc79c50e790a221a4acb8867075221347ae947d065e467c75c82e71092516c9e98fd51e5a45ac9b58f5b1db242bc7c880f921ce427c7b68f9110a221546cf95991cba4a0a84fc85710a203e4434959710ce0ea4a3e832f27a63f54423909f10aa40bc0c68e1b26fa38cc42e845f0d8e406494c8eed10d612c40f583e71ea23c9284fcf9110ce0cbc9e988471b3e566472e914519fa4df442e845f0d8e40947768deb213e214c94c84392102377c89e509f836e3b3a873c84d21ce081c43488512b2e219c1d4832f27a63f5484f91c90bf6214a84fc84d065e211c1d488550c5e3e242fd885f10a60f04a5483531e75439e42888692b2e219c1d4914d0bf6439a75cd45b10a221a4acb8867075221347ae947d065e4f4c7ea8f2d26d6211c75c8e75213e01dc0378e1b1e7e406c8198f6d10a940ce7c883a91b3e40cc79c4f3f90a221a4acb8867075221349b588471eba51f41978f2d27a63f54a2d8eb91cea427c03780771c36399c8b581a1036e214c94c912f1e7e343c6b58f6d1d06067c8fb94951d15427e42883a91eb63b6484f8f912b3221540e98f389d73516c434884d10a2565c43383a91eba51f419793d31faa3cb48b5884926d6211cab7807700de386c75c901b278e3db442a53c79f220ea43178d9f1f1240cc2fd885f0822214c1a983c121b13ae642888692b2e219c1d4947d065e4f4c03b806f1c363f5489b8eb91eda154c42a862f27ce17ec42983bb10d64f1ca4b4eb990a221a4acb88670752382c24290331e71453631793e7235555be7ad8ed9213e55bc7c8914ca8b721a442688512b2e219c1d4832f27a63f548b5884926d6211c98280ef1cce406ca2d884d01de05cc74c94a3a32a4a64a514f5d9092213442888692b2e219c1d4884f260a03bc80d8f5d014a029c197916b1d7205cca2dd45b10ad3ae642791951ad635c2a2dc85107524e541b383550bf6))) (q (q (ReplayFast.packedGroup 6 0x52a4a6f90d910a63d4c857530b9aca35ac1cd82351f194d6e762959710a2213483e886b10d220e41af884f06ba217c41b886707524dac423848b065e45ac77d883d10ae3b3c80793d3109205f41a6835911e24e0c42e935b27f6117c985866320de44f47a48e091b823ce47f48f6f2336215470c922524ae56648ab91bf1eb642bc6dc8d85226e06dc86c926b203a36cc6b587d10ad647f43e9507da0fa2144434884d1d8a4dac423940129b60d34199937110ce4e449e983b729be436442490af2946406a9b8c869109a41f4a0094db2b2e210ca8188530c022122a6dc8511d8a565c992886727220cdc1db83b9233e0a74a6f90af00de54cc70d540190a221a4426907d1d8a2174a0094db10ce4dc41ac834d065e3cb48b59533219e0edcaa890d928514dc6428936b108e536c4338ec52b2e211442b950322d2214c864884908be4a6473393051eb642bc427937121b24c1ca1854dbab2e210ca8188530c022122a00c85110d2213483e8ec52b2e4c944338389069a3cb4a008f472a6642aaa00c867025a50c486c5533857a0f9479c5371a7060d4c6b7930b1e923ce2992c84302fa215a83ec85110d22134acb83a910ce210ca0388530c022122762d59710a221a4762907d10d620e441e88371e76458c43382bd058e4c94426884926e24e441968f2d219e51742fe8852a6e3565c83e886b1d8a21244348f3b05864dc442f8f4911e254cc42e532590a2215c433932529f60cbc07c80e7280141f683e94db109a2124a4795030bfa214aa47c84929b6182c426507da0fa3b14a6d884d291e219c9c883bb109217f4429548fa9b621343078848a0fb41f4433885d29b62134762885110d2523c42b8179109e40ac9b8916310be0f8c424943b215e49348b583bb0bfa214aa47d4db109a182c424507da9b641f442654db9d8a214443495971e76458ca6d83e310ba523c7ac8333274e4d8c86c8413264a210c8b54f5990d23b14428916307c63cec1638f592b2e05f445088571086219c79690c51c35523ea6d885d10d23b14428916307c63d64acb883f10ce0cdc9be90c5a2d601bc1db90d91eb5536e762885110d2565c79d937122c63d241f194db218a4e9c86c93251086219c197948f22d54c96a7880a71eb5431642f8ec52b2e21148b4936b218a4c92a6dc8491d8a565c0be88a110ae210c43394db22d5431642387bd26153b1642888690752219cacb88431d8a212441b886b2a0618044294ec5ab2e214443483a910ce210c42b817d109a183c424545ba41e473aacbc85110d2565c43383a928b63b14862902b10920c64196885d1dee0d74a6f959390be50ec8574f6fa16e074c4298f6f1db13bdeacb88671d8a0cb442e885110d221241d493611dee3cea862c8692b2e214443383a91d8a213c86288471092564c1af8f3aab27219c9b082c910be40fc196935aa69b483c454934ca8bb061ca2e4ec5a8b62144434959710ce0ea48b58f2d233e483c762884f2056564c733807300ee01bc4238e1b109223143058e37057a17f48a9885710a60eec43594c521da3c7c8008f3b06ba217c245926124b649443a19240a98b21540c181e9298943b64288073108e213c43490ed27060d749aa885ea1db214443482bd2b2e219c1d48f3aab27564c429945b0bfa21229c2c85f06ba4e12ac9c85110d2565c43383a92b2642bc8b583c129be3ceaac9c85110d2565c43383a91db2516c79682bd058e386c0c388530bfa2122762c85110d2565c43383a91e5a0d7c762807700de386c15e8f3a9d8b21a41af88512b2e219c1d48f3b2b2e219c762885110d20ea48578f5b2b260d7c8cf920f22d63d248e790ed24d6458aac9c85110d2565c43383a9233e483c796916b28b63b347ea95932056171ca3e959b00e601dc03788471c9e212470d85fd0c16214c42b83c1077621ac74e8d2d1a8a550c063829f20024c7c42e88550d8e1e8ca1d9599258e3974700554390a221a4acb88670752406c91e92d528b621243058b5b0bfa2bec429807328fa171c8158fd52a8629846578f6d18962a4c8ef884715c243bc42a8b2125ce56649aa8f771afe3974242885f17b2443c57889ef25064b247988eaf21ca3ad48498a891eea2bb47b18f712a462e9487d8d5d1c3e49b46858a531d3629ac72a92792a8a545c8788ba1285e40445dd9115179e422c818910723ba32f48714d5d90be35746ac940d1a863f9a6a2c5c7030a060c42a935510be4a0c70f83651e7534b642888692b2e219c1d4916b28b6566c424919f241e17f442983c100ee3cb40378e1b1faa51849278e1f06ce3ceaacdd45b1092566c2fe88529ebb119c3d192f4ab372144434959710ce0ea48cf95932b3621247ae90af1db23d6ca3e945b0b8e40ac9078fd51e5a45ac0c383c1030606dc42a8e7522da56641738d2d1c3635144238109216a387a6a2ce5d26aa121442f914525063514a068e1e9a5b3974907829d1a5a217423386c70f46409489c86a91c01566ea2d860b1091564e42888692b2e219c1d4919f241e3f54796916b28b6213c7ae807700de212470d85fd10a60f0492794611c3e040cac9901aa8c30d54a305593ab2e219c4288869075245aca2d884f109217f4429860b036e3d5a7aec85110d2565c43383a91d8a42bc8cf920f1faa45aca2d88490bfa214c1e08e1f06aa3ceaaa1d59710ce) (ReplayFast.packedGroup 6 0x46544d782b91c4655148789011222a442c5d0914d107620f432d8c8f189a2d64a6f908b1ef64b8c1f58fe919d2387c8c78c87190a38e46fe8f18a27b2124305832f109941be42485fb10a6182c426860d1ea60cbc8314f53875221a2a71d2d1109d540ea4f885c9daf09a41d15045a08a213a944c84b090e4a22739c84b1b92373425793c09e070cbc78152bda57a39cc429927110993cd60898f35109954ce2af8852a7f7121425c8fea9fb313dc28b900522a54c9e5d29326a1730c7485c4f95a08e4dd41ce55939f721f74980536ba056215a9aed35d1c66393a867cddb1bc6454aaadc5d110a607cc73f522b8c2618647315251909a0d9c1aa9550a307175c8c1534d90ce21a48cf8f3b05863d24907934d2419540677e86c7073150ee1979062ab0f54a4423524590d6398c3e69244a4db3bec70a555187825542992c7e5207540ae83e86031091562e43491632b164052985c84d065e05d49b6558b8586562a800c84d06b2405c7d64ee5909e4e8c77250ab90d20d6473ac869074a3cea734cbcb21e2551c8088e69222a31448458e7521e954c6a98884e9d8b3c1c7e48eeca5e3116c23e86c91c4d3f0e433832f1d52516c8cf54af84e252ba73ad5271c8a2f1a9eec39f1aca3c32aa8d3a324353c36427916f21763c349d15149a186217273ec3990736356473e5037a06e211a9afc867241e1c449af91c0a0af415c4265367a40a1782abccde72879445e88c911715f640448219578a8cf214c93784dca6ab03f41ad923aa79b211c2a6848b1f35453678f817d2299354e6a99192a5270cdc42e523790d617542eb92369d9b21340788e16a42b45646eb9214a64740449914d539aa639ea834d06910a948a60ba9228a0fb214483e88611d9a219c9498857018e45a49e6935500de21a4a33936705860e348a45355a6aa213caa893dd10a24a4c42b93cd1db244dc7ad8f9120fa21840638e75201e45a478f886928ce3fa40e988552b3239747e192f10c6e3d3aaa8d3cd20fa21849c18fd0a7bb41f443082c310d14d56949885720fa218406392a8a79b3b344338851075221a2949c84925263b34433832f27994a4e305884c9aa704a46a953cd90a24f34424806f25263b34433907d10c24d540d3919f22d63b6c9ee8853078221a41f590d92aa14f762fd8848a6ab2144766886720fa218443482c3272a21241d4916b203617ec42983c1030a537aa1cd10723ba438a763cec7243542be797921aaaa3182c42653cda79a3b3443392932aa241f443088690586212479d8d6f06b245ac8578e1f078217ec42953cd9d9a219c19793cd10995546766886710a20ea443455979fbe49ac1cf53f3a33e358486553b79e124edc9f952939d9a219c42888690752519aa28d45110cd519e83e946710c1338e1b38f3a9d9b3b34426860f10913b3683e88611d9a215c06394f09d9b18344244db5964245f47b08af11e62439484990ef1eee443c42a92e715123dd45768f631ee2548c5d290fb1d4e55345298a6b24f2545c5d08bbb223a2eacaae8bb513de2f442798db4a2f745ec80a4e53909e05d47295109a2123b32a6ed4dd1d9941968328ecc9d3b3a7476652218e322172929d253202e488470f4d19a32a464c68c8ce2aa5754ac9495323a646441a83ed07d1092565c2fe8852ab2f565caa8886b107a50e49aa885527ba214441b8ec5216e42141c48f2d21554d5683e884926aa17f442953559d9a565caa8886b106e219ca1c883910a220f442b886926aa3c7c42493612002312c4e2916d2616213c83e85c50b823e7c9738ec506ba2f5c42f902b06b20d346578e9d197a438c5ad8c8f25aa4c945308ae103d249b459095871cce01dc039943b01525404423857910ba2eb44f78eaf0916454c9c88a5324a20704535866f0ce226bc542922b265633a42fe8afb2ab5561e43390af1db24934ac353559d8a21a4acb955110d60d7442f943910a24c2c427907d106e219c1a6938326aa211c03990af29be49348b583c110a617f44245551a0fa50e4aa888671092433c42e9391077617f442950cfa19e2144aa8886726d621a4ac988551f2a21240f580c707ce3f64a1c8ec50e224feca998f991e72217c7a482c71f4a4efc70d82d71dad564e9b5907d1092564c78f95030bfa214aac9d30b109e2144aa88867287221a483e8ec52706564c42e9391076e538c42f9355108e01cc85794dea9c721a41ae8ec4ab272124a1c885110d24c2c427907d2aa2219c8158ec506ba0d341ac95932865554683e860f1091433e83e88570c1621229b5d07d0c162122a86ca892a11395e5298e56a61721a41af8ec4a873214443483a910ce41f43078848a86750cc4334cfb97463dc48898bb92a46545c88e8b9f19f54c9683e8ec52b2e2144992886b107a20dc4348867069a3b3c1d4832f22d62124a1c85fd10a550e642883c1036e50e2992d07d264a4c2ca81950d10a54c2e992885110d2565c985936b108e41f47629383108a210ca99886706be0d641ae832f109e217c796916b0b86433caa8935529c54c96985885110d2565c83e812f02664c947ad8f2d00ee01bca998e1aa6172144434959720fa0ea44338843264a540c2ff8852a6b73d141fe507d9d8a565c428884d20fa21ac41c883d106e21a442b886706b20d340be83a9065e21249b593f727a645ac423935b2616)) (q (ReplayFast.packedGroup 6 0x50b44244f4d9dfe3d326b0cd61266d5526aa4884e9b6717f44265253a4a621327eccdf11fb1394e729884ca4af012492b55938fb2564a8c1cdc92305445e77a88689d8b3b144305551aaa22132839d07310994d069a08850a0030d348004d539aa621326b8cd71109d4b1696288509f773eec434535f8e264d7a84ec71321394a0e15d92829ebb3d744264f219e4221326a5cd491a95419690782a6a3a3483c15253cd919a4f329aac32526a936168e693869fbb3f7483e54c9a99221a27e8cfd110c148fe8158856aa9b3a9caa64e979b963a5a9c6d38d10a9344642693932326344491f5559a01e190c8b64ee990ba2eac6dd8ee8a5c3213c7c880f7108e12e424292e11fd554ae0a5952aa82f505c4244e69a80a4bac7344e979d2e55644254eb19d4e3abc7588d8513dd483e90791d110c153b63f194d69d771fac75d51cb99d2438c8e594ed20c94c3e430930f1f493b3642681731d994c3e384930ea91b2184387948ca6870cb49a155719d5a55c488b4d85aab2388a988c5fd1091428e433919f21464c42a9cd53910bd453e42688c5229d46fe423866f289d492e9258866aa0f211c2a58671289d400e42688492326400ca83515790ae07cc8b653f58c1e2122826c84d225e0cbc0be904d224543a630088489d9345b40d9901aa0bf417c76490e927e954ae0a2952aa4af39740278ce710bd3866318862d27a13dbe26388509b83489442351ab9ea62122ab9cfeb1f7a55caa3ad12f207e15fc8c95323a646477277ccef910a93de68458f7926362c8a962c0e7030a3a0280fc869069a0fb47bd4f538c1a3d4aa48c84b091e5242a25cf530c1a212273ece7d232538263028f52a8cb519491752c3a58621aaa32c48528c948be72e848522dd41063e39040a80b5014917884ea8db213c31b946ca21b217c5ec910caa232b84a638adeaab3275495089d2a5b30454aaa90171fde451c12192d8aa93214442680ef02ea413c0a59252aa73013ca9c4f539ea621443018848a52f3a9c7578a5314d62a1484792972a8a552442a50ff9ee243fc5909119252e5562a1bcba317362ee4a1b5111a2fa3a9c7578a5314d62a2ca848af11e623b0c5768f6321fa424ca8f8ae9223243fc8889510aa3332bc8ee90e31d3a219c1979518a39f2edc5da94811735418ea349014a85f50bc88391dca27b2184399913ca29b214442584c71f8e45749119332a2373d7c88d886aa9c7207c7a753fd90ce4c1c9fe8e1ea27b218438390249ea7219c7a9913d10c240ac425886929c61cd442f835d1de9538e43488671ea644f443088490bf6182c42694e32056212c197914d10a6418c4358eff233e45ac3019187239e1d0ca108e091a5e512c42f901f109e40d41b593f9258a517280fc8671ea621242fd88530c16213489e886129c60cbc831886b0c0640ac88591db2516211c07b901b203e51d48d5544b90c2212ca258f05109e476c9054e09a60a4c34427884723b64a2aa71c83d2a9f553c4354fc385761042885d10b109a182c424510ba216219c3068848a9a73d247f48f38a88f41f442588511cce145ca23510ba216214c2fd8848a217212488588511ea621a432d86590cae44f4197914d10c241f442586550c1a182c8cf916b29a64e549c391631e9234ac8358d3f22863f0c3eb945d206a538c80d54d3878241f442588512706494442792d1275e53540c2920b10be0d94a69514d90364f4a885c6031091460e42a8da52162460a7a6ceed10c21d0c42a8fb71e9a442a8c1d0a723054946426817324a14eaea2693aaa217369485884f723054f8e1af835d27c5553e429954f20c6239c885544d891e121ca26884ea217501c429554faa9e0cbc433506f90ae05cc8b653e7858a386aaa7c8e710ae05f442988e710ae07cc8b654359096387439693c0a0c7418c433542ba26e406a9a0ce1b282606449a0544b90c21b04a25526990be0994934508d989e3a96752908d191e48f4a155421895e508277ccef910d13bce434848f1de6217c1ae8f3a9f770b047dd4ce799ce212a994d32910a949a642f82c124d14bee7538eaf1d6a2a247ba8aed1ec63dc4a918a5314d62a14a8f8ae92232444ca8b8ba11afe2bc479890e5212643bc87b910f174a43ec993911d25f64b8ca1a954e99cf429c6734e47a8263d6a829cf492729413607b88472186118442e826f1cf944f689e904d1e922124815860b109a03bc07b884f108e476c945504da27a4134077884d0c162122826d04d10d151864418ed8a09b413414f8f53065a467c3068848a09b213c8ed904c9c9335e4a0151db8c7a18e49e8d07d10954136826902b1095413642e913d109e3e448268f1f27a2172c8ed88472262121442f884909723e6a826cf53227a213c7c88ef11e754446889911116465524aa2513d9ea6212430585fb0c0618344268853227a45ac1e08869209a0a6c7249035030a517415c902928c2414a724cf531092180c2fd8853202621544248f530c06406c42485fb15f6180c570860b14c62134429927122fa40ac4f6884b138a44f43068869209a0a6c79e8eaf14a629ac545950915e23cc45498f7515da3d8c87e884f25ce2a14a8f8ae9223243fc72492791c8e4c9c5908f5328a22eac87791011c7e47548b593e70c7a0f0ca1a906f1d3a32bc65e90e3078221ac89b8187030a06e40dd945d257e) (ReplayFast.packedGroup 6 0x46743e287c90f8e55b48e4884d1d72080c424907d0bf2214c0df83d51f1a465443d88471f2244bc1d391cd07820f0c0638861107207a442a8f89119a1f843ee931d1a463fa41f58fe51c361d1c717930f1e0e374c6eb95932142365c8694d239aa2348c80a885f27ca3c3c4278f1927a251028ced56d1aa247244268eb926fa080c424907d0bf2214c0df83d51f1a465443d88471f220ea41d391cd07820f0c77d80c710c24af4435883903d221548079353233a348c3a1885f0d82499498e9049202a4f449f2884eaadb212483e85f910a64df40f491c9109a215475c8203037e0f547c6919510f6211c7c883c3074e0ea41d291cd07823bec0638861257a21ac41c900f1f122334aa88e1f109e38c49e890492ada1fcc3f2930f263a4d4c8ce87551e864a3442f556d909e4f448a88efb10d620e48d9956d245638547dc87df2a814df68e4884d20563b3a691c2c906a64052690cd211a460e9c9be528d90c220e49328dc525194b7e77d880322d5553e41c954e9a6b4e4c0df949ea39341f430388489f133e24435902b109241f475f91c89f131f9c7c451d9a64e2f3c88e917d151240c483c91d92a8a31447118ea31c9e551c69a8bcb17264b7a73fc3a9074a47344668607109a3bdc80b884f1cfe15349e891509f1341f4424902b1f12472475fc17d0c0e21327c4ceb9018e218441c938321ce212483e86070bf2182442688531f1240547a48fd31faa4c7475f920f0786540a7c4d383213e0e94424907d0bf2214c7c48e050bce178c303884d1d72031c430883920563fa4918884f0f6614ec2cd8eef1f7238ec92e900f1fb949767f48853074a463c73181e907de0fb492e90171c3e064c69e52319c0a3e449c185a702e63bdc8ba900f03d248c27c4cf89109241f42fc88530c0e2134304938321ce3ae40638861119a40ac762884f1dee4e3c42f86c124c2211c92a833727323b3480a931d9e920af498e930ea4ab21748649254a4c3213c0248e6c9d9b1ee4426886110720cdc9cc8ecd108e4984380949d09de49949a9925b085a3ee2930c84710c21b0441c92611f4a1d0c35586a724ca40f471784611c360fac985538f90aa41f44248607109a213c0b9955920563bdc2fc88530c124e0c84f83a51d72031c4308839119a0b249c790d1277a014c82d901501ca211c6bd9307202e4db4aa89281293a3f7c8a98f1d1dba08c488f8ff10d5a3e9276ec85510c221743639025227219ac3348edd246e4f648d4511f846208d47f74ec5a0fa2124303884d02fa1ef442f82c9270641f44248607109a3e2442a938f119a427c8e683a927a245442eb85d51fe63b1442e87bb1f72099c7e68337202a17e44298609074a3ae40638861107240ac8b6955926a648dc7ef8847109a0cdc3de885f27061fac9a1930f1ae6374c80b940f250208c488f903c9d8b217c1648eb9018e218441c884921921b1c8128deb02fa3b14aac8dd31c1e45e434c93851cf13e2683e88490c0e21342fc8853205607a47675265a4ca218284fceb9018e218441c884920fa3cec7ea909d0c0e213275cd02b1d7251ac4264eb9a0fa181c4245141842245028d6c78923594c4e295931299e7217c69c8cf31c36470c6a1808122963f9c8f588a31d0d439e1638f14ab1f0af4ac751e1a2963fbc6bc82331d1e47847435541a2ee19d478352658d824992705c2bf1e29389e36184830b8a389aa52cdfd23354996844930ea4d3217c1b59268a9271b2435d8fb0a09317e47fc92a4a56b0cbca80509990c20a6c84c5155a6be21228e4c857257a45b2ac0c4d12b013c36427884d06f20dcc78693a3007e3462aa1c32f2a8621327eec8571d9e3f74426556fa1aa211a7c1c8512026220c84253fba7f6212a769cf5310ad42d642b81eb22d9503642b817322d93db630088529d873dd47618a9525ce2a12700d415108d35764248d5d10ce380442b8f6d109a05cc85b860110a535767008f6d109a03bc434906f0bd64ebc0e9835f1f454b267cb81d720893db6700885710923db40f485fd10a53db6700885702f245b2951d2a3109538067a98848a5471cd495152c7a326358c73d51e7a0ca479c065531f9e923e92aa1c6071091351643086bd0e6a3e92696c83d1ead5246425863f2921566e9fc885ea7d3233483e884b1cce12e49f4547d823a1584426533da67a2142a5dc71329754f46319863727a149062fe8848a1db4a4c4334f79877618244334e299c5255148789011222a3de2a62c5d12855541625c95049def215c0b9916ca18b3bf48e6886920f63cec16f9142a6c703c40b9884722da06fc94053a782fa4b6aa6dd12f29b53d66426912f20e54d164269193268a3e32a47d10b22cd521e7a49486a0d31764834543187de3f0aa14c35d28f14c36428941326193e5e7cb8868a3f747ec28652bd83e64af2a51c73110bd4dc65e6905ea57b41f442985f9109137ae8a18deb1dd954deaa68a5314d654daa1cd2d5287137ee83e9299119a212279aca491e6a292a6fbcdf71bf64af28e7cba1239d536e2bb9470a38f05cc8e35471a8e22132868c84f02e643427e9c2c305923f4c4304d619ac221228c1c4b523053a5e6e38e96a8032134429811b0ad947f6435885310aa192c0fe533790ba53340194e9390a244dc7494e8590a221542ec8e849d0f211c42e866d1d0d444694b9110a85b))))) (q (q (q (ReplayFast.packedGroup 6 0x33cc7da4fe5a0fa48fc43388691d724af4885946b1092181c06388611d9e05f4ab6886b23922154aac832f27063bec0df8fad2a2644bc4238fe52b161c0438493c49fcb21549e892bd247e219c4348eb902fa4e0ca7d94d72ada21ac83e8fe91fca491478387bf1bfe19d4384885f25b644e296bc869074a41f442488cd10c2346c4298d1d257a0cbc873956d10d6483ca2d83d71dda562c7a487431ae6422480b940f10be3ed48978ce125ae435c8a99145012249ba84fd07d0bf22122843c6c3210d33ee88c8cfaa57b213483e8607109152669379498aadb41f4ab692bd1c12215aab6d07d2056212430392e5109954d6a9a88689e8321a41648f4099eb41f430388489a5f34bc67a537d805a04fa671c869074a338a8e4c1e9205645b275cd07d10923ae40638861239221342fc860910a64df495e820310d620e4ab6909f074a540c7c48fd5202a49441a69543243549467c48eb9018e21849be92bd10d620e442491c9109a41f4304956d2a063f5480a909f075247342fc885303d221544668f9124a20d541a9884f10be4f447fb928ca4a33e4475c937d0406212483e85f910a647244268d59065e211c8e4884d109241f42fc8853213e0e9480b8eb9018e21849be92bd10d61824ab6950304062334940915324a241f44248eb9018e21848e4884d0c1255b4a81937d257a21ac41c8f891faa3d0a7c4c8491d72031c43091c9109a41f4304956d2a0617e4429937d03d2427c1d483a7074a473495e886b04063fa420184011f123bf436386c1065e21747ef94711f9a35cc1d14fcd9f9a211c429884d20fa212446690171f1a4a041189153228e350c9ae4f89a13e10042018fe910923ae406388612392213483e86092ada540c1d483a5239a4df495e886b107217e442981e90406403c7d28eed1f1251c4aa1885d10aa213442488cd2326486c857912f1c7a4f448a990b11e0e374c89c87950f124e32a38c861109a540c0f48855066e527ca5594711c2e08c411a90af1af2211c8a393d10a9a41249465503a41e1c44a814f89a13e10042018fe92a220ea41d383a5239a55b465e884920fa1824657937d257a3a748718eb9018e21ac2fc885303d207bc101900f2392213457d8a631f120314060902b16b627147d081bd024e405c4d78fdf1c7a50146bc8d731af62f04590927122fa54345788f3121ca424c42a8a892a9a294c5358ec315da3d8c7b89523264e2f3c8778f77221e2e9487d8127022e218441c8eed0e863e947c892d5247a312c83e88cd07463f5c9e88f4d22a227bc2eb8f0724ca2f6442f85d51ba653e4818934304be53dc1278bab23b2477486a88471d3e03c40098a93237649e4049951713aa2e8487c9106a1ab217486a845f1c42487c7734fd7a0fa23344278fd71b5e42ec42f8e5d007e3e6ca57885c9f433ae49be820323923e848e4884920fa17e44298eb926fa080c06392bd10d64a4c6ac8fa51f22427c20084031fd20ea41d383a5239a55b40f488550c122134466912f0262454c7ef935d1a4a34a4ac791f927a2470c75051f9908e218441c8eed0e8637ac7d2885303d2403c42488cd1e9a45448249069242a49947da8e5d19e645128e1cd0710aa214c430884927a218d44278155228a470c041807f23f2396c8328e85223e3ed4398906ca6bb3e4442a886b10a641f442488cd1d1e4d7493783ff07fa341c7da91ed1e8a41a4ac18e8522a2055467e8cf90c6a45126acc84d10f63c82949cf91213e1004424907d0bf2214c9be81e907520e9c8e6956d1d72031c95e886b10aa080c8e4884d07d635ec9ae887b1f414d76424884726ba117c9499280a6bb214c83e8849119a454c9378fb520d245449e88ea19b5e494642f925b1b424a326b7d065266e47bc156509faada212483e860923922134197916aaadb3ae4063886126fa4af44358839247a212483e85f910a607a442a8203201e2bec30491c914c621347c4902b16b627141e183c1038206fc4d7956d213a427c7ea8f391fd235bc9a98fe50f8e1f0c3e487c50e861d1c39e92511f4a3a849ae8d589d432154426907d1092233473d9393232a3a84897885d207e4c1c4239153227238c46e98fb91e0e1984858885f27a254fa6acd4eb1ab13a864269393232a51cc42e903f260e44e4718866b1f713566590927122fa2154aa68a5314d62a2ca848ec315e63cc4872909321c243dc8878cbd195e3a74871886110d64b54625907d21b235649d18adf27fa213c5498aed1a164f4497392791ec63a6c7a695171ee227bc750952326122ecc5d29327239e2f3487d911d17a253d476591dd28fe3adc42f93cd1759494642a884d1092233436386cd065e1f6c42e8f8d232a49440168f91109e211c9e8938d285a1fec980556d909241f42fc885326fa06fc1e083c31d72031c43092bd10d620e40f488550406472442688cd239a0e9c1ea8f8d232a3e4443d88472ada348ca708fd3202a3fa41f58d791fca467470d8efd0d8e1b043ac87571c5e451c42e885f262a4a1a7e9cfd3263953866a893e529c24f44427519da33a55b48e4884d1d724df4101884920fa17e442981bf07aa3e348ca887b108e3e4489783a70786031c43092bd10d620e44668fe907d63f946bd8e1b0e861d1c717930f1e0e49943aa8dd31bae217c8a990a11b16416c6c0847d2249348e9be92bd10d6) (q (ReplayFast.packedGroup 6 0x21842fc860710a6472442a93d11ada454483485d7295e48cca079529225e211c864915320c24e647d28efd27363c1442f8d990d72496c2458d81207a46bc350866f0c32185c9da8f07230a49d2830c85310ce54a442392bd202e486c5908afb14c645f442a92e72a1a2bc479890e5212643bc7bb910f151255b4435886125aa312c4e28849197a3a7465790e320fa21745d58d6f279a47546b281c1078655445ec8e1f135e393c5498d0b2a9a3dd474d8a5315da41845358f6321e249e47b890112a2e548c88a9327239e2e848458bd125c639148188ce9179a417c995930929e612144f753999b6221a488592bd2802292c92f88671d7251ac83e88490c0e05f41978ecf1a360e9406385f910a635b4a6391cd239221549e8915120d252bc919940f225e43248a990172a522bec6258861138a323c65e956d1d3a32bc87183a72a222d6c9cc8e4f29463ca45d693cd04724e6c42f54a390a6219c95e88691d720cbc7ef8fb5046a41b49cd94a29e532c84531917d10aa4b9ca868af11e62439484990ef1eee443c8ea92bd065e486ca948a892ada21ac96a8d650382554470f89af1526342caa68f751d36294c576906114d63d8c87892791ee24044a8b9523222a4c9c8e78ba121162f449718e45179a3b2c82f8e4126122e4c4f7822f045a02b479450c9a0fa21a488592bd2802292c92f88671d7251ac424860702fa0e942fc8853065e36c47678d1b018e35b4a6391cd239221549e8915120d252bc919921b2a52503c2eb8b5b16422beca888a6322fa4b9ca868af11e62439484990ef1eee443c544956d10d6218496a8c4b138a403c06280c1191e32f474e8caf21c60e9c86495030e021c2442e8bad1df635940e083c32aa23874a9e8f0729ce3ac401591d51c3e2a4c71b881f14a6342c7ba8e1b233629ac74d8aed06fa49e48308f6310da545c8788f7101164044a9191bd222a4c9c8e78ba10152422c5e889ef25c639149848e42a95f41f4434910b257a219c75c946b109217e44298607018e21840608ecf065e05f41d3956d10d63d2416482bd014e0284202885f29ae3aa47d290c92a0613bc42e81c1078606fc70d8f8d2a2646f4015925b002252ba6b6c861257a21a475c832f02fa55b4435907d1f22153490d8847246635b48638db6a4bf41f430488489b6341f44668848a80341f4a008db1119a2122a00d07d0c1221226d8d2bd0ae621a483e94c72a2247348858b5b2ada3a7465e8867195e3ae41d383a521c605f4197946b1d9e0314063884910c217e4429811b23923eb4a89919510aa44bc4238f9127a23fe48a890691b6250047ef95031f6a454c8368d6f046a4e6c42f848b24bd50067c8885510a655b443580c710c24b5462589c51092403c4348eb9257a3bec6b281c1078626bc727940121921c04384885d1c3a3c1c40f919b06e655ec6c1925b297e217aa00cd652ada21ac43092d51896271495e88691d720cbc0be91531b0e55ec9198d6d1b6f3d24a6b8fa4aaf72c8457d8a63257a214c938917d10aa4b9ca868af11e62439484990ef1eee443c544954d14a629ac7618aed1ec63dc4a918ba521f64c9c9e88f91108e21a475c832f02fa323c84f95511c3e2a4cabd8db71a1649e4a008e9b2a2e15c483091cf174248148788bd11d2240448ac925b222a121442f8bd9211627bc1ae93a720624b8c722930917564dc284fd2bd2ada21ac434907d2706427c9c08867247e439c75c94d729f63aa41c28383221615cca358ecf018a031c807884910c223342fc8853023647247d69513232a21547e8912f108e3e446ad93d1239a531c7f28ff922a223c47a090691fd24cbc42f93a710ba43248a98d6f1df6384c8cd8dff1c194e0683e86091091427e84f907d0c1221226fecdfd27193f4695e923f10ce21a475c817d2ada21ac42a955927a20cbc9c194fb20fa3f448b594d127024dfc77d9245271a23c4a52509fa57a219c91f938310d23ae4a6b956d10d6442ca3580c71092218484f909d263e3cea84fd07d247e219c4348eb9257a442ca3588490c0e23340638861018a05f4ab6886b213e214c8e488552ab20cbc9c18ea929f6535c87383a51fca23c476390690bc6175c7a08fe91ae6405ca079529225e4cbc42f92db10ba1c448a98d6f1df6466c7d98dff9bfe380c89c4d6f90a63f7c7da8d39010e35ba997c86b0f7e232c7cd8fb310ba466c11a932e9e8348fc063886110924af443388691d7205f4ab6886b2ab24e0ca7d94d7202a3d047a4885f1f4a1efca8187010e123ecc77d8e1d103e466a763c86710d20e9483e94c72a22473491f8eb9257a442ca3588490c0e298cab6886b018e218496a88cd1896271406280c11d9e2d6c0be909f10a6472442a955927a22bec9c18ea929f634741978c8f195e292c65e91511f22169c2a6854f0b46166c76391952436448c68c8a93108e3ecc8da8e2b1e8206f4a6e912f1c4a00b442f89af24ce36d27f2c86710d20e9483e94c7239a48fc75c92bd221651ac4248607119a031c430817d10a6472442a93d1065e4e0c7f291511f2215347638847218e562a7f2c86710d20e9483e94c7247e3ae495e910b28d6212430380c710c203140608ecf02fa214c8e48855065e4e0c75494fb29ae439cab6886b20d2175c7f295031fbe3e94776958b1f6e4b5c7a487431ae6029484490172a52) (ReplayFast.packedGroup 6 0x519684f925f1fd20dac4288861201e51948228ee31af6215470f8635255a34340a28dcd0dfa463c9b5955b10d5411684f925f10a221848228e010c7e502c4298feb1b4e07cc7e4936b10d5353684f925f1f2e4fe41b584c71ace35349d192c928ca517a6a6d09f1af60fb485d88550c6a522aacdd59b213d565eacb831f1092353490788d1233d353684f95971a9a2184782959b9e921cd4acd4f059a9a565c424831f22163bdc782886b03e60edc429860122d53536acb884927d20c7c0b98d4d1a8e03c44238d610c1245aa6a3c849063e351c6b592a49a8f212418f860922d53536acb884927d20c7c6a68d4722163bdc807817310a203bc9d79137217245ac1f0829f10ba4fd490d900310a542e64248efb036e35ac429901d232a15d494c4f05a13e565c42493e9063e05cc4308fa51dfa4ea4782885f0d8e0dac42e90b91a9e214498280ef1e1a4ebca328e5d19f2211c9f390a91a7e4c326a7d5971092353c6a68d4720d2214c30493fca0d317e44245597a2160ea4428959710aa3bdc0f488530bf221226b3d09f24be18fc99c5597a13e0ea44289597108e131c1d391cd063e35346a3910b1dee471c68181730c6a359c7c8930322a23fe4429906903e6405c0f783c11f6a21ac424860725021824aab8fdf19da3384907915324de41b426d945706d60aec84b8f6f10ba3e4c11a829f046249948a34f6f9fbe483c8a98ced1f223dbc11e940305c635ba6b3c3a91a9a351c6b3901710a651544244d678752214418f91950c0e2122acbc3a910a20c7c6a68d4702e603c4acb8853202e4a9442453efa7de427aacbc5f9109145c684f8e5d091e45c2a34d09f10a20ea407793052036399c0e88f0d1cba45c40b5848f28d1380684f816b22ea013c31f8e00a6a70d7c9c34f13a13e3fa442883a929a63c3472e8f13091e3e5c42f4f0da4be4eb48ae8d5d10a93c4e42880ef1efd4a963039194a0c7427c6e28dc91e923c8c83153bd86d64ef28a6d09f24be05cc28c922f260645349524f03a33638547814e53a21645b29b5d36b213d4b0684f884f0f7a123cacc4cf58406106c7844f8b865e3e2aab6d1372ad94f768ab8852a9d33d7ca7488609d83547c7608a9525ce43c29a6c35f10d138660c38ed8a3b7476c70c884ea443483c1f090cb066e4882790d473225e3c8442353aba756427a83ec8512036458c9c3913703a6463a696c2bf07663ceaa9ad1a521cf3d247f49014a5db497c7ad916f1cce4bb29f3c4111f864f9a781ce6b205555b62e88ed89c333864ab68854a0570d7c1cf556da13e18ec6ae8850a57b19843dc9176aaaf213473d9557063e4e8a9b5c86110723edaa0bd10b216e505a8e3d1c710ad3dbe84f80f101de211c7b78f9c9d73497c4f6509f9096497e434925f10ce427c75c936aa13f4dac84f884f257a55b443080c72056471aab6d02b2ada21ac96a925f10ce21a484f884f257a0d7c7818175065e0e7c68e90e72a6a323c6968cbd1d3a32bc8718a9520fa2d6c8b48ecf018203140638849138a4d3462588cd27ba4734a8894c7074a33d4919901521de4b047298f1314c63c347c880e5274644bc092917d190e4d4cacb8d671ec233a4a4e823517262bc46fd91531756214c57d8d6f23923cc483481b510aa2c8488090e522a226bc88790930c6a55348e995369a5b497c433909f109e4af4ab6886b10d24dac75c835f29ae34b44308fbf239a41ec8aa8fa49a5b4af49b5909f109e031c81591c69f7f497c433909f109e21a49b58eb9257a0d7c78194fb1a3a05cc7df885323922c8442a90e724e20cbca9a8afb191e32f4ab68e9d195e438c54a886b20fa4b5441e8d2d16b645a468180c5018e21244e28c4b119a4f7467a923319c64e545318f0d26da394caa8901715be45f4643912f1f224e8c7ef949d21de3d8467491531ace08d47bb8af11ade2e4c5d5910f1e6241a40da91d321ca45444d790930c6a5534a9bc9ef14a654dc535951f15163b0c5778ae91ec633ea9eec0c7257a497c43388691d72427c427835f29ae0cbc0b9956d10d63d240558fa527ba52727dfd25f10ce427c42792bd10d20d7c7818efd065e05d4ab6886b1f7e3d241618861107a45a405588491f4a4f74a814fbfa4be219c434909f109e4af40ba835f065e0e7c67a923319c640547df8e53225e0394acb920f1bf5497e83e86091091427e9b5910b16b6427c95e956d1d3a21ac4348cbd20fa497c642940110ce32bc75c90e3191e53ec674817d065e51ac1af8359069a0d741cd80c715264b0442f8849138a218446685f90c0e214c57d8a632002486c6ac91c9225e3e4442393cd10aa122c42e8bad27a240f48d78d21046a19bc9fb953d239a5444a63954b22a227bc30b8e64a80341f43048848a4bf497ca008db122162d6c84f92bd2ada3a744358869197a41f44338caf1d72438c647817d065e51ac767947f27ee3cb48b580c7201e217c9078efb109227144308c4b0bf2181c4298afb14c651dc93891c9038206fc7c88855135e3e34a8993d1225e211c9e6925b22a6122c42e8bad1b4240f469082350cde19c47278ea91e0a3c1c7b58359069a2a4c8d795771f664cac56f919b19d23ca430e9312a80336c48858b5b213e4af4ab6886b10d241f48e69511298e5004525925f10ce3ae41d383a5191e05f4197946b1d9e03140638d1b1092))) (q (q (ReplayFast.packedGroup 6 0x4ebc89b94b910be44c46ae88612b3651a2a5cd09f06be52e48298f0ca17f4fa446683a910a1536e84f88492b2e442c77b900f02e6536c85f92ed239a0ea4428917511921cd4397886125120cdc14f8d351f2203c4072930322a24f944298609295a07cca4f8fe926c6485269ac3a910a221242fc86070c1234d44295289a13e42fc8ba88c9109221749448f9101e23e6a944d0bf22ea442ca6d92ed0752214494483a51dee05cc95293ef225e448a9f7d09f24be2324424900f0bf2214c0f981e9202e21541aa94b1295a3fa46ee52a5a4be427c7de83a910a2217494488c910924a9481f8e7b225e17e442981e910aa52c49f795791fb14a263038848a54b0ea442892a5109145d692f909f25da0ea442883a5074e473488594db217e3ef48ba88492b2e3bdc807817322ba4a2472e944d2756123c42383551ae2355ca44885528aa214c0f9937d10ba39d49f793a10c364a9499e83d51e424d3a9bec33726f94bb692f909f2216536c85f8fbd22ea2124acb8ef7201e05cc976915d1cba51349d5848f22e24d4c1b3835527ca3f14a4481451c1621548c785d12ab6214c73a8337244d39d6424885d27de4a9481f8e750cbe44e42338f209ceb427c42490a71bba181c79052ed9e920d7c79d50bfa9b6442c77b900f02e6217c1b590bf10a23c4c1d480ef275e44dca348f491e7551a692f885101de0ea48ae946925da167c8c750bfa4be217c1b594db22ea21248858ef7217e39d4866885303e607a443588551ce651ec98750cd8bf2212273acf491e7542fe84f885f06d645d4424959722163bdc8078173239a0ea41d290bf1e92405473a88610e5a1ccc8668ee3108e519442e8337208a17e43038609232a21ac42981bf28e13b8e1b58f49202a3fa41d283a929b645d4424959722163bdc8078173009e4ef40b58ee31af6215470f94550b1a3434429918f2ab6539273ac85f06d642fc7a4901529b645d4424959722163bdc80781730bf2214c0f981e929ca3e4407893a3108e35e473a885d08be09a4a014e7590be0cdc1328e74a42b48546eecddd219e37a48a954e5a4be427c42a8fe9074a0dac424860729ca4ae47f58df128b2454c6e88ddd214d4ae672e92b8a9cb51cc79088471af653926eed0cf1bba3852a2cd0b128b238746f18de8a8b337446e9860709d2516490d94ab207e44e2a2ccf2f1af605ac72e804f108e15346eb50bfa4be427c1d283a9239a217c1b594db22ea2124acb910b1dee05cc8ae9199217e488c2fc860722a2214c6d381f310d64c3c7dd92b901e24e8c4238d7b1ace42ea95cc16b1af60cbc90d54dba13e21248858ef702e6536c42f8d5d10a218d442a81e90bf2214a6aed25f06d60ea40778d5d27f221547a493d125724eb2a6dd09f1092442c77b94db0752214431a885503d217e442954dbab2e442c77b817329b63b949f2945927513b9692f909f2756458c9d68f0d10aa21441f6863f27463b929d4c85329b62124acb817306aa4f949d185f91c1721449d78f0d1a2645c2a6dcf4906be3ceaa2cd09f03d251649275175a4be427c424959702e645d442883a901de53549d794db10ba382c6ae885527a235c472e93ad1e92566c9ca886127ca5144927860110a5382e885917510a20ea442480ef275e536c42e83371dee382c42f93a910c20a7ca2883e1036e18044294e0ba13e45d442880ef275e44dc42483a929aa3c4c8858ef7201e05cc1b58e0b10c2566c85f946925da05aca5988549c170dac8ba8851075251e2a6dc6c706be1afc430947910bd45d6197917529b6212477e959722163bdc80781731cea4ea435f885d1c160d9c1aa93a3244f17e430392269c17497c84f829f109223349d58e0b22ba3d2439c94ad22ca3fa420c886b246a385477d86091fbd39d6424959722163bdc8e38d0302e6217c1b582c127e23eec73a85f910a6353442e92692562217c4668f91274635e4304914b228e4c6472e821326c640f26a6c85f06d62124466959702e63534423845f0c0e44b47c88e49274544b6896921a9a9b217c1b5884902e603c4896912124354a1e8118e87228d44b642f88cd1af23cbc811914b228e211c72e94230a9a51cc81e5175a13e442c4248ef70c6a21540f485f910a53b967729175074a44b2a6dd09f1092442c77b94db0c6a21540f485f910a5536e424910b1dee536c0f485f910a5536e92f88610d8e21749d4885f06d6411443588ef1092565c8858ef7201e05cc42a94db239a41ec6c2909d1ce64a1c3fb87fb2722353473188471e161f0c9c693bca9b72124466886111de1b1c42e885529b60cbc9d4885f06d641144358efd2b2e442c77b81731c02214c96c80f101e603bc07293a3108e4124a4e914d1e9240546b983a2a29b427c42f90bf1ace4a1c85d91271afa084c8d1549da4be4ea442f836b065e21248858ef7201e05cc3ad8759293a45747e3914d1df63c0a96cc6c710ba0cbc9d488491dfa565c8858ef7238e340c0b992b1a4be217c30386092326465470b802b037e211c8b58fdf25620e941188f4925b1536e92f909f2752217c1b5884922163bdc0b98f912446536c8ae8feb1e921ccc3ad9015214e454c7f48f1c9c0317e442450459092442c77b81f30bf2214a996d09f0c6a18fc99650cda13e3fa442888611f2203c49d1884707c60fb44358855107218d47fc90cd1f6d) (ReplayFast.packedGroup 6 0x219a778c8cd10a23d4c42b942103d22154a71886927a2213c86083a90c1e219a965cf8b108e50844288e67109a42fc07b88671d0253047b6880103664b2c8c84f47909223344288f8b108e04049e890a5226e35340ea94e3284238d47338f4710ce3db482882b92ace165c778901507d6183c929512d8dfa4ac6363936a9a9b3d7c8b64fa390d2394c807835f238e21349e88849224243349ca8fa321824e1c7a481db275a35c42cf8847231e0404303942a9bc72b842f78adea9df0cbc3f787f329de44ea91ac8491ebe48d49728607109948d691a81f30bf2214a9eecf1f27b948d691a85f9109148d642492350c0e213291ac853246a2124a598de3109e4cb47af817d1d9e403c3038d4d108e35c47a48fdf256218249dbd3b71c164b46a4292d0a563212430494769a9b212407b860928ed3f7e7f48f38a46b52cc1d48868a967219c30488489bc7378c433860910914ea65358a8a9bc7471c426860710914ed66f88feaa26b44d44234d89a27246046df8d892769374630388489df34f4477c4e7190ba0a7c738545991c246baa40cd75204542967c590a523ab399c4668e80a1f743ec8ea948117453eae30788489f0321347c09056a4ef429c7f553d3a7d24f4a959c3bb256543ce7b1910515f22bac93890f2aafb55f442453519cce426c8609094a847508c9a8522da45a49dc7d54e7190ba0cdc73852b98c02212286ec26721b9339e9e893e519cd37a69e88e72a9cb18244284fed9ebe215a79aca4b14923cd47f64d0da7ca4a248af4dfd990e321441487cd1bf951c681f878f0f22411642e946590ce0a7c8cf4ee39c6a5082866c3a922414bbe70d941325dd34be435903b11e2466a82ec85110aa060c0f4908523724174697555b86b20ec479d5135909e05e489a4e0b90ce0cbc8b593b70fe21f947314fc5aa0a211a7d7cfaf10ad4d4e423804f232d492661f8c3d059e0b5443092d510d553a6a74924910d54d3e8cc8f492ae53c8642f82450086452a99ec14b1c3d4e867a98848a89340fc0959448a06b47342f790349ceb0d7c79d4d5f9a26357a9bed17510bd423e8478ec0a9134584726c6171fd543ceaa290f29ebf3d4c42452bb90be4a2495d5365a7061ef49b250eb978e549c87a8c511d7a33a48718e9d21d63d7c7264f15858a3c526abcf53109150ce08494329f3b118c7ce4fe99fd221a2a48c85d08aa1a0ca1e509f9b9a372c40392fd2585554e43494872aa6427a768c869239a3b44a69885f27ca565aa71c8551e26538a6e1cdad1b854ade1f192b6a977218494494baa13f46cc2da947b27ca217a714d2ed108d557e4308dcd2abd518689b94609c0f211c7c58e0729e54ede8e3884f01ee211c9768f91065e45ac0be8d9b276e2174424885f1f163e6a75cceb91c52427aa49d493213d35166a2909eaa0b541484f525fa4be52429fdd25f27f54a8e92f92a2aae33ae4ab8522fa45e427a8dfd1bf213d42f685e909eaa0f541c84f5573a4be55caa36d46d213d4b8692f92e1213d4a86950909ea843508484f53e3a7c6427a739d25f1ce544f689e909e9de73bcc84f5183a306427a673d25f19cd444684f8eb922213f667ec909ea52f427c75c9296a86b497ca1a52fba13e3ae497d4d9f9b3e427a9ceceb92739551675c95449d5b3ae47564eaf9d723abaaaeceb92ab95356a6a909ea417497c90554b1a4be52c2a45d48b213d457692f915c9cbf397c84f544fa89e427a725d25f1c953cf679e909e9ffb3ff484f540ba816427a945d25f25154fae9f5909ea82b505484f5317a4be4c5a956d25f2559509e92f9426a783497c9e052bba576427a9d6d25f27594c6e98d909ea5a34b4484f5347a68e427a99cd25f26714a6e94d909ea5234a4484f52b7a56e427a94fd25f253d35c692f928aa50b4a1484f53099d724c2287cceb921f14306860909ea14f429c84f5007a00e427a7ffcfff213d3f1e92f8fc69de33bc484f4fb79f6e427a7ded25f1f793ec67d8909e9f573eac84f4f9d9f3a427a7b9d25f1ee5513623a909ea7df120484f52a588f6427a90ac479213d4d8e39c909ea333497c8cc549f89ea427a791cf23213d463692f918ca7cb123c84f4eff9dfe427a981c733213d34d6396909ea5131cd484f5175890e427a976c485213d414e25e909ea8d3231c84f4d5d8c6a427aa5cc4af213d3e2e25c909ea65b18fc84f51c5a4be4712772d25f0195489e27d909ea46713cc84f53ab8a26427a9d1c4fd213d346628d909e9e2713fc84f4d1d89ee427a815c51d213d3e3e469909ea9b7145484f4feba4be3faa8afd25f22bd565e92f915ca2b7497c8ad5335a66a214277bc5fd10a5471e8e388689a73427c43084bd095e557ca10542ba85621428b8ce5d02d645c469c51e78bfa21229e9d3d3253134e61ab885e9a03497c6808d3923cd471e0b9910b238e3bdc6819597109242fca6d832f06be3e3c81594d719e234747898d1910be4e8c9d58f491e7648cc1d29226a757497c9d5915d1dca0e9499653a3a4be05cc1af885f27564e8c6b994ad275a21540f485f910a53466197902b06be21248988f9310c2217438894451a3203cc07293a31f1635cc4358fa51e92405268cc35f065e212485f9195232634648978043253218240b588531aee0e94a3b4f13909242fca6d835f065e442c77b900f02e6214478983a901de)) (q (ReplayFast.packedGroup 6 0x42446298ebd26ee0b049b79132a6ef21846258cbd239541fe19183191c3e21ac1dd81f320fd4a3e42892951ebe215c95483a9271a217c1ae928f1db2213c6b3885527a23c4ca08915f2a56211c9bb81871c6e4e1c7798f15255e386ca2e900f1e5a0f84729933ea8233d249ca528f90a24a544278d6710aa4f4478992a9075238dc733928f25da211ca0983c307c20a5c4308d3527954a3e94794109acf4aa442883a9252a3d7c42b884f271a217c71b8dc71b96373c0c18d6703d242dc8099085108e3c7c7c88e6725da41bc972886b1f2e0fb470092a1293e4e8c6f891b91a0e05f41ae924d109a51e478b88611092394c9b0903708ba45ac7968fa527aa454c8ac83c11c3602146c08e1f19ee3d2c26e8e3909c248048ff8e951d221a342ab914e9c034e3442f8851252a213c95483a9210a399c8ad8f4906ba3cea972c85125520ea49c68f9910bd40967a482c120494aa64248f5f10ae4aa442a81e910ce4b94307884c9a7734ec8b253c99e3e3d7c42b884f279251a48d84e5390c21c4c729515ba33251a48ad52a9a55221a28c6c8511db2406c73388831c524632954d2a910d6219c7008861106e3bfc38988489c03214494a8f5f10ae4aa4435881f109e4f4478988671c024abcaac817d27ea2132700cf5f10ae38040be8851252a213c70093d11e263c1c7f592ed108e03dc740938d10be0b04433951504d20d747a190232ae635e400b9072aa2b183c4244e0190ce4fd44264f07a52a3c1c700906f108d3c1e42892951ebe215c954886b103e213c9e88f13255e5564424817d10ce183c4264e0190a2399c74080f71c022122729c861106e3bfa812c861107e4092837c84f1e2654ac42452a99ebe219c9fa940710994a569c6885f252a219c954906f1ebe215c0bc915710d6394c4308eff26be2122729d38d28f6217a837cf6528f62182954d29510ce21449c6885f1b8e373c9548d351eca21a47af836b0762215c837817922ae394c6fb886b201e2154783881f205a2124a8a839d249e39ac9e880eb1f824fc68b78e5d1e1941be4289295255221a41d8884910ce3d947af88571a6a4e3442f8dc71b9e543c389884d01de41bc0b981f303d221ac42a8f071dfe207c3b3924f1f761b1c9e8885d1e5e52aa954d2a910d621247a9885702f2455a954c8491ebe4aa49f88ded1be221849c6885f10a23eec7f48f5f10ae4fe40bc90b722ae5564778884d01de4cec9e891a5288e167c7f5533b90a2213407788691ebe218485b885701923fa471b83b307624e3442f82c106d64cec7378f2f00863a3c80b94ab07fe39ec8f591ef23e24cdc7438ceb1d1209a48a34ef1a52a183c433552ba7a24fea9fcc85710aa05e485b53f19ebe215c9f8885502f242da9f8c861271a217c4288fbb1fd2212492793d11f823c3472e929510ce2124428938d10be21a41b58f5f10ae4f44737860f10993f067af885710be3e2c852884703463f02927cf5f10ae371c6e58179216e394c4248855201e4f0478992af21494a564289295075221a294ad29510d621446ab8857238e2d6c570938d17b2217c71b8dc71b9e493c4348cbd27e23e5c9fc836b1e2a21846258fe91e924e24783952b03d2403c42a8b211e263bc40808103108e3f1c9e88a951e4632bc8ed8efb03860f0470a8afb1c3e323c97594dd138a43fa8edc86121964e44907885d1f4a4ac477e8179204d3c8e4308f651e3620448c34ef190a2355c42b952b03d22154807929510d64e3442f886927f23d24a158f5b29c6399c9e88d5710ae3c3472e8f7eaa57355c7ab52959aae215c0f992949bef3d7c0f4916ca8233c4c9e8918ca2233e2c4668f83108d397e7c88e5ea977218441f94baa1ff43bc74b91df1d5e298475a8f6115e243dc8878e231d5a41245458ec315da440c872909321f6373c6e394e91ec643fca9191112822292c5248df72a2e0484889957114fa54ac53d538da71a213c7788f2323b6357442b885502f207a47294f23a71a3bc47918e0910ad3c8e6e58dcf1e46371c42781791ca607a442a93c1119a2122778c869271a21447af8857109e372c6e78f2302f20d7c72990b722ae403c42a886b1e26207c89a915b1cce559c7788848a26b39748ba91349de3214442790a5226e46a47789548a71b4e347af8856a71b21a49c68f1310aa3d7c96c8867216e05f4426860f10914b666e58dcf271a4b647898855291e359c92f88cd1091359e42883a91f05523e7af8f1310aa07a48b68f1f1d9e21347ab8dcb1b9e3c8c6e392a1291e211c6b3885103060ea4a4191b9275e3b64683924d1bea183c4244df59cce372c6e78f23108e421c2a08df527ca470490782e71092462c22e944f0d721a948a99159236236042c2929aa5b3372c9c68f131b8e4a847af885503d24f94430884925b24cb4a6d8851030642dca4191b902fa2134a4e8867219a4ebc7c18f911a0e3e6c9269044a93b4e3478988551ebe42dc0be884d0c1e212296cc85510923d7c9f28dcb1b9e3c8cacb8e67119a421442883a9216e05f496c548f90aa07a4a475571909a2984ab8504994d629b453092712a894e369c6885127ca372c6e78f231092339c42a818310d2456c9f591d51f160ea4423886701ee183c42652d990ce183c4264e0190ce183c4264ce79b96373c6e38ce6a71b4f946e58dcf1e464cb48af4e498752) (ReplayFast.packedGroup 6 0x403c7f48da9234a48cc78e8ce710be4a441ce900d243242a48a990271ae63bec718811120e63ed4749949919c217847908d4110da4824716837d0e9e40b278ec8491e3a20048a99475215139369e8859f1c993b06a2588511fda3b4c784886122162124300885322ae21ac57d9417269a2134914885d28362eac07791c715c235348078b5b189a323c9e88ec1203640d48ea9409290e40547f4918f1e9e4d5c2c6859f0b3a168468e879922ee53cc0b593ad2152374c40092569d832c84973931b23be3abc5318eb5151221349388a5314d63b0c5768f631ee2548c8778f77221e54345788f3121ca424c87d8a85238e32b407789c5109235340d98187036a06148ca89af064a388c7c095451d822ba488c91132a2e473c65e8d2d29ba4afca1b910d1b76339aa25c60910913c2678488510c122122784cf092896215a784cf091fda3d94956884702023b4c8da921110ba1c3c42688691a9a442c8b48d03201e4d346e593cb241a3c4c8538325218a217c027816b1a2e508c77e839d25e6357c6bb814329b23d546768029002e347c436542390be3d948a182e105d251e44248fef239a5084a119126a18b339c4244dcb820235349e88f4925124c0c873901510be429c0ed804f234a16340b551b58c1e21229e5c10127a2457c9e5859f29b244dc0ea91b49e133c24a2588569e1321a47698fed269a353488591691e1240fc7b28fed1a9a403c6e586ff1da643147d14dcb8dfe372c6e28dcd10d64b0c40090a9270d431637f8dcb1b8a37348e690c51b0a458c1ce841725853e8e0f988531f464b72784cf650dfe3c2442f9289241a0d7c434520d87320ba49064f099b9a4cc4784836310ba0e64a8082e925223ff4776886b0e8a33d420b917a9da73fb49e88ed31eca3d7c42b8f531a9a403ca539187255a37144248f8b1ae24fec9058f492b36217c43483a91b8e0daca8793bb207e439c80a8853256e41626e3cdc5201e3d946e38869213e0dac873518790923b4c8c386c71ebe215c7a9884702023caca538fed1eca45a46a68de110be013c6f58e3526a63ff46f2913b22f253342339423227e465c4268e7b282633948748fe72aaa214a7f3c85f1a0605ac68b8fef1fce33c484b4de59bbe37946e387669bd7211c7af88571ea604047958de110be013c76991870d8e529c7b28fed1a9a403c8b493d110d20dac812816b0b1a07646f582e924d23fbca9c914b284635f489c94cd08ce4b1c7e58e7a9bd744f46f594212a69461e7af88571ea6211c0808f2b294e3fb47698f651a9a4f4442e88491bc2217c027886924d20dac8c3816b0b1a07649ed8e67119a52e4860905324b237cc85453db9da63d947af88571fda35344238f5302023cac9e8885d1092378442f804f294e4d4c434836b02d607642c692690422403ca9a930322863bf48d193db1afa183c6885535a14e54d49e0535390d2217c0278f6524d20dac8c3874310d607cc7b64de1a94e3b4c7b28f5327a24a24360920b19ce1d9c8608de1215221a2a53ced30e262122795c79f0f3a3caca53884c9a23211c1088d1126a53d4e424860910a13b4e7698f5310913b4e42488571fda3534300885303e64a5443093d110d20d7c76994871e7648948e390cd10994896430922510d20d7c7f693d11a9a1804429929503e63b4ca438f3b239a40547f481e9201e402467388d110c2217c134886906be521c80a8fe91e764734804886b10a64a549668edf109a464477d860910a234b4aad80ef2432454c8588e1d22e23e04a559017030a3ed4a4c8089250f35046a19165250e47448f282a8a43321348978f59232635e419990232431464681d87df232140264358705100240243ef903a9da721a443592251fda2334860942110a23b4c1d4870510024b3c96552259fda210441a885710d635340f988530c022122673cce727a25084a5851719c7a35ec8b8816b1e1a013c42392251bad3b4e4248ed31fda21a46a6900f1ea64f448e6947b2182217ca438ed129623cec8748ddd02be214c764860f279e39ea7f6c1791fd94ab69e892ed2559371eacd8869215347341d49190a9634f94a58518790c2461c7768f4921514a5694a8dc7211a213c6ab8857238e213430388489b9f357446693c09b8f219c94a8609109142368468f5f10ad42364249295265a23349da8e5d1b9642346e38dcf286a2184789952b108e392c4348ebf2822219c9c6885f06ba09a49a7914b21b6086419783a31aea181ca944ebfa52a3afc42451899b8e373c4308d352311504683a9294a76b4ed4acb4d67a99a00c442e508d90aa42346fb8f5f10ad42367f6817d211942f685e9596a11b4a544268607109148ee07e923aa2132f448188bcd2a8e3a8c6288bc72212549c74e9091211a438a94ad29510d14aa67c18e29210a399cacb529590a24a5442792a90752359c42a8f1327a23d7c42b938d10be0d74a08918d030a44dc5ad8b2115c243bc54992e71afe2bc487b910f17b23a5c8ef8eaf1b9e371ca748dcb10922714947832d065e0c64191885d175621345308e1f24e63ad497593c12a56457c5448847242a4fbc7ba8aed2206439484990fb23ae41fca71864b0c9e55643268afb072a0e4483b8f63191e183c2738ba31ee232bc4d88bb92a46388c5e78b9f1d5a41248188bb524f22f2ca8b954717363a8c5d88bc72a4e)))) (q (q (ReplayFast.packedGroup 6 0xfac93583e31c3653ec4358e2f26d541ee4348d9f27ee483c197916b1d9e41ec8b18fa5082a21aa6eccdd910d146b63f791aca9db2144a1b884d1ebe215c6cf832f22d63bec9fb920f272a53c47a482db1d9e36148b18861201e10544358d2f29da3e92a1bcf5f10ae367c42693f7241e0cbc8b5817d286e21444248869069a0d6485f9345225e4a6442993ff295150de4268f5f10ae471c4278d9f286e2184a28884910ba417c42f93cd10d20d341ac9246a0bf0d744345247909221347af8857065e05f4a9485f910a550de4268f5f10ae471c427932d10922334905885f06ba21a2a1dcd9f2875460e6e691829c7f43bc7bb917d1ec22bc479890e51c7e43ec98d8b9b286e2ec46748bcd190e32149238ecb20be1f3c97c8e412a4243e2821ceb51ec22bc4798910315f62bb48218f7514a64ea2a2cc84f28b245826cfcd9f29ca4c84430945b106e394c69c88489ca74c84a2d8e531091367ea728d9f10a223344244d9fa6422184944885f1e9221a41ae9394a9cb21a4990886129ca21446cf8f4925124fb49ca4d9fa9ca367c4238d5727ea21326abc85110d24c84430945b106e355c42b817d065e523442e93e1273d367e6cf884f25da4eb442a886929ca2144990886128b620dc6ab8857276205f46fb90b51dc14ec69d8884ca9cb1824424546f90be3f0c15d946e9eaf158ca21886e9b3f355c42b91c727ea2132a2dd45b109e355c42b886b1b3e214c0f98f569b3f516c4278d5710ae471c2ff884c9a27214442780eb2036344c8d0545ba8b6367ca7288489b3f3d2499088612512217c434835d2729516ea2d88510c122122a2dc81910d6516c3078848a8b721a4990884d28b6367c78f914910ba0cbca4651499aae2134a2d8d9f1e3e42d442a93d1273e211c9458848a8b721a41d4938322c621a46ab885707524c84430817d1d9e0cbc20a841707c2516c1d14d9f909a21a46ab885726420cbc0be90b5291a215442e93d11b3e385c424928b108d4b4672e93aca24750ac42a938720fa3e3e7c791a8a6434c844278f5f10ae471c426860f10914c8642488192642183c4265277a7a249da990d32110a221a47af8857075242fc0be832f1d9e403c891885527a24b44942914927c2204c97e93d1290e3d7c42b83a91fbe40ec78d87e52262413442f90cf29614a169e8920f28365304386928524ed448e7af885702fa3ebc85b8ee0a5a321a499088511ebe215c85f94871d9e403c0be83a90c1e1804a0b881310a621548ab8fdf1e364b4486794b110be0d749ca52d1a25e41349689122a6432124990923529c94c867af8856a7bb3d7c96090e927b94b364338835259946ae7af91ab2642214ca789241109946ae90782db235621244268dd110a23d7c42b90a51df23ce41f183e51f56219ca4d829f052e0a6c76d885d2866211c9768f8b1ae21504a8293b522a6375c429958103e64acaa19c85128264d04a198f5a9f5746ac7d5884c9e730b6c79c90a5a35621346e8885107523eac43351aba41e46ac852940710a6561c8a4d1ab10ae21249f4929921d2366e0be88671b364522ac3d1ab214a501c4298849075218044334e7f86de39fcac350a59092214485285f910a542968d59406a87750ec4334ee190a605f47af916d10920ea485f8ee122b642947a48feb265a4f449ca8fa910aa0d740e9885f275e4a247c880f710c23e6c42e92b91b353b861d48853065e05f442490bf1dc2430c42e92df108e17f49cf52df865e212485f83a902fa214c8e38f5f22da403c43592df1dc24bb4229947308ae3e4492c885527a24eb4919922729a636f481d8f1b22c236e46e15259865e212485f83a902fa214c8e38f5f22da403c43592df1dc251cc07380f91f22115c229845d25da430c42e912f24b24cb478893351b4e407292cc17d1ebe45b4807925929a640ec7358dad235e3b4ca854dad9e3636b46c88dbc9e2305f41d4832f20563c441ae834d10be4d141f0922122d60a7c9b994bb1cf93c46435817d1ebe45b4807832f270e40ec7358f1129f60e8c137930ea66b05f47af90b710a60ea4424832f266a211ca3992811a0a03e4a3e905529be3762770c8492532206c9e9533582fa3d7c85b885322da0ea407b901b266a074c8b194df23ce3b8292cd3e92b2d42964249469214a466485f8868a14b4f9442f8f4910d20d749ca4ed3a35e1fb48b0515d919a45729d0c3a91f2d3fb67f693a110ad3fb64248f0910c23fb4769886906be3db443488cd10a2353485281d5201e3d7c7c588470202399c9e8929522ae50844358e3520a20ae480a8fe924b216747a34ed390d21804429860f1da63c24430884d24fa217476080ef27a2521caad835f1a5a48d47f68d4d202a076c7f48f5f289645a40648d03269a455c40a8f6722a63fec1ce8399204e35cc9628111030a55e4839885f236e452c7f78d43002e47828dbc157009e46dc67b8cdf238a4cdc8f78080aaf355e46734ffb9dfa09a489d885f1bce339a7b3c84d225e3d6422f8f671aa235ec423902702d6098c01e8ffa9d831824428534d902e512e43488490c1e512c4288f0910c24d3442493d1109a03bc760913723aa521c80a8ed31e1221847f6910b22d23b04424944b10a22134077913723aa39349e8948728560ecc1d8860110a6455c4358d4d03de4a54a0b934d24522174a0d80c91a06) (q (ReplayFast.packedGroup 6 0x565c8cc8e5d27ca186ca658e1710ba509c9588861256a462c7d2886b1ef207cc1b78eb2a5630d34a4392b0a80b2124a0285f910a550167a494ed10d2544487783a7074a32f44268f5f10ae471c427832f02fa5054a898fe9138a21245498d9f195e2d6c53192712a5237dc79e811122fa50141a6885516423abc9398f6115124c6c2fc8a5315e23dd457d8a6b1e6243dc576927921ca443c7b1951721263dc487d9523264e2e848e7911d17a256744308c4b25124c0c42f8bd9290254f497590311dfa099c7118bcb10ba5514aa3871121e239a48089115211639145e3952721ea31448e58c8f070e50e47bc81f3296a3acc4138eeca87321aca1c8e9cab3b3d7c5ad8857109a05f44348df71642471c427932d29da473442488550bf22beca888a9314c649c48be8f6115e23cc48729093074a0cbca0a9529280a2a247ba8aed1ec63dc4a919327074e271479e8eaf14a629ac93c9517239e2f445d090ef21ee443c87d931b2a260444939834d1c7a56747a48cbd1b3e32bc95893e525124d8c626953d2236388caa290f1202244548458e4525c62f347658def201640e474e94dd10ba2eac8718c8f23ba46b475b8e41283a3bbc95e946c9bdf3d7c5ad8857109a05f44348df71642471c427932d29da473442483a910aa17e457d95111526298c938917d1ec22bc479890e521260e9419794152a5250145448f7515da3d8c7b89523264e0e9c4e28f3d1d5e294c53592792a2e473c5e8931b1e920d3495893632a7a388caa290f1202244548458e45179a3b2c5d09289189a446c87790f7221e43ec97193e52a2604449398e3d2b3a37bc65e88cd1b3e339c7de8dcd0c3618748a894cb1e6e3bbc70b8ed510ba2eac72090050d023adca77951905c63aa2acecf491fd25672a40d48107454ac642f826929023b5aa0ad4ed282a21441d48868a82b2124423884d1ebe215c8e3884f29da47340be932d10d20ea4a05941510a637dc42a861b27f53f267e492b0a9fb35fc57891df1d5e3ad45448f7515da440c872909314a629ac542951f15d244147b8952325aa43bc87b910f21f6312c5ec94fd2562323aa76cf5f10ae213443494ed10a23b3c80794f11b3e4fdc8e3884f065e05f4424939f10c246ac6cd943705b64f4c42a93952ab63f7c42993d1069a4edc90d539f909221a44268f5f29da2144a7888571d9e367c9fb920f065e3cb48b5817d05ce4e7c42e90c31f4e4f4c429943b27fe51dc43580e721b23514a6f93a110bd4e7e434884d1ebe215c42490bf29da21447678d9f27ee483c197916b02fa4e7c4238d61247206fc42993d3225e4d14770834d2b213b864268f5f10ae21a4a768851065e53c44248d9f1d9e45ac0be90bf27ee483c9cf88471ac248e40df885327a644bc1738d031e5a471c427886b1dc23a2c41c83d11cfa47cc1388ee4a4733d7c42b886929da21446cf884d27ee0cbc0be8fad232a08d407390d929be48e48b154ed909a3d7c42b91c7109e4cb44348849217e53b4430920b10be0d749aa8847222e4ce29aac869109a3d7c42b91c7109e4cb442490bf29da2184905885f06ba2f6462589c5065e05f4a899355248e3544a028dd925d649cc7c2885d175a4e7c83c4f859ebe215c434884d238e213c9968849217e53b4430920b10be0d749aa92471bb221546a8927325d65014197817d2a262f6462589c51b3e4fdc9078f2d22d63e9c9d085f920f2214c5d5943b037e3e14133886b22e620e489e8d751ffa392a9d0cd5110d24e8478a8d48a0f33d7c5ad884d10ae471c5498d7f21c22c8453188552636477c7578eb515123dd457990f7221e32f46cf832f22d6213c6578adf0bf22bb44298afb22063d8c938943b038a43947b88a5310d63a744d790932a4629ac96a90e31c4643ec99392792a8a2f3ca8b90f120f240c45d09322a9db21a44268f5f10ae212485f91c7109e4cb4a768d9f27ee483c197916b02fa514491a948710ba407c42a85f910a64ffc9e69513037e04448b994df05c63aa41d18d751ef64f9435f87bd1ae649ac8d694eb1a963d649d253cd909e4cb442393cd25da1534a0593fb10be522430b91310fda46ba80fc84d1ebe215c6cf945110ba471c427932d10d2212485f948727ee483c0be8df7203e42ac42992471f8950de42b817d10920cbc6cf8d9b216e4f4c4294d75909a3d7c42b817d065e0e8c42f9355204635d492354ed909a3d7c42b91c7109e53b499694371b3e0cbc8b58efb27ee05f4434907b28a246ac424885d10d623342f685e50bf2214c6fb88551baa45cc9e181bf1f5a544c8978847279a4bb442f8e07207a3b5c13493b9058219a43e58f7b1fd24d5c84c919a9bab3d7c42b884d02fa21a46cf907b109253b42fc88531bee21542f688cd28a221749fb91c7109e46ac9969437241e0cbc17182db07320e8c7bd8fe91ae637544239071248e3d649aa915310be55e43f792c09bab212442792ed1ae24fec22f94591baa429c30a8ddca8c73a2ca3191fca6af3bec7f484151a5e4d5c785886aa0f72184a76884d1ebe215c8e3884f265a2124466920b10be41ec7cb52b590be0cbc77e92b5074621746ba8211234541ee4268f5f10ae471c42794ed265a218442488cd2416217ca1b832f02fa41ec77e94d71d761fcc1d193471ae653ea83dc84d1ebe50dc83d54fb908e4d549234d499a92) (ReplayFast.packedGroup 6 0x5f473b8853252a21a48b690b7280e403c42a886b106e39847a4930325123964aad885f06ba3bd47a190e70766531c9618dcd10921c4ca108de32a223cbc82b925320e63d640d29575289154464268f5f10ae05f473b8853238e219c43490b710aa3984981940710d620dc8b6900f252a4a2442f835d21ce4b0c6e68de316b62c8457d8a6324e245f498d91df1d5e294c5358a8b1d863bd4a888aed1ec63dc4a91957d138a388caa2908f15d244648899517239e2124a1087132a122bcc79890e521264c9c1d98f491e862f6465e90e121ee443c87d92d529e232b478493d125ce4ab454990b11b4a211c8a98e51242244bc7ac92191d722eac8c992eb07260ba47229317189644226f1c0ef01ee213c95688469cc321347af885710d239846f1884f01de3dfc72e90751e19378e73091c710ce213473b88531ebe215c434940710d605f485b885527a2378c42380f7242221743879075275a456c9058e5d27c6347442f9589109221347af885702fa39dc42991c710ce21a485b885527a241d4905885f01ee484442e870f195a501c74e886b197a438c7848a9325ce298c938931b23be3abc5298a6b164253c457d8b5b0c122b8493c951729b23fbc7648d6902220ec4a7e8e1e9fdf01e442f9075238e219c42680f71ebe215c0be921110ba1c3c73b885310d2501c4358837232a3da4192912f002e454c7f791a3204a0aec7ca926f030a5122a6ccae110be471c433870f195a213473b88531ebe215c43494071d3a32f4871817d216e215498d886b164245b4a78927116b6298ca6c9083258a06cc1d891951f020c6ca7ed4fd05c24e2c80a5075909a471c4338e7710a63d7c42b8869280e21ac41b817d22da4a5483a92cb1091378e6b888489cc3213473b88531ebe215c8e3886710d205f485b88551cc2213c9e88de301ee211c6b888489bc7471c656884d1cee214c7af885710ce21a4a038e9d02fa42dc42a8e61197a438c5ad8afb1bc6213c53192712636477c7578a5314d62a4c93c951725ce4f442f791cd10d62c848b6901b1eb63b240c295631cce4654424885d275a482c18d83250e2637a477994fd10bd3986077835f1cc23fb49f84e59a512396442f4e77a38e39dc42451c7909221348e390bf10d1471e434884d1ebe215c8e38a93109e4ed49738d7f14c64c6c8ef8eaf1d6a2a247ba8af321c24f4476793431d3a21aca0289c5109253b48e68d9f195e0cbc0be8b5b075254441d2913110a25154576923d10a62bec8818f6324e237dc88090fd14a62c84887909314d63dc487d92792a46545c9938ba1239e2f449fd88471ce254a495892eb27ca3ef49058ce71796347465e8c4d1b8a546c6dd8ecb29d2438c711954521e2404488a908b1c8a4b8c72091dd1d6e2eac70b8f912b2e532a9fdc851109e4f4497693fb28161534acbc61728b14ac642493b529da0ea4a2a8853074a21347af8857238e213c9e89405065e05f49589528a76b2154a76884d1ebe215c0be886910920ea46fb88510bf2214a767c84929da21347af885702fa21a41d488511d9e21546fb85f910a53b3e4268f5f1d9e53b442b91c7109e4d0c435885f10d254445498a63138a0ea4428932d109242fc9f293b52b2e4d8cabe8ea71d5e3ad47b08af1074e501488d920b189a367c6578e9d02fa32f487190ef17ae0cbc5ad931b25ce515493b8e231512214c57d8ead1eea49c46fb8f3114d62bb4aa28b212202439493c8f6321e2443c84995171ee2404487d9523222a4c9c5d091cf21162f4472292e320622f34aa38ea318a23a9462790912a4e2f1c7748bc326321a8c0df8fad2a2646548978e5ea6872124a76934310a621a41d49454a68721347af9406a80b2124a76884d1ebe215c8e3884f065e05f4430886907520e9485f8851265a482c42f85f906ba214c6fb8855280a21749a18f9303e639fa7c9c84d1ebe215c0be91c7109e53b44308869109242fc1d48851265a482c42f835d280a21747c985f910a64a541d3886b10723cf44d789b1271255f427584d105764c0c85e8fb69e7b367c6578e9d1ebe215c42691c7109e21840be94ed10d221241d48851217e17e44298df710aa21ac65e90e3265a482c42f835d280a21747c9923d25aa2f645ad8b2115f654445498a6324e245f47b08af11e62439484992e715123dd45768f631ee2548c99383a7138a3cf47578a5314d649e4a8b91cf17a240c45d09343175a4c6c1d28c4b065e388c97d954523ba43c4808911521163914a1c8bcd17824bac75b9529243639049848b931d36342c90e54059ebe2d6ca768857109a471c42791cd280a2184434951121de21241d48851217e17e457d817d10a637dc5908f77221e2a4c531927122fa3d845788f3121ca424c87d885525ce2a247ba8aed074e271479e8eaf14a629ac93c951726364cb49058bd910be0e946258d9f195e0cbc3888fa7282a21ac74e92d51f4a4c0c65e953d21c6388c9ce95452a3e43c487990111ee24454a91908b264e2e848e78e4525c62f445e690312a8e3a8c6288ea5189e4244a938bc725d654a490d88471f224bb49568ff929e644b47db8dfd2ad150567af884d29da21a442483a928aa501c4295405a9da501442883a910d150167af8857109a05f443491c7109e53b48e688491fd250142fc88531bee0e9419794152a5221541a688cd265a))) (q (q (ReplayFast.packedGroup 6 0x21549e888491ae23d2443491ab22da459420c8f42a6cb2134a0680ef01f203dc0738f911ebe215c73b8861238e219c0be936510d63ebc7a888551092213c42392ed02fa3e2c7cd885d066609bc9ee839aa6cb21347af8857238e219c0be9365282e21529b2cf5f10ae39dc430884d02fa5034077884f01ee211c4248f8b22da403c7c892ed1f3621741999365197a271407c80e724e62a4c8e394b315c243bc6268cad10ce2d6c531931b27a24b9cacc952b275a339c97091df235e43a46bf8d1d26c6546c4008eaf0c3e214c57d8af129d2388c75a8b2124e2455c87b8f311d5a55145448e9d221e4394535908f21e23dd4871909324f22bbc879901121f6545c7b891152a46422c9938ba125c633a46478835264950367af8857238e39dc43094b315c243bc626884d195a219c0be8b5b14c65034799886922da21244e2927f10a62bec93890b722ae45f442a8b2110d63a7498d8fed27a24b9ca0d8f7723be2a4ca868a89221e3abc5788f7514a63cc45768a6b21ca3d8c93c90931ee2545c87d9523264e2e8476483b12726044408c81bd24e6537c4d78e232a8a43c480891152116405c9f294b1275a37346e28cbd21ce53a48718f1d25c633a441a8c8ea02f49fc429884d27260464434811129be3ccca068e7710c23d7c42b817d216e21549e894871092217c134901724323d0a80bc84d1ebe215c0be91c710ce39dc430940d10d249fc42990b710aa455c4358f3327a2521c76491cd07624e4c80b81190222537c42f8ed706662174134884928363d0c71e90271af24b348118dc128053b5e76b8d7320294e4e799940d1cee2184434884d1ebe215c0be927f10a642dc42a93d1290e471c433884928364e4c8ca8f69207e44bc8a9957910be3d0c7af8b5b109a215c0be8e7710c249fc42990b716422bec8e394b315c2298c938917d281a2154973950d15e23cc4872909310ce3fb45498a891eea2bb47b18f712a464c9c98d91df1d5e294c53592792a2e473c5e888691092465481f8f3328363da48979153272655e45ec903110be0d747fd831b10ba3b241d883b3239a43bc7bb910f21f644745d093d1290e455c43589c5189a32b47f48cbd24a64a1c4d78fb52892388c41a9545191e43c47349011222a422c7228bcd2a8e43ac6a18e8f07fa47a47468d371a7543ae7228bd9189a21845e09023280643ac423855326554a1e044928724dd494e7f48869281a39dc430884d1ebe215c0be884924fe214c85b8855232a40fc8e388671e66506c7b4912f22a64e4cabc885f06ba3fec42e8ec9076247349e8948722ae45b480794b3226e06940c2918f24a6409c2c3858b1af2490c811956e9d933ccca068e7710c221a44268f5f10ae05f493f8853216e21549e89487238e52cc80d8ec9030a465418d94df1e7549fe42491c70c02219aa0dd41b24fe4a12734ce6929b93cce434884d1ebe215c0be8849238e219c799886b22ae3db2799c84d1cce3d7c42b91c71cee2184a598f5b07620ecca06817d10923ccc42a93d11d0244dc8b6900f10ce538ca108f6d1c6a061c9298e1b069a0faca5b4f339092471c7998866a81b21347af885702fa503442a90b710a621248e3860110cd50364348f5f10ae213c4268e77238e219ca069063277a501c435956702fa53041af8f7f1cba3c348738f4916b652cc5708a9514c64c6c8ef8eaf1d6a3d8457889c51092546c7118ead14d62a2c7618aed220642dc59090e5212649c494b951f15d244147b89523264e43a457d91192226545c8e78bd11d3a4ae46e294e9189a32b465e8e75202a556c8718f1d1e5e20d440a925320e652ac7ac8c8f002a21745d59153108e36ec6f38e3f0cd64602ab3c84d1ebe215c42791c710ce39dc4309063277a38d4a59817d1cce21a41af956720a2494c15c958ca77b43a442950639092471c43390630c02214a831d2b91ebe215c427884d1092471c433817d252a508470e870d10d23dfc72e8f0d1e924d8c831955b10be3cbc9de94ab108e2174a8292b9252a38744278f5f10ae213473b8861109250848e388691efe39747868dd302fa3d249b1885f04d20d7c8319219277a3c0454a8a632ab63cbc7c0953b24e24c6c8258d151d363954aa290f1202252cc57091df1d5e294c5358a852a3e2ba40a28e31295621748738b5b21de3ad47b08af1216e2c8487b910f15163b0c576910321ca424c87d940d201e2bec7b18f712a4644648899517222a422c82b902b244e3f646c0918f1d224d9c7495057a52a38744278f5f10ae213473b88492842471c433940710d621a47bf8e5d1e1a4d8c5ec9327239e2f448188ba1209605f47a4955b20c63cbc7c081451a2a38c482b903f2956217c9de8cad1d3a32f4871835f21ce374c3868e33216e503480794b3189a354c8a98f012302360489c8dbf23523a4c2ef85e123fe480c9038e911b2636546c7958528ce2f0c91e9249285d354e7af8857109e21340be912f1eb2354c7978e5d1e1a418c43452b99ebe215c426817d1a3a4ae442990b7209d4ae68e392b910cd413e7af8857109e39dc43088492972413c7f48fbb10d2217c1af9135295a3c32827c84f209e0d7c434504f9ebe215c427884d109252e4a06900f238e219c0be904f22de39747868f4910d2556c80a8f2f29563e047ac885d028a1c64a7f4e77909a471c4338f5f10ae) (ReplayFast.packedGroup 6 0x518c70f92951af610449f382c11c5e498c4304d85a9ba213c8918da910a23abc810884710d636148b6900f27064f5c9d68e5d2446513495291751cde217c426845d27aa454c4298dc9058221846a28fa510ba4da4477939124da398c3a391250fb6361c8a74dc9a9ba3cea9ebd4dd1e923cea6d4c60722c93abe7248eaf22c94e0e9c1884f1b52448c9eb88611b922174388901510d6351475791649a8b351442f8861109e3924acd93ad1f4a39743639368a02b3c7c9c18da922da213c89193d71b92217480a88610e22403ca6e91ab1ebe214ca2a8f8f0ba221448109505108d3e3e7c7918ea02b213ca6e8d849b934e0c4278da922463c7ca6e8dc91b0b36149c390151c923d2442893ad1aba488c99991989b934f5c9c1884f1b52448c78f94dd1b9221ac7db8861109e54b4998839910be3bf49448fa5275a1c2438091351b9e21426e4cda91e3e45b4a6e91ab10a651549c8841522c5515672494549f6f3c7c43587f310c220e4427912322da403ca6e8fb71b92460cacd93ad2286557c72e920f10a245bc85d8d1327e6458c08190b2a3073924a2a885110a635746fb9182a7af4e0c4278da927ae448e46690c11c9221429ebcf1f1b524e0c42794dd27ae392491a9021108e51ee79d947b1e92448a9ebd3d710a140567f490149b53183c8b25123a6fa4eb2810d16d201e213c810810103b2448a9c1d383224245929c1d3831c92183c8b25383a7a23c7ca6e938322da403c6d49165224238a47d794cf231e44dc9f594871e753ebe7d78f491e753ebe430916522423c7c8b6900f27a239cc6b888471f5e21ac8b181db234a3c4c9318fa51dfa0e64a1e9189204e03b46ed91229f5f45b48078faf22ae463c429956d11065312714d4dd270d36a678f916d201e4f44a6e85c7109a46c46d494551c524e1c8c74e29a7a255b4a628f9101de220c7144da98b8e21349f491b11e3e4e0c8b6900f27a2537442991ab10d64e1c6d4954f290e3ceaaa7c85310c23edc7e4954f0fc22174916906aa7074e0c307884ca99f4cb40ed94cea70715ec8b254dda9ba4592a8bc85527a2160c326918ea9bb53743038850a9bb5374a8b938306be213c54993d10bfa214c57d909506ba4f8c1a68359216a217c9a48f3529aa4fac68494df0c1e4ffa79ad31b23be3cd4673951b14a63c7c8ab8e9d16424f449d6920b29a621846268cbd2852438c4e28e23209249e473b860f25ce35fc98d91df1e6a395c5448f7515e63cc4ab5942915da3d8ca929327239e2f4491a8dcd1b8a53a4a8d8f1f22ae21ac6a6900f0b8e323c46a93ff1c3e061480d80ed1c16541c7ce8a611e322eb476a8e3ea12b4f8c1af94dd109e4f449c185fd10a6545c9a490950b163e4429f8eeb203638ec0c294dea59b4b349c854dda16a2152a8bd1652242183c72450b586ba0d7c42f884f265b46c4426932d10a617f442451c790c21c446a25135a26a471a737ce6f238d3d7e7af90b49bef37dc8e35235a46a471a705ce0b238d3ebe7af8faea0bb41748e350b79ebe42da8abcf5f22ad39de73b9516aabb39dcaae4d9f9b3e53729b4d369238d403e80791c6a1c7367c8714e999d32471a951cf5f216d39b673691c69eff3dfc8e3544f82f2471aa32c0c3238d46fe0f491c6a35707cc8e3516d9ebe45b28b4cf5f22d142160b991c6a2cf3d7c8b3530f82fa471a996cf5f23624cb442890b71e3e4c3c72490131f0642140ad88471cce46ac4358f91109a3e7442e91bf2a5a51928dfd1c727ca211c424845d22b246fca278f9d10ba4e44769929510c24a249519087275a4a7c6c6952d26be38748cf8f871f4a54bc8a9905d0d4a134ca504f9d9f3a211a8d5d1ab29924d947cc886127064aec42e530fa36221343078848a65b46c4426932d27ca4c3c430928922ba2122987d1c7246a448442451aba356419a8d8d1c702fa37dc42988490bfa4592a50d4a123613ede43088391f6e4c3c69a92629a1f39248904fe1a4ee432a6e9cf5f1a562144724916705b645ac8e693d510a545ae7af885122da459c6778f1f241e4e448b5885d207e04cc4248d0108ce374c7be8fe11a1e358ca128e1e9ba74a6497b92f4a59b0f044334ed38786219a93bc3b910cd505e14e8866a8370a5c43350098652219a8e6c3bb10cd3d0e18c8866a45b0cdc433543d865e219a8c4c32310cd4bbe9778850a7ff4ffc4334d2d9a5a21a27e4cfc910c13abe3038850aa0b54144244e2788ca389a9ebd3d722c93a3e7f48e8ea21f181c42851e3a3c61432880ce772202443a8efd1df1d5d55ae73b956aaa4b39dca924fc99f9220e48c44ddb8c0e21326efcddf1bb650f2a29cd9f28a63a726f3c85d1b8a379c91686bb2275547673b951caacb0424ab254598fd6450a936d39126ca49b2aafd55f1b9d367e6568d9f195d38a67149458a853471c570923515bd50363038848a6cb219c1dd93909cef3d7c5ad51c79ebe215aabfd2952afe21228b2d16510a2471c43386091091459643491651cee21849b2885f109a5034077884f01ee211c97680f901ce3e447af91c710923e2c42b817d22da403c424835d058221ac134886728523d0c8e68fe9204e20d4804941b282e2152a0dc84f10ce4f44a0d93ad24ee3b4c9668dd30b0e3c647f9879322ed459673b886126ca217c134884d281a03dc42380ef109e3d7c42b817d1f5e)) (q (ReplayFast.packedGroup 6 0x4df28bace732416213c430959b21824eb472e94dd22ea44d471b5175a416213c7398e47108e45d476c944f22d945d6739920b109e2184acd90c1275a45d442f94dd058a3cea76cce732416213c7238847213a2134a6e8e1b1db233e480d81031a8a21742fe8861109e566c86093ad1cba344c42992cd1c3e052ca2790ba9a8b482c4278e73218221843888d452a0a21ac4299067235647347ed4ed99ce6427476c818710a617f44264e478202391a905d09d109a39cca6e920b1cba4bb49f2884710be4bfc77a8de91c6e448430393ef27220844a96937904ce3c9c79683a123464d046b29374a7df427442688611ce6537490593e510be3bd47ad86070b32164c2c585830b0e37a4976884727de4f4442e871108ce44a46d9914f10a64a547c1957f22b648cc30e86151bce38748a98d891b0e199ca498e10a827504c70c8e1a9bcf4a5442e87111bce454aabfd20b25da211c739909d109a53749f2885f1dea3d6c303858b0b2636cc4298f83164239746f48e372afe4a542c392ff191e2f649738ee32635448684e912110994bfe739920b1cba4f94a6e885f1dea37a471b909d109a171c97688471eb6161c2c5859925fe443c3038f732842386ca098cff1db1508684e884d1eb6218473994dd24164f9442f8ef52842456c30e86152466171c2cc85870b164bfc8a793ef242a4f4477d9391219621748f386c71a56214a77dcefb24ee3b4c4358d2f2082214aa10d09d109a3d6c2c3858b25fe482c2cc8e731cba4f94a6e885f1dea37a471b85c725da399c46693eb10a23dcc67f8e1b1c6a508494a85fd10a538de43094dd10be3bd471b92631f8533fe423818719fe214c7ae92f510ba359c8a04f73a9ba0b1479d520b90c24274426920b27a23dcca5c92631ce65374944885f1dea39ac2e393510fd25162944c861213a213490588cd10a23d6c2c585830b0e3e2c4238e7329aa03b4733956527d64f447b994211c6a52e493194dd251234347138f871f62471c42e952d1d56467c4299417030e4ffc70d8e1f07d6458a8e3d129238e524443593652622214a735c861213a213490588cd10a23d6c2c585871f16211c73994d501da399cab293d11ee652e4931942129ba3bd48af86150c3a39ac42e8467225255f46ef93beaafb53747398861213a213490588cd10a23e2c4238e672aca53540768f5b27a23bd48af86150c3a39ac42e861f1642323c2c585830b0e3dcca108e3520a655f4a5c926325ce2f6486e931a9cd74e44a9682671df60e847a88e6b1a5d4c6e98d91df213a298475a950d119a2b8457890e1109a39cc42890c11526410c880956b21f653747c588471cce5594a6a80ed24e62a247ba8aed25ee4fac82994b929d2312c233912925ea214c57d89c5030e4ffc7b18e2327ce387cab883e325d654746749452a1bb3c7c2e290dd10ba119c803912922763bf48139162a1bb54b486e520ba7a239cca6e920b275a3bd442f509d9ce64fa484e8861210a4f44905885f058a537479d509d90c242149e88e7329ba482c42f8ef5213a443c8b2509da9ba39cc430909d210a4f4490593ad1cba3f0c945884710be40242fc930d287a3cb27e1c85f1f8651bc1f28efd283d402684293d12516211c07b94dd1ce640249fe901b0c0e45929fec853030e214c0c293fd2506386ca1e8f2ca10b39cca6e884f21824214acd916d275a39748b790bb1cde03cc072814b10a24ff42fc88529ce74594890860f1c9134aea6e8f3b1a56483c8b18f4905ba39cc9b5886b0c0e47348d583e322d53d6e7ad916d261e181c4265009a01248ea7adcf5b1f224f449c1916d02b6458483e88511c9246cca6892ed108e220c76c9137234e34649d58d1d24663c4c07b884d27de4854a98885f201e459c9e48cef29ba3cec8b19553058a34fc4309263207e386c0c385fd10a540fe426916710a23924796903f229e340443583e324ee45ac7f04d0190c2192c7d288531da64e44865885d1a021aec7ab8f7c9eb741f48b6900f22ce33bc4288e4915c24f44a6e94d51eb6406ca158cf9138a51547f48f8f234e3c4c91992271a3a32f479d8f491a62521c69f93ad1c364f7c4308c4b27de3cb49318dd310a62bec0c28ed32722432c42e8d011a663df461e81291ac62134530927b2a2e3e947e486bb191e3d5ca27918914962a4c70f955d07c6367a93dd27b22d5374e4288e4929ba3cec69f8e1b0c9621ac1f18fe11ba64592a2ac8511c9253748b1507d90a23924a6e907d2036077c8b1507da36221344288e4927a245b49c18f9102b6458497688471f0617f4429500f90a23924a6e900f03b6458a807d00f10a239249e894dd20fa4f264288e4927a245b4a6e8f9102b64f24a2a94d11ae23e3ca308846a2db53748b6900f1d5e4f4481088511c9236a487694551ae2211c4418ed9270e44dc7c750ed90a24f44a6e81d503b63b6420888831e9235c44234da9a04221447248eaf27a245b480794dd20f940863039164a8ab3d2479d4eafa2da3abc8d588530bf245b475791ab10a65154427912329ba214481088471b52483c9ea92992a0a21348768e989b5345b48d5885328aa5374865841522c53abe427912329ba3abc6d488512042211c6c291691e1a3d2479d5169a41e4fcc865919f10a2213c8b4916d1a06537472e9175245e42ec6898e6f1aaa42b442f81031a2e) (ReplayFast.packedGroup 5 0x84910d253747398855236221348b2944510ba46fc427932d1a1e217ca06952d1fc6505c907884728624bba907d44510ba4594a9694171fc6483ca6e8e7310aa46c442691bf109e343ca06932d10be3bd47c5845d0a824bb49ea915b22a6214c6ce8fff1b56458c6ec92951f06404c82e92cd07de456481b8d071b02363470f91fb23c638e426f867928ce371474a552d9a1e4594a22885d2a5a467a687d1651ce621548d88d0f109946fea22885d22ca39cc42a91b1109a17f430391bf10a621447f1818325463924974905ca37f511442e91651ce621548d8884d0bfa181c4298851237e060c9258e492652428aa22ce7310aa46c44268607288a2184739885522ca53744288e49289e213c996947910bd513ea278e7310aa46c442690b70bfa214aa22ce7310aa46c44269165288a21447249123222217f44295123a2ca39cc42a91b1109a51144288e4929ba448c427932d10be3bd438884672532454c8ad88531b563e0c80991bf1bee060c95488471f223c7ca3492f11f3251e479d90371fea21ac7d282c50cd236046c686bb0d1a41b4437914f28863d2a891d1651ce621548d8884d0e22119c891929910a6513c6fb51659ce621548d8860f109939ce739860f22c939ce73993d1109e43047ad920b29ba51ec4239163205239b491a81011c8e344c8d0901b1a4e484ca0d8fe11af60784741935b1d1d39b673993d1109e4304a6e8f5b241651ec4238e6d109a181c42853d19ce653749e88f491e754f469e8920b1ae2214446694871ce6537479d4d71a7a235c4423920b1ce6537491a8f3b28f240a4696948710be4fa4673884d1c6a504c77b4f5b9ce63d6c9f48e5d29163d249d6548b9ce6537479d4f5b9ce6537479d8f5b109e39cc72e90c11e924eb27adce7329ba4f447ad90c129163cea7adce5d27a239cca6e8f5b22be3d2479d4f5ba9ba39cc9058e5d109a3d6c6fc8e6721363e2c42388cd10a2535407694852aca4fac82993d10c3e429c71a8f1926a24b4c7cf8d4d28ca4fcc1719046a8cb5374a328411204e0b8c86581b71ded5196a32885105720afc16f82db28260e748658f511a36518a78cc8511eb621349058e7329ba165478c9471205234b48a794132a6537e69e88e7329ba522c79d4f19909e4f4478c8df91e75521642785c7290a5662905ce7310c2482c427959b21824b4484e920b109e39cca6e8f7f289e42ec7178d0702063cb48b68f432679427684e884d22ea50344284e2f90a24274a06884ca2eb4274426940d1ce6482c42788612b3643049d694dd22ea38bc79d91631a7e391c70d8847058a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000020000010000000100020000000000001100000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000020000010000000100020000000000001100000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000020000010000000100020000000000001100000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 56, 60, 113, 128, 160, 185, 252] 0x1000000000000000020000010000000100020000000000001100000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
