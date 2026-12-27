import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe6dc6250)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x148860)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x116e2626c)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14e23c44887) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xfddf425e)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xfe1ec1f83b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12fe5827a)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x17a2744a81d) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xf25dd3b8)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x154878)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x124e42274)) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744c895) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x133836)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x13f6774ec)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1d62b45582b) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 22 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 18 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xecdd2254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14e86c)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11de34466)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19a2b446885) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0x134e6227c)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xf85e925a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x2b7)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a64d276)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b22844c895) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x110e1a268)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x14585a)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1e2304588ad) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 31 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(start h 3 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xe95cb252)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x14b8e6)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11a62d26e)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x115189) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1015fb260)) (leaf 0x19231442845)) (.fork (leaf 0x1ea1f43a835) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x13e84c)) (leaf 0x1e23a458871)) (.fork (leaf 0x1c22844e899) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf55e3258)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x15787e)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x128649276)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10de14266)) (leaf 0x1be35c69897)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x145683286)) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 42 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xefdd8256)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x151872)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12163b272)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x108609264)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1f23d45c8b5))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x140850)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e29c51827) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xfadee3da)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021c436831) (leaf 0xe21a418829))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12ce524a2)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13a26c4981b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11462126a)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2022043f871) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x15069928c)) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 18 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe7dc838e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14a864)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x118e2a26c)) (leaf 0x1c23746a89d)) (.fork (leaf 0x13222442809) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xffdf825e)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe21b42884d))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x130e5a27a)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf3de03be)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x1857032aa)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x126645274)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13225442815) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43683d) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x10c147) (leaf 0x14267d284)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1da2c4568a5) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 19 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 5 (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xee5d5254)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x14f8ee)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x11fe38270)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1a22c44888f) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1f21e43a869) (leaf 0x1c236450899))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x136e6627e)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12e82c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x2bf)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x12be50278)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x112e1e26a)) (leaf 0x1f23846c859)) (.fork (leaf 0x1021fc3e871) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14d69328a)) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1e230458831) (leaf 0xe1dbc24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(start h 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x165ec4298)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x11c63126e)) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1035ff260)) (leaf 0x1181c7)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1021f43886d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x133e6027c)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c230450899) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xf6de625a)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x158900)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12964b276)) (leaf 0x1131e9)) (.fork (leaf 0x1422644b895) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1348b8)) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x1448d8)) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1de2c45788f) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 20 2 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 34 5 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xf0dda3b2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17aeee2a4)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12363f272)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225449885) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x109e0c264)) (leaf 0x1ae35469853)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13b66f280)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15a2ac5182b) (leaf 0xdb5af35c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12de544a6)) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x115623444)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021e438841) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x153ea028e)) (leaf 0x2023fc708c1)) (.fork (leaf 0x1762dc59833) (leaf 0xe55c3250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 57 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 39 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xe75c738c)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x157ea8290)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x117e2826c)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444887) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xfedf625e)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1e43a855) (leaf 0xe21a428849))) (.fork (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x13065927a)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xf35df258)) (leaf 0x1822f45d83d)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x15587a)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x125643274)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x16a2644a885) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10c611266)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x2023e4788e9))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1428d4)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1d62ec5582b) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 22 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 30 [14, 62, 94] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 19 2 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xed5d3254)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xd219424829) (leaf 0x16ced229c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11ee36270)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x105603404)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc3a839) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x13f84e)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xf8dea3d2)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (.fork (leaf 0x108a0f) (leaf 0x2bb)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13c848)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x111e1c268)) (leaf 0x1c236464859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x14c69128a)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1e22c456891) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 20 6 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(start h 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 44 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14c868)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x11b62f26e)) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1025fd260)) (leaf 0x19a31442845)) (.fork (leaf 0xfe1e43b857) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13365f27c)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1c23045089d) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12d82a)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x18c7112ae)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x128e4a276)) (leaf 0x1f23a464869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x10e615266)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x146685286)) (leaf 0x1141fb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xf05d93b0)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x152874)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12263d272)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x108e0a412)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1822fc5e8bb))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x13a66d280)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xfbdf025c)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1021c434831) (leaf 0xe21b41882d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12d6534a4)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x114e2226a)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021f438841) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x14785e)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16e2d459833) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1298a2)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15eeb6294)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1378be)) (leaf 0x1c23746689d)) (.fork (leaf 0x3103205409011221842008) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x130830)) (leaf 0x19a32462885)) (.fork (leaf 0xfa1d432835) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x13165b27a)) (leaf 0x1e23b458871)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0xf4de2258)) (leaf 0x17a2ec4e83d)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x1568fc)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13b846)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a25442815) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x10d613266)) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x143856)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12b826)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1508f0)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x139842)) (leaf 0x116a2b)) (.fork (leaf 0x1a626c4a893) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x107607262)) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1822f45089d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x137e6827e)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0xfa5ed25c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1e21c43786d) (leaf 0x720dc14827))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12c6514a0)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x11361f43c)) (leaf 0x1f236464899)) (.fork (leaf 0x1021fc3c871) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1131b1) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 32 0 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14d8ea)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11d633270)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x19a27446885) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x131832)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x13466127c)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c629c528a3) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xf75e73cc)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x2b3)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x129e4c276)) (leaf 0x1181e9)) (.fork (leaf 0x1b22644b895) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x10fe18268)) (leaf 0x1b235464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0x14968b288)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1e2304588af) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 20 3 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(start h 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 34 6 (by decide))⟩,(bitC h 51 1 5 (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xf15db3b4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1538f6)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a8c4)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a2644a885) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x10ae0e264)) (leaf 0x1b635c69853)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x13e6754e8)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45582b) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x12f82e)) (leaf 0x118a2f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf21dc1c837))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13d8ca)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1422744d88d) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1368bc)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3105209411821441004) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1546a128e)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1111b3) (leaf 0xe5dc4386))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 18 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 40 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 22 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe75c7250)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1576a7290)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11762726c)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18e23c44887) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xfe5f525e)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xfa1e43a865) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x12fe584ae)) (leaf 0x114a27)) (.fork (leaf 0x1ba2744a81d) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x12c8a8)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x181efc2a8)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x124e42482)) (leaf 0x1d638c51863)) (.fork (leaf 0x13a2644a815) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x10be10266)) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1d43685d) (leaf 0x2023fc708df))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x142854)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1762ac5182b) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 22 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 62, 94] (by decide)),(prev h 36 4 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xecdd23a2)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14e8ec)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11e635270)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2344280d) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x108177) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x134e624c2)) (leaf 0x1f23d45a875)) (.fork (leaf 0x1c62cc558a3) (leaf 0xd85a9350))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xf8dea25a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x2b9)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12a64d498)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1422644a819) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x11161b268)) (leaf 0x1c236464899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x1458da)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1822c456831) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 17 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(start h 4 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1626bd296)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11ae2e26e)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x117189) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x101dfc260)) (leaf 0x1aa33462885)) (.fork (leaf 0xfe1e43b867) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e8cc)) (leaf 0x1e234458871)) (.fork (leaf 0x1422744c821) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xf5de4258)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1578fe)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x128649490)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x16e2644b887) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10de14426)) (leaf 0x1ee35c69897)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x145e84286)) (leaf 0x1121fb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 42 6 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xf05d9256)) (leaf 0x1f22e44c839)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1776e72a2)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x121e3c272)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1a626c4b893) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x108e0a264)) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1f23dc5c8b7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1408d0)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xfb5ef25c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1e22043886d) (leaf 0xf21a41c829))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x12d653278)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x114621440)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43c871) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x150e9a28c)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e2d459893) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 56 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x129822)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x14a8e4)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13783e)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x19226444809) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1005f925e)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1d432855) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x130e5a4b2)) (leaf 0x1e23b474871)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0xf45e1258)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x15687c)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x126e46274)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x10ce12422)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x142e7e284)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x17a2c45682d) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xeedd63aa)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x1706d929e)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x11fe3846e)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1a625c4a893) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x106e06262)) (leaf 0x1be3446788f)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1f23645c899))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x13766727e)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15a29442825) (leaf 0xd95ab354))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12e8ac)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x63e)) (leaf 0x720d414825))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12c651278)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x11361f26a)) (leaf 0x1c23644c859)) (.fork (leaf 0x1021fc3e841) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(finish h)⟩,(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14d86a)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x138840)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a27446885) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x103e00260)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1021fc3886f))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x133e604be)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1822844c821) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xf75e725a)) (leaf 0x1822f45683d)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x18ff182b0)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x12964b494)) (leaf 0x1161e9)) (.fork (leaf 0x13225c4a889) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x10f617268)) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3783f) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x148e8a288)) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1822c4578ad) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 34 5 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x153876)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13a844)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x16a2644a893) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10a60d264)) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021f43d86d) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x13be704de)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13d84a)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744d895) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13683c)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12621441803) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x153ea053e)) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe7dc8250)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x15b6af55c)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11862926c)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x19226444885) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xff5f725e)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xfa1e43a835) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1306594b0)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x1558fa)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x125e44274)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a885) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x10c611420)) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x141e7c284)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1da2c4568ab) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xeddd4254)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x14f86e)) (leaf 0x70060))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11f637270)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x105e04262)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1f22043c877) (leaf 0x1722dc4c897))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x13f8ce)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xd8daa352))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xf95eb3d4)) (leaf 0x1141bd)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x2bd)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13c8c8)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1358ba)) (leaf 0x1f23846c899)) (.fork (leaf 0x1021fc3e879) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xbe1742d853) (leaf 0x14ce9228a)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1e230458891) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 47 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 20 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(start h 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 44 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14c8e8)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x11be3026e)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x102dfe260)) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xfe1e43b837) (leaf 0x1021e438869))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13365f4bc)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1822844e821) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12d8aa)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x158880)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x128e4a492)) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x16e2644b817) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x10e615428)) (leaf 0x1c23646b899)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x144858)) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x17e2c45788f) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 23 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 34 4 (by decide))⟩,(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xf0dda256)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1528f4)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x122e3e272)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x13a2644a893) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10960b264)) (leaf 0x1c234464851)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13ae6e280)) (leaf 0x112a23)) (.fork (leaf 0x15a2ac5188b) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xfc5f125c)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xfa1b41e82d))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12de54278)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11562326a)) (leaf 0x1be36c6989b)) (.fork (leaf 0x2022043e871) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1478de)) (leaf 0x2023fc788e1)) (.fork (leaf 0x1762dc598a3) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0xe8dca252)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14b866)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x119e2c26e)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x113189) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1308b0)) (leaf 0x19a32462845)) (.fork (leaf 0xfa1d42a835) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13165b4b4)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1822844e899) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0xf4de23c2)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x188f0a2ac)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x13b8c6)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e2644b893) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x10d613424)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1438d6)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(inc h 16 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 30 2 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(prev h 19 5 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12b8a6)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x173ee02a0)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x120e3a272)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1a625449883) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1328b4)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1822f4588ad))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x13866927e)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1171a5) (leaf 0xd9dac356))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xfadee25c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1021c436851) (leaf 0x820e418829))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12ce52278)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1762744d893) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x113e2026a)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021fc38841) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14fe9828c)) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1171b1) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 32 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xec5d1254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1696cb29a)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11de34270)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13a2344280d) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1318b2)) (leaf 0x1b63346588b)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x13225444885))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0x1346614c0)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xf7de825a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x2b5)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x129e4c496)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422644a889) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x110619268)) (leaf 0x1f23646a899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x149e8c288)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1822c456891) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(start h 2 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 43 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xf1ddc3b6)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x17e6f52a6)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x124641274)) (leaf 0x1ca38c51863)) (.fork (leaf 0x16a2744c895) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x10ae0e41a)) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3685d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13ee764ea)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1d62b45588b) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x12f8ae)) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12f65727a)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x11662526c)) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e23c44887) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1546a1540)) (leaf 0x2023f4788e1)) (.fork (leaf 0x1141b3) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 18 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 40 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 29 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2d2c36f4b8b94ba1b2a5c4c62b0ba12e1e3108496970b18ac1fd4b838c520a825c0c61f03892dfe30f800c95d32ba427d8b1a96fb189c298853315d21b0458d4b7b8c1e004c31f801496f30e6c04f861096ef121c30e4b758036183a5b9cb6700be0d94183860e96e318b42178b6f8b3216e25b6c62d084a16a42dd4b6b8c5e143c23185dc96cb043c0814a6f84b2097458e4b2b934a2cac4d34b2990fa2ca443f4b5b96ae1f145ad8a6e96af2d4c5ab8b6496b72d5c5ad879296a72da45a9877296af2d4c5ab877696d31dac3b68b6796ce184c1a1834d0c2201743074b6780c2016430783490c212d963c787a50f4e2aec3c44b5396a629d43b14b5396a62c943a94b53969e2d4c3a14b4f96c62d3c3984b638e521cac5accb590c260c7c193860f008a185a5acc0410092183c191861696bb2d445ae881896a3202c597880c96bb2d745ad8b57100e1fd43fb8b6116a21ea43c887930f021e0c3ba876b0eda019c1ac861096a32c9c5ae8b4f16a62c945ab8a75100e2d8440487f116be1f743e18b510e621d0c5ac87530ec61dda5b0c7f70fea1e64331879a96bf1fdc3fa87cb0cce1f325accb4f16a62c9453a87f70fea1f0c3e287b10f661e943c78b510e621d0c3a987630ee61dac3b6807b06f6184a5a8c7b30f621fdc3fa87290e5601f41be861296bb2c9c5ae87f2964f1f9459387e696bb2d745ab8b5b0fc21f8c3e587cd16a21dd43c98a6f0f862d563d886650f6529be53787a896a31f343e5876b0cbe1db25adcb5716b61dea5abcb5714ea1d925abcb57164a1d525abcb5316ae1d125aecb4f16b92d4e5a78b530e652d3e5a78b230e3d2d3e5a78b2116961c2438587010e061bcc36f86d90c8a1b6a5aecb5d16a62d5c5ad8a75164a1f2453787a90f8e1ecc3d887330e8a1d543b2877b0f261dd43bb876b0eda1d8c3a987430e621ca4395808106fe184a537cb5b169e2c8c5a98b57164a29d455d8a6f169a1de438487910e3e1eac399878d0e8a1dd43aa876496b72d6c53a876696b72d6c592875696b72d5c5ad874696af2d4c5ab873696a72d4c591872096a72d3c5a9870e969f2c845a786f496431bb459086ee969b1e6c5a6879896bb2d7453a8b2516b62d5c5918b530f5a1ebc3cc879b15761e4453787790ece1d5c3a387370e421c345a6c7010c9e1c0a537c79b0f321dac32e876c95771e6c3cc87810cc21e0a5aecb5d16ae2d6c53a8b2516462d3c3ca87970f021e0c55d87210e6e1d1c3ab87670ef21dec3b5876d0eca1d543a287330e3e29bc37a87090e021c0c034835b0c2129be3768a6f0ddd2aee5a98b4f0e1a1c3c38186f515761bba5aecb5d14ea2c945ad8b5716462d4c5a78b4b0efa1dfc3b587670eae1d1c39a87370e521c84386870f0e021bdc00886d90dbd2d5e5918b570e452c8e38b8b230e312d7653a8b5d0ed129d63ad8b2d0eb92d765928b5d0eb12c963a58b250e992d765ad8b5d0e912d6e5ad8b570e721cec39487230e2e29d438c4b5d96ba2d6c39e4b5d96ba2d343934b5d96ba2d4438a4b5d96ba2d5437f4b5d96ba2d643754b5d94d2299c36b4b5b969a2d5c3924b4d96a22d343894b5196aa2d4437e4b5596b22d543744b5994ce299436a4b57969a2d4c3884b4d96a22d3437d4b5196aa2d443734b5594ca298c3694b53969a2d3c37c4b4d96a22d343724b5194c629843684b4f969a2d2c3714b4d94c2297c3674b4b94be29743664b49946618a45184b3d967a24e25a3cb3d126d2d1659e893496872cf44994b41967a24c259fc92f167b187c4964b3b80121a540054b3980121a4c0054b3780121a440054b35800a1a3c0034b33800a1a340034b31800a1a2c0034b2f801219a40054b2d800a196c0034b2b800219640014b298002195c0014b27800219540014b258002194c0014b23800219440014b21800219340014b1f8c56188431e4b1d8c52187c31d4b1b8c4218ac31c4b198c3e18a431b4b178ace002a58ac56500152c4e2b1800a962315840054b0f8abe002a586c54900152c2e2a2800a9613002c2a18008960f002c2a08008960b002c29f8008960713e40034b0189ee001a57fc4f5000d2bf6279800695f713c40034af989de001a57bc4d3000d2bd6268800695e7133c0034af1899a001a577c4cb000d2bb6263800695d713140034ae98986001a573c4c1000d2b9600384bf00092b8e00384bd00092b8600384bb00092b7e00384b900092b76255800295b70f640014ad987ae000a56bc3a500152b561d1800a95a70e840054ad1873e002a567c39d00152b3619a800695970ccc0034ac98662001a563c32f000d2b16196800695870cac0034ac18652000a55fc30300052af6180800295770bfc0014ab9846a002255bc23300112ad611880089567085c0044ab1842a0022557c21300112ab610880089557083c0044aa984160022553c20900112a96103800895470024102800a95430024101800a953f0024100800a953b00240ff800a9537079c0024a9983c6001254bc1e100092a560ef8004952707540004a9181660022547c0b100112a360578008951702b40044a8981560022543c0a900112a160538008950702940044a818136000253fc099000129f6029800494f70004028800294f30004027800294ef00dc0004a75806a0002539c033000129c6010800094df007c0004a6d803a) (q (ReplayFast.packedGroup 6 0x34d430d8d370c3a24340c5890a9a6b34d4318890d08f2242a69bc90d1982242a69ac90d1972242a698c9c316622712699cd330c4a189c698862f0a1627b2698cd310c2627ac0fa89ec9a6734c430989ed03e627aa698c9ed189227aa697ca09166e282a696ca1719ea2852695ca1b16762872687cd0f0c3634ac3178a4717be2912695ca45148e343c694c5cb0c35343e5238ca51489341e51a8d070c5a0a2451b4d07946a28dc683859b0c5d342651d8a3d1a12328665086309a133424687862c9a4f19ac09c4d25963a313410d82789a47048409c4d21827219e421486189a3f0ce458d4d1d989a2f5268dc0190c8e005a68ccbed0b522f3268bc93b091e24f268ac67d0555344e20c86189a2306ac30e4c4b8c3611a46254d0f94760a6451e4d0d817a03546264d0b94a62952625c3f11895342651d8bed1479341e51a8291146d3416317851919b1340e0b2861a9a030da43084cff8292184267ec0db01b218ca67dc0dd01ce2c72678ccf10c6133e630b80cf007a042a67bc78106ae1e0a667c617199e042267ac22b045e18b42aa862299e7189425286b7094533c62d48ce899df051430a4ced8bca18ba5e2c1cd0c862f12675cb2316c533a62f68630982f124c60b4ce79276125449e4ce58c26331c58c80550129338e0b981690c2e116c30e4cdb99b6335a670c34f06aa2c6a66fc1050cea042a66ec121016e04e266dc6250d4212a266cc5df0c5d335e252862499ab0d9c3084cb7890e1ab42414cc1998232da669c5e10c5d334625a8530999f185c3248106999b11ac239861b023a1862665c61908361a9c2094cc9807a02f40814cc780e201cc58c4cc58c5a139c5f685be99870b3c3174cc1832611b430d4cbf8c4a2be457e84a8997b189c27d85210a6932ee1cc8626997306440cb861d196f11d430c4cb5808e0242659c4d909ba2c6a623c077188e2c62577c6270a6a2bbc2984cb1887a32be2358484995b186c0b88162994332842da86189957184c01f80929953183c00c8c3915162acc58e4ca7871a184a612c283036e3092652cca5057218c2652c5c90b9e18bc15a861a994717043164ca197da0a6c3164c9f812e184a64ec36d0c21326e2dc862c99330fc41fa8c9782c6186a64ac57b022a185a5b2c61701862d92649c3e107d2185c30a8c918186040a635cb59007e31ac3124c8f83ea07bc313853109621892646c6310bea16a423985ec991706bc0e94ab78c2e040c0858a87156e2c72644c62d0aa616e2643c0910c25321630b824b0205320e0e586229903189c29885330a12149458d4c7f8afe160458f4c7d862a0c6431a4c7b896a12dc13b4c798c3a182c63bc3e1090131d631385310d8614e2639c3db07be18d2638c67705a131be0c8818918960fc430d4c6d989a09fa635c6170ae60f841e84c698172032c6264c678c1e192c6314c6585aa18ba631c0170c1d307e22f862f0b32146460f4c5d98ba2742630cc5d13a5317e62e89d498b7316c5094c5d939a2ccc4e74c5b941e2ce45084c138776304a555c6310c5a0b8c1708bed15562e0a62cc18d0c3206340c481910c360fc420c4c27984e279262bcc2713cd315661389e898a7289c1318a2898a3184c1c2838915da2b1458d4c4f966e0832626c25b04ae2c72625c4390c35312628e851b0c5e07c43124c4786ea01e430d4c458c260e44287838898870a04338827a988316642d18c3f859618ba61ec2af059d30ee30e83950c12120261cc1cf0c4530de31383950c12143461ac4af0a6130ce21f8469090d2dbe31685fd16dd30c6168862e985f16642d18c2d859a18ba615c38f08ba1202614c4fd0a0e2c6a613c9e1166a278a5e9c3c317a53096111820c984716fc3164c218c5e142c60fc57b0bb930762948b1a9837140428a8b1a9833044c30a4c178b2e144c2644c158bd618c2609c3b5163d304601e860e981f00ec01c8632979f00b45e74c0d955e2c72605c1170c2930261238616980f15f41268624980b2adc55c827e980702841c98612980309fc344827897ff2b0c58d4bfd95ea2c6a5fdc51f16352fe630c84df09b62c6c1f9834f08312fde2e385ea97eb091c088827697e70edc1df8b1e97e3189c28f84ff0a6d2fbe25b862697db16c42d58619053e18c25f5c1f503de14c45f4c4af0c492f9e114861497cb18bc2cc85e297c7178c3174be18a66189a5efc2b10b9e18c25eec61702122f6e07880f716392f66023862497af18441a7833b06d52f56172863097a70f140798b1f17a32ce458e4bcf8c2200a4018860f068a0d925e6c2e30c612de630e8b7909012f2e240861c979318143134bc78c5a16fc36285bc978b07443114bc382a218725e0ca5b14d52cae59589ae977f2cac4d64bbd965626aa5ddcb2b13512ca6594888a97732ca44444bb79652221a5dacb2911092ece594888297632ca44404b5d96ba20aa5a8cb51102d2ebe5a88814975b2d444094bab96a220425d4cb51101d2c9e59387f0974f2c9c3f74ba5964e1fb25d1cb270fd52e8659387e896b72d6c3ef4b9f96b61f725abcb570f812e765ab87be96a72d4c3c54b9b96a61e225b4cb690ee12e665b4876e94eb29d43b04b9794ea1d7a592cb250ea12e56592874e969f2d3c3a04b6396c61cba5c9cb630e592c8e591871c97232c8c38d4b2196421bca5c7cb210de12d2e5a586e0971b) (ReplayFast.packedGroup 6 0x294452a4b8f8db22e3a5a4c6d9169135666ac8d309af735644ff4d6d9ab227e2698cd3113f52d3e5a7878696a72d3c5a94d0f9486343a684ca2f1a1134ae5028d2a9aaf26ec6ab4b2b93462caa6b5c9a116552efe4cf8bbe9aa326745df4bbd93362ef26b9c99917792eee4cb8bba9a6b26545dd4d719ae2254a5cacb95128535c65ca893e967b24ac59e4b4192522cf25a3c927168d2d164928b449687248c5a14d5d9aba2d0259fc91f16812e565ca8b3e9abb2e544904d5f91f2357a6adc8f71abd358647a8d609ac723cc6b14d3791e2358a6bac8ef1ae9353e6a78d369adf23ac69b4b95972a35ba6a7cb9511d9359646b8d6498bb23546b24d6791a6359a630c8d11acd35a64678d6898bf23346b44d79919635e269cc8c91af1309e6138d389aef231469c4b95972a35da613c8c7172b2e544584c57916a2e565ca88a098ab2e544524b2990f22ca25d9c87b16512ee643b8bb8976f21d45db4bb590e62ed2699cd33176534ee4378bb2972b2e5469d4d3390e22e565ca88589aab21745cacb951089354e4248b95972a20c2697c835172b2e5440f4bab972a208a5d7c801175d2eb63ff8bac98b7316c5d54ba98ff62eaa5cacb951751316e5ca87fc974f1f6c5d34d2d8fb22e9a5d2c7d717492e8e3ea8ba499d733ac5d14ba18fa22e8a5cacb95174133ae3e98b95972a1ed25a6cb950f712d4e5a98b4c97372e6c5a64b958f3a2e543c24b21964233aa5e0ca571781341e52c8bc0971f1b1c5c74b498d922e3a684cd091692341a695cd2b1a5a316c5038d2e9aaf355c6a94d599ab23552698cd311a65355e6ab8c549ab3356462b4d319a62309a6abcd5713bd35666ac89dc9a6334c44ed4d579aae317a6accd5918c134c66988c5c9aaf27046ab4d59937e3562698c9bd1a612cfe48e8b3e9abf357c6a74d619ac2356a6b1cd631ab935d66ba8d709a6f34dc69a4d6f9ade23a46b94d77918635da594cb291aa12ee65dc8d6a976f2edc6b64bb5976a35ea5d9cbb31af934ee69d886d17612ea63fc8ba897431f3c5d04b4f969e2da25cacb9517312d3e5a78a74972b2e545cb4b4f969e2c925cacb950e7e2e4c3828b90971f2e3c5c586dc9a5332946944de38b360a443174ce399c6186c227862f089a184c22281790c3937860a68611084e1864219862d02861852640cbf119012fe63558bf896e7015c5b94bd98ade2f62664ccc90c2d309659b8c2498d700f46354cb19962187260bcb31182d30ce619861c9bbf2d640254ddd99ea155a68dcd1b0c1d345668a862c99bf337c30b4cb7996e1872633cc6716e9376e0b3861a9bb3058430d4dd785be18c26eac4850c39374e1ea86169ba30f4c30b4dcf890618726e6c4370c35372e1c586129b9300543074dc781da18526e2c4150c31370e2dd862c9b83170c3164dbf8876186a6dec41d0c3136ee20d86189b73105c30c4db78a6a189a6dac53b0c4d36ce29b86269b6317743174daf894e18926d6c4a30c4936ae59783a69b530b843184da782be186a6d2c2dd0c612e0e5f68b829b472cdc2a34da185fa183a6cfc1090c2d367608586169b37040c30b4d99855618b26cbc2d30c5d36561c486129b270e143094d9186ca18426c7c0930c25363629886269b170dac3084d898026183a5e9c0fb17a5361e08f83f90c31361601783090c21360e316859f0a9e328a6c0c4a10c492f7e6528bdf0c3535fe31785fb0b321772650cb3109912fb65f68ca096432c843834d3b9a7622426becd3b112535ee69d88949a7334e446e4d799a72237a6bbcd3911b534de69b89009aeb34dc4814d739a6e23fa69acd35122135c669a89129adf34d44874d319a62271a699cd3313dd35b669d88969ad734ec44c4d699a7223826b3cd3911c5359669c88e49ac734dc4824d619a6e241a6afcd371211357669a89149ab734d448b4d599a6227226abcd311395355669989f09aa734cc4f94d2f9a5e2832696cd2d143134ae6958a1e9aa334ec44d4d4f9a6a2462687cd0f14912d465a888289a0f341c51c4d099a1228fa5aecb5d108135361f083e304ed352e1e083b9163d2fb614c8bed0c59352631782af048e0ba41694d478c5a139c21285be95372a6c0fc8b1897b3185c2b8856d17b2040a6a2c617008e09540814d43998e058a6a0c291050e16e25a5c6270be22d2a69fc4e50c4d34f65ac803d07121a8c1c34b9f820e185a5adc0bf1a452e3601e86169697147c29a4abb8c620abc30d4b6186de0dcc58d4b27831e11ec30c4b2382f2061463c4b6387a2185a5afc617076a0f525a6cb4d0f412d765ae8b5196a22d7c5a98b6914ea2c945a78b6316462c8438387030c2a2c9c307802b0e012c9e5af8b5316d229d45928b4f16c62c8c59087070e062c9c30883090e012c9e5af8b5316d229d45928b4f16c62c8c59087070e022c9c40187f5173601ac3c04b5f96be2d5c593880316c21e825afcb27100a2e9c4018b5f0fb12d365a68abb17361e8a5a6cb4d16421c1c5918b63169e2c9453a8b6915761e1a590cb2116962e2c36486c7171a1b6432086da964f2c9c5ad8b9d0f661ec45cf87cb0cca1f3269dc615111a04644474d399a72186409e86149a7334e4308842711b134e60a688d89a6f34dc3178d390c2e23ec0c188fc9a6f34dc30d88fb089e23f269cc8fb11fa34dc225861a9a6f23ec67188fc9a6b))) (q (q (ReplayFast.packedGroup 6 0x2c825cdce0f17352ea672a8ba896a72d4c5d74d7b9c1e35ea5cace551c1e2e526abcd3f1aad357672a8d5c9a573a3c6954d6d9a7e35b274fce5510493a7672a882696a32d4441f4e9b818e185261ac6270a1630d274cc4311b0e047466686190b5233846894e979bc60a243164e9597da0a9c6e14dcb96ce016c02f8dcb072218425b0c61316c2372a749c62d09b610942d78bc69d2300fc0f78c869aa72fb42d48bd4973b127c24e8634981b103c66a4ab9957230325aac6150c12051430e4b5f96b20c946cd4c5784b6086c13f4c5999c22c6c2d78c5894ef0ab458e4b7b9b922dec53b8632977702d40628b1c9a6b34d45dd8e5918ad38de71b8b5e9b0f04946c3861a96bb2d444218b5c96a7383c5a987cd0f962d545ce4e59932239644c94d3f93ae34fc31189d91aa6189a69fc9d71a7e2762747ca23180e28825a8cb511cab39543078615103a033440d4e559caa185c40e83ab1035395640d80d31039383e7078614973b35ec5ce4e359c6a39543114e2b851a38aa72fce331cbe186a746c5a91a8d3a2e34f8d8a991707646454c078492301c3174c8b99161892744c93b037224f2743c1b701ae313a6a1cd430c35322e01f8c8a9d0b07746c64e838c5e07bc61f4d1d9a3a18c2715c0c9044a38aa740c6270732363273fc62f187e37fc6474e7d8c4e0e646aa4e7b84f61a1413f4d559aaa09da6dfcdbf0c3539de2b78e769cf3011c0864dbf982636fa73bc61701822f6273ace451b75328e65186bb184539ce30b80c11a892c9e65c8b269ce32fac3114e6f9a8a18926aac6271aaa3632736c617047a03dc5cf4e6b95862bb470e4e6981763132733c61701e202ec6ce4a6f8c4e36dc35c8db2958b364c5628d94973328a45138b9914dd39964a786831299398e49d81bf127939863d983750f61397e42b8bd310a939764fa89f71cb707e40fb8b189cb325f4343897a971f2fec6db4b4996920bec5c74e578c4a0c847214e559276124449e4e53929e07044a64cb59ca2142c2878cb50c492da657e852112fa27d45b44e4f86ee393a6a5cd4b01fd390e31284af1c85394628886269c9f311c1b88b331635393664d86b31b81388e1168e229c9727d429589f69c9315ac2bb8b1e964f2c9c3184e4587663912723c82f19f620b2565cb01159539161d88b1e9c8712346c04e418c4e12bc2708d8c9c7f142c3124e3d8312186a71dc6270c5a13546e18af31b6538e630d812101e2340a71bc24b0c492b366e28acd1b752e1630d8125170938d649d81b1127938ce42b80f910a938be0d780431b112b265648e2e9c632c0458d4e2f9586344a60cc3e31832185a716cc4d14de3232715c1ad189d38a66478e2789ce189a5e2cbc50c452d7e31281d916bd389610c8e2383b209f2650c493194138863138bfb1c01387e309831b067a364a70ec62717f636ca54acc39152a320a5f4c22d048a2fa43114e1b8c4e38042578af595ea2df270cc8571a9621525f9c31717e6374270bc6271aaa34ba70ac22d0c45384e0d48bca9c23189c2588d2e98230cfc1a28c110c25383e3808d850e0538067008626979f33d42a98e0b179e188a706c82f01c620b2705c66d1b8d382614581b3189d2fee2928bfa9bf30a446fc4b99965e31fa5afc6250086322a6e9cdd316be2e62703c7b300ea1ec2702c94f03862532701caed16362b1c5648daa9c0336cc35e8be09917322c3124dff8732189a5fec67902712b3e5688acf1b752b2e5658bfc9bfb16a46894dfb99c216bc6894d1f868e347a6fcc5db187d368e2cf85510916368a6fbca2918fe289a6fac0c11b352c3664d8b0d184537ce31684ed191133960318ce499fb00ec67e8b1d01ca037c6074df19b0a371a5ccc3bb163d2da64af895b16d22e626f7c1430c312d3e62d8618973325cc4b78989130a35446b989b9136e2e646b68a031a552aee23484731575316e0a18614969b2a1c58e821b155e09fa5d5c6150ce6371a6c2c02b1b0a183a697cbe115e62df26a9c1e509d218b26aacc7b1a6707743114c058c2e301411c8d9e98ab25a44c14c5792d225fa613c94112a12e565ca8956967f25044ab4d6f9ade2cfa6bcc8b31af135de4598d769a7734ec4514d4f908e216a6aec82110652ea6410883897432e845d44d719ae22e565ca8d5d1a9e309c62b8c551a6635546a98d2f17562d3462d4ceb99c611925a6cb4d19d52c865908b4e97372c845cd4b5396422d4a6bdcb211af535c65908d70972b2c845ca4d5d964235726a7cb211a9d309e5908c2698af2c8462b4c5596423152699cb211a6535565908d549aa72c846a94d2f964234ba5d5cb211755316e5908c5a99d72c846754b4d96422d326f6c47d0ab937ae23e84989bd314b41884de78b0615626f2c583061d2e2e2c183ec972316dc1fe4b9383320722592c265038d2e5e132810094eb09940754b5784ca01325a9cb5316ad35ee5a987ba97372e6c6bd4b4f969e1eda6bdcb4f0f792d365a78b4c9a1f343c5274d0994563422695cd2b1449355e6ab8d7a9733355c4fe4b2b931e2caa6b5c98f1ad52da64c68d6a9763258c4bb4d7d92c225da6afc96312f12cf659e894a96832d044a54d659aca357a6adcd651ab5317662e8d5a9a5b22b445e4ba7915a22fa594c86716512ece4338bb296bb2d744294b9d973a2e9a5abcb571a592d3e5a7879e9a63) (ReplayFast.packedGroup 6 0x2f242588d8c9c4f02747138610972318b45aa84e719352a8e3188aa3055a34726d1c5791b452c265ba86431b91328e651862c98f72ebc63d4e139c3630647094e458c2237a46c84ac58c5a16a42fa8c22966f064c65c861908f618c2628c61b0c620abc1748e391a393bfe77f8cfa9b2318442738d90983f108c2d78dc29a4334840a5862c9a0b180c2858cd89a433784603823f0486185c22c85fd0482189469086130a3236c42cb8d051a520c9460f814518a208840648b37027a18640a486111d9e387c63b8d95158a3b4c7708b031636338426d85af1d4a37a46e3814b1b8639147658b091712174c5c88b8515aa2b446e84b0996122c1c58a8b8519e6379c1ff4e45876639141d88b17162a374467983ad1bba37b41d74d21828a17f4121861708b234847678431154e3b8409e8618954f05241218617047e3484767814508b217f42188bcb18a218c46ea8cb91da62a741208625154e2a9411080c915422a7c59b8c070c3605b4313850b1842139c6bf8cd90b2e04f4694861916ae371c0a58e411d023804539862317de2bfc5b38ebf18722a54670813904be09845388cd51b0e1a7c3078d890072303c03781fd1bb23b6c5558e9f05460ecc5cb8d4a96af37a466a8ce115fe38026f4c3090616183c01486229a4305243084a738c4e142c61084e719b2165c7008aff1e013146121814518a12a761218241154e08fc552822101922a8454e8b37180e09cc138826f04ce29ca628c61718a205243084c518bfa11647678ed9027a1862539ca7302921842539c6270732180c30b84590c4a142c66c8d29184237840a28149029604f46ea8bcb0c5a18641ef8d7f0b2e139c7208ee11db23804311861b0c622bfc65c8f0119c22d9c66a869f0c1e00a46e38d8918722a546318a7114e631440b68d271a42361c74a8e9f07662af46ee830d1bd2156a628cb5918a214a45788da517060a8c5ab8b251bbe29e45c04d219a52189c28585fd08b218c46908d2702922ff46c386110c320e6476f8e811dc2380461a8dd515822b7430d8aff0c4632e40918f0119c2369466a852903f607f40fc8c1d0d3e2b1c30780291b8e362461c8d1b007200ec5388b7f0c66003c0708b931b722e042d68abf061a2e1c6f583129a4310b46904bef97de34ca642c617008e3212784c4eb0c4d3c1e19c8eb89e0b051430e4f0398f2185a6b8cd71189a1a2413f4e518c2e04546424c49989239443094f018c2233846c54c7d86a60d4463e4eff96763912668ccd10c4d3bde5ac8ef69dfb301c6cb4efb8c062f2a73ace750c313be660c810f17953bde624808f1b253bd630d816f186137d660c83e10c2e18540238df49d0718bc1228e829de7185c08880c11909300e5f68db89c37386c60186109de30abc6784b5f98322d7c18e8e9b0c1d3a76304862694ef184426d83551b15375e6eb8da9053a29da5a8cb5110a12d4e5a98e9c98cb148c29386349ca339440fa862e9c37027c309839701461872601c39b1806187267ec03919f92fce5f9861695872b0c70d4dd39ba6185a772cee50c253b461f08ed09d7b3af43164ead99c63ab275fc3e11d7d31de63b861c9d6305447584eb79d6e1842748ce910c2539ce0bf8e729bc7378c6324dc19b8218b2715c24f1c5537e66718df89c17382c30a4eef9a2a1862776cd2919d93bae2b68db0984f25ac4b68c2712cd3ba62358eda983b148460e4d179cc6345c3124ee5871e0cfc6c94c1f8bfa307a6a6c2771a9a3b92773ce97057a34a45f14c1998323b9608d861c9dc718741cc8ee18c3a11a46ea4edf8c3a0e642188bca9b230e646c84edd8842122276dc63119722f3276cc61d084211cc6ea4e578c4a142c72b4e8d9d1a18b276bc62f08b230a46d84ed582921852769cc19022e2f2a6dec89d1b0e227a5ffc631179a1a6c6d24afb95f609da6ddcdbb17fe36f2768cc191a9a2bee34d827c97cb2f9457d8db09d9f0e643134ecd9a9a2da667a8b691935309e4b28e65184d3b2e30c8ce11b713b264db8d569d8f2d6401e8dd09d8b33d45b48dc29bcf379c6ee4ec3977e355c4db8ec19ae62ef472c89809d7f306413c822d0c293af62d384db184537166708dc49bfb37f430c4ebb8b8e2c6a582cb09160a18642d48e4519953ae630780c7007e00a40d7805f1b1131de3038c769d6f0e3c19e8d909c3f184c1c78e1e9b7736ec57b8dbc9d6b18bc2878cd89b8337043588dc29d672ac45578bd49a57184c6438c9f03da331a74fcbed027636e25e8c6110c4e138c1cc8af4988f189c2878db29cc31ecc3d88e61188e186a753c8551c323a9c5438bd0975b2eb474f4d6d90ae0ef442a4d579372355c6b68d2a9d6318b409f814f0c323a343084e35828a1852731ce631c6a183a6accd571ab234ae5018d2a9d5f20bc722882c9d5b0b1c1448cd295eb364457a8cd49d5736445618cd49d53189c28783951b193a9e42b8855077a03f430d4e4d9c9a18b25d7c4af175d3a963088cd50d463402751ca2d18a63422750cd010806344a5d7c2450c492ca6234846b0c320a5c3184d7184f209dc1208c4c9c1f301c13b4af595862bd45f04ab9950e2ae25c6c45308a22e343094c6599ea0aa464d4c718c5e31c46324b6984521852747c61d0882375269fcd3f1d1e2da26accd3f1ab1395672a8e0f1ae12d765ae8b2897672d745d94b219c1e)) (q (ReplayFast.packedGroup 6 0xcfc1a5833b16ce38a46c68e11190e13ec5e38d831b8201b420284090806310467a854b15ea301c12886151b0a3be40618dc7179e33ea77ccc191df2374a5b1c62709622d9c6b68c991892386c6434bcd8c4e2f3478181510c29398e4b789551316398a781cf030c392f363138bcd0c16051c30e4bcd86760d2c5b3833f179a321c70d8b5d0c6230bc5b186190c4e1a9467382af0c36389c0a8861496bb189c2fb8c9896c7050c30a4dc58172032c58e4e278c3a10f47714ce78c5e142c6734bcd8c4e2f3430581470c392f366248627096230bc1a2860f0d4a0d2c19d8d6d0c62339c15782bf0c362f3430c8e270c3a054430a4e2787322aec649843d09112f360a1861499cf18bc694856d19b210146764c4b855e312a617cc2f19ce18743138605028e18b258bc7b31c0e2c5a635c293043a3662617cce70c3a1a9419d8627096230bc31684e718d6384c5e68d111c36389c697850b178e3a5c6184bcd8cde1852709c33b06961a94313862d09ce384c5e682eb0c61384e3168627096218bc2858e131b892f3619d834b0c4e12c46b6850b05ea18ba635cce7185e31ac60886170ae62d64313862d09ce12c430e86a506960cec62480891ada36d43188c1d1c260bac5e68d11198a3064202840916c531ae313862d09ce12c430e86a5067e0d2c19d8b6718d6386c6438c491ada36d43188e1305d6344433786149c2718b4317856d0b3233b45e38b1395fe2c4a635c62709622d9c6c68d2f1892142c5e38c871d2e06946184c2f99ce18740a88614997b189c65e8c1d1636135c5f04a859b3603545ed4ce799ce18b430383450c1e1a9419f834b06762d9c3138ebb09620e642738a851b1a34bc28584fb178e370474b84050812100c6178cf50aa630c463586150c46069c6438029198e01b47098b5d0c2e2bd411d80c31556371c67dccfb1d95339e673860b0c4d339e6738dc906960cec31384b1073232645c78c7102a21852638c6310c4e0e641a2860f0d4a0cfc5b38f03198e185c6388bcb1832324c30a82510286030c30c8d9d1dc6186c69580ef01ea2f6c759829317562f545e6802500462a4c53f863298e31a943138399198e185c781833f16ce10f422a861b1a5631c421e861b08aa18c431383990d4a0cfc1a5833b068a2d9c6248c8f03da07a403f8db715de138c1ae8b19195a307458d8623024e2f345f682a505263bf45c64b8f8c622ccc14a8b1b197a2f3264cc627096232645c74def89ae2ba2673c34b06763aee317862709620e6475d850b197d37266e4860b0c4d37266e4867f19ce0b9c3138631073237ba673c34b0676339c3174def9db237bc30a4ce78c4e142c6734dc986960cec22a862f05ce32ec3138ce70c62182c64ccae909ae38825c6c60f08a22e3464c8616997f36dc5778aff1635331e2288c7899332bfc5808619189634ac64c8c7198e2331c6c74c9995fe2c0430c8c4b166a183c03f81ef03da326465f8b191a2606e42348cad1bb229f45ed80d51b913c0e1cc83450c1e1a945c68c111e05312e30d843d1895339e3058399096236dc5778e81171e2c6c273863115fe18b41738ebb8c5e15b422a8d049d7b3af475d4d6d97f62e3c1b08db49c4f389c5e44a858c0a38a25c7cb8f0c4d2a0e5418a851a05331e1428cc6971f17dc5c74b5d8c1e06dc0658d88987b18bc1748c3c9c0b188c4b38e05174d32262708c889cc725ac761cad11d8534d630b817b0182321262acc551a6935ce31386110a1e0e445f88f01066e38726b1cb53152a36f468b8ad1107621344308bb7115222e462f8b9b17462eb441b884b10be2ed445388b71a72358c5a289470c36239c7038d7516422d0c5d089451aba256c6a7896f1a76262c6bb8b2b1ade2cfc4b58ec3930e3b0a6abc61b177b048c6bcc61b00e2325a5d3cb5317662d446de8d1715a2218c5dc88ab11762e9c6ad8b41108620f44268861176e22a445c8d671ac22d1c4a48bb11752212c42f8bb5114e22dc6b48d37168a251c4af89730c2a35e46ba8b43128a256c4b7898b165635f44aa8e5912d62ef26bccdbd1af135f65a98b5117662b4468b8dbd1a5a218c5dc88ab1176356c5a08d7d108620f44268861176e22a445c8d671ac22d1c4a4895d12e635ac30a8ba91096217c5da88a7116e35a469b8b45128e25644b7898b1aa2355c4db8d73130e25ac4aa8945168635d46bccd391af2230469d8e0d1aba353a5d9cb511766398c30d8b5d1ada21aa731cb5117662d74719886896a32d4c4218b509a2f345c3118e6319ce18925d9c86317652b4e5698ad7199532be30e8443195d2aae6c28e0a96a72d4c54ac7f71c361fd275fcb9b17462e943e58e07164129ce3088b1b19c2135c66a4e8989ae2c6a673cce71d12183a717ce2f0c1d38de56a8cd3189238da5abce970b32365a552cb67027133a67518d0e96272bcc58d4b15962a2c4c6744aa793ea30744fb4b1786f2186a732c95f12e625d44b28e6512b1379e31384e3186933ce1298bda96472c8c0c0861696e70e642718b729d930c1c75b4bbd930a26045df8bbd1d912c1e11b823f163937465f78ea895a326cc5f789b09b8b189c2fd8db495bf18642d78ae315be10946e24ac58c5a108c5624ad58c5e334c35f8be29bd3189c3088de909ce2bd25c2c62f0c0636c25e8c61108562f4262cc18d18b218625e4c6271c36) (ReplayFast.packedGroup 6 0x1a941a5833b0c4e142c1cc8bfb1c3a3b645e58db71e12139c30c8c1917de18b41798d15058a09da777c61d0d4a3bbc67a86270732180c6f38623044e18b42738b6e9ddf3af461782e90c3a11541a2860f0d4a189c28583990c0637545e58c191dde2b546048eba95ab187422a86a50c4e0e643018dd50a160d2c19d857b0c2a2b5465f862d0b32139c2f38e011626308a56ac45517be2aec2f38ad50c3132fe1a2860f0c3a189c30183991bce188c22a86a517961854014857b1832375428582e906960cec68e8e7d1da239ec1ae84d717de31a40a18b1b197e32f46128bab1696179c76d8c4d01ba100c6014d1d8c2a187466082e9047e08dc62d861908d23b6468e80b917562a265438a891a053bbe313860302ea0b24163861b1cfa11a478484e71ddd3aee30b803d1d763322648c61702223242674cce91a1532565a28dd29b6b138c257853c9df70e6477d4ad58b32050c3164cb38c2a04dc76a8e0b1d9e32ca6bfc0271965333e317850b170931b65da8af49a3b34741498b1c999333246364d3b96863b1a659c0291b0a188c6598cd497872f6c5cf80bd19bd2e7e5ed8b1d04722e7a75ec62f1d7a189c30185fb0c5a2f0c30a4b17962e1ec26a7cd4f1a753af619d834b0d4a0d143078c2f080e3af431786270a16333c316859909ce35fc56a8b71184633d45898db31b6a0e645f78c950c39333e667861d02a2185264acc951c1d333e667819f199e30bc31786270732379c311822706760d2c35283450c1e101c75e850b1796375460c8e890c623ab466c8db11afe34a465f8e970812100c2d28bef095a09e4594861b02e218540148c6915792ca6313839916523ba46cc8c1d09d636ca756c6270732379c31182270a16301c2bd8e0f1cfa185c5f78f0909ce05c465f861b1d5a2ca46cc4ccf999e054430a4ccf985e18bc31383991bce188c113833b06961a941a2860f080e3af42858b671796375460c8cc11d1218c46678cd91b6235fc6948cbf1d2e102420185a517de12b413c8277156a096c68686150052371455ece0b1756054c30c8471157a36cc784835d1b32320c5f681b71dfe36e255ec6190c2e0e6457f8b1314e63b2c55e83b317e631ca686c25b156a183c01e8d0d04862c745848a8f1522340c7138b4e96132c243074ccf980e15ec13f86171a1a32be01e8d9a9d1318bc313850b17f63a246db8cd917de383a75ec6270c5e3af42fd8603178b18b417c861c9d7b18bc313850b1d7a0be41768bc50c3a18c41cc8caf1d12186c66c81710af6185a75ec62f0c4e142c316859909ce2b546118b131b660e6430e82ef1d7a18c25e2c62f0c4e142c17c82ed0d2e18743188399195e2fec5e58de71d12388430d8db7183233647848bef180e15ec5e2827d199e185c556803d15093aee06a8d9a9d13189c2e38e891c4130be61786a50c4e3aec59181770732187275dc62706960cec31785ff1d7618740a286149c7b185c60c8d9d01861852617c627185e182c30e86050c5a054430a4c2f8c4e12c461783450c1e1a941a5833b1c7a2d8c5ac8c11007e3c0c30b85730c2a2c9c577836119ae31640a8862c99af189c27d8db515fa335a593cb630c2a30bc3138f03164e12c4352834b067618c46b68c9915d20d8c1b0835f06b232ec30c85b31d423ac265dc67b185d2d8e71e8627096230bc352833f06960cec5b38b630c6232e465d8189031a186c30c83f115de386c1b08359190e327c6898c491b6a2bcc58d837915fe31ba577c1890c36063430c83f11972189c25886a506960cec5778ae909ae0d547084aef831a186465f8db715de38c46374cbb8c3a32ec6ea4e3d8c4e12c461786a506960cec2008e3d0c2e1144223861d0c362c9c0c381890c3218c46b68c9915d20d642d98d129c7b10142008627096230bc1a2860f0d4a0cfc1a5833b16ce00f45b18631197238f4635861d0312063430d8619088e1854061810f16ca36741288c270c5a2e447498c5909ce153c5748db517a62bfc6e64c278c3a054430a4e119c22344a6e6cb011b9931ae65c803d1976114421e861b0312373c60c8c930c2a09440618d9d02ae2f6c6c78e29191e0b04161862d09c613ac63586229c7b18bc75d84491c7a187268bcd17184d2a5654a8bac95a32b4469f4dbd9b7a2a5468b8e5497432a545d04b3d9a2e2cf25cacdbd152a2e5259fcd17167d2d0668b8b409a7736f469d4bb3976636f46964af59b7a229a763cd171289304e56889b496a32d444314b5396a620f26c1cb5110c92d766de88a89a2336f44554dd39a2e251a673cd171291384e56889b69df32b444dc4bcd96a620ea617cc2f0c4e2f3431686051df23c0c7098ce71c3637fc6e98d1099cf304430b85730c4e18b43028ce709ce0d1430786a506960cec5ae8e110c622f1c6c18dc1055e1014204854b0c36304c7634ef9985e189c5e6862d0c0a339c5ef833f06960cec5b186310d3a0abc77c8af51c3637fc688861d1ba719bc30a4af58c36185c22385730c4e18b4273860509621a9419f834b06762d9c7148d8d17c22df47088c79190e13ec2938523178e360c6e0809d0812100c2a58af50c2a374c5f98dbf027e0f9456c8635157a3b2a77ccc2f0c4e2f34316860519ce0cec1a5833f16c618c4157861b055a1a7477c8e1b1bfe344408a861c9df3189c31684e70c0a12c41a2860f0d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x2dac76b87cd165a0ce430780c71daa00fc3cc8cd51ac60c2c72e81bb1b1139467118f07180e3b5a67cc62d1d3a18bc2fe86191d223a3431882ef1a2a30642738e4d19ea351c2d78423198a0e6430a8b67018233e47718dd50c3633042078e5118420f3c3128b6b1dae2e145f1824b008e2cb419c8c491a523b4473c860f1b1e2ffc54681db03ae03bc5408e5b03762dea728c4e70732185469a8e510c4a3354667869f180e357267cc6151a9e03043168e9d0c5e17f430c8e911d1a18c464482ef123628045258a411a0e342c6878ea31a2a30642738e4d19ea351c2d78423198a0e6467b88af16ce0e0435784430f9a21ac69a861b11ce18947038e331bce142c7008d7b0c463a045d18bef152a2bec6038a9d19da34a457f8d1f0c1e00a476a803d19f22f0c3cc8d89164206d45d08a9b1c0a27d472e82d91af1322668a862d0c323a7431785fd1d22351c2d784e71c9a108c1f08c890c2e188c0bd8bc89a2b18b474e862f0bfa18647488e8d0c62345430b845905de3b7a68ac62d1d3a18bc2fe861908463a441cc8d151a9e30cc5258a411a0e3a346858d0f09ce393467a8d470b5e18c467b88c1115e2ecc421861516ce030465a8ea302220bbc500891b1df6373c1c0844308b210343e6861b11ce21ac642882f1c6631743128bcd16a22d046f3850b1c0221345dc862312ce3a044308d1117de2edc45d8afb16ba318460388b91ac233b462f8b471a522bfc69b8ce71a3e2d145d8860f1ba600a476a803d12be1e645ba8d8912e6358c53e81b51cb932d63168e9d0c5e17f430c842318663a446a385af09ce3934644862317932d9c74e862f179232d431684e70bfa34bc31284b11d0134be74e8d2f0c292f2631684e71d3a18bc30a8d2f0c4a142c5e44d2f8c5a139c1cc862f0bfa3ae478383471a5e30a42c38db3162633b2748c61502921842619c17b02da068430b8c330c3539460a48614953718c409181551cb62ffa537c6310c4e138462481eb14de363454d8bef17fe2bec67a8e949caf18942bd8e5696ab333c3124e9d8c2a04f417486310c4e0bd43168e9d0c2a186421185a908e62b245aa83991d1a37046e78aed0d5e30647108e730c492d5630a81490c213456660819d1b9d38d634f8cd49a5f189c697862c9d7b3b8c30d4d7788463b82697c33908620e646974a7d94fa35e2697cd2f1845324e1f08617007a324a71ec617007a38f2644cc890c59353e5f38611029218526aecc910c1d37466e88afa954739745968aa69adf2e846b74a9f953e2a8a70ec03d1c3935be6b78d5d1a9e35da5f3cbe70c5a2d9c19f8ebd0c4a0d143078e3519c6345430e862709ce1014352833b16aa308c64d8cf51ca218bc0f78e9105ea09146458e1b0c4634bc6058c7a9ca3189401f8ce308c2185c72880c30c29345671a8ce3068a183c75e862508aa1144317861704aa324430a4e359c6a2f9c68a86310c5a18742fa8eef1db2186409e86149a2b18745f3862d068a183c75e86250d4a0cec68a8be51dde2f2c60c8b7103de0ba41228c8b1882188c2768ca31936185467a8d451c2e3b425b8cbe70c5a18bc2cc8d150d4a3af431283450c3a3bbc1a5833b0c4e139c5b88c231a5e30bc61485af15ee185430c8bc71d72188a5e3c49b028233525f2cd150d4a2f945e381810c2e2f843134bc78c3a2f9c31686a5067618bc2cc862709ce0e6476f8b91178e163c6974be597ca05fc3174be59a2a2f9c316834506761a943138edf183218741cc84e70c1e16645b88c2319ea34bc5f78afb180e0b246d88be5185216bc57b8cb30c31345630e8be70c5a18243134c2f99a62c4c6d94eef8732189a6e0c61d073217e476c4be197c21872645cc8b0c492f861cc8c789a8b185c0c080c31a893bee77d861c951b189c5f781d9151a2f825f3c14b0c292a3627186229d7b3af40a286149bb337645468c969d7b187431383991d7a33d419d8be70c5a18242738dc11a5e18542578e149c3b185c05e80f119bd3af619d834b1d7a18747108e1d068a183c30a8eef08a2185c1238c909c43189c1cc82f305d21834316863109ce3882777c6151c3a187431383991dde3af461783450c1e1a941a5833b1a2a37545e58ed319822f4462d8c911a9a09fc5f78cbd1bde18c46348e0b1b4618643168abb09ce34645ab8c229bdf189c5fd8e211bde36da6d1c61d1c16186476c8abb1b2e0a9476d4c5b868a183c30e86151a2a2f443528627073237546608c2f1da6387475e834b06762d9c6038247047e316c31684e71c02388460e86311b463b0c77086191c1631a405c8dd69d8718c411b823f0c360abc7618da89b4718743138399067618b42738e010d4a2f2c30b83df1baa2b6470e8eef1d7a188c2578da315862fac6978b7d1b82328c2a68e9708122fcc6188c6515760c1430c814119a9316e30e8c5b0c323b6455d8d1d0c612f4631380291b0a009c31184af17a1345668a861c9d87183c30a80290c3609a412f826118d231347618dc7032a036c5458c0f1611345631386090c5a052c30a4e1d82fe3af2648c617007a3242784c1b51b113b0e30a8d251506345e5448dc69b470ea46d14b3f967e25c468b898b1d8537ee30c8dfb16353b0e5958ec29ddf18741a5833b1dde18c42f98f090c4e142c1cc8e1d1bce139c31182270c593c2630e8eef0c6217cc22a8ebd185e) (ReplayFast.packedGroup 6 0x33fc0a28614962318c42e68cf18c6211dc6784cff99fe2c4430b861d178a2efc30a86af1d9e3b6409e861899ff33fc30a4d6b9ad62cac72c8988972b187430a86af0c4e370409e86189623185c30e8bc5177e18543578e910c620bb4313862d16220e6427384311baa2e546118ec1081e05246c54ec18c2a04f430c4b95978a187430b8bbf0d5e0f8431882ed0c5a2c4421886270732375427382e90c5e1a6c30a8c191d22165c5ca8d911b163b047808dbd081e13f47118dc31d02126c3114ec18c2a04f430c4b95829218526dec6270c5e0d541a78ce11852336457f8db2962318540a48610978b0bc45e28630977f2efc588861d0c2e0bcc317862708b2378477d4bbf977e1874588862d0862189c1cc8dcf08e6185409e8618962318440a48614998f18741cc842b198d2c3e5878b1119192efe31882ed0c4e2efc30b861d08b218b476f8611029218525dfc63105d218ba5cfc4fb0a0a2c6a62ecc5d0c4d30366068dc29adf2c846b74b1f8ad215d458f4bc585ee18bc2f985ef178932be30b80cf195d389630b824b0c2e05b464280471c4a034405d8b9e9aa335445df8e5913093be677c8dbd172a25b44c38ec118aa384c6098d5896f3187470d8b790d6a373a748c6151d22051430e4e918c2a052c7484d1f89ae347a62ec50b09623a0275ec82f1dfe20b2748c615027a3a42619cba31529388e603857b1c46189272ece5d16622a9a748ce910c4d3a760a486149d233a44316861908463a7431785fd1866338c0b681a11d7930ce6198c5d0c2e0f7c35783e11a9e345474b861516ce349c6c38c191d3a18bc316859515da3a4427383990c32108c2fe8ac90c62314c177869b0c4a3b8c6ea850b1bce38042bd8cc11d02188c6828bef045a34a457d8a9d0cd6186457f8ce10c2a2d9c693861b0246337431186311b0e052466a869f1b0a183c6e38eff1d963a7c5898da5158e07ec0fc81fd1cb606d46c48c63187200e467e8a6d15662cec5bf8b89001e17545c98de517022afc1864ac989ce0e6430c84230bfa16a42398dfd15920d546148e6a98a728046198c5d0c2e0f8451686af10d2353c68a8e970c2a3a74317862d15da3a4427383990c3233dc21185fd1a0e292c52086311a160bbc629869b1a1e246c7718dd51a12186c4738cc11d2a31241c184fd0a1633844c9866b1c0e35ec3e68ba3152a18545b38d27024618c445781490f323354590869f1b0a2e843078eb9007e32ac4b28d8900e605640ae81bb10aa2a8c58c8d7d129a2a6454b8da49d2b345474b8d4f0c2a2d9c693862d1d3a18bc2fe8619084630cc62e86170d5e3a4431882ef1dc6186c0918cdd0732375466083e10d36306457684e71d0236cc5f78e9519b219ac273862f0c2a05246fa8e790c453a5666086310d360f8460c862d084617f460383c7079209f467a821b04423b1474a8c1f163a16b420682b71c9236942908e029cf318c45b38d2915fe338466a869f1b0a126c3078e95007e36946c481bb1cb537d675c8f071c461a7c6038a7315fe336262ecd151d2e353c30a8b671a4e30cc60c8aed0c5a3a4427383990c32108c74e862f0bfa03040a481a718ba37047718dd50c62186c660869b19ba048c6fa8e790c4a142c6f38e011d02188c5f7822d15f6301c54e82391a0a2c746948aff19c2335434f8d850c1e371c01e8ca9156206d472d8da49cf3353c74e862f0c5a17f474884e71866186468a8615034e3a5c5b38d270182052462e8dc10c6237d42118ee30c36048c34d83991baa330460c8aed1a6a092c02383cf1c4639e4311815b02b229bc6c783371d52311c75a8b1317de3b1413e4df58b2609cc7408df51c7d317630c8e9119ee1e645cd891b0c2a353c0608d871866306468a862d09ce230474e862f0bfa292c52088af1766210c1c086af08fe110c2ec87cd10d634d430d88e7174618944c88e071c66317454a8b2116a22d045a98ba1177221345d48d1110c2212c45d8bb710be31845ae8bb51ac222e457a8b4718be22dc6738d371a722d146ba8dd31686257c7638d5f1e122b426ddc51f18292b462ca8aed09ce0e6430c84230bfa341c30a8a011d0236cc6f38bef0c46259c1168ad11cd637f2568ca2d0732186430a86311a16314c57d8d0f1a122a745688dbb19c23bfc6f88cd49e13164c7404c339a2a3a5c74883990c5a18642118e9d0c5e17f46a7861516ce30cc6938f090c2e116476f8edd05de33343184f099a2a3a5c6a7861516ce18b474e862f0bfa18642118c331a4e2bb474884e7073233dc6838a4b148222bc06081110292069c3cc891b1df6373c5cd8381088611642ec8ccd0f9a186c473886b1a6a18c46858ba31c0e38cc66e81230c4a1a6c6878a951642379c5008e811742188c5f784b1045a09f47518a9d04722c747028e5d154e0ce4755860f1b0a00f47844d158c5a3a4427386190846230474e862f0bfa341c5258a411a9e22bc7468d471c9a2c343188d0b1a1e34546448ea305de1a6c610817b19f1308648d8a01183233d42d784e7073233dc211862f0bfa185430b88690d5e30847718dd50c4a102c207840d105e394431189650aa238645e68c07078e0f247248ed11b562fbc5638b7c979b239c4218bcd109a360c5dc8d11117631846b08b4719ce21845db8b5d1172317c69b8b451ba639945d98c5d16822ec41cc861516ce)) (q (ReplayFast.packedGroup 6 0x29045958bc11a16343c751862f0c2a18b40a4861109ce33dc0a2861d0cd6378430d8b0d1c9a33d47238d350c4a142c30b861109ce0e640b68b2b1542348473d8afb1d76366c3118bef0c1e2d646da8c17091a0c1c6d78cd515fa3382723c61b02da2cac30a866b19ea3014318862f1a6a189428586170292184427381450c3a0e647238e1d1cce3bb409080f1165e1a046d380850f9938763188d350c4a185c73d8c350c452cbe31786151a6a1894285861b0c2e38cc43581490c2205143cc891b027a23040b688af165e399c70e8b1f16b2183c60b8e4312ce210c5008e069d3334d4312850b0c2e18b4273839902da2b1423985a91d2e165c6938e99199a147c5fb8db51a46188a760c62d0c22139c30e839902da18bc59584591d8237543188b3716d213f4285850719c23c043128cd50d3e36143078c67007e36240de8b5d19ba2a2c6f18dc696d32cdc318862d09ce2da474b8cdd152a086c1108ec5163a313472b4a958c5e2a546908e7c952b18c4626827917de3a025b4c62f08b218b42738db116d2301c73e4b5d989a35c410d8ec5163a395e15b8d52980309e46008e851cae188a642cd110c5a18543178c190222045c30b861d08b23b7c0a486109a23052c30a4aa982223b4c22c86169b53396c6d44a8395062aa466f4d2382f6348c73d4d05980e092c68286249cf72cac73d82390496090c3128d1119bd39ee0bd8b2b1cf639a4068821f190a09dc3128d118a163a12734c25b1cd22f72776c62f165e38e458f8eec9a4702ec6914cdf989a337c58e4bb99982066c6e74cdf843209e25edc61717b6337a5a8cb5117712d4e5a9884c97732ee46884bb7976e2d726ddc5fb1b7531460be8c509c47388c30e4e418c0e390262ec60118b935de6bb861c9c7b0f8471e4e1d9c3a185a713c41f1c4d3416682862e974730641f54c17868e305a680cd010c212aae60c8aaa9af7051430e4eeb8c5e14647754b2b965618440a486149c0f239c5a88bb91a2222ec30d8e071af62e8c54a8b53106e213c4308bb716ba22e46b38d61168e339c425885f176a2bd445b8d691a6e2d146e9895f12e634e46ba8b431d8e256c4b7898b1aa22ecc6ad8b41176235ac6b18ef916922a9a729c62312ce394c7314ae7881e3752595cb2b0c322b9c6fe862f05d235943184dfd978a37f472c8b2b0c321084748861b08863b8c3134e9195ce2cac30c8e910c2a2f14313814b1d1935965e282f31ac93a466fe8b2b0c321084748863105da18b43138ed51d3a364276aced50c1e33fc30a81111bfa2cac30c842115ce18c4176862717222f146a3862d09ce0e646838d0b14820ba45258d0f140218bc34d8e331182396448d88af1d220c1c31189670292362c1a7840f1b9e37542c883cb088611747518e2510d61f343128ba9182e2a9a76accff0c2a044431882ed0c5a2cac30c8ae7178a189c6a385af1bfa10845c88cf509ce0e646838d0b14820ba45258d0f140218bc7198e0719ee396448d817b115e3a4476a87991b22362c75f8b21069e103c54a8c291b9e375474085910796110c22e8bef09363a8c57d886b1c3a239c3e68c07048608e458e8ba119da381469489f51cba0b645de4b2b827a185260bc4df182d388e1c78e8e9cb3069c6fec61d028a1852732c9731cca259a666cd87199a37f264ecc071b352fde318834f19c22fec5fb4ae78c2a2b9c0a5862c95cf2b9c64e8e591d2e388c595861d123616542cb8de69b7718c42d4861d08e6165c30884210732139c6e08f010bae36ea6f3ccff0c2a0444060817b190a18940a487990c2233dc5cd842110d622bc5e28d071d22189c50083991b22139c2858de71b0a362c7008f011d02188c4b3834f166a2c5c28f8bef177e08b47108b210c62342c57d8dc714962e941768c07048608e454a8a411b7a397c687844308ba3a8c30d88e70f9a2e847028ba7163a2adc7298cdd010e022c6724ae78c2a2b9c0a5862c95cf33fc30a811115cd390631384e718b92b9e30a8e59165618740a48c9d1a6a189c3128611178a139c62e4af9968e339a5cec62506a20d4c6708b9d15f2336a72cc6151cb2052c3164e5999fe18540888e2319fe05ec74b8615018205243088e911656187431383990842139c6c5834f1b22361472c862f193a2f14739862515ce39046c6862317de12c425982e90d32388411686311b3616745758dc704fa11cc2d48dc116b2373c5828b0f1cea361c693808d011633ac616846717be2e2c6468adb07d52c3e31885a908e62c3c58a8dac960b18c458283f7086a31fc6784b058c6216a45828e7518fe2c42573cae709f63c0272cc13d0c29388e30a813d0c312cae0a28614993b33fc30a81490c2232745958e231cb20bb43184e59978a39643134e23993a33fc30a81490c222cac30e8421178a3a443168e230c620ba43178ecf08b2165c5e583cf0c4e139c59e4e2399fe18540a48611178a39643134ec18c3a18bc76784591db1396630e8473084237041cc83cb1b9d2cae0a2861496932d243074b3d9b7a362a64ec615027a1862680cd010d5232726b2ce8d0c4d2ea65a88bb91a2222ec63088e71ac22d1c673861b1c0e35ec5d18a9516a633dc3cc8b2117422ea44278861176e2d7445c8c5f1a6e2d146e9895f12e62ecc6b28b3d1762362c208882f1086358a5dfc9f513ee14bc2908f0099ff) (ReplayFast.packedGroup 6 0x334e09e861495cf114430b4bc18c220e642158bd71b163a041aa8b9e97bb18b40a586149777185c5dd8bdc9de32f7c7784dff9bfe2f0274ecde11d3a2b9a694cd291576334a5aacc070496091c5aa4cd99a522aec66c4ae78c2a189c30883991e0a2f9c301845515ce18b42cc84e7184635ec6c54ae7829618525fcc62d0c322b142d4847317f135ee6bd814515ce18625bbc3db08de2dda736c61702e2011c7368bbb0c2e05c40238d9d19e6366a76fcc19022a3b7a680c40f1b152dbe31685fd085a2dbc67a8e7c9c5b031405a8e2c9e0b3c143134bc19576373a621cc4d188608dc6924d778c3a10fc6bb4eb79b0a00a475b4ce999d22f02698cd3117813b862218ee09af704f430a4e2388d2388a683c45918ed3ade75b860e97832f045e28d069e0b18547828d7b0c12052c3164f059e0a18b40a586149e0b18540a28f050c36340460084251d8239cc6e08631055e340460084251ce637043188b2b1d8205fc6a08e830c4a139c30e8399191e3c1430d8d5718620b5c5548d2108b2142c11b8c850292052c3358e3f0c1e017c5ad8d2517de363271fccc1084a0e64554861b09ce2bf467a8e3f19ba2a245b38e451b8d370630e83991b8211cc72d4d5796563b040bf8d0109ce30042128d410c3a0e647398c8f17d6188c1168c491b1a2fbc74186251c0207b4782861b0c62355c6aa8279047e313405b8cdd024205245b380831b22369c6c28a871b8d355e318861d165630645548dcf1b2e33041358d571b513a0e30e81ef048a3a0c16b845915763212647c61d191e31e41f084591b9e2aec6184e739a0218741cc8d411e0a186c600842509ce3b040bf8b2b0c2e03040a48111048e39cc6488d9b0c1e2d646708d5505ae0abc55d86311baa16a46fc814b1a8d35060a28b2b1d8205fc6808c01084a3c1414684e71a823a5c1438cc51d1a186c3188ee319720abc147861d18ae189476d8dd51cb71abc6e74edb8c622cac6608edb1aae396c7004c5796563b040bf8d0109ce30042128d411d2e0a1c6a38f050c363a3431882af1dc60a346628cb918ae18746f1828f03de091461e8aa908b235c457d8c8502422a346608edb03f2350a62bc61d0b22323c63c8dcf08b23304661826d1aa532e6318861b0c2e03046288111048e32e40c48bdd1b9e164462b4ee38732051430e4f059a0230042128f05028a3b8a782cf050c2e367c0a481111d8205fc1238caf0c1e03046cd8b591a0230042128c2909ce2cac1cc846919c2355461f8443028a3212670c625073233842588e7f17b23c1a6cfc61702223b040bf8247195e183c6808c01084a30a431284e716563a5c1438de31a82351c2d78d9f1c362de45fa8bef1b1a01b46704b7996f218926cfc61701820444760817f048e367c5958d7b051a300468084e71d1e10946f18bf517de30145a683991b8e05246f44e8f9af60e6421284e71a820a1c30b811102fe091c657860f185218942c58c8f1d1d3b8e30e843f1dc5338627d850519c23a2a5bcc1451c3612c421284e70c3a2de41ee83e70b123a74755869f1b160d3c5cf853d1942336a614cc291c993a3e74b8e9d1d2633bc23484b1084a139c6e78e8f07ba0f9c755869f1b1604cc1a78c87173e2d64783c53d1e0e3602755c42509ce36447558cd5068e2e7c5ce853c9c9b1874771839908d210fc6e78c191ce5300609e86189853185c0878e729a3f0b0c6aa4d01829218426aacc4917d6188c1168d549d8318540a28ec09c7f31346b88e3e9d1718447458d009d8318bc7608d1f088630a430a4e3f9c7e3002614cde1027a052430c8ee30c2132161cc84311ba93b862108ee09a3f18540a2861c99d333a43184d019a02347c66a4ec19bc21854760813d0c313b0630a8ec102921842760c6151d82139c0a5862c9d833b0430a8c850c3605b43178b2b1852393474b8efb18ba052c3168dc31cee183c71e8c9300be349c0aa815b04da354a73bc61b02da052c316859707c2052460c8e771a6a38d262ec615028a187277dcc291d821854642861b02da18bc0a2814b0292187477d8dcf08b22bf430b860f007a3174779862495fb370c2078e8b181938d631284b10a16336c29e4e4d9d8218540a58e4c985318541cc81450c393b0630a8ec102921842760cc851d82163c30a862f028a052c0a4861d0c5a0e642a984e70c4630a42cb8d8d09fa142c71a4c29990a18540a5862d0aa6188c76081450c3a139c1cc81490b1e18bc7498c291b193c1e2498cda985313f42858507185218947838f009d831854642862f1d8205140a581490c5a184477d84590c2e1844273861b02da2bf40238ef295fb184462e862499b7184466d8afd1a2138d63128f0119c238d475c4ec18c2a051430e4d119e02338471a4c858c2a321409e8618990b321468880570c222d9c30a861b02da18bc5958ec10c5a1094273812f028a04a430e83991b222dcc53b8d8b1b0a188c1a7822d1852371c742827904ee383c5578d21156a2ae458e8b3708b22f6c0408ddb1b4e329416d8dbb19d92cde30d862f19b237546948b3715113b060a58614990b344402b86110c2a18bc60c8111022e185c30e84591bc23bea688c6151a2204f430c4d118c2a186c3178d110c5a32146f0813d028a19ac0a4861d0c220e642738ec10c2e34d43128e990c62342c74b8d23186a188a685c6311496))) (q (q (ReplayFast.packedGroup 6 0xd042cb8d8b1a8e103c6778dd498ef33143088d7b0c260e3c6f08a410c5a3c1430a866b028a04f448d8c770c3237645e58dd51aee2ddc76c861b11ce3bd455d8a4b19d2189c273850f1d02311c56e8aff1e020d045728c7d1b153c06308862d0c4e139c30c8d7b0c260e3c7808337154e2c6a57fc61315fe2c0475a83cd18892a9e31386111af6184c1a0838f0c5a139c6238337183a2a9c19f88af16ce3c142878e1f0c1e3a045f78a0119821854769861919ee230442187cb0f322b8c5998e3b0b5e0d545788a731afe33d4611849b1da2371c2ca8623180e34847538eff1d7a33646dc8bff1b0e2ac46938b8302d60a8c4348a75164a2e6c0da8c3918c629c45458a7b17012aee316861b1dea18446bd861b02de2aec1748cc11e0a184c1c786151da618b431384e70a1e3a0470f8bef0c1e2dbc11b823f17d22ebc311802915052dbe313850f0c5a139c7408bef1e0a0e3c7698b6f1cfa3b3413d82210b2e2d6c6264ef599823c143088d7b0c260e3c30a8ed30c5e0ba455d816f1dea365c6248245047e18941928d9302422c1c621821b1d662fbc6f48dc69bb318b430486269deb18bc55d84691de92d6e30d8b5b1bb201947278dca998b33140a28614998b18b466286090c4d33163168de10c2235ec309838f198a185c63b8f05026204b4099812b1d2e2f2c6ea8c191982185409e86191db235dc3188d290c5e0a3455d82e91a06325c6f18c23081e354c7528ab91be1325e27386269a5318443168d2909ce189a694c6310c2a330460c8f051d2e18446bd8613071e18b46f18c2317da16bc2078ea51b16361419e83370682371c3078b1b0a0634a46818c9706ee36545ac8325079a36243128db1037a09141748a9f169933166628b030c3204c4096812b1bc23a346778e971d3a189412586110c5a18bc2fe8df30c463a4c6bd861308ba0e3c7118c2b1a0e375460c85910b1a366c6608c9b1dce36c45ac84df192e140c71b8b1b06e2329a746c62d198a18bc2fe8d7b0c26117458186191d2e18441c78de11d1a30ac76c8c190c62189c5c884e716aa33d46e84e8d828a1852662cb030c3204b474b86111bc218b41468627172218246628e8d19ea327465c8c51028a1852628c2470c6218446bd8613071e3784711861b18a233045dc8dd518323c14734827e9973327458186191d2e18b431386090c223a346f08cc517220a340968d7b0c260e3c6778c770c2a388c65c4c9d9606186474b862d0c4e18243088e8d05d218c263bcf0518ed2c0e09e86149c6f0cf419b860f163638dc2818b031b6234f464e4c339a122e6e5cd8c3316a621845db88b918be34dc64a88371096217c63688b71a7235d469d895b16a222ec6308d6115f22ecc6ad8b4112be357c7328d6b1ca62cfc7308d6e9b2718446bd8613071e364c7728aa49e0b115c2288f050c2529ee53d80e895cb184c28b83411b252b863098ae115ca0cdc5b04eaf9d5e186470686149d3b18bc74e861308ba18047754e6592be3992717c60f16ce033c7174ded9bda0fba6bdce9d0c5e35ec67f82470c2a189c3088dcf09ce32c474e862f1af633fc0c08bc507323c142158beb1bc608b47388c2c97d73a743178d7b05d218c45f586270c22373c2738bc507323c142158be71c2a31246d9851f1b2218645fc85a11e0136466bd86270c22373c67f8f0508562f9c6c88bdf0c2a361460c80c11c1538566bd8f051d3a18bc67f8cb1030204d46164beb9d3a18bc1798d7a9b9f3a743178d7b05e618b25efce9d0c5e35ec17a8cb11d3a18bc6bd8cff03022f14308862707323c14215861517be139c6e78de3048e30b45f58e149b9f3c14308842b0c4e0e646bd8bc51b9e2f7c30a8f050c222f9c2158627073236446c28d7b19fe3a743178bc505d22b9c31884730c3203047054bdf9af63a7431782f30c5932c674e862f1af60bd46bd8e9d0c5e1a7431882bb19fe06045e286110c4e0e64782842b1962186c1598bdf04ea380430a8b95043608845dd4e019af63a7431782f31e0a18442158bc50c4e18b42738bdf19ea370c13a869d073218c4658861b1796373c22885e91c02189430a821b1cd92f7e7828e9d0c5e189c6bd8bc50d3a0bcc3088be708560e6431684e71b162f7c30c8d911bfe18546928aaa97bf184431684e70c622f7c1cc842b157616a45eb8ac5182a16845fd4d259af633fc06086149bff3a746bd862f0c223c142158bc51bfe186409e86149af735ec0a286149507185423484730c622a0c6924d7b9af6189c3088bdd09ce1824782842b1d3a18bc66986191c4e186c0ba8e291bc6365c6188c490c2a2fa47404e299d3a18bc3138bdd0c123c143088cd30c32389c30d817508560e642738bd717ce29dc6bd8d911c5218546c28ae71a3e091411f8237048e189430b8b9f08a237046ea8631198204d46188beb1d02188c5f78cdf15072a0c68b4d1f8c5e365c68f8cc295cf3b4c0888ae69c533a74317862717ba1824782861119a61864713861b02ea0e642738be71af638a46638cc30c2e095431284b1178135ee6bd81450c292fee5ef8bfb1596312c3184d7b9e0a1844215862707322f742738d7b17ae3a743178abb0c2a2f7c3048be71c4e32146e7861b19c6114460c82af1de2185c31885a9182a2fec2d085c519ea16145fa8bef048e09fc7168bc11cdd35ee30c813d0c29) (ReplayFast.packedGroup 4 0x2b343138a0117e232047258b1b0b1e2cc45168c329c5718c430c8ac50c2218b42fa8b6d161633d43118d3114822934687862f08e616a467b88c11af6184c1c787cb0f3238ac1288c4f1c1218947438b5f0c1e0cf424a8a771b160d3c60d8b0f1d5e189c5008c751c962e6c2588a2d1a1237dc5678ad31b41351e316861109ce189a63bccc51af6184c63b86171a8e18bc0be8c3f0882352430d4eb79af63adc3094c3f9af6184c6f0862d187e30640d18c3b0c4d30fe63b8d47198a18b430b862f02fa352417482470c3630fc30a8d7b0c22184c1c78c4915c23784335813d1b3618645ac8ef708d236546c9834106e6361c6fd4d479a8e186409e86149a8f31dc6f08d4719a23b7c0a286149dbf189c6bd861308ba18b42fe86170c223b7c2738d730a1e3a045f7838f188e30ac7708dd51582186c6608ad902d62fb46e18c2319ea165457d8c070486092c11c8cd90c4a38e461a8b1d16722e8c6f68ddc97db185c0b58cc10c22139c6bd8613071e2fb42d7840f1b160cf419b860f183a2c6c5898e9b17fe2c041578d3d1a0a366a668cde11af6184c31685fd0c22189c273850f1d02117430b838f19a23904311862519de30ac6ea86150b1e2bf46068d851b8638bc6804cef828a18526a3c6110c5a17f46bd86130c4e139c22e838f1bc2)) (q (ReplayFast.packedGroup 2 0x388c76c847319c63c14229845d196e3064698862f0c2e18b46bd86130c2213b4764860f048e366c0218c370c4934c64218d3114822934687861b0c2e38cc60c88af10d6239c318861908e618b42d4861119ee23042fa8d7b0c260e3c3e587990c46351c5b68ac51d6e33d45858dc71c563af45cc8eff15be) (ReplayFast.packedGroup 1 0x615029631dc0a2861c98ef31dc0a4861498ef18543168c770c6217d466286111af6184c1c78de10cd6051409e891b0c32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000020001000000000220000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000020001000000000220000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000020001000000000220000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 57, 96, 113, 168] 0x1000000000000020001000000000220000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
