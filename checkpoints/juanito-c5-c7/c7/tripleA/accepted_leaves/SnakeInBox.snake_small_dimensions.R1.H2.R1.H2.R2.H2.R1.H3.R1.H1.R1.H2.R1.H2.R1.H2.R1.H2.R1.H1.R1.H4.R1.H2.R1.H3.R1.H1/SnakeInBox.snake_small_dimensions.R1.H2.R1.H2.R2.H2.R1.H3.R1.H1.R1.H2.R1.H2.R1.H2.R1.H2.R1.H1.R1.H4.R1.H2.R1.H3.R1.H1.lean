import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1322540c815)) (.fork (leaf 0x1ca2b452885) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xc357f2fc)) (leaf 0x1f23045c899)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1e2304588a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd9dac356)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1aa34c2a853)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217428821) (leaf 0xd159b244)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3105209411821441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb8569236)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x43)) (.fork (leaf 0x1422744c891) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe35bf24e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 11 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x10f1f5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xca58d240)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1021f43c841) (leaf 0x108609264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f47c8c1)) (.fork (leaf 0x10f19b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xde5b524c)) (leaf 0x1d236464849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1141df)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1d232454889)) (.fork (leaf 0x15a2944682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ae2644b817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd5da4246)) (leaf 0x2023045e841)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15222442809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc216424819) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x10a20c02803)) (.fork (leaf 0x1c62cc51883) (leaf 0x142854))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x1298a2)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 2 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1b235c698c7)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc21741081d)) (.fork (leaf 0x16e2a453827) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x11318d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xc6d8630a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3e871) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1101b1) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a26c4988b) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xdc5b124a)) (leaf 0x1b2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10317b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a43c869)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1aa2d44e895) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x123896)) (leaf 0x1822fc5e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x14e25c47887) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbad6e238)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7f07e)) (.fork (leaf 0x1151a1) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0xe65c5250)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 3 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 62 (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x10e1d9)) (.fork (leaf 0xf21d434839) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1d22a452829) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x139842))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcdd94242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12621441803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe218428811) (leaf 0xb55632c4)) (.fork (leaf 0x17a2d452895) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x42004)) (.fork (leaf 0x17a2744681d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xe05b9370)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1d2394718c5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023f4768bd)) (.fork (leaf 0x115197) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd7da834e)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13623c4688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc057923a)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x15a2a452825) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21a428831) (leaf 0x12a8a4)) (leaf 0x1181d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 11 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 4 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1e43a865) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x820e410819)) (.fork (leaf 0x15229c51827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1e23a458871)) (.fork (leaf 0x15a2344280d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x104e02262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1e230458831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdb5af24a)) (leaf 0x38c3986b0ce18e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1021f43085d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4748b9)) (.fork (leaf 0x13225442815) (leaf 0x125643274))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xd259d338)) (leaf 0x37c3005f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb9d6c2d6)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x70060)) (.fork (leaf 0x1822844c891) (leaf 0x140850))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f236464859)) (.fork (leaf 0x1ee1e43b837) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf21dc1c837)) (.fork (leaf 0x15229c44829) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x121812)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x10e1e9)) (.fork (leaf 0x1021f430841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb3d60234)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x110201)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x132e5e4ba))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c)) (leaf 0x360680c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1ca38c51863)) (.fork (leaf 0xfa1d43685d) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x107145) (leaf 0x1722dc4c897)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124818)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10d1ef)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xbe57523a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x5a09406805)) (.fork (leaf 0x15a29451885) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21b434831) (leaf 0xea5cd252)) (leaf 0x3a03c0700d119c33048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 63 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 16 5 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1ee35c69897)) (.fork (leaf 0x10c175) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x720dc14827)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x120810)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d2394648a9)) (.fork (leaf 0x1021fc38861) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b62744d81b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xdd5b324a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x15229444885)) (.fork (leaf 0x1161ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xd4da2246)) (leaf 0x1822f4588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15226444885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c629451883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x10716f) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1f21e43a839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe21a428849)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x112a23)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x122814)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x10f183) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11b806)) (.fork (leaf 0x1722dc53897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x5602c)) (.fork (leaf 0x14227c4b88f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12789e)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd8daa352)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768e9)) (.fork (leaf 0x19626c4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e88c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ca2a452885) (leaf 0x144858))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xed5d3254)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 0 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13225c0c817)) (.fork (leaf 0x1ca2d452885) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a2344280d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xc3d802fe)) (leaf 0x1722a44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c454891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12589a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2ac5182b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3105208c11021441004) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x64048)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc33837) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1622a453829) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xcb58f240)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f23a454869)) (.fork (leaf 0x1021f438841) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x11a804)) (.fork (leaf 0x1141b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e460881)) (.fork (leaf 0x1422744d88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xdedb636a)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ce39471863)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1722d44c895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b494))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd65a5246)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1922a44c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11d80a)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11221404805)) (.fork (leaf 0x15229451885) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xe95cb252)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 13 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 10 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x108175) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1c628c31823)) (.fork (leaf 0x16e29c51827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xc7d8830e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc3e841) (leaf 0x106605408))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x119882)) (.fork (leaf 0x1171b1) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xdcdb224a)) (leaf 0x1d2344648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x10817b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1021f43c875)) (.fork (leaf 0x10f1ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd45a1246)) (leaf 0x1822fc5e841)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15226444887) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xbb56f2dc)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c629c528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe6dc638a)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 3 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21d42c839) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x19231c24847)) (.fork (leaf 0x1d22c454829) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xced96242)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3043085109211421841802) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xb65652c8)) (.fork (leaf 0x1ea2f45a895) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x4e01c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xe0dba372)) (leaf 0x1b63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1822c4568a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x13225c4a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd85a9350)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc74871)) (.fork (leaf 0x15623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xc157b2f4)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xecdd2254)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 11 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1f43c875) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2a453887) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e234458871)) (.fork (leaf 0x15a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc5d84306)) (leaf 0x1822f45d83d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c648a9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x105603404))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f4788ed)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12ee5627a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdbdb024a)) (leaf 0x1131c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762ac5182b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x2023e474879)) (.fork (leaf 0x16a2744a885) (leaf 0x126645274))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xd2d9e33a)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11c808)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xf3)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xe5dc4250)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 2 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 36 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 9 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23644c859)) (.fork (leaf 0x106a0b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1021e420839)) (.fork (leaf 0x1622a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a626c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10915f) (leaf 0xccd92242)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e438841) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214424811) (leaf 0xb45612c0)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x116201)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce38c51863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f23645c899)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd75a7248)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1161ef)) (.fork (leaf 0x3103205409011221842008) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbf57723a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b428831) (leaf 0xeb5cf252)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 8 2 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1e43b857) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x820e418829)) (.fork (leaf 0x1622a4538a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224447889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc958b240)) (leaf 0x1fa3045e8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc30841) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x19a31446885)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128649490))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd55a3246)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13222442809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x10a16f) (leaf 0xe7dc838e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 7 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc21742884d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a2644a885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xd0599244)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x115183) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb7567236)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xe25bd24e)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e2304588ad) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1422644b819) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xd95ab354)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc257d23c)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a624c29813)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xee5d5254)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 11 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 5 2 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13a2540e815)) (.fork (leaf 0x15a29442825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x2023c474871)) (.fork (leaf 0x19a27446885) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc3d8023c)) (leaf 0x1f22e454899)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1822c454831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12581a)) (leaf 0x1ce32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13a2644a815) (leaf 0x124641274))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3105209411021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb85692d0)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc3)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xe3dc024e)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 5 5 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe21b41882d)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15369f53c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1141f5)) (.fork (leaf 0x1a625449883) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xcad8e240)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f23a464869)) (.fork (leaf 0x1021f438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb355f2bc)) (.fork (leaf 0x10f1b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1422744d895) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xdedb624c)) (leaf 0x1d232444849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1422744c895)) (.fork (leaf 0x1da2f45682d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16e25c49817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd5da4346)) (leaf 0x20230458841)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x15226448889) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xbdd742e6)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x9211404805)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1e21c437869) (leaf 0xe8dca252)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 7 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1b235c69897)) (.fork (leaf 0x105175) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2a453827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2444780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3e861) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x119802)) (.fork (leaf 0x1161b1) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x13a26c4981b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xdc5b1360)) (leaf 0x1d2364648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x104a07) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1021fc3886f)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44a885) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd3da0246)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18e25c47887) (leaf 0x10f617268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbb56f238)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1171a1) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0xe6dc6250)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 10 2 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 3 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1f21e43a869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xa213424845)) (.fork (leaf 0x1d22c454889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a2644a893) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xce595242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14621441803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xb5d642c6)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4c018)) (.fork (leaf 0x1ba2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xe0dba24c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1722dc548a7)) (.fork (leaf 0x1e2304588af) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023f45e87d)) (.fork (leaf 0x1422644b895) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd85a9248)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13623c45883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2a452885) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e21c434851) (leaf 0xec5d1254)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 17 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1e43a855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14226410819)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2023c458871)) (.fork (leaf 0x19a2b44e88d) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4d82302)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4788e9)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3605009912c25044018) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdb5af35c)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ca38c32863)) (.fork (leaf 0x1d62b45582b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd2d9e244)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x12e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xba56d2d8)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x73)) (.fork (leaf 0x1822844c821) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xe55c3250)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 3 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 15 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1b23244c859)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d22a453829) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x121892)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021e438861) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb4561234)) (.fork (leaf 0x17a2d459895) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x114201)) (.fork (leaf 0x17a2844e88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1d639c71863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1822e450899)) (.fork (leaf 0x1de2c45788f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x124898)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x114a27)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xbed7623a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11e21c07807)) (.fork (leaf 0x16a29451885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e21c436869) (leaf 0xeadce252)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 63 1 3 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 4 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1e43b867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x15229c14827)) (.fork (leaf 0x1131a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422444788d) (leaf 0x11d633270))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x120890)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021fc38841) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x17626c4981b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d21a424829) (leaf 0xdd5b3364)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x19231444885)) (.fork (leaf 0x17a2c45688d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e2644b887) (leaf 0x128649276))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xd4da2342)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19226444885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xbc571238)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe7dc8250)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 10 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e42c839) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x10413f) (leaf 0x19a32c2684b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a25449885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x122894)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x113183) (leaf 0x10be10266))) (.fork (.fork (leaf 0xb215429815) (leaf 0x11b886)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe1dbc24e)) (leaf 0x19a32c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1ec3785f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1822f4588ad)) (.fork (leaf 0x1622b454831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b22844c897) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd95ab248)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1e23b474871)) (.fork (leaf 0x19a2744688b) (leaf 0x11662526c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc1d7c23c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3a06c0a813)) (.fork (leaf 0x16a2b452885) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xeddd4254)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x16e25c1b817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e23a468871)) (.fork (leaf 0x19a2b446885) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xc458123c)) (leaf 0x1f22e44c839)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e230458891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xdadae24a)) (leaf 0x1ae31c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1f23643c859)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x2023e47a879)) (.fork (leaf 0x1aa2644a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xd259d244)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb956b2d4)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x6604c)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x128820)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 5 6 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 12 2 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f236464899)) (.fork (leaf 0xf21dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x820fc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xcbd90240)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x2022043e871) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11a884)) (.fork (leaf 0x1161b3) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4004047e0f81e038060080)) (.fork (leaf 0x13a26c4a88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdf5b724c)) (leaf 0x3a0680c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1d639471863)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc5588f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x110a1f)) (.fork (leaf 0x16e25c43817) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd65a5348)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x15226444809) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x11d88a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3a05406805)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21b434851) (leaf 0xe9dcc252)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 7 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 128 [126, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 16 4 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1be35c69897)) (.fork (leaf 0x10a175) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x620b414825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d45a875)) (.fork (leaf 0x15e23c4580f) (leaf 0x138840))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xc8589310)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc3c841) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb0559232)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1762744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xdcdb2362)) (leaf 0x1d2364648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1021f43d875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1131ab) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13225c49817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd45a1340)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13224444885) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbbd70238)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10616f) (leaf 0xe75c7250)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xc216428849)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13a25449885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xcf597242)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3043085109211421842083) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb6d662ca)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x54028)) (.fork (leaf 0x14227c4d88f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12781e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ea394718c5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1622b454891) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1b22644b895) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd8daa248)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc58871)) (.fork (leaf 0x19623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e80c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2a452825) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e220438831) (leaf 0xecdd23a2)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6585308)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1021fc3e879) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc788ef)) (.fork (leaf 0x10e1b1) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd219424829) (leaf 0xdbdb035e)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1d638c35863)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a25442815) (leaf 0x126645488))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x123816)) (leaf 0x1822fc5e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1da394668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11c888)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7c078)) (.fork (leaf 0x1141a1) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xe5dc4386)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 59 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0xf21dc3a839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x820fc1e83b)) (.fork (leaf 0x15229444829) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcd593242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021c430841) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xb4d622c2)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x118201)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xe05b924c)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d638c51863)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1822f45089d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f47a8ed)) (.fork (leaf 0x110197) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd7da8248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc768e9)) (.fork (leaf 0x111189) (leaf 0x114621440))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbfd7823a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a2a452885) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x12a824)) (leaf 0x1131d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 63 1 5 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(bitC h 3 1 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 4 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1e43b837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf21a41c829)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a22844888f) (leaf 0x11de34466))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xc9d8c240)) (leaf 0x1822f45683d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1021f43c861) (leaf 0x132834))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xb255d2b8)) (.fork (leaf 0x1762d459833) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12689c)) (leaf 0x1a232444849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1101df)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1b23244c889)) (.fork (leaf 0x1da2c45682d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e2644b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd55a3344)) (leaf 0x1822f450841)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1922a444885) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1201c02803)) (.fork (leaf 0x1c629c51883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x129822)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 10 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1021c430851)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xd0d9a244)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3105209411822042804) (leaf 0x10c611420))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb7d68236)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x60040)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe2dbe24e)) (leaf 0x1ba3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1822f45c8b5)) (.fork (leaf 0x1822c456831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023fc778df)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xd9dac248)) (leaf 0x3883906a0cc19031461044)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1e23b458871)) (.fork (leaf 0x19a2744888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc2d7e23c)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x420740c815)) (.fork (leaf 0x16a2b452825) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xeedd63aa)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dea837cb9f173a2ce45018b3aa0e341b48388b48a0db41b476a8b32a0db41b481c8b22a0db41a48368b12a0e741948395069a0ca41a45805065a0ca40dc5765065a0ca41ac8308ad715b22b345678abf15562a944f28aa6a0e741cc834906d20e23b5481c8b9b1d9e2dec5cc8b8517062c045898b2316662d245b18b43168a2ce459d8b3116422c4457f8af715f203542d389b49d9f41c4832903720d241b481c8ed520c63b3c8338b4715ae2d845768b7d16022d745898b4316462cca838d0711daa2cd2838d07120722c92838d06d20e22c52836d06920da2c12834d069206e2bba834d06520d22b72832d06b20ca2b02835cab9206a2aea833cb6b20ce2da2839d0731daa40e4838906d206e41a45bf8b8116d22dac8318b611d9e2d1c59a8b25162a2c145778adb20cf2b344f68ace9d9f2dac5b48b3914022cea831cb6b16d22d3c5028b50a0e741cc83690711daa40e481b906516ca2d9c5a78b5120c62bbc5828b15164a2cd45a38b4916722cec5998b2316262c045768ecf15822b5c5668acf015615d44d94ecf95723b3c55d5063a0d2419456d8add159e2b047b88abaa0e741cc76a903920e241b481b906920ca41845a58b4d16722cd45928b1516062c1457b8aef15b62b745668ac300362a94555506da06e41b4578503795ca40dc57350739daa41cc59b4ed5965241045955073a07241cc5935039963240e458d5073a0e241cc58b5071a0e241b45838b0915ee2bc45728ed515cd41ce8399071161541ce839906315e941ce839906715c541ce839906b159541ce839906f156d41ce7638ec5154541c6831906d15e5418e833906315c1419e8359067159141ae837906b156941be7628ec3154141b6831906915bd418e8339063158d419e8359067156541ae7618ec1153d41a683190651589418e83390631561419e7608ebf153941968319061155d418e75f8ebd1535418675e8ebb1531417682e8e7ca0bf39ec82ec9cb1cf141468288d3ca0b7414469d5059a0a234e282bd0511a6d41568288d34a0a734cc828c9c11a61413e0048a4f001541360048a4d0015412e0048a4b001541260028a45000d411e0028a43000d41160028a41000d410e0048a150015410600289fd000d40fe00089f9000540f600089f7000540ee00089f5000540e600089f3000540de00089ef000540d600089eb000540ce4e689c313b940c64e589c113b540be4e189cd13b140b64e089cb13ad40ae45c800aa05322dc0055027916a002a812c8b30015408e458800aa04322bc005501f915a002a80ec8ab0015406e441800aa0332204005501790fe002a80ac87d0015404e43d800aa02321dc005500f90ea002a806c8730015402e438800aa013002c4378008a00f002c4368008a00b002c4358008a007002c4348008a003002c43380089fff002c43280089ffb210c0034ffb9082001a7fcc83f000d3fde41e80069feb20ec0034ff39072001a7f8c837000d3fbe41a80069fdb20cc0034feb9032001a7f4c817000d3f9e40a80069fcb204c0034fe39022001a7f0c80f000d3f7e40580069fbb20240034fdb900e001a7ecc805000d3f5e40180069fab20040034fd38ffe001a7e8c7fd000d3f3e00387fb00093f3600387f900093f2e00387f700093f2600387f500093f1e00387f300093f163eb80029f871f540014fc18fa6000a7dfc7d100053ef633580029f7719a40014fb98cce000a7dbc5e100153ed62ef800a9f6717740054fb18bb6002a7d7c5d900153eb62eb800a9f5717540054fa98b76000a7d3c5b900053e962db80029f4714c40034fa18a5e001a7cfc52d000d3e7629580069f3714a40034f998a4e001a7cbc525000d3e5629180069f2714840034f918a3e000a7c7c51d00053e3628d80029f17000c28c80009f13000c28b80009f0f000c28a80009f0b000c28980009f0713e40014f8189ee000a7bfc4f500053df627980029ef713c40014f7989a6000a7bbc4d100053dd626780029ee713340014f718996000a7b7c3a300113db61d080089ed70e7c0044f69873a00227b3c37b00113d961bc80089ec70ddc0044f6186ea00227afc37300113d761b880089eb70dbc0044f5986da00227abc36b00113d561b380089ea70d940044f5186c600227a7c36100113d361af80089e970d740044f4980120d6c0054f4780120d640054f4580120d5c0054f4380120d540054f4180120d4c0054f3f80120d440054f3d85e6001279dc2f100093ce617780049e6f0bb40024f35859e0012799c2cd00093cc616580049e5f0b240024f2d858e0012795c2c500093ca616080049e4f0afc0024f25857a0012791c2bb00093c8615c80049e3f0adc0024f1d800a0ad40034f1b852e000278cc29500013c5e14980009e2b0a440004f13851e0002788c28d00013c3e14580009e1b06740004f0b83360002784c19900013c1e0cb80009e0b06540004f0383260002780c10f00113bfe08680089dfb042c0044efb8212002277cc10700113bde07680009deb03ac0004ef381d20002778c0e700013bbe07280009ddb020c0024eeb81020012774c07f00093b9e03e80049dcb01ec0024ee380f20012770c07700093b7e03a80049dbb01cc0004edb80e2000276cc05300013b5e02880009dab013c0004ed3809a0002768c04b00013b3e01680009d9b00ac0004ecb8052) (ReplayFast.packedGroup 6 0x40ba8cac8a1114626dc0d38156a327214418889c6a32312948c7c3b108dd46362cb80cb1379462e0ec86f3137d462625291879222245c23551859342266c4d289d12307110c2375181939e44d411181ed13a211c448b915ea2ff271413e8a3904fd45f613e89c4a2f720a441380b4a2f3244448b846ca2ef26e45388664a2eb18440a089baa2e705841d58186a2e338148248e06a21b1934886516f871a0da27b4c9b91ed23dbc0c6516d92aa273a8b5c849109a40ba8b4c1a90d0626da8b3c98d13a1429634b89bd044642928b2d0810a8a14fc8b1c0d722c3018c4d8515f92a62a444a7515d904e20b44e2915b85560d0a8a4c05d00aa274a8aac40b08d5454682588c922a145164e889891fee263a89ac22313a208744dd8929044a44d44888995048645144e49155112e26dc8a481d512a9456601f9106a2af3d8c8185149a2aa22544e282ab112e26dc4e88995137624a417187250e3a26d489780fb136645048a48ecea2ab455407d8725136945564e889bb12522654488895712b6291c0eb89b32282257c4c6872510aa26d41828348a2a7208440d902ea293257c42a898ca28700dc27089b0a2a31dec43c4f379d9e0d0c7998f372059451689a8225043a088c12189d1132a26ec4949145047e07544db915114a222848a189c512ba263c8a589c8a2a327444dd8929136e44044ca891112b645448199149139144e61d989b8a29327444ca89bb125225744c788d111be45244e2882703ae26ca8a8c9d1132a24444dd892912b640148a888d711c227248a489c5104e44e44d95149872245228a8c9bb13a224a480289951222256c4c4898f1fee450489c89b2a29f03f42e289b49fd33fa47c9902ea29b3fa48175013936e06b40dc89b90bda18fa8a2c24313a2265448889bb125225544ab9145202606b439189b8a02727444ca89bb1252263c8098a89138a24448a689b703a60e6c4d989c9229640cc34c86d90dae3eac2bb86b6a29b27444ca89bb1252263c54489c5114a450c4e4914b91a2237c8a4c2ab07f9451e4dd86990c2a1b628a2c9bb125224444ca895512be25748a091391365450e880888b206545064dd8825103e44fe817869b0aaa1b5a89ed1012277183c819513983a6075c4db8957220244de4458897206544d637886e1137e08744dd51338766069c1fd51318c861924819512f83a626fa896c4c7136144ae15989c8a25324c449589bb08562742893c393072a26dc892c4e50c6d448e4e4834322430c1418089b50a16271a88fc5fd0bce40ca88ec9b9023e061288dc44512c6274288cc9b9031a445e0ad81612061445608c85ff1371444e4dc80d503ce063a888c9b30aaa14d42c4510f89122742886c64f02ba40cc885d04d2061442616d82d52059441e4d98039008a26c4882c5450b05440e24389d0a20326ec30386990db143fe4d189bf01f6272287ec9cf12aa2a2c4a950fb8502271287cceb91d9143de75b8ec8a11342246e350f5a1123712879d0891b8543c68448dc0a1df42246df5087a10e31ca876d08718e143ae8438c6ea1d3421c63650e7a10e31aa872d08718d141ce8398bfea0df41bc5f550e3a0de2fa2870d06f17cd437e8378be4a1bb41bc5f1503ba0762f0a86dd03b1781436681d8bbea1af40ec5de50d5a0762eea838d0711761434e8388baea0db41b45c950d1a0da2e42834d06916b5433e8348b58a107420c59f50cda1062cf276aced5165d432e76a8b2ca07340e458f50c9a0722c72832d065161d41f683e8afca18f41f457d5037a06e2baa862d03715d141ae8358abea18741ac55e5061a0c22ab2860d061155542fe75d8a96a17b273448f50bb93861e2285cc9c30efd42de4e686a0a16b270c25b50b3938612d2858c9cb089d42be4e58410a15b270413350ab9362008c4ef8024a153172c07b89b2a14f009c4d850a5937a110c0ad81bf03fd428e1c890a185560ecc0d683faa13f088c38889bca13b03fc07d89b3136a139429f8582a13727442388337090d42664888956a12f225c4ab509589b626c2849c9cf0dd224a44a84f2b86863cac1a350918c12184c819508f938a09641508278a11b06940c2508b87860f2c81850899b7640fc6de508798ca40f46334ecf868a2722838d06d172e41c47675085969e2d4483fc0a1014626ec8168569208a40ba836d06920da41fa838d06d20e22d8a834d08320d22d02836d06920da2d12841cb391676420684089b50a86153c4d980911361420604a808f136215244d9507f96be2ddc5bc906316b141a68348ed5166141a68349039164141a683290691621419683e906515fd41f657b8af920ef41dc4da85050a1a26c403589b8a0ef019c03789b10a1226e2839d06f20e62fb2837cbdf20862f82839d07320e241b45ed8bc7179241ec8378b7b16c22d8c5a78b5116862ce459d80a90ae626ca837d03b20e64194834903920da3b545ed907b17ba2f0c83c8baf172a41bc57f8b1120ee2c845988b44a0f72f245e38b6914162daa83ccbc9178e2e745098b9ea0ef419483490391daa2f245e38b95172e2e0c5c28b7716be41bc57f8b1116422cc45a08b39167603442d189b4a0df2e145c18bc9178e2bdc57c80d30b4a26d2839d03b20e62f1281dcbb720762ee2839d07320da41c45d98bb5173a2e7c8378b4316c63b3c5ca90759706283c5c24ecf9d9e)) (q (ReplayFast.packedGroup 6 0x419e833906b15a640dc83e906520723b54841906316a941ae8359061217e2a5454990c1154a2784553503ba07641c48688b851706434c5ce8a0f173d4cae99589b718ea06dc63b532ba65626e463b867b18e94cae63a916918ed4ca699489b30df63342994d18b19a14c9e99389b9043633e2993ccf9264e1c544de5327a52233e2992d325137a4c9c4df8d09044a341a992d32513a234243a28d06a64f34249238d06a64b342491e8d06a64737848228de2a643272499089b51c260c2470853219c26464c708531f9c7e412c720531d9ca24b14727531b9cae413c72c52f5a5ea26f474d911b1d314bd674d921f1d314bb67438e8925da485e90b89d0a5db4bb497a89cea633466c8875301a3f24c02791c9b501b6035c4fd8343068e3cac7918f3b20594c5e894892922054c5609c813113a54c4e69f876f1a814c4604d809d13a54c3e2f68636a61b24a48b6530b93763ccc79881c4a61326fc0828256a33f08348cf5209a412449a983c6d713754c1626f89b0a607271c3b685070f954c064ba846aa5ff095c4df52fd936a41dc28391e9011626c297dc9b924e64bca96cc9b904324b6297cd049205d4bde34e81bd13754bd674384211d114bce1d9925ea52f26d44e380db01ba41dc4f39296a5e33aac75752ef93661e8c3d08586a5db3a1c8948e88a5d739fc8fc8e80a5d327448fe92b7137e1d1c12b52e783b6273a972c1ff13794b8e2c389b2a50726c426485871f364a0a970c1d5137d4b7e095812713a54b7613989d2a5b704b409e9030a41b0aa490652d993720ecc15982ab03124a644e252d7877240c2952c49f25494b564dc81ad25a70ecc0c652b7a56e2742968cb4f0abe2d42967c3ff1eae0fea966c1d5139d4b2e0c789f103194b26600861118054b1e30689d4a4bf26e492f818ca53301b494c52c5872a0e644e788a313894b0e4f380daa58316b496052bfa57e271a960c9c70b564afe3e48a870f8d4af617b82ff20594aee25f89b0a573088c10e822513a226ec95bc92925514ad64e8921725514ace16f89cea563259c39452af84f6278c87d52ada06e41f2955c26f20614aa64c789d0a54f12ac952c2df06854a8e26c84bea543274c01a8156a53f34fc3be8d40a53b35546ab826d04ee274a94dc8a122bd4a664e3907700c64a5e3e592958eda26c2949c3431e420ecc2355291841e08244dc871f137d4a3e4da89bd249e03740fd820108923b948165275a4ea49ba946c2ab24fa0d0a945c305076611ba944c18102fa0ffa943d049250b1554941c55d205d49e693c926ea50324a44c9527f830e288c0c7527d85a60b64927527b932227428b4c1af22d226fa93cd275136149de4dc81b30766062293ac9c714ba1f3a939c64f02c626f2938c9d113162a144c8526f8f92271a936c98b13a149ae45188a1226626da934c585136548ee5378766a48f491c91d526785ea11aa932c5c31369498e4db85ef09be18da930c3ff07f63dac7ab9030a4bf26e44f48188a4bb229444e8402a4b70c5418d902ca4b326ec36c8a690da1495e0318113030949568fc843322bd494e0e489b2a4a326dc27288a10c6d449e1c89127138942a6854923f01b9493e05e80c3205949364de81fb1dd607fa925c135025240c2924c7ad0f6e2752923c2350e6e26f2922c9c71fda3fd43e751078b06441c27489c4a4871c6c4df52418b8647a491fc305139148f61178237137e48ee39d89baa47301b406b5237903a208c8175235819246348165233825e04cc4e95231936a03644ff80daa45f26c42648a5b0981485e90b8937137548b64da806501b148ae14189c6a45326cc17289cea44f18e40a09225829240c2911c9b309ca209c2c1522180c60c1406b516f881209848b751c9a39226ea90fd21f089a274290fc963089626f290ec9cf113a44a44ab521b8692272290ad21513c6429a90cc957139d485e8948429139d48564d88ee11dd20092909c0e1136948462c689b2a41f253c4e7520d8fc6271a905c1ad036a26e4904c5ed136d481e34b869d240b07f44de508d9372045484652038cfa1a0434489b9136e480608a8184a3ff136431b51fd93a2266c4948739131d47ee10b830508d547e62068917139d47de4dc89b501b6079c0c451f5937204548f9c063238d47c64e382a123df096414151ed938e0a1451e8286a3d7273c44d894ea3d3035c4da51e793720edc0c251e5811a021c81651e3a00e3ffc1e791d913a147864dd86970e861b6284cc9cf0dee42628efc279138947761dd846ea3b7235c4689032a3b3237c4709032a277181c89d51d79362140c8eac76d097d474e46d88d5206547465128470a39f0a8c1fd51cd823217dc4db5013836a404a8e5c1ad076612941fd51c98d2e26f289ec9bb227a1b628e3c215035a0ecc0c251c590520bac4e251c3939e266484951b9a37237ca8e0d1b91be146de8db8e4aa37f46e46fa51bda37237da8ddd1b71c9946e66f690471bdd46de723904d1c9146d6224820708e146ce11489bb0452088c11789bd0d2e1b5a8b8d1711c1546c68b88e08a35f45c470651ada2e2383a8d5ce1d064e387a8d4ce67079e39a28d3c3fb07fe3d2c8cd51a593420bd44d2899b13a20ecc220846ea347088c12b51a1a0960da28cfc3b308d5467616184711e7a40b28cdc3c5077a40c28ccc20d076646128cbc5390aa2) (ReplayFast.packedGroup 6 0x4c7c98e537ba6f646ea98fd31f236d4dee71e937aa63f38ec98f5381a7024df29c1d38326fd4c8e9919320a7374e6c9cc5381a70246b29c1d383235d4c8e9919170a7374e6c8d85381a702380a9c1d3831c014c8e9918dfea7374e6c6fe5381a70246f29c1d383237d4c8e99191b8a7374e6c8e053819bbe4e029c1cddd27054c8e6ed9322a73737649cd50539a36414a9c4d38926e54e2e9c59384a71b4e349c353a3a7464e7a993d32726494e769ce8ce327414e9665d93a4a10f421c9ba50eda1da4e52875d0eb272d43a687493a8a1cf439c9d5532ba656313c87250dd9796437286acba121a941968329082a19343248665065a0ca3b52864d0c9219541968329038a193432458690c715a24312861d0c3217e2aa2a22c2e326a6271287cceb121f23ab47558ea921ee3ad452b8eb2a5234a444de8717136a1c3410b89bea317462c4d986eb13761c1c4e78705039e26da941d2831365460651791809e473c8c4e452418b964902854d0a91369441e88389b2a14b0854852509d820a42728a0ca6d2281444e50691129e6f3cdc4e45443a2ba272297ec50b25f94d562f69354a67f088c99f5257a4ae26e28b7d04b22dd49ae44d926aa8831c2c4df5255a58a4952952d2a5139145ce8b989b8a87f4b14453543da0ee143a850c4a92141428e25090a2a4ff49fc4dc523ba47626fa8e3d1c7137150ee8208084a87340d40175437840226f2a1ac1fb137950ce0e289baa07b40f433654318cca26e2a17c767137d50b638489bca857061c4dc542984f62712a13c98913a150964c389d0a84700944d8542182ae26daa0fc6d3137550764a889cea83725644e754198db626eaa0bc6d91375505636a89baa07f40fc3ec54138f9a271aa08d0491089503e3e389c6a81b413c45d507f813241faa05d04705a1502624289d0a80f07e44de540589062742a01c48b13a150063e589c6a7ff1f3c4e353fda09621e29fdc4c113614fe60c689b8a7ef062c4dc53f5831e26e29f9c18513714fc631f89b6a7df10f44e7515fa2be273a9f6c953139d4fae1a689c8a7d318e44db53e78c8226da9f2c637136d4f8e31d89b6a7c316d44da53df899226c29eec4c513613cae79589c8a7b7036c4da53d98b0626ca9ebc58b13654f5631e89b6a7a703744da53d181be26d29e7c34313914f3614489c6a79703644da53c98b1226ca9e3c02313614f163d489c4a7871e9c4e253c18f4a271280cd025203144360b2910ca77f26e49a1818502c2056c7a69030a77b128c15283faa777010426e89b2a773273c489888f2431446e3e289c6a43f487c88d89bca76f22644469032a76b025c04f902ca76741144064fb191ca238c4ea5019a0323ec290bc9b70dba44ec31f5129a252485a9d8c9c906024ebe1528342a0d741ac56a53ada0d62b4a995d32b18f14eae9958c7aa7534cac63e5329a65233529d3d32919ad4e969948cd2a64f4c9c67e53a3a64e33fa9d0d32719f54c969928d0ca73f4c94687539da64a342a991d3231bcd4e6e9918de4a6434c8470b5399a642385298fd31f1c854c7698e8e52a6374c6c72d52eba5d63a0a976d2ed1d154bd697a8e9ca72f4cac63f5395a65632029c9d32919b14e469948cdaa71f4ca466e538da64e34029c5d3271a054e269938d04a70f4c946885385a64a344a9c1d3231bd14e069918deaa6ff4c8470c537da642386a9bdd31f1c894de698e8e54a6ef4c6c72e5375a656320a9b9d3251a294dc697a8e9ea0df41bc5fe536fa5d63a129b6d2ed1d1941ce8398c16a24b26dc37a9124a6d7192c3229032a6d34aa41938992a253108489489cea6cf26e40af805924fd4d9622183b3092211ca9b1c30d088612442385361937201b41dd8184a6bf26d417d80c301b94cf6895933ca133265484c535d8be617b44d889b900c644729adc9770d6d4d6630285eb20654d5e07d89c8a6a74d4c4e4509983ae07240e989bb136e24a484c5355937217dc2f99161238d4d4e41582e713654d3e4db889d266b1a0431b534da69a1c944da933508b2118c232871d0e2626f489a934f136603cc0d68256a6a324a490c534f905a456a9a6c72313714cb64db85f326594d2e27184d513a94d2607f89b2a68f24a44e85345a27640cc2f2863aa68706244dc4fa19f4240ba974c11d0226422c8cd92e8a683227445283faa67f087411289d1137624a44c64fb19f6240ca99ec9c901fe0d0a8adc9c901f6456a99dc5f30bda17dc4d889b900c6061a99cc06313714cde89d8640a66b273c17493350e4a26d299ac9c908b2118c07d82ab06854cce34c86b6a663274422189bca65f11e44e890c125694cb64db86e523fd434e2fa85e323b541c626189b0a18308ac3a389baa0770d1c4e4507d9366160c2c6881f104a41f283dc9c9069628fc1a450379366271426d87a90b0e1dc483ecf99205d4186063902ca0cf419c5b95073a0e641be837906120d2420c76a903920ca41f481b906b15a62b3c83d89b7207626c401d8acca077418483490831daa40e4832907d206e41ac5698acf207626cc26e8acca0f7418483490831daa40e4832907d206e41ac5698acf159a40ec27389b2a077418483490831daa40e4832907d206e41ac5698acd20762f5c5e390cf015a2d3a830d06120da40ec5eb907b16e5418681d8bd921b62f5c83c8baaa0cf419c83190cf16e9))) (q (q (ReplayFast.packedGroup 6 0x538604489b0a9bf3b9476f9432a9bb018c03689c7136222fc9ac54cd936a01b49b094cd2855536e6c08d7d1b36365ca6cd08329af43946e98dd128ba4e6c71990caa2bb128c8ae54d58e5e1ce499854d3839e26daa68c43f088e533e4e88735137953360b894cb83ea4f6aa64d4012532531e33093f2a98b1cf43989330a9872724953c2ab254d53067b09030a97f420405992e29fa3446ca008fd11fde40baa5ec44313a2476c9545095936e287ca104f05a22a3da492589bb25b627244e790812832507c7d68697225226f422492e725c63c1416a82df296642544e24f058886274488a8f69249626ec4e489cf093e0c1490f93ef24364f3c22d8f0f27f24fcc88c8ed31e0a018c02f813913a626c4194860523b649c2a5dc7dd278152e684080b127764b8aa5bc9bb2832507c34b8929266152d622189d0a77700ec9dd89b09ee73dcc97154b38112024c81654b19392496ca57d109243552b6a09901d223552ae9488723268552a627f89d4a7534ea46e653aba7563732a53cd751b2952966ba8d8ea0a735146ad50579a8a35829ced39d20ad46e68dc9052a74b4e7482953a799464e9a8d7d1af27494de665193a4a6574cac645537da6fa32429c3cc1f187146ee8dd8c3ea193307c61f539597ea301a86ecbf518194bae97590dca1ab435486e53a9a7524e5e9cb939526eb4dd48649387237346e48b8d171235f46bc8d6d1ad26fb4df48dbd1b7237746ec98ed31d26f24c6e975931aa153170c85454a3a3160772832d18b03bd518e9488726a5d7419c975506ba0d6518a9d6d3ad20c9433e9d690cea0d34eb483454a1a75a518a9d4d3ad27514e5e9d69396a72b4eb49ca5375a75a4dd2864d3ad21914e1e9d69386a3734eb48dc5171a75a45c28d7d3ad235d46b69d691aca6fb4eb49be51b7a75a46da8ddd3ad23754c769d6931ca6f34eb49bc531ba75a4c6a975d3ad25d54ab69d692aca6df4eb49b75067a75a419aa4fc74d135d52763a687f0a937218c3c7549990c61742a4bc8630ae1525643184bca92723ac3f7549191d61e32a47c8eb0f0152364758656a91723ac30d548991d61442a43c8eb0975521649c84eea907259c490548192ce1a8aa3fc9670ca951f64b385a0a8f7259c25c5479847a0cc2a3bc23d083151d6197832ca8e70cbc024547187b605b2a37c3db07b151b61ed8124a8d70f6c1345469885a104aa33c45308a151964b288e8a0db25943c55069a0d241b2a31d0691719433e8679462a55b4ab45c4536fa6de2e22832d0651711518e8328b8ea0cf419483350c7a18e3a9a9b8d3711d4951868638ea4a0bb39bc82e545f9cda417281cce6f2071511e7369038a6f74dec73250cba19639929c0d381288d3b5676a9446a8bb4e04714545b9daa38a2844cda1211143366d090cca8b3367c86654579ada3612a2acd6b1b09514e6b68d86a0a341446a95389a0a235429d0d3a11aa14e3e9c79388a70b4e3c9c251bfa37e4e12a28cc9d1965513e64d8cb2a6ef326c65a50879892421a9cccc49273141ce8398c30a1b741cc61750d1a1a2436a836d06d26ed51368689376a55b4ab45b75065a0ca2dba9b7d06526dd512e7548eaea1872a948615449954e430a9b6caa526d94316553936ca63f4c7c7315383a7064312a23d3831c554e6e9c18e24a6474c8c9cd50bfa6463882862d3231c4d4e6e9cd8e22a0cb41945aa5069a0ca41a2956d06525594dc674b9370a18f3a549b852f59d264bd282ece7720b940e673a905ca0bf39cc82f537b9c724dea865ce3726f54e066eb93809dab37549c050899b724222866cdb7211143d66da90f4a10736cc87a50f39b6243ca872cdaf21e543c66d690f0a1df36ac87853a9a75243ba9d5cda721dd4ea69d48da8a72f4e5c6c853a9a72e36329cad3951aed4e5e9ca8d72a6eb4dd46ae5395a6ea3562864d0c91a8d4dd68648d42a0a334bc82853a19a5a414282dcd2b20b54c96694905aa0b3349c82c539f9a4a416282bcd2320ad41566909056a70f4e1c82a50539a3a4152864d0c920a54e1e8648d1ea71333dc9c4538599ea4e229c5ccf327154dce678938aa71b33bc9c651c199da4e329d1cceb27454c9e67493a2a37346e4993539d99ca4c9a864d0c9273946e68648ce6a71f333c9c751bf999a4e3a9c8cccb272146f66649390a727331c9c951b1998a4e4a9d3ccc3274d4ca666093a6a2e345c499453a5997a4ca2864d0c9274945c665f90c9a19232828d7cca52193432464451ada1923232843cc61210d4e666319086a1db317c876532198ba43b2875cc5b21d54dfe62c90eaa1d3315c87450e798aa43a29bed37d21cd4cae62890e6a1934324995537d98a643268648c36a36f30ec864d0c9183946ee61090c9a192301298ecc09219343245f95379a1922fda871cbd521c5437e5e990e2a1c32f44870531ba636437a86ecbcd21bd432686490dca63743245e750db975a436a9bbcbab21b543665d490d8a1af2e9c86c52eba5d6435a86acba321ad432686490d4a5d72e94864d0c9170d419e8648b8aa0d341a483350cfa19e419a864d0c916d94dbe5b890c9a1922d4a956d0c916ad41ae83592aca75b4eb495650f79d6643da976ceb521ed430e54990c2a6db2a54861505da0ba4db282fd05f25d9417682e936ea0bf417c975537ba6f64dda98fd31f26354dee9bd9378a63f) (ReplayFast.packedGroup 6 0x3eb47d594169f5f3ebc8964f999f324532a33d4672161541644d91c2a9df3ecca0f5473939226d403682a11e4552fe02c942aa0e326c48388a5d27bd4a4e4949306a62b44ec9f4550385660a947bc89c6a07b4a144979306a98f41dca634f79938a136c3b693c0a78b222444a9032a9ef2724a7d82ab1e724f3c79594f6a22b25dc23554c9922622547f3c76b27f942a646c88d320654df69be8719076626e29bec75926f953fe1be8387206152be4db889f22494b0e45f90329e63387484a8e1ea01b39a48ec8e66a6fb172c4e485c3136a0c149be94c3138a127c8068a6b0e3a1d7438c870b0ea211ac8aa89b9137a47e48b286b725ee3cc44d88063258652bc4db84e527cd3cc64dc85cb1392170c4da83052986271453584db230a4b0ca5793e6a30b41dc0368063230952be22484431372272424f85c3136a0c142e5921f24824f6c7918ee1295e493c0fa80c103da0a7c1589109287e4d0c90d916703423ccc79886c113a650cc0a389baa9b353644d8537da6fa1c2c4de5185a5761db44e34f739ee64f7a9bec7590e324df28f5c9cf104e47aa946d28d13913dd615589c4a6fb27242e189b5060a273c9be9187088627448068a6b13723dd48c289b129fe04544db934f113a16048af5185a30a3dd2919c9bb063a48cc98551858b9627242e189b5060a4df44e789b9201a45948c387510b9627242e189b5060a273c4dc8a6b235a4b0c03689c7297653ec02c805f00c641dc22189d1230a1124223921f22ba069c1558397241e45b49e78f2b080e23d4894892712520b6493e8f1b24da26ec81690a910aa0ca48208ee31dbe48cc81794df0eee07a411892bb27f253ac9dd8117022250e413990309eeb26e44e485c3136a0c144e7937d230e110c4e89185201a29ac2e5915d241e45b4962892712523dd44d894ff00c60454a5c94cda4a227127bac5cb1392170c4da8305137245948c38449201a3dd4961913320ee018c03682ab138e2714a6cc4db23a93dd62e589c90b8626d4182915d22ca29ac2df89b724a213644e293e7055652e49e78f2b20ee018c16c82e124fa4f7c81692e321521adc7da8fa31eea3b9476f856b0e1642dca40856ea6fb128c4e4509590ae42528d6c9b709b24d3aa28c38f070a40c2917d3fb0efa48baa26ce6911ba399a98dc9b72062492c1c29420a0d74c7483590d721c22fe498d90dd18464324873944d21be2fec6078c2920de436c60a8c2b210e31149909451235a31049bf8c99192a4df46578cab194e4e149c89393274e4e849b991c1264e5154a6c54e59226223c8a854d9a64a4e7c82a8d4d1a9635246b38d631abe36046be8d79219a36746cc94d8a45f48bc9ef9501a776477a961c9b927b607d4a158a172685403653889b907662724806849f25861c2c4de844313a2112453889b9239a1d443ae871d0b8626d418285cb243e455423594ff136217ac302950129ca476c936943f017a172c4e485c3136a0c1438589bd0892403424f871d22aa487c3a884430eba29c44dc91cd29fe26c42f5860513a24b0c235950129ca476c936943f2082533420487590b9229ac2df90a927b641dc90f84430bd618144e891db255249b47f389c7136e26e48e689c9060a530c0d3839329a627149fc911913761f7426d876d02c641349ac94dd29923f4488a93c51ef21b2c81e9248a87f27248169109063e486aa72c6050bd610244e4849f136e110c4e8844913724734182921f29ca530c0d393670726534c4e283fb08064fe488c89bb09b644ac1588f0923b241347b0843524e24aa490d8fe7063e216442a94eb205a40d48209237278a4f0485d943f20da22a2a80d00d1392170c4da8305093e1c7421c846aa9ff26e42e194ff1369403653889b90766273c53889b9239a1c2c4de85c3136a4034a8085c30b9627244da830514e226e48e6870b137a53344e39503258626dc22189d108921d443ac875d0e3a487c2f586052976476ca7d91fd24da4aa495a8323063e0ca44dd892526b222fc98a82ab21524f6c949805f00b240b491994df03d2069c9fc500d9392170c4da8305139e540c38e846b258626dc38589bd08862744224844714e226e48e686b30eba29ac2e5915d034e45b4907925507f6100c9f993f9225224a480682ab053e0ac403181f503d207c44dd89c5136242a426d85eb1e5252fc2be94731ec650cca6f94eeaa07128c4e452c38e1626f453889b9239a170c4da85f313624b0c03181f524fd54064d894ffa586018ca7ec1f5285553de16c902ca62b2724182844313a2476c98a89c924fa53daa7dc9c9243628dc81d54f9904a40baa7bc2ab279d53d613091a0a58727242e189b5060a172c96190a8a8e73c244e7844303d246140f889d122da4764894892907aa26ec1ee947329ea5084a198ecb008d53d650c89b6a9e7406492c54af93923bd405b94aea8cf519c11d5315938a226c3ee890ea977271441389c50eda226c26d94baa5bf4b7c98a90309dd73bac7739432a9e3222449693eca9df029c81654ed84be40b284ac855205d3c167b58402a97327244da830509460aac7915115936e4454a5c8f05212953ae191832913a553a66c587b51b11536e6b48d6528b2536a7f9c9c70ab64a144ea8ffd1fe61f6c93754e7910a249490c54e58946069c9f9936100c6271c4d8876d138a538e155839707f5)) (q (ReplayFast.packedGroup 6 0x589e2f6911cac4b233c9fe5623936614f426c93d8ac4341dc28593f2ac3f098c3b789c49daf362c3dc8d88a157508c8558ed713a553d61c494f4a20b26cc26c9104ac3b044408b9030ac371da49d950d1a1de43c483ad5c729493c667668f1913a541ce90f896d08dd552618289c8aac7558caa45079a0d2438c86f907921ad436e83790db183630648398c011436300a834d5bb20d22e7c5ce907521a1571e6d195c71b493f664e48df9288a37eaad1ce61076a397a837d06f2a6b54d44d895a3136e2fc408d8beeaa6b54d44dc8bf10c062fbaad1cbef2b462fc2a9acbef239a2fc2addcacf2b762714a9a89b709d62b32addcacf2b7626cc0218accab772b3c566953509ce26da839cc1320e54346a5090d0aab35564add89c49fbb3f747ec92baab4341dcad0561989ca4f62ae6d5572b9a26f2b0bc9272839585690f830f08dd584e9c1937b1c5e38cab08cb4f244a2d42b07d21f08e5583646088c32c0e271ab05cd3f04c63502b04c9c509ce1364a9f825913613b468f48ed127a5581e187846aac0b059c4de5603886e483a98cd31913a158069c3932aa78f139c26c89b104b24f1a7cad3dd1f2a4aeaaffc9c905420c0c9e7556f925255ba9d7c9c9288a4ebaafed3af139148fe91f9442ab3b4b3cace83fea75f0c0c9d755fb872257e615583faabef0ffc51c8402abeb23c447793e4abe74a1497155f1a4322a248b650c1a47a4302af7c1e9268557b626f93c0abd71c2c4de55e9a58a100a91cc30f2471579e4e786e7125a5072af2c9b9075605849a153f1a59e4efaad4c9b72b524fc289ed2cf07fe0e1cace55afab5e44f2ac3cc8f2b0d559e4de81bb2acd578e96e90faabc34b7495755df85460edc1fd55dda23226f2ad5d5ab136d576e73495191ccd51766b48d811b36420c8668dd328ba536c8658d491c6641549cd93271ba24ca48728ca71b2e323c6be90e71ac630f46ab8d550f065502ad5c5ed2b555466a8c908aabb335e46c955d79aae28d46aa55d59a7e09946a055d3a6f24e92ae0d4a1170a2e0c2cc95c0aba32e142cb8b82ab9f323c65355cd986a44346195173a85645cc0ad9030ab972d3c0508b50ab934efc1d5903102b6044c9fa55c196d6433cae08b4eab8f362c51d8d88ab8b4f8c2f985f72b8726c403493f2ab832dac4d990cf29422d445c1918d20fd56fe4e8903323b624cc95455bd82be016c9a1536da6da12c486155bb9a7e1dd46a055b991221dcc9fe55b7a85228cc8be55b5938e26c43be90aca02f49b480b9166a66f4cdc4db55b3910e224c81950919806424460055b19aae09c46aa55af8dba26eaacbd5972b5b493c9ed55ab936e1b7490b913b2b5329849f353378dba4cdaad3cd5f1af141fe2b1907eab4b4db425990c2ab4747342f889b8ab4316cc8f453d5936e4f5453993e4ab3f442c9b5559d9eda40c2acdc9b727ce4f94449913aab334f9c53a93e2ab2f0be4185902cab2b17d42f19032ab272d3c2b18b50ab233d84a1455858b325612ac7c7dd2235563649486e72431562ea979446ab1342448279174ab0f329c6a49329264e4152a6bd0571afe367484190531af63664a6b541ba836273aac2d2350b26411c81755839ac635f27decfbd0d155606442892d2431473e1cb91ceaaff016c03089d2aafb028c81651c5a38a0b84abe941ca83745b453b941aaafb22844e250c1a182274297cc56925f240b2abac6172ae93ebe4d8876d1f5e475aab4c9b70dce44ecab4557b9f3a3f94817557998064b6c6004f999ff23e62abbce1d1c3e0c5c18f902caaeb18548195573a1de373aab8cf53206155be4e88223137955b61e383bf206155ae2cc8593205d554eaa989bea2c714ec8b15569936e4fc452c93e8aacf056c9725565917a231c89d5563876e271aab0c9b1136a14dc9f08f9f27bd557e96e9428aabb511ca30555b8b1e16544ea55599a7e096c6a05557986a058c619555594124bfaaa9c1ad09364bfa7c9c8a11ee93e5e7cb8f92a58f182c9634f939f264c1aaa8c67f22d226e2aa7c9b5249e4f4a8b2d1650a7e26d2aa6d19b211647f2aa5c64f0c9a40ca957d2af138955264e382a323dd551e0d38397080d55164da84fb27c216442ca902eaa572274a9555438f625032aa0cc3526d630caa9fc9c50546477aa9ec45b08ae100aa9dc9b510923fe49f0553989460e5c1559132aa6f14fc2a29161136954d656693bb159d54ce64292f7190d54c61d984a305564b3aa97ce692116399aa96cd8b1b12542c3d789d4a3a739a48e98e66aa574b1444d952522b22712998c7330e7e4cc2a94cc03026e3002a93c321053a4faaa92ca192841548e4de815b037650daa90c40f04ba468296ec26b25b952fe4dc815f297d48366e5920d1b91547e2a284db27b154769e49225814e02948165115a3f244528bad17524493bae9858eeb205946b64db87010be646b2785cf1b13760304927930b1e1604fc4e9551b93a240c41ea9519a0864762765c15f02b6274c8188f631ec250cc7659428aa2f3d7c81855038556540a9a0c8a11eea4d02a34d1df28523c9ca8a90af28d20f5aa8acf611e320f52a89d3cb2a2305c4a1b51ef938e01a48f7550f939e244c44b920ea03726dc4e7888b283a406c9f8550d970a03145c1550b9b161eec6c455099aae09d46aa51efa3de271aa83cef9244945363bb92ba9f5b) (ReplayFast.packedGroup 6 0x21347e48fcb137e208cb0c909d276617042de891d12365b5c0d683b325fe11cc93081e90fbe4d0c88d865f2db7230cad556d7936e271cacc86070c1e5b5ab64c9b10a065b22b6cc4d92da55b5eb2f92c3281d5666acc89b6adab1afc9f356d39362140c95d56d1888e11cab67d2c5113a4282b66c71113795b2e44e915ea587232496156a7a88e5a9ab64c77725455b1e750955cad5735e46bd96ab1ae15b166d190571afe367484189c729ae59c46ab8d551ba243946cb94e92a5a1e1c81756c3939e3a3c4888ea128c15b06172944522bd5afe89492c527dd5af64d884db23ad57666af95d89fc74f0c7f193c0ac3326cc29f92372c315aee4d8854d09be475aa01d4091456500aac3d0e72b0e536aafdc4ab2bf55ae608a89b0a627575498989c6ad6f36943e18da2ad6b372c1578dc8aaa355440dc89bead6742fc71a56b1939e228437f920ea7af4f5c9ec540593a2440c5299404ad5f0fec5298400a7a34f444da56ada78a256ab55cd6f2bae414ab54c9bb250a5052b53d461289553be4dd892929de4a4ab52c0bf20c154d6a9a9446ad4743d4b388dd12d43439487995c71b255a7e1558ecea7a34f4450691e8a217059c885569d9e5e4abab4dd285283d5a6618f9698a5274a4c4dd5699862e4254820902cad2f170c29e93d8ad2b0c1c1828301136a271c28194acad2707544e74ee79dce40b2b48c9c905560b849e7568f83a626cab46c9b30e064f62b45c9c905664f3ab44c2fb23695a1e948896b2c1d5a164d880bb1dd202dc4e98033214d5a0e0dc965b27ce3ecc89b5653a8b2366c8418dd31b2e43946e893811b2643bc6e7938326f638cc71a8e2d235642fa87cd3811c5e272473893831c664dec87c931f1c6242fc8d589d12896594ca3050f99ce240e4a3090f928963a8c8d492f51cd6417a7eccdd11b9e4e047ec5235970a2e0cae892351379442eaa0966d2215580699393a319c24de4b3b9600a31b2e148c68b82ad0338c4b3fd31f1cd559f64d8944900264312b3dcb4f01322d42b3cd0e12c8159de61a8647186559c66e99381273659c2b39d6731aad59d62a0902eace71e0c6aa5559904e4d269a489c8a17327144e3825b21714f5e53493d6abab5754aac89b0ace338cc865566f980655d46005533990a321ca99869f137959b661a8c332cd7191c0b489bcacd326cc9348a6325c5599e1dd846aaccb482cb2d56639c6640e4b30ce31263d3e964d985591f4a48427e0c9c7258e597c27d92beacbf182c306924922754d8e2f6935d042626e27c8ce712352511a7dcd2c713aa3ee49f35493a2ea3002b29d3831fb238cca239039263e39a4718897f1c3e42faaa4c9c9094a552410b9653136644ac07d87250e46595c4dc565393661bd4b29912b09ca085caa484a5139203ec79593cf26a6524cb2b8f23137241dc538870f137a3e444e38a8726c64aec4f3954f27a63c8416d8471139e07b4450965ca6c74d4c84086b52a9e3c8416d9363139e4a6c4e84f91936644ac07d8217094a552427286f5279e4d4ca499657137229c479190771f2201943e089b10a8a4aeaa49ca670b5e4f627c8c4a52256552407d8217279e4d4c81d89b30dea594c27296571e4626e483b806514e21c3c4d889bd2a3e15147c892e325763e9c3ca87710ee617342e794932cba4304111821d13a226ec94288552cb6597c9f193e522761b2c33c8961284a3f043f4565f83aa05548e193bcacbb4bfc0dc8a1d27c9596e0dc81b527c9596651389baaca71d7cb295657936a13947919165230b018c4d885f32309593e840853f22ca54dcb279212acab0c6c767565384a6092c38c89b904a226cc37e912b09ca594c9ec9353279e552438d89b4aca714fc8b295491369594618191e8ac9f0bfc927564d939e2284413920eac971cbc39a89bb083e274296bc3a925ad592603489b0a3cf479c9a18efb2279591e365941ca2af3c048ab53bd87624ef2b22d29109321c2c38e8719137a26e4221928aa6731c6c38c93391369590e9628433241d421e4db870323fd438e4e387dd257e446c7fe8769205d41ae3f293cea3a3474423a55c1887e0ea423a56138cea0e4c4db55a393920c5490d551faa3e26ca7eccfd92b46584aaddd5bb2b81535ead18fd929ad536ead18fd929b551767ec95a328b954d6a9a8fd92b76568c83553839fb24e0a991cfd926454e5eadd9535272d4dd6a9a95bb26e945c6a9a95bb22e146deadd9535236d4c76a9a95bb263941a683490e2a1b7436c8435399a1b64e629d6d5bb2759433eadd90cea55b56ec956536fab764dba833d5bb20cd46eeadd953523754ea6a9a95bb27514376a9a90dca5d756ec97550dfa0d2437aa50d5bb29413b567ec8ed4a7033f649c0537bab464dea9cad5352729432ead190caa63f568c98f545b9fb2516a9cdcfd9273542fe7ec90bea35f54d4add91aea37356eca9a91b8ac8354d45fc563faa6a2fea837d06f182958f68378c12a23b0fd41f5911cac7742049ec513da27a0fea8a1d143277626daa8bcf6b2a2d58e693189b0ac6f47e44b4921f08e158d637b89bb12524402af6c9c50eda57b2b19d357104e273c25693aeac631f743ef83faac5f26e4034908ca8cf273c40f86e9125e43f277bcef71e72519c11c562d80ca0c3c8f4562b8f661eac4ea4f5d9ec63d7420351579eda455ab14c37f1389)))) (q (q (q (ReplayFast.packedGroup 6 0x26649a857259366273c40f93c91fd643f2b91d0c128314d1e10e8223268e26eab90d0770a16471ab8fc9bd2b0a501ab0dd16b2c3553c6a7889ceae03272416b9700ae3b2724a2293eb20f60aac07a89c5104e26cab8dc71b2c8a26d2a11c8cf2991429e85389e328455c662519340abe357c44e7571788d20cd41ff5715876a232c23752d3aaa219d496989b8ae27272415582e109465c4618293ceae1f227490c570d872e0aac1d98406ae170eccafb5709a326213c2374ee7a872274a79dcf3b1e663b9a89bc9d1243e273c37889bb29aa24a48fe96352432237c89b570788fa2742b82c2a1279d5c0eaa881a5285d5c064e484930636486ab7fc4a3251554764e78929133645b291ec235247a26ec3a389d0a76b4ed4a8e556f8e1e55bab7ecf231e1e486a827d04f25b55bee4e48827288a26cc07a93ceacab152cb0d52bd89ba151490856f981ea5be495e82d72ca95be64e4903b279e0b7492d56f7a88612bc4e456f5887610d423556f3a88a2722b78c2df05ca271427289b2a95313eca5456ef81f60d3ab76c9d122ce2a3ca125193a3260c4c4da557593664a149e4504fa09e55d2b75d24b25b6505ab30d11727e94e5e6b895d71add5b9e1d89606a7030eecb72c30108d55afe92c96bf27c541e68ed9144a29f1df44d84f4d9e9a453c4d952b788864adaa67c4410892533a94ad2952575483686092fe9e930ec48c45085927a188ca0b51fb895247ea856d6cf138959069be85c3139226d425490e1860a11c282ec9b3103e15749e4545da6265172765cf091d953fce2ac8ff29e173bd478556e9867e5ba2b42cee12d094c7e98f905ca0734c7c81c506fa0de30b2b1fd06f185558f6b1e8c2aa0d341a4b1f50dfa1be58fa83fcb4f16a2572c83f89ba9e9b03dc4da85c7020226fa8a7c5cb229e26faae4c0692b9148be91789b0adbb5b744e44ef788fe3bdaacbd597136945ce8b989b8a4670c649194eeb9e763baab4bd697136558b6b1689b4ac131394b04560d918a5832aded5bd137148e610c9238aa4f549c4e45643a3f2590ab71c1c7137d41ce9489072a22b4a4488a5525aa4a26daa63d1cd298d539630294e4ab4b56944d856d7a83a1b2c9f156d9936214f4b6c56b5938e2134b6489cf2d6a27143b488212767154448a93b2ad6b5ad4b6489cf2dae272417089b30df25b8ab5ac4a5137d5b5eb648e8f139e41147e48fcb1a3226fc94891cd1b4643dc8c596e313662dac0e98a09039226dc60c8bc7137632dc64f90df259256eca9985510e4a2454b1f963d0e223a844e486b70e42303c61589bd19c25b3c34e8c4d184e436caab8c471882513c990937f237e325c6498caf195646f48d8937323824c949cf90511a9e5b5c4e8915f12523f4c8a992191a8235c44cc8d4b28ae42846b481ad07665ad415596911e9a0dfc6c095f725fe5b747678305277e43347868221173a41dc4f490d7257626c487084e12c82302c6118c3d21ce323c6539329264e41546a48d651afa36748418dd3215a42bc239926103da3bfc5c190c3255a43549ca938726564de49d290571af236648728dd121f2373c87794a726ea59ec84250ad9e36274420a841728da51aca379475024642b47a4917f07aa3cbc4bf832aadaf26f44df822322d205bc97f56e3ad92273c4e3884d137e4a448e68541104a1c9448a89c90d6e4ecc3888777137a26c497b8115136e5b3c8af93ed13a244a4111844322d2440c0bb816f08de0cdc97f56e1a5ee4b92b6ec2f508de3ce490d56c9937e12844e3884d252247346d1918b03aa072c0eb89b7183226ec65b89b316d2154439292c90e224b444e48e2f137a3384aab96c9023a044c4f496dd09ca136427389c521460b7cb7096e302ee05bc0bc815f02b20584b6b8c4d206200641c19449241a245441293b2a41b48346b88d19193e54ccb1e8c2b188a433c83c963f181e309c62090ed192e32bc8de9373264a35046a689c52a12359c6c0937f192632ac8d891c1273e352c6b18d7d1b3a420c6e99399289e46fc8289457219a419c86c8ea10aa243dc4df8e912dca47e49d9858117924384b208c0b184630f48738c8f194e4ca499390551a92357c6bc8d9921ca37449c096e708de0c145ce90d5272a4e1c9959379274a414ca5390ef1b9e4e0c71990cb2dd24bfc84f81e713a2512c5c1944d28c24e5ca2f93ab1cd64c8cb3056e9938a03c408183412bc15b9e4e289bf03d24bfc078810325ba0aaca1456e588e611ac9f781e91eca4bfc1a09428adc726fc8e69291138e07544db81d713661544b648721076606b492f56e1937e07544db81d71366139427391cd0aa25b24089811d0e2226f425087790e425b5c1d981ad24bd5b5e4e282df137e05bc0af815902c240c41c191df22fa0ab496e80f104424bfa8b4c9bd0446110c97256dd8aa226fc4e396dd0ed23f7c7e989c50d6e4b8c8518fd58d7e5662b6ec5510e2226f44d989b7137e12844e3884d1f923f2cb6e850b1faa4f9cacc916921460ecc93b89c5104658649d99309123a07a42394fd58aa25b7c7ea85ab27b15b7e35b86bf0b564842b6ec5510e2226f44d989b7137e12844e3884d2dba271485195990c0e183c961911b0fc25b7c35b86bf242216f4b6b889327f95b7e4e389b72b32181c30792c322361f847ea891b25c64f647d396d6adbb15444d989b7138e) (ReplayFast.packedGroup 6 0x2e7429f871b0e221c947178d19137a3384a2c95c50aaa59a490896f31e9a17042de906b2e464ec4b2f55c5a316075c51681d5136e30640e589bb196e327ca9989b32e8e26e462689b5173a14fc3928e2f0e36346438889bd19c2516444f84e52b8a59a490896f31e9a17042de906b2e464ec4b2fc6070c1e16ac4e392c32582446c3b5965eae474a449f493e32aa21aa4b9192feab8b462c0eb8a2d03aa26dc60c81cb137632dc64f953313665d1c4dc8c4d136a2e7429f87251c5e1c6c68c8711137a3384a2c89c925225d3444f84e50aba15642ad95c5138e1f74b0d90e3044640fc8e685e321523fd4ba793e90c1e4b0cb90926eae9f0c9c22189b51372554433893092a7641dca54962127ea214c1dc974f220540fe4db84e5295e5cf4acc50a9936a1c444de8223138e1c944db89c90e3626cc29f92912e8e227c27291cd0bc617d485483b5117e4b0cb99913b209a10249f49551223142a64e387dd136a26dc44f89b309ca42a49f4860b22761ec481f974924dd42a67e489c70fba26d494889b309ca55443388685261255144ea87ab215240fa871c9b3136a14fc2ae89c72c361f742ad85590e2226f44db89c90e364a44ba3889f09ca274487193e927c619c434291cd0bc617d48698ff72d0e58ac81fc9c7258249bc9ff93d9207e52a2b43d55125220ed496188fd209a49c488c84092d0d3fdeaa889d1138e26d47fb88531fea3fe4a5493e1257e4c2445f88fd218256fab0dd2372c3640ba871c9c70ab215744da853f0c1e181c35f92c30d6e47342fa972121c64afc9f085c12cbd57160eb81d5136e26cc29f92912e9a5d1c4dc889f09ca072c4dd918b07765714892932d239a26c403491c6ab8b26e44db95512b8a5cf630e973ca8b35d0498992c92c7a436ca2791bf2742555c6229321192e32bc8de9373264a35345b489b325a2433c86b9069181e309c620937f192632ac8d891c1273e352c6b494531d424a4427290f7232616b42d48bc92422488c9ec8b852cf215742aa8e91246e4eb4605916b1fde3fb486a8c23138e36946c58e1f272a30f41dd9459270e439c237932b191e110c9bc8ca713a2512c9d29329289a518499390551a92359482b8d831afe5aac6cd8d971b26420c87290ef1ba63f646e88dcf28be5a069cd90bf1c665a0294cc0690776589aae0c0c324b640b4b33c41d220540864b09032ae9b07540eb81cb145a462cba690212ccd40fe3c8903eaccf47e44d99747137226dc4dd84e515061acc35a94af2b32484497186850c1e181c7a696f320d62724b9a89c72586599c18289b50b7a16ac960965f2022446ab33d29123f20ecc2355021ae9a07540eb8a2d231626cc4db84e5204226d429f85ad24214086541919313665d1c4dc821323f20ecc235561983da4f6aba6d1f903aa075c4d99747137226dc44f84e5039626ec516918b2e9a183c30386cb0d9258644da82132a9240848c98fdb250a41247f88fef1fda5bb4b3389c7108e4b0c8e895c113924a6422180fb137a1acc8f493db0e163b84b2e9109045a3bdc90d5667a042464c0ea81d72c3226d44d997471372084c8fc8a2d1506599a810c1d5136e075cb0c89b52a9226ccba389b904265d348fc81cb137628b454190210776581a810c9b5136e183c30389c7258626ccba389b904261b2435f855b0ab247e49aa94af2aa21a04342974b2042597c97d9278a043271c2ac901112364ffc94287b30f564b1a97dc60f0c0e271c961860b2276597c97d9021257d4bee4dc83b325f6583ca065021a032476c469902113a227541118f7b2859403e07d89c8ac33075c0ea89c913665d340e589bb0ab247e4ba389b9145a58642e0900f150626dc303860f13725cd44e392c32cbe4b02807d1f9123240448079735138e16ac2d6958eac33075c0ea89b71392072c4dd974d0c1626cc2ad85590aaa15748fc9747137228b48c59619291a3f0448c9011201e5cd44e387dd22364ffc3d594a8a91b212c8b59735138d3f060e589bb2e9a07544db913b03ae26cc272918b0a7e4f6441192231392181c3059747145a3f04a4696cc9f83462c0ea81d7145a072c4dd974d136e26cc2aa961909ca14fc9ec89c90ab23f02ba4c8d329513f064db913b0c0e183c8fc974713722a0c3599735295e271c34287dd2cbe4b0c7e093ff11a65d243c88ff7207d52364dc91f902c6407c8158a830e225cd485e89c7257e248c27d948d0ca55d3e20d9116ae9b075c4d981d5136e227c272918b0d664f8aba5c21326ae4bfaba4c8d328195d1e4db889f0cf217b48925745843226e2ba1c555246d3f66ba090571ba635fcb558d971b2643948778fd8ae83372c8958dc8aab3556484e573f93a20ecc0d691cb07fe4b3c1c491d9222e50948609436a04b40a48129424a10b55449069084a1c31c3c39089bd136a110c870512181fe41dc285850722425cc44d8573d8d7e1adab4dc9bb125e3f347e386e92d35458e4da908122c55cee4e786e32a3947368e685ff13715ce60e381d5212626ea835c7dd20d6271c18089c8ae6f357c8728d7f1b2d5cd610a9380ae67110c1038472ae6326d4045821723d13c161d28f0508dd5cbe53886b6a393089c11091c8a3e747cc4dc572d889211bab95d6f3104e27244e284a906025c129a4c81f2691473e0da83b1239d5ca607d89c8ae4f0ea4223846ea6a3)) (q (ReplayFast.packedGroup 6 0x37449bc93a520ae35e46c990ef1b9e43e4748894d087259740f68470a00f5d0468c89c72a6626dc27290f7196e26ec60c93132c1a400c80390430c0e4cdcaa093e32aa219dc3379387129a4bfc906932b1d225afc111941926f21024205944b0ab24e94a97957728c25b14a2350bd918619744679336a9071c3c4dc57118b3a26f2ad5c1d503ae5d340e58cb7137628b48c595ab2e2206b4124824f13721c8c90595512b5226dc4d984e52cca22649288e911a3206b462589b926ae55247388c191d4258cc977872123f227244d3830523f626a41f694831e4642f483b8fdf1fb6446a977d7411b46271c9898c9f2a664b24b1e8bc721be303c6138c472642325c65791bd111a2264aa08c4126fe324c65591b127164c946a69399289e4e3c9d0913b16d226cc96890cf09ca43dcb9787210e1e1a6c35f8b9f137a338497192ef21ae4704b7992370f2e35bcb3c939f139238bca7487b1248a5004a2b8c0b1a960c1494b93ff2606387cad091231846486c05e89b101260f94a2e925b1cce5a9ab19c9b32c665b9c97191f90d7e5cbab88d5ab2316075c0ea93572e9a072c4dd8a2d2e221a5c4de820512e64ac418783b12dea57f2958d18b03aa075c0e58a2d2e9a56ac95889b712e64d544dd8cb72a9226cc27293570eca5c4434b89bd040a483497f82230d5a16bc34c869b193e271cb0693af086a10e42058fa50f62409c81192372be64b8cb2a86c523261efca12921b13923f7418f83172966553a7d2ce710d3227444db89b309ca271cb069001201a43dca258ea11d225184a2385af25fe1a5c4de869b2a663e9491b95f325c659543b486bf232650049f3929720ee196c0f392769f4b5d046c590011b4616bc68c9313183226dc964963d178e437c6078c27188e4e64a278ce1237e4e845b489b325a2433c4de950d275a4364b3c8c0b1846310c8768c97195e46f49b993251a9a518c6498cab236247049cf8d4b1ad2514c4e892ff1f923cc47d2919329864a5c9e789c91c5e35bc0f381ed25b25bfc625945c9f4b27444b085af136e26cc27292bf1f4a3e342e689a7293e174a9d7c9b71366139434c9355138e58342d78697137a4d5c3b2820525fe088c4e8869b275e57cc7f787b112c24afc7d289b726aa2724a4c91fb24a20ecc32d89b89f4b3e947d49410ac1b26dc9db8fe7a7c63f9c89d4fefa3263fba9d7c9b726aa26cc272935710464b8c2ac86bf27c62534a4c4fef9fde11c40f69296a8c74dfc87590119896555c61e55d79ad236046c18d6f2bae358aaf9c9b3246e57cab88d2b10eca26dc4dd89b309ca4d5caa4929125fe5c449718559202247e44a38a830d6652662d792910eca26dc4e489a723f60c144d683b1076611c4a4c89c71372173438786770a0226f489295a9286207b444c913b20564a5a808d3550d6d5c46948920d2de6209c2bd930722525c449aa86b6ae2327248fc8a8327de47ec1f39710a56326dc4d984e526ae55244dd921127b2488c2ae8555104658cc91b89c9256247e454191fb042e0c141d9847113721d843878721134e4bfc4de89a903da520c9ed90bd20ee40447e8520d8eae4832958c9c7137626dc958884726aa271c4db86b70d321afc9f18797276e1ec49ff52b1936e4d5435b87610d2e1afc4d393e727c626a43cb92b11fa2196c2d89462ab57462c0eb81d526ae5d3451681cb2cb626dc1da9363136613944dd95ab25c648449d788270eca271c4e4960d0d6e25c42d78697134e26a49589463119e1974b6d560d876a47e44b791faab5726dc1da89b309ca26ecad591f912de47ec4e455ab936e0ed49b186b725221d844b886970d7e4bfc4de93e70cba26e48c289c924ee07a4b7f565b83aa26dc1da936303ae26cc27281cb137628b48c59551035a0924b2d95a913722264ad588c32c1a271c8fc96332e5e1afc9715363a4164d8aba6c1d5136e072c4dd81d713661394516918b113e5d1c4dc974d25225164ae2906b26ae55943b097230c1e181c8e4918525c65bcc4e49489076a2a3496188fd23f6271c892840b060a48e4b0a85f50d524cec9ed921b08de3b8489d927303ea496c4de89d10e8250b42ce859b246d52264d989b709ca26ec9ab97472aca1d848e492e32422227cb919549291217cc4d891cd23e552264e496f32e8e26e44db84e5230a1d84948889f295e1adcb2e95510d0a1a5c34d86c10d7626f491b91b313a2265ca3183050e561cb490d91f72912526442a83bb0b9a5bb47c38ff11ff649d4a1e92bea39326cc358890b295d55964d9935725225d1c4dc956522ca0c144e45565936e26cc272935725225d1c4dc889f1376461497192112de61d7cb91956526aa26dc308860713925bccba389b909ca461444f94af0d6e5974aa886970d361b0435d91c9137a48dc8d9821f209245144e891db27fa56e43b589b1138e0c0c8f493db2cae486cb7e809329663cec88980c1054e274c7978015003e50e2ab2c9b70c0e183c4e489b9076a559496191fb138e102c18796dd247258549ed8ee1296250fc93893552be941ae0ea89b703ae5164ba689b3039626ec8c5900f139241ac9aa903ea0d74a44ba389b9060a4592ae2c1d5136e075ca2c974d039626ec4d984e5231614fc2d7921126aa40faa2cc1d503ae26ccba38c4d137226dc44f9533039626ec2728a2d193e32dc60c918b136a) (ReplayFast.packedGroup 6 0x512c9d68c93264a43546558d4d272a46c486491c1273e352c6b495d728a64334b0c916508e24f4c62584390812102c0f3924f21ce3a446199047191e51849c3902f194e4caca74932926f2366c99393a5210641546a48d651fb2511c7348e672a3222643b59624a16b075c4d989b52a9226e495389c8a99726cc84089b5299626d494887190e1e4bfc4de81ed27a6586618289c8a99726e495389c8aa93462c0eb81d5136e26d451681cb1376521c9aa9549137a1a5c38786b7137247e41d991fb13915526ba08c9f2a66075460c89b7039626ec964963d03ae2da44d992d1219e2e7c86b9069181e309c623918b09ca26d4aa4900f178e59e46058c23188643b464b8caf2732513c65b91bd271e5d34516948726aa3a849488e7121ee4c4ca869463275a324c86a8cab272a46c4864938b2712532c38c870f1a32338499291c11a9a4e7c6a58d692bae514cb0c8c4b21ce323c6539329264e41546a48d65216a5544b32965b24a24f9c44c888d1d22181cb19913b2a82271c6d192ef1dae4e1c86691f91b364cac8419379274a415c6bf96ab217a274497896531f233e44a3050bd9d424a4487b900d1fb2511ca30944b21c2272285ad31303ae28b40ea89b7039626ecba69291196e521c4da94cb0e32346464f953318324b245b489b325a2433c5cf90d709ca403c5e396791816308c8348c0f184e310ca318c93195646c43878ce123824e7c6a5950d275a43549ca90c91ce2586462590e7191e329c994932720aa35246b2963d188e43b464b8caf2732513c8de938f27164e249928d4d1ad2514caeb93551d4243dc97f822313a2512c4e48305216a271c6d190bd219a583423881ed27b64f4c83b89e725295836a998c9f1832462c98991f908721adc748869928c2583480090051dae4034aa08d9b288e4e1c8418fd92656574a85ad6e723ef10c49de5619936e26cc38c89b5252213940d6918525fe27244da83052c325bfaa65c9b309ca26d480789b9035a0ecc8c2934313920c14a6596fea90f4a444db89b309ca1c9438e87230e2626d44dc89bd035a403c97f83b3290e46148fb83051391521e4d992a71391401e860872f25fd5bce4b4960eadab5b5497153f1835a0ecc9f891caab5756ac4da87252de55806734900d12f6260488056bf876e0a948f356f3ab5626d4b7996bf040e1c444de56f3ab5626d40d6872113715afeb5f89d12b5626d44e4974d145a1d843908711137226f41d9822326ca110c97f843108de0d048e556bfae8256ac4da81d71366072c4dd96bf0aba15548c581d5136e5d3429f89c90ab65bcc39089b9145a2da465b96010be626c41d991cd27e601a44e3916b1b46178c2fa900d25aa531c8518d6f189a3a8471792d1219e2e7486b8e71259243dc64f8c1926261d8438886b31a3226f4670961b2aae056c7e494e9227a3cc489590071e9a4274aac8341179255149f08e91134e11bc2cc8ffd1356110c5c19413290e512c3c890b528c2355ca9a50079d4254cc0ea89b7039626ec9648c9f196e306451692ff2b0e07a4748843908e558064db89b50a7e2724b79872113720ecc64f8711137a33843b096010d6e47e488a938108e6271c99b925f02b644f40f4834125fd5806ba087611a3226e4aab89c9214635bc1d98c4d0ab615542ae8ea11c5e4b448678b9d21ae26d429f8e712a6626dc96484e521ee306498986990d5a1afc9f192c5129a22649db93bd23963a444d3900d138e368c89589ab266e45ac76b961b290e497c7e487b11e62561c7a6909d06822f24aa287970f2611bca098d57088607d4281944b170642d4a309535a18a54d2ac3d74120d2303c6138c4126fe324c65591b1238234649cf8d4b2c7a311c9908c97195e4e64a2791bd271e4dcc9c4905b1a9a515c87b8bc725fe59e41118c0b2896308ca308c3d2b0e511a8d9d25f03d24bfab79c1ad0e4226e2b5fd5ab2d7e26e40d697412e9a462c0ea89b703ae26cc0e589bb2b5613944da853f25c628b4b7992111e9a4ec43b288272d7e26e41d98c4d138e4cdc68c9313193e54cc60c92c92c7a2da496890cf173a435c8348c0f184e311c5e396791816308c62190ed192e32bc9cc944f196e46f49c793a11b463a447508e2f139239c487b93092366512ca30960128c6401c6498b8319564eb48d890d527164e5499290c91a9a1c4467091c1273e352c6b495d728a64334aab90e724be4e1c647815b227a07a49958ca708de11cc9bc9329066a10c420493a3273a4e9470e8403222e54bc6a48f61288e35946aa94d6ad7f1c844da5007936e271c99b900729054cde4d896bb8be65aea803c3b30e4226e2b00c7111379520e0f3872124bd5046b159410a36725f48d952a7842e03ec1829164ab575d04ba681d5136e25cc9aa82171d4254cc64f8c19039626ec964963d03ae2da44d992d1219e56ac29f8b9f21ae41a46078c27188e4e64a2785451362152c29a90811ce2139451690f7196e462c98989c91c5e03ec1828bc7254e58b48b293d32cf235bc4e38da31372312c60593211846325c6218caf26fe46f4649938f195646c49c59389290626f4670950d017a4d7c8e093ad2212416c86a8d4d272a515c86490e7191e329c994960120b2352caeb90cd0d6a1d843558d1920aa35246b28d7d1b3a420c6e990bd200e40048028ed72a82365c9c390e52656))) (q (q (ReplayFast.packedGroup 6 0x7244dd89b7141256ac4e788a12316475422189d1125242648af921926a626649d889c72d761c84a025697860a038aa02d40513714756ad581d3136e07244dd8a09231626d44e788a108862744494915f24324d4c4cd89c925fe0c140f693b126aa4f4c91889c72102022c83b89b109be4752a02c3b325d2497ab20d1f9122211ca974c3b3189a56ac9749641138e2724a0291f92d2e074c50481c92d7626dc60c89b52e2e4a2c89b8402ad2f26c41d995ab139e462c4d9882709b65a5c4da80fb060a4a2c0f481f525fe4f4c9be963aad2f26c44d984db2b56273c413940523f21db48c585030a7a5a5c9ec8faf2612088c0f489d108de49548af96312d2a4f12a02c9b12b56273c8c5847323f607a44da96bb1366209c26d853d2d2e4c249ec56bb9362074cb5d89b6ac83056c1d9964113920a949de8f4b2b3959069c089c8a5d34ba403493f1054a2722974cc4d07664ba4b2081d3141207244db8c192e2e47e423981e925fe27248fd871b13695c5e4dd92c5076656ac8c59717280a2722b8bc9cf26ca11cc4e881e912524bfc4cd9218a80b26ec962815b2aae0ecc75095ab139e462c7a591172b3a0dfc7ab8f59280a35bc717971713a224a490c899b25fe07a40f3846f2dfe2e0c19a89b5173a528470e90d721195c5e2218223091a5c5c2375641a58a056c1d995ab139e462c4d988272c82457c4e489d1280a469c9b25641ab56273c4d98827258a056c1d9918b23f24d948cf847313a207a4b20899b13924bfc1a0959d071642744db5641a3f256ac4e789b3104e462cb9c89b713920c144da909d0a7e4bfcb209222a5d30ecc20191cb02b6555c7508c4d2b56273c8c589c91c5e57e46b792e923f255340e98a09039226dc60c89bb11425014413913708de5bfc19a89b5173a3874add90d7211a2744111871b2aa54236ad589cf103654cc4dd92c91142327c65b8da3138e39c4747918b262624a490c899b241a4bfc0f58ce1211a561ca748ed722a61a6cad785f5232e1ada846d601209654ba89bca09243e110c0f4913725fd55368e583b30806272497491f92bf235bc1588e2f1e22271cb188e711d423134ad589cf231626cc5b488272a9a26ec96890cf280a22844db91f5211a26d45ce90772a6e435ca4389d12a3a465423781e926124f64888905d0f36586c8b594131ffa4f828cac341066a38748ca54878766100c4d991cb23f25534afc8d6f05623c447388ea1088646ac2378341232950168af93ed13a244a42218223280a0cd42375195ab5647e48c589cf1366209c4dd94f1196e368c4e3815902be555c74793132a66327c38d92ff2182088c11081eb13a2274c670915f1252228444a89b71836045401891950276451c601900d20663b5cac3554dab56273c413918b144e071c4db88a12ab259348af93ed25fe2744894919908860cd4a0252e982b60eccad589cf23164d948cf91fb08e6583c1a089b503d24bfc89b89b32c824ba44dd81c7136e14fc91152e9939e209c4e8899b07664ba48fe892929aa553484993f311be468445093c5003a5084a929146a26f27444e7899b2316074c0e489b7137644dc8fe892929aa244c46f91e3220240caad5d18b262607540eb81cb145a26dc60c89b316d226ec65b8c9f21ee4b449649533219e58f4ba68e712b564a44a438ea1201e1c8438d8711139238bc4dc8c4d1a3226f467090a3035a0eccaab90db1ade3114a279321237e325c9d08caf237a4dcc9928d4d28ae47dc4e38da3266e497c0ad8161227a53fc20195ef08de5bfc1a08335173a2f1c97f8e1d21ae437cb3c9483181e302c5c18c2718464eb46209463187a435464990e7272a32ac64793872362329c99591c126524de49cf9327274a352c82a8d4908e65d040ad843908123a4488b952f23363d84a258d5528c2359ca238d81219a358ca6b55ef8e4226e41d981ad0e2226f44e4871b136614fc94895ef2d9241dc83451f7a3ee4e02834c443088e487c1d981ad136613940f4815b25fe4c2489e94ff213a0d0490882a50806208c8cf9285138e1024a9d908b24e15b2638889bd088e110c39089b9076606b44e4871b136614fc94884e5238e4d0cb5f93f1239a5b2477d81e9138e53fc97f9309266e100c1a09211023a422c88a92850d6e1af43629144abdf26e44d984e5230a57bcba5500fa31607540eb8a2d039626ec65b974d290e3a849488e71183226dc964963d16d226cc96890cf2a66139487b8c9f262626d45cf935521ae403c8348bc7181e59e46138c0b188e308c9cc8c43289e43b464b8caf237a4e3caa490810a8a26c4b1689c71b46532caa881ad2cca093c92893e71372312c44c888d1a323a44303913b0e1e4dfcaa093a11dae26f46708c93187a54349b98cab21ce4eb499291b1191e43546a691c1194e4e549cf9329270e352c993932b1ad2575c82a937928a643346cd8d49274a420c6b29619216a110c4e8944b201a3f64aae5619860a272285ac47108de10d41f693cea9974a440ea81d7145a072c4dd8cb72e9a521c4db89b3136a403caa490810a8a26c4b168da3138e1ad42a58535193e54cc60c92c92c7a2da496890cf173e435c8348c0f184e311c5e396791816308c62190ed192e32bc9cc944f237a4e3c9aa8ea11ce243dc98994cb216a1c643878d1925fe26f467093a104465434a31937313a2) (ReplayFast.packedGroup 6 0x51549d68c9321ce32bc86a8cab191e46f49ca91b1194e4dcc9c391c126524c94995939f264e35349bc8d4b20aa359c9d28d631a92360482990571afa35e46ce8d99294e422487a90f31ba255cc70e8e1f06760cdca75846b081210c48188273255d55ceba08dd313a238bca259461289a26dcb38939b28be38ccb3f890312160e4471893d52c1242fc6d19572adbf4ba44e28ef3139e428c4e8899d2bfe26c4b6f8305136a1c8438889bd035a46cab6fd2e9138a3bcca6189ceabff3bcc4e781cb1376075c4d981d5136e4ba44e282df2146401c90f918b09b21514acc86b70ec2181c3078a7d0d361b0435d86bf1faa26f4908844308923d344e896ed1fc257fc4da87212dbe16b47fa8fd3257646ccaa8932d2b3623e44808fd12d2a5c127fad095205e53ec7678ff5060244ac937943fa586271aaffcfe11e9a0b7c8fd83052bfe16bc20594fb279e50fc4e39095225602f4961877727b641dc7e84ef3835a3bcab4bc31b06420c948e685f3267626c40b894b321565a5c12f968524b53bce97489c51de609444cd89a313a257dc22182ab08f626f481d830529553bce97489c51de626dcb67918b26b64bfc9848a0901f626cc4da87210a7e4d24a5589bd0886111c4e8899921464284a9882ab22be0e249df9119288a2094818911720ee3bf49f5943723260bf4ac293e0a9571c444da5349a6b64bfc07d89b526921c444de5349a00e4d6c97f833708d610e419d80fb136a28244d9853f25d2271477989b70e424c24b67918b0886111c4e8899922be4284a9893f1269220941c4911920ee40c488b94ab13d23bf477c90430d6e26c438884d9210e50dc90893e325763eec7ce973d1eee40bc85b85990d4a4f84a47948b22d642e47ff8618a6b74ba44e28ef3136e5b3c60c90071d42487c8c582412182289c4dd8cb725924d6c4e88a91133258d485195f70556457c7b58f0d288a4ec49e78ecf2dba0c1417e8ef7136a2e740f781e903ca07b43909741138a54c48508389295635c46708c9f2a662f1c86f963f181e309c6239557188243b464b8caf237a4dcc9cc944f237e346499290511706528486b96791816308ca318c93195646c48e0939f1a9e515c61e8da3138e57dc7b5903121463a3c15589d1243e43dc62691b327f2439c4d896b51dfe323c94f96992186329c6a5973f265235a43bd93271b025b6482a90cd13662dac6a492ad1aca43546be93951b3a4e1c841932b1ba64de49d290571af236648728dd121f2373c8778d93294e53a483f9374a95747342f69118a6b7090497489c508fe53ec182909f13693bce50e95391332268c4e88443137a1c444da90ff060a4bfc23f94faa00f25cc0d6846125d227149a690071de61c4c4de81cb1376075c4d981d5136e462c9ad8725136a4d7435594ab00c626c426c8fd59faa4b8aa55d4ab03d2482c4e4535ba6b61c944da535ba6ba4d6c95389c89de7462c4e7920f21fa22744db81c7137624a44e884430e2626f2803d2e9138a4d348c59007241e4b1485089c8a00f4ba44e290a313914f1ea5993c6a7bb271412c838325ba4abc8be82990066274ab2ec15f02b24b7488b5239a58a2274aef520b8e4a1c748ea89b4a5d3462cad592e9241626cc0e98a09039226f44db89b3247217b42f989b9136227243889221936a022c9105239a43e26f44dd8697139e26dc45089b30e1e1adc4dc87110e1642044da9239138e272418291e927a6458c768907700be018c79e89b109be1db42a993e327aa06b4b2e93dd1f76181c306860f200e3bcc9e0881b26a65bec8a9933d243616747e8847f1e1e50b496189d11efe407c4949293212a56bcb89942520964f0c7e28f85292a1964476865111ce0574845549593665254a4b90b30ada3ba405180cd065651e40674f859f8a206c7c285650d1a45ec34986910d1e526ca3f9465217619444738f071e314f068af89d108fe40eca7d912b2781482e97489bd2b56273c8c58827241654747bc89bb144e071c4db92512c9a1d8c97f909d13913de634b870f0d6e26e438889b5254e2722a8ec6b125d226f4a8e89b7038e26ec38889b50d2e56ac4e78827231653c40e991cd2416487cb97870b13723da49b089c71ef24b1444d889524d644ac8fa83b325aa26c420194c72a961db4a8f84db0bd63c247a692e32e9644b4803855d0ab215542ad847d285a3bdc4e88f7d12524764a1289c91ff23e641829539206e411490d8fc310ba218442f949128fa42ec2cf8f2d2d493de697489bd231654744db81c713761a5c38587112e5e47344da920b26c2271cad589cf104e457c4e889c901f60c1497f847f29f640ec8958f7923e626c2a8ed2e9137a1c449aa89b4accb4a9c4da520bab56273c8c59551143a482c92851d581f64bfa974d2e92b56462c4e791d51366209c22189d122be4b14b32889b114226dc0e389bb125227249de89c72be22654a8e90130a7e1c84a0296bca02726d407d92ff03da26d418293db27a641dc84089e729b14ba6ad5918b139e47544d98827088627448af9665113622844db81c7137624a4af88995239a29c44dc92e925a95996ad589cf2316554450e920b24a14756ad5918b03a628240e489b713764754aa889cf1142110c4e8915f26a627240d696652762482c80989b90f321e744e39423227644844619177205740aca0051d583a6)) (q (ReplayFast.packedGroup 6 0x561e88b9031074e4d0aae7cc9f219e435cb0590df184e50e46058c23188643b48868caf273246f49c793a1137a3384a86955726e64eb499290d52dfa4e54a2b9312ae235c445c150b1a192439cb1e8ca726524e349cf917d2ce2589c82a93272746337c9bc955722cb4e1c99550a7a14e26c279dd2911e7543fe82b8d7f2d56365cb508d93261e43bc9cd8f011c6642fc71891a9a63e46a4b3f4ef5a95e2712983d02f250a4c1a79dc9c91e7615144d88a650a7e420435586b51dea03ec8608305254e47a44dc93390e1e26f4111821d13a243fc97089bb139e4a4c494857721f943fe2a290810a7e272479d8ef501f60c1495389b90e1e26f49e984a92e8e4a344e24ef5936226fc99c871d0e321c2c4dc89bd060a4f2c0f696fe9e7b39a4a235307926a4c1a79dcf3b13923cf44e783051dea266487f89d122ca110c4dc870f13793bd64e483051e7a273c79d8a650d6a3bd44dc90b10e3226fc25492ff143a26dc44e915d241d3bd653286b50d620c1429f854513624204953806322ca26fc9e590b11dea1c2c08a89bd03ea49fa989d3132b9d54ce98995332b0d5aae98996aaac17582cb3c5741a6265d04a6b545daa665d04a2e5375aa66582c9899374a2e354ccb059170a36f582c8db531dac164c728ddd60b23754ea6ba0960b2a664c4c9d453abae824eaa975d60b25d54356b0590d4a7134c4c9c45053a626414a76ad7411da9415e9899056a8b75d04a2d51afac1654cc8d751b9aa66582c8dc53a1a6264e82995d53326554e669cc9533289d4ddea99939926ed58f6a998c8eac4f4c4c6a44f01ae82373a837d06f1889437e86f8c10a87341bc6235471aa66324a886d533192d45f69898d4aadfb4c4c6a6530fae823742ba6d7411ba554de86f8c0e9e7b272479e95371372127c1828f3b0a7e420438c870f137e26f407d844927a602f4ba6910922b6271279ecf3d13923cec29f9081060a47a407d89bf133a2744221870b13793cf679e9537137227248588305261e26fcba694c313894c3e2a2933913613cf64e48f3b0a8a26c4532853f21020c148f493cb1e9a03ec4df90b113723cf44db8115039e26eca6a97030e164fd4955c1f513793cf653290810a7e0c148f490b1137203ec4df93cb1e7a3d3424f854513621a04358871d0e1650bc4de94d529a207d44dd81cf295e27148d083b3138a26f405e9109055627144dc846b22aa50ac218924f02264aac95750b181f61c644df519d9afa357cb3bcd9d2ced53b6a76919c9e773cec4df90b1139203ec98789cf1332267c4e8849d060a4bfc1f7846ea61f420429f8f3b13924c3ca9b89b9137e03ec51692ff0e460c141f7846ea61f26fc07d830523d15c465c2950d2e214686204838d04c20ee408e91a0a1633cec4df8a65139203ec85889cf09524bfcaa88a1d136e2274182916513724c3c35a96fca1633cec4df89c901f628b497f90b12a6e26e4391830507de11ba858c9c91e7626fc07d853f21020c148f44ed9a3f211c290ac9b11dd2485279dc9c90e321c74b7f89b89deb273c4db934f113a5bf62bf920eab83274405e95c0accb2d3c9d6564bac96445c4de57379ad2514cb38530fa61e26da7a7c4711e9e11ba972cefb1dfa4b92916c30f2459536e30085e9206559c6ba08d691aca360c6cd9083211259c4a6d8dd1272e5cdab4bc49123054cd699a89b6a2df451481755ffa48e50baa94d5cb136558fe5a78a0716a1524ea498c02acef35e4b51d7412d454346a5390d0a1b7437cb05953326265d046078c2718824dfc6498cab2362433c86b96791816308c61e90e7191e329c994938d273e352c4de8ce12a1a4c9c9d6905521aa35249ca8d65270e35f49958d9d26f242249d290571af25a8e6cc96a2a53f4b44b0889baa0c3419c9d690c3170a2e0c91a8ee920c226d2adbd5b713894e668379399253e26f486d967718994a7e837939921b6555c625506fa1be41bc607929f137658fca948c18a53f437c8378c0f2c7e57569648c1aa6274c4c4e295d5253e271a9cccc452731400e8049003136e44ecacc4ef38926460aaced3f326863becace56ad904e5ab286fd0df2c172f247a68bc6ab9f5d04a998c9f187a43ac6498cab236247049cf8d4b29b6352482a9327270e4ca487495cea00f401c4e4529fa53e582c4d85007a00e487c97489c51de6273c0ea82df136e57fc8e685f30bea26c48b796972cca26d49ae80fb23f60c14031933b033e06acb6e840b086253ec8f493db2dfa3dbca5981f51dea3cec76c89d31e5e26f4858803322fa443422a801728e250e4780816aaccb4ba477989cf2bfe5a5c38889bd03aa26dc8e689c50be626c48b785ed05be0aacb32824d020603c4b13925f2232015c0ac83832bc159964d890a313a226740d691b2ad2f57fc77989cf25d227142218441137a1c440ea89b7136a4d7407d8305033e06acb4b94faabff3bcc4e781cb1376075c4d9918b2bfe110c4de86970d6e1c44b3255ffae824ba44e295ff1362582c77989cf03aa30644db81cb13764b24b1e81d716d226cc96890cf196e0b7c8518e91200e3a846b89533193e43dc4e8899d1a325b7c7a6824d01f6040c0788bc9136a2e7486f872121ae303c626925f0e2259e461390db1ede26f46708c0b188e513caab815f02b607d40ac91bf18464c84620929d17064e84a318c3d192e) (ReplayFast.packedGroup 6 0x271c29f9081061e0ec4b169291245a53f40f6870b137958b638e89beadc35b844de565181f6594279dd2911e7615144d89573138e14fc840962d01f62722777d5510d024bfa920c9b727ca4f9c7d995b2accf274422196669e7715144d89573138e0194532853f210226fc1878f3b25221ac438587190e3a58b49169241137a26e477780c1077653f4221844729aa07d44e893432856554476e8113023a50bc818899d1392127cb2782a50342449c8aa93eb2456101492783191e663cbc00c80211ec63b9a79dcf3b139153f62368a5508dd3cee4dd9573138e0c3c4df854513620194532853f2102127c79d955129fa442494886b10e161c6438e922d137a26e49c097272c9e02f406183bb0812102c81691f108de109c4e281f32b5245d477582a527d5442684085450a7e2994ab994fd02a23ceaa7ecf3b093e271c18789bf136201944db92910e161c6438e922d137a26e41dd8a1729fa11ba79dc9c7137e26c40328f3b22125d143408ef50e3226e277ac9c7061e019410c83bb26ba47c477a5745893e4ef415283b12c265d148f35109839e26ea79dc9c7137e26c44db87191372086408a9360ad7f26e425596beac135bc4b045573aae62722b42cd991b264394877930f254f3c04b31d39b217e598aab9d573094a085c2a289b114ca14fc2a59081060a03ec95391e927a626e4b428f3b136e4d5488489cf2dee1ad4391870f137a4d7cab79551034649444e282ab24fa5bbc78b92c507d2457c85c89d09e2f271405c80bd255e3c5c7979149249e53b47668f2723bd55be252821725fe273cb7b918111424a344e25109936e4d54182821701f626e49e984a50e461c3c4de80bd26be4424ab79551224e5a741f693cead3b455492795ab138a0aacb4e96eeaadf03ec18284a5042e4bfcad581ed138a11c4155839108165bbc9578f2f249d3ceeab983052102085c29f80fb27a64a9c4dc96851e764b844e784a5036a4bfc0e387231d422e7c4dd92d103a62da486790d7196e4304b7b8c9f1d1e15144d8962d1b46312c7388a650a9614d435586b50e1e55bc81e9259137a33849f694e90c5607b411181e7258a306c7a789d118663c1479895791c5e3be44e28d6f2846576ca995685a10214fc1829573042e03ec8f48545267226c2a79d4f3255155ceab984a3139155ce4e495732d0a15144d88a65060a4a44b22928b1372018c1d990b108d651044db91f91e9626f47ff9727206253fc1bf964d13894a2e38c89beac8b59144e892912ae64b14b4289bf0a8a26c4532899b139e0e4c1c89613138a26e494583b324ae55443589124ac8b59144df5573aae627227ffc9b90226056c93f548fac4e41549939329194e43a6b1e90e721d2312caab9386aae75a144df85451362299429f9081060a128cab9948f1ffe4a44237846b26fa47e4955942f26721c6438594d1279647a44dc89bd018202e407c81f5268649fc0d08113023a40c4900964d138a0aac93e95e0a403345c4df92911e76128c1829685291e11bc9be8a652ae6420429f854513623ffc955870b19c250bca6a8cb908d6327c38c8c4d137226f4aab906f2642443465791bd26e64c94b7e9339240230645cf950d2942435cb0590df184e3104a6889bb279607d493f811d2926302c611946328e232ac8d891c1273e45f46b48c3d21ce58f46539329264e4154b138d651b064e648df93a128a6044ca9791e901ea2da42a585352e36274479890f72896533c7508e7122aa4a7c9d690d5272a4e1c9959379274a10e47489461288e38bc9ad52ab937e554433a89b924be018ca2092ab27953ffea4789bf0a8a26c44db92910e3242c285cc30504223bcaa47c9bf07661c644dc4ef9a51a4f4aab9c9bf2ae6273c4cd964513a142c64dc806324015c4e07a9712a84717f4a11544993624314a24800f0022274a9add0571afe5aac9a4cd9d269140f64dd903d205d55ce79d84a321ee0c14b428ea11a2e26fc738853f173e15144d88a650a9614d484092910d624ce438c870b2e361d4c3ad8c9f279647a44dc8c4d137a33844e8944b273202e406180f501f24a2c1d9950d2e4e467c8cc95572c9e03040f681f503e602f47988b69243e48048aa94a108123a44837934324fe40b471789b718324a7c86b9461264206840899047275a582c88690312a5e40bc86a90df195e108ca2394e921ba309c9c28c2318824e84a318c3d28e2439c655963d272255cc653937323824c949cf96fd22fa35a4a29935b137632dc9649329272a4c9c9c390b120aa4cac6d1962726f24f746b293a52bae415c6cd8d7f2d564d2684496a2a6b74e648379321221a32bc9c293a11ad2514c8188c19136e38bca499395270e4cac9d3932720aa589cb388da3054a582420293eb27ce422c7b1831f1dd61b34a1254ab88165702983d307137557de1c889cead0b1c744df52019372069c9005695a1de3c027c8cf9125e13fd68e0967728b955ce8d893931972329c964963d272a432487356dfa38259de9cf917cad4b2e14b528b82ae6f4704993939f20aa45f4b139736ae835d0482b93971afe59daa27d0e72c79535e9d690d4a21730d48858c32acf32d3c2b08b50a4134154b135257a4be495c7b794feac270e4cb099208a7974f2c9095587a22e561c089927eac9f15144d880630a7e420416a82db2c9e493c9e5ca112795))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c499291c12cee35a4a2992ad187a513c6539329264e48246b28d8326b64e949bc932b270e594498e8c0103862d3ab77d3db27960bdca595597936217ec28394d8a27f387470f885510ae44fab78d4452de24f62b05c20b2c16565a765d04d222d582e046830b27a1484e4dc93f3075e49faacbd597249e021c90954718226047481856fdadfa26ca886c6c9242145f6798935aa9d73874a758e1ea9cf539c4e75581ab02273aa40d4810e9544fe89f89baadfb4f2452f9210a66b26dc37685f309be4cd2b13c9c5113e01b403189c72c4e26c2987d2f7137943de4df92ff226a1c4c4de5323939e22749e79445241d577e15189b92bbe3d2c99151b7834e538a8ddd4a12e8a302c61191bb289e329c8db932b274e4c9c9049379274a5aac86e8c4326fe32ac8d891c12cee359482b8d7f1b3250e465791bd26e64c949cc91bf274235a4a298d81219a442c87b51ff936e1bf48ff574da9aa50ba950c9b1219a4d6c8658f311ae2151ca6c5335936e227c99a4fe3938a271c3b684df2bda3f8c7e8555daaba512a7a2c9b91e8a4a82b13c7dd2bd944e6962942f2aa22424afc8a7b227145964cd964ea1ef576c9ba90cb288d3ee6a1288591f714b7e96f89b69f233e4487b52f1a5e243daa25d44b21ed4d1646888d72689597641388a121253d464dc93f327ea3d44b2e52a1874e446296fd2df25414bae9bc92eb22c94c8689582ab1f2657b4976c8271389578e1bf95e2ad635ac44e250f7a1ee129c9764f33988250e2853cc0b21bd3f9e4db86e509ca3f9a776ceed214d432ea5390caacdb30d4619966d1e6543b6272889f27a9431eb1b933eaafb2d3c5a8967b2af94bd697a90c6a1e343c44dc4f5fa2063d7ca04537b8c6218d4a1850f194f250c2a6dc50729b650c2b55d0572d553e467c889d0a62b52848678b851706031cb0855b3936e56cc98a55ff843a57faac4c9b727ca5624acc55e7939e222caf350cba1e6432c719938320eb5a5483a90f0a1a3491c122942ea473228491c89c4aadb55b44e983c921a14c8e4dc806d076e567293fc9b9222e49faa2dcf531ed95ace9cd96952d66516a9d4d3a926454eae9d593229dab3b549bd545ba8b64dea865ced521953c06a2d90caa1e343c47805439a87243b2837d06f26414e56a1c9320a1bf437c61450dda1be309aa9bd537184d435686a90dca5d74bac9ca539da73a589a87ad0f52e9943ce879930ea0b7416cb7e5059a0b245f2876d0ed22194c86990910ca1d743aca38537fa6fe51c286cd0d92c153db67b68ecaa8d347e4a345085929242127dccfb9136d5a0eb4189b6a68b4d144db5587ab0e26e29f8d3f11371401e2539006ab9357244dc573d8d725cf2870c72321c15c360d3970ca11342244e756138dde584aab7c1c7137d3ffe7ff89b8a6bf1c6c4df56f9adf227228b1c53922c54af695e89b2ae671254b9956ff84325bfa7ded5511f795bde89587e6a3cf47340905215aaa21a2aa7ac3af29e946be8d789bcae275c4c4e453cba79626d2906c4a724193b867709214a807500c4e85301a3264c02857d1f9215d46764e28d712b6246729d1cca718464e8aad2cf61222d3bd66b48d811aca35f46ce8ef52e9a5692b40ce1d2d32387a868c3c1206148ae4e38303138e01b4150922aa0ab4154b1390e6a82b260ca175589912656227d0cd812bae35c27fccf991ff23e84a0a50e7a01a40cc87394469fdb271c6d18ed721dd420e841974ca64b4c94b7e562b938e15642ad92852c563fb493a53499af24d229b6d36d13614f5e9eb89b2ad435a848689680ad0b158481755c7806a477ab3ccb4f16a259e42ab902ea6df26dc44e9086a0c759449c352ada55a418c9b750898e065b2ab32d6652df94c36370930cac7b1294b1e50cda19a4224ae38d9aa54f5a849ba92a6ab27564c8178b4f0ad22d42a82c9cf104e54129d1cc3d289d43be82b96ab1afe36646c996a121de5a069878f012d0158f64df87191371585e4e7881f2c2d59969b99324a1af528486b960b1816437460090d503865992775ceeb264d439e76b9670a73f41bc990910d195e4e648de938f274254dca5090d72c16302c6148c4126fe51c465591b123824e7c8be8d6928a6308c61e90e72c7a329c994932720aa589c6b296711b064d6c9d2937926564e1c9ca90d5275a2d3c5a885650ace54b2916d3ad245946be10580c102be50da848c0d3286d5696b3894471cd2511c733900d11be569484891af23724e8c82a96271aca415c6be8d792d094a9e98790d1254d53d608e94f4aae34b74ab8562da1aa58b277ad08321ea571c6cb504f9806413c6005745a1ae582ab27c9cf0dc6593aa6bd4d727293bae9949109987a513c65352038cfa26e40319202a5f32d3c5a880a325f15986b0e96609dcf0814aa74f6389462722799c1672061593e49495f0a5f32d3c5a895932cf64be2916d0d52459568e4e482f72b453ffe0318ffeaac7558c9d2522da74a58b69ca9563a2ca4de2872d0e5261d594686a93949e7756a44db860f03a226eaab9d0810a8a14fc4d89573138e01949488f3b137e59444e44f3b8d6a4a4479d89cf0a8a26c4ab989c714ca1c2c38c89bd13720c3c1dd91991372558c85889c52c9a26da8f8c9c700ca0c0c8f84f3b9e7615144d89573138e019429f9081252259444e44f3b937e3cec2a289b12ae6) (ReplayFast.packedGroup 6 0x44949f289b1138a00f47ff82ab285240c47b08404a6e335a46b28d8320ae35fc6ce9083144638bc4e485f50bc617cc99d91612bb626c40b881f5209a4f2caca80891dae55dc87790e720be4dc2b09c71d13925bfcb0989cf0e1626f438c821924b227244d986ef2ae64df422392232bfe46b29a7cc3d2ca23092a70d44505a60b6493e9105205a53849e551ad938a273c44e89a3137a1c7410c9551060a1bbcab984a3034e288c0d881a12b4e06b41fa83f9235a4d3c8c3942f264626c401e920f0d6e491c0778fff288a4bdc8d792af2ae2477aaffc9c50e1626f422189d10892273c44e89a30e360864aa889c9060a1acc2f9920f26a226c41d982ab288a26ec99d84a307ea4fac95795ff03ea07c479794b32a25584e4e49613133a5c6c4e856138e3a584c8fc96f50e16086492c955113920c144d986ef2ae63d9c35b94c529fa05ccb709247048e50baa62c70b137a26ccab986ef2c263d9c20589c92dea5bc4a86871b173e1c6462692591b46271c5b48449253e4eb467089bd2aae41bc9bb871d193e32bc9c2950d29425d1486a90df18824dfc655939126e64e2422189d1289a512cab986ef23f21adc97b840904322724182849f2e4e55447178ea1034e06c40d081ad07f23064a578d17285e5d349e793eb184627146b89325248e531499889bb197203bc61e9457235e524c8d8944f253a59448e08ca71ace4e1cb3b93291b024cac6b19327219a4de46be9209274a3674b55905321063664a5390cb21ca5a549c18e33275638c4b3f945f28c210e474853aba17e4eac70f94a510b2542c76b934b24813d9e38e961313925bd438589bd0e361c6492c89c72dfe3b762f989b100c6178c8e68409081626ccab986ef2de20864aa88305243e110c224845b13a252fc99d90d31e06445c0b181f503e207a482693cb27b6565496194b304aa03bc76e940d084650bcba687ad0f6e531499889bb269648449129433028a3d9c4e983192815584e4e4871d060a127cad356f58e3a272410c89b326fa5bfab25c4252c9556b61f58389072e0dfc8ff911928e226c2b13c9b32ae65114b7882d505be589c7a695aca4b3272418289b30dde49644dd96f5258a128cb0989cf0e321c2cb8d89b9137a27441d991991252445490c56138e3a10c4b0995a713715bd65b489b324b226ec96890cf259232dc6d189c70e3a27241828e2f0dde55cc75092910e321c2c38d89b9189a26f46708b9f2a1a555cba293ad20de429c605965126ee310461291bf26fe30f4658944f237a32b49b991b12712470482d96f51ce2128cb8c83b32dfe569cb8d935d2bf244549be94d5081210e44e8944b138a35bc64f86b71d22518427295ab260a5bf4a2b8ca70d324f5c68b93f326861b1435f9329104659dc0a7911727c64c9c89f904d11324152b7ac71913725c644d9925913761a04b7a55c1ab82481aba6d37d2e995bd638e89c9093e1c644dc9291060a1bbc1d996ff2e365bd49be94d513a22674a1795ab2c59496692c87191371496692c8155258a271c38e89c9060a26cc37795730432434425183b32dfe569c9ae937d23f23d2c2188719139e1c2cb8d9223137a27444e2972722be0aac1bf970b288a5c74a21959d24c23c6c8ad80d320ee4ce4a519523254626c40f082310ef651bca8d50d1843249640aa89b30dde1a0486889cf235a26c403187190e1626f41d9911d277e4944b1450d18e3a49644e48305093e10c4ad354158e3a0c14377846f21724df4a0a89d0a4b34964b8c871913715c664e4871d0946273c18289b30dde55cc1d982192dfe569c9ae9719230e4df435b871924461c2cb8d89c5137a2744afc82ab23325c9c97b915f26a21a0490e9323080e4344a22971d01de5ca407c88dd1e3654540a9814f23be516c9fc5515936647fca5189b103c2497c957946f02b2545292cd25921221c644dc50918396073c514871d1392127c18289b30dde55cc1d982192dfe569c8aa935d26fa102435b87190e165c6c4de89d125ee112484895fb08062714b7e93050d8e48949a1915703d250ca848c9bd0e3a2724182849f2b4e102410c96ff26fa0eccb7a935d0dde1a04a57899d138a50bc86894c305561ce407780f927d6101c78d8f6d21224d0a92cc71d1392127c18291f92b4e1c644dc55a7876608642355673ace6569ab05c06d2c15561e4dc811d2b0d4c16031930523094a8e95189b0a36f26e44d990b1236e26c481ec9c5104e547a93fd24f2ddf4f4c4f396eeae77273c4dd973b12521ce48a051619372082c8e685f322c249fab4ec391138a13944dc9573230a0e1c1be820b222e4efc99d9551224d3b36a248f16a0c74ca49d38cb926564b2483154ed937648942b5562da2b62712976c9b3220e00e497652eba73233848df89bd2a1a52849d690d921ba4e5465791bd26e64e24992945721aa308c621937f195646c48e096772bae436a956d537272a32bc8de9373264a4e649c793a118824dfc65591b1238259dc6b4945329424ab486c8c0b184630f4a278ca726524c9c9048d652ce2360c9ad94e9274a564c975566fa0de32bc8de937321ba31049bf8cab2362470482d9399237e4e24b3b8d6928a643546118c3d289e329c994932724123594b388d8326b63b5c9d2966f2c593c5e9cc91bf2742528486b974521be308c9ca8c43195e4dfc8de8cab26e6)) (q (ReplayFast.packedGroup 6 0x274435b937d1d424fc4747964d28c22714aef94e1034251dc1c48f551ea610149b38f192a7d4fc64d995730dde1c7425196e723f21adc38589bd25ee0a9438c89b900da4fc418283b108de1124b93937d22aa1024b7896bf2d3a5304aa881a72e9a50bc7ff89bb248e45d49129172a6bb496438e89b32ae6584c4e484a30e3226e40368305076211bc9be82a50dde47342f9935d267626c478181b126be3dbc4e7899b244646944e889c504b24f1c9e793eb2a4e03bc18d94b321554f1e4d99573288a0b4c9e393d89edf4d7c38e89b32ae63b7492c96131392128cb73871913720ec49ae81a718320c14237933b1ede06c4781955126c6345c2f989b10bc617d48e6806d189a327c9be9615054a39c471786ef16d23a848aa84092de257349e793eb01de3ce4385871b0ea65c6c94f89bd173e2744a25919926ce07d40f881e92d3a445ca60900d1d224f2c202908f27ba5184a59808923b2455c9ec944726160c7cabb8c01284a1b3c3658cb727d24bac3d08d6ea6bf1c744d98edd24b2584c4e484a32dce1c644dc83b126ba069c60c955126c6345c2f989b12676178c2fa806d193e4e64626830508de4df48fc82a51ce238bc3778b691d425d34a17935f0e165c6c65c9247299e2e7c4de8ce113a2512ca86955703ea07c48df900d294241bc9e593a12e8a32bc79494b3011243748de929f2aee31049b993ad26fe4c9486a8cab184646c461e91c1289e59dc6538d692652514c99392091aca360c866930b1d1e5934a30919d288d4c2e4e484a3060a26ccab9969d08125bc420293eb22ae4c2a76ec9c909463b7438c89b89dbb584c38e89c9060a3b744e792590776461caff89b30dde1c2c4de9727134647ac4e2889d08de4df438c8681235a56b4b8c55ffac2649648e685ed26c20fdc92c871d0bda26e41dd9613239a4d8476e89cf1346272418289b30dde11bc8c3937d23d657fa76ed25913923b744ce89d12bd61c644dc55eb8e3a0eec85c95ea9dbb1c744e4849f0d02584c92c830513661bbcab98edd0e321c2c38d89b9137a4e041dd972723f2102c35b846f2c4e4bdc22491f12b1203eca3989c503aa52baac4c9b326fa1024205974d285e491cac451f18e3a272424f93810862423aac4c9bb242248948b9924b2b1145ce2179432a11f136427289b1138a00f48474edd8e3a272424f86812c26496418289b30dde55cc8e685ed0be626e49b089b1270201b41dd8409285611bc7b7937d0e161c6c4de84491dba45cc0fa81f103d247c49ed93cb138a0954a5984e5113e5bf4ba684231376029ca19814b244d584e10c87191371496692c87191371496692c95510e3a272418289b30dde55cc75082192c26128c51181b103425bfcad381ad26fa47e4a6889cf1d1e488c4e282ab224e1adc385871b2e3626f45cf89d128965434224919925ee5184a50942f2e8a491c8d79511279e03bca3b83891ea61014a0ad1df1e333c6487d5477834226f497b89b30dde554438e821913925bfc9be81ad060a273c8cc942f248e46bc0d895732446271425182ab279e03bc94e8d711a2e3384ad38c9f27321c64626955720de32bc9c293a12e9a32e48de9373264a515c0d38c1921ba31049bf8cab23624704b3b8d691b0243344dd972723f2288c7388e2f2926302c6118c3d289e329c9949327241235946be8d9d1abe35e4a3b9045282a511cb518e1f1e6226147ce9219258a5302a0ac9cf0dde39a4aed9415212d51de0d681a7215e51dc0f194a2aa2326f493e951129c1449e4e49613136655cc377871d04325bfc9be94d1139e488c4e282ab1d1e0c142518719189a327c92c81ad1a2e069c60c81a10362288c73895511c5e2da475085f50bc617cc99d89b102e2449ca86955703ee42e4224919903ea33844e8944b26be5d349ed900d28c22e7c9e594e1137632e407794472966024c04493eb063255dc76651278e1626f2a68c71d136655cc4e483052c26128cad3871923f20864b7f937d24b2288c0d395510dde455420496f129a2449c35b870b137a5c9c22492f723fe53047ff8f9d202a189c7bb86bf1f664f647c5c9bb216e3f948ba86a50d4e522ca4b86191f1653b27ffd5a91ffe4f9aa60c9b32ae65bf49088fff938a136415589b1080a4abc7ff94c0a9a3534438e89c9060a584c25195a70812086492c8a2322aa327c9cc89b30e3231340d68d172dfe069c60c8e711b46271c7178b691d4217d42f9933b2b9a26c48378caf0e161c6cb8d89bd19c22e7c4e8944b2a1a11248cc916103ea07c40f493852bb6528494f8e91209a544c9d09745275a5184aca808921ba4354a238ed72aee3104611937f187a32aca279391194e4dcc9c99063264a5cdaa68c9c9136655cc377871d0432584cb7f937d2de20c1425195a7081249645119155193e4e6438c8c4d035a345c8fc81a7183206840d88e712aa2368c4e38e2f16d23a849af942f2e9a1c2cb8d8b9f248e533ca6889bb197226f467089d128964a7c98a9493237e5434aab93ad2e8a302c85393a120de59446118c41195e43249c3937f237a513c9958cab26e6329c9d3937923624c949c69327273a4e94b3b8d651ad2360ca2990cd26e21adc97b91af2a4610e47489461288e5d04abb94eb017a50dca89964b222e0514a6f5523937a26ec0d88e672a5e0f94a918f0b27d547fe25186ef23fe) (ReplayFast.packedGroup 6 0x4e4c4db95731fd64a444e483052e4e273c2049579274e4e3482d932720b235a468b92091aca360c9bb93852712514cb28938726561bbc8fc86b70d364d847488e2f1d42116c22189d128962674a308e712a72069c7b490b1138a587465b89b11e8e4de4a8f952f274a208c8be9446ae071c6438e89c913725c0cb7f56fd82be4a72b81c70b0e3226e44de9259136644b438e94d3136e55cc7f5929113920c14b9389cf08121bbc8fc86b726c2535422d84432e9a5c0cb0e89b92e06116c90f89b32ae60e4c85889b12dfa1b1495488f7079654f2b7ed6fd27924af44e2944505565644b86561d9372587488c54d38e1626f438c89b90e3a2724182919ea6c326cc948871d13921c644dc937d2dfd44b638c871d13920c144dc82190e1626f489684a32e4d44b692c89b71372069c4e484a313720ecc8968feb136655cc37791f90e1649644db89b9137a1c6c4e4821926c2534c35b92f71fca273c8db89b92c3a1bbc38e89c9060a273c4de919923f247ac4e283852172274410c846f13763d5492581112ae60aacb8683c911ba545c1e38f6d00b2017c0ba93b5286e491c10e82332272274c8af8035288a51a29dac0d325193db64e489c5055611244dc8219137652e49a180ef01f207a47b69433288a3c849da5361a9a61c748968feb136655cc37791f90e1649644dd89b9137a1adc4e483051fca273c8cc83b3137208649b089c7139e26dc18289b32ae642e48db907327e64fe44e891eb2e4a018c0ad816329ce27144d8945129ca54949dd9107257a41c44128f9d1f6e40bc9619542a9a71c744d989b9139208649be96fea25b2724251871d1372272418295a6aa87476caa190329fcb26ec92c81cf136d3da60e789b69fd71c6494891cd24b2306c4db871d13920c1471789b30dde55cc5b48ea1137231347f58e712a72128c0d383b32dfe42c44e28d6f26c2531c9be8f6913625bf44e391b7193e18142f5951f0eda136c4e78e911fca208c8968393263645547cd94d32c6255e4ae6902f03aa26ec65b8d1725a24c1c38589d1289626f4806968128c24464a23904d25d640cc5cf87b122d6504a7f5c9b913923fac4ce89d107664c1a7f5cfeb137626e4948871d13920c144d986ef2c26412c1dc931b139e4c1c4e8873912523eb48ed91fd228a487c8bc973aa60f1c7485c870b1379584e7f589bb13724a448e69259136e1c744e4830513661bbcb098739260e273c49493b91f5a476c8b6970326c24da424991450d665cea9b4c71d13761ce438589bd139e26cc37789291f5a4ee48ed92b7138e49644db89c9060a4a448b69703239a55ccb9393692e2a474407d91f9285e1aa4986973b26a256043398687120a4a4cb758825258a40cca10896125da58ac94052b7a43e4ada8b6c6ef13761ce44e789291f5a4ee48ed89c91e9a4df49b48493228a5cec8fc86af22da4a4a9b4c6ef1376273c49493b923b654144e28739139253ec8e8936923f25cecac09020a60f26e438e89c9260e5bfaa54c9c710b24254a548fd31fa14c1e92c89b703aa4c1ab51d09524e14c1e4d989c924b226dc9488feb1376584c4dc870b137a1bbc39c93072e065a8c38e8443243e47349b08da319c232dc626955720de306c5b492d1219e54349d690d921ba31049bf8cb1237a4dcc182849f2e4e55e46058c23187a513c65691b12382416c9bb91bf2712345c9219677173e35a464f965128a6329c9c3932926564c9c9bc9209274a359482b8d831afe43346ce908307661c748e693611b465aac82b8d7f1b32439434386732896271ca2689b91c5e272475093f327f24464a5f920300be058c0ac904d1362537430285eb26b2476c76b91fd24e250346c98e912d2a51849c18e331daa517c8778e1d29d6216c81a9248ad471bbc0ea974ca60f26e44d992910e3a27249be96fea2db26ec2aa89cf12521ce4377937d0af647448b68493122a4514983561393721c744e489d10e1626f422196fe9fd726e44e4871d1fd65bfab15d62b13613fae92c89b71372069c38e89c9060a4a447f589b907724c6c4e79613133a412c90f96a324b226dc8e689b30dde55cc9b093f327f2271c03189b10bd6476ca9594bb071e5484a929107104a4574a2089bd088611240f8816303d247f425189c900c626c42f591db00be01644e78305230e539c81994dd281a1ec48179041205a48ccb8e515d838e26da98dc49f081211aab09c9d108861c2c4de4feba4b226dc4dc81a70e1626f422184471fd627242519291239a26cc37792592d4627444ce9613138a26e44de89cf13920ecc4dc89b7060a26ccab994bf22324fcc7a3805f2636441c01a970d22ba03bcab6561393661acc8f54feba4b2073c4db552b939e26cc40f93c92a563faca0e56a393724a4438e89c913664df4b7f53a796d226cc99493a719724cac96894d7a9ae4e1ab39c9c905424a92aebd00d288e575c6b28d7d1b3a433487396732d45496638e89c9060a26cc377957324b2584c76e84a307625b9c23791f90e324df44dc806d26ba1adc38589bd2e4e112497b93f10eb646644e7915508125bc4b5f969d034e47fc84794c11ffe4f647ce90151eee1afc7d98f8aa7e33b7492c871d2c26272425196e723f226ccab986ef26ba1c6c5cf870b137a5434a509745060a0a9438c89b900da3c8c07c80ef076211bc224971b2896))) (q (q (ReplayFast.packedGroup 6 0xe2488b567b969e59ec0578f36ad5f5abc1c4837f223147168e289ceaac726f467095572ac547be4e382a123dd40e681c931f1ce25134b3f56758a6659d27b2cf65255d5816b02966aa0f35a0491651dd860247728f7c9c7060247ba916d0cf2e8a4374620937f195646c48e096771816308c61e944f194e4ca499392091aca41bc65791bd26e64c949cc9385274235a4a298fa1219a46749ad923524595616ac28b82accf0bf417a89d124b6599c8164fab903a1574b34516f9c5e432aa33c97f1c3d5ace6cb90e521ea27246c995772d65567e1528406a5974b2c4dc566bacd6567ab1fd63f2759581632396049f4335a47d0542ba22e01a4a1551b585ea46d2ad9c9b70bc617d4ad9535193a2273c4cc930d26a248fc4da53518e3626fc38d92ff0a7e273c4e886df26a222744db8999261a209449493b928ce071c860916f282e450435b8fab20f15b764df970393925c0cb6e899b2e362742b6ec7192dba274494897030e3a272418289b92e025b0495b953909465bfc1d981a7138a461c90f870b2c9e47f44de931b07265c9c20183cb2c394ade4dc83b325221c744e48305256e3d8c23752b793721c2c4de871b25222724b6e97012e06128c4e88739256e235cba689c901ea48844d888d126b20c1422496431252487c8b386f1230e486c42b831f2c1647944e3904529ca42548b791630d6d5b06b6e89d12e021ce4b81892913724a44378871d13920c14ba680f5136e128cb8996ff0766461c4e2921f2d62593c450916720f645568aa895b10425a62b80d74d13760734b80564381ea0b7416b91e4ae0326e41d989b90e3a2724b7f8c19136e5c04962974d1376572c65c8c4d13725b74a2589d125225c0c378871d13920c1407a8e2f1a2e3a84385871b137a33845cf92212a1a555c22389b1294241bc2f9974526ee43748df8c4127424dfc65891bd26e64c94251846b230e590c2198f4b2d82327c7479493279e32aca308c0b2362308c8e08c3d2cee513c6b48ca728a64ca499392091aca360c1f98e712e264ec41f083f1247e27146b789c71cce48c45b5882109be1db4a23907721b63e54798570193720eccba689bb039a5c02918d23103ea4d0ab80c9c909465d344e497012dba4a44b81871d060a03d42378f0f2d222712787c9b72e9a272407a89b90e3a1c6c91089b10be60c1438589bd2e4e47e4b58921b279e3c3c7c9912b0de24cd426f93e527c65c4c9d882b12aa21d3c4e3953d0eda57b441093d121024c1493b81f524614f4690f89bb13a24f449e98ed120ee07b40fa81f31f2a4b4c84a8f552a0e49b48b383d322524c44a1956b1a88a0b9417096b0ae0326e41d992910e3a272418284a308d55b7638c89b90766272438e90b90e1626f2b81d18b2e061c641d989b8ae074a44b81871d1392273c24f974d01ea0c14172921b1d2238bc68b8ea122aa5b7464f93990e321c2c38d875b2e0226e462689bd19c22e7c91089d128965434aab91e513622674a3094a120de3c747978e712e8a32bcabb81db03a23554b8993b1270a26dc60c89bb196e27146b789c71b464e8496485f321ba46f426f95a91e7651546058c4126e64f943038c2326fe4c9444c8c3d1956513c8d88ca723824ca4b3b932720a95c0eb81871913715c0e1d997030e3a08644e48305139e127c218846aae07462c1d9871d04325c0cba689c901ea0c144e782e5093e4f3c895921b22aa4c6ca7e96dd243e4b9cad19713276227144e387190e161c6cb8089bd244227444d885f30eda137c8f29047063e3cbc0ed81d113765354938942f202e5544201908b11be238c821815b276e49dcaf693e3278646147eb860d217655cc417906d10614b9e4e7974d03b626daad1c71d1392273cba6830529fa5c0c340942f29aa07444dd5703ae060ecc38c89b8ae031c2c4de871b2e9a2724172849f060a03d4b8095a323cb4794aa757038eba5c0c38c89b8ae075d34b8186ed25ce26dab81d74d139e076cba689c901ea1c744e782e5093e5c0c7388305043253f4b6e931b22aa4df43ac8c19136e5d344e480f50e3a273c172849f2762368c4e397131ade2714abe821916d60c1490d8e911c5e345c75081d1137632dca6a92c924761c2cb8d8b9f244226f44e8944b1362518426f85f327aa4f9c44c913b2bb63b5ca2395cf1c3e55dc18f80872a9d5c0e4e789c92e9a5c4c4e281db04325d3407a933513621c6c910537d939e1c74182929126fa53f28cfc4d9007a26c27f5d1f92e5d5766aec9694a1ff53a487f512d9ec24ababa6c9c909465d328b7c9d10d321a6c8ed916eae9b1c644dc871d13925bfcba6875f0eaa272407d912d136655cc3778feb233e47e435b86990e3226e4182870b137a5c0c8cc929124b226dc22d8443256e46dc4e888d123b624a4b5693b929862712ba6c71913721c744e496ff225a26ccab986ef1fd6467c8fc86b70d321c644dc89c9060a1c2c4de970323324a4492c89b726fa535422d84432e9a4adc8db89d1240623cc47888d123b624a44d896ad22a24ff44e289c704b648aa8cfc71913721c744e483050e16467c4de5703a4b226dc4e781d50e3226e438e89c92dfe5c0c3858ce10e3231344dc89bd2aae41bc92c8c1b16d226cc89692d1219e1c6c5cf974521ba31049bf8cb12a1a4eb486a8c23187a513c656939126e61c74a698c9f194e) (ReplayFast.packedGroup 6 0x26c483a92b909b24d12b3ed4e921dd4f569ea9598aaef5b04a9b90cf2e8a302c6118c43287232bc9cc91bd271e4e84a2b96712aee59f483396ab2d655826ad589c5136a272438889bd05be07544db84a107220aacb0485ed0be626c48d095a5ab4a4abab04c3b32b5627141c889b51392072c4dd8711137a12848518f1d05be07540eb918b2c1240044e35609939226ccab989b72762582498f8f4d2b325bfc9eac6bf24214006ad589c5139226d40e589bb0e2226f485181d52002241c9ea872127654006ad589c5136a272438889bd214607548c5900127ca240cad950018e424ecaad9c9c92b56271485184a1076626d40e589bb0e2226f478e821503ae26ccab981d5136e462cacc90032b66182c80088bf292618349088f4d0b7a1704a619249232616ac93754938d7e1b2436596ff297a11ca9d9d5ab138a2724155839105be07544db81d71366128426c919f136250a48d095a4a633075cba6871b136957061118443240d3cf67d88f3cab4b081c4dc81ad0766497cad284069d9726e41da92c31d96497aa55c9c913a252ac4de84430446081c0eb89b3039626ec2508f1d2b824c644dc93b323a2524cb33815b24994ece4e889bd08861024205842f222e47968f29102a95727440eb81cb09424a4478e870f0e2226e44da830501f64c6cb318ef323aa110c0bf847129564f6a8f7c9c7077647ba85cc21504463c7485c89b50e36554a7e3cfc71f9645acad58769139e20849d95467937e0854aa95649a39a17b42f989b92c92471aa53d447294e519c73450eba12a5092808d37f202243aab42c5572d0955fe4df9573039226ca9e6c4d90dea4f928f6c9c723da4f3414d957eaaf74884abd9210a7e74fdc9f94f2f9e5e45fa930c34124c1524e78e89d126324b5ca495231866e440ab8fc9b5104a14f4b8f54938886123c239522da45a26da8b1cc23184a306c9649650ae1706b4b854f3f88860f14246531993a2106c24b93191e7e26f2ae0c721136a2744221929121c2102cae08f44a3ab5d348ea531993a2106c24b931903963cfcb3153198e2226d279fc9d11e8e3cfc1118443263145c698e938726564de48b895d1a59232e2833d0672ca24e1c99593792ba15396ab986df2e874f5cba192109f573eac4d954f993664174a7c51e5a49a496ab05c719137d4d661dd96970e1626f2910cf4d01fe4f62b01d1f92c054c3e34f930ea97b487ca5e542ba8e250aaa40d481216d3d8e1d896e4ae0b27241709704a96b24a4a5a4eed936a5cc4ba64ee59dca3bb2b01d4452c054c6e11482232cc547f68fe96dca12f244c84b51fd895e2722b7fd1f90d6d43de0e989beacc75b74b3186b51e3a43dc4de96632ae626cc38789b9042e2724b8996ff2c9f4ba44e25663acc626ec4de869723161adc78e89bd0e1e26e41d991f923f543de4de84a50e1626fab31d663137a4d5438589beacc75b744db89bb137a1a5c10b966321ee074c4d98f1d2c9e47e47a289b90766401cb7f89c8ac9f3c7453889b9076647eab31c9b72dba07544e7568faae626ca87bd6dd21ee03ec4e450f7936e43dcb6e89bd0e165ca453889b90d663c7410b81b513764bfc0ea930d13a22724b7f847d25d25c344e25729ae5248fcb4750f7894a5b727a2c6df2ae63faab60cd652d8152a642d94a8ae233f24b885213937e43043a4559b936226dc4e2803909d942de4dd89bd037a42da950d6ab254152a67f094a8a10b42144df53e9a7d2273ab41c1b52d05599e24f9666ab6756ccacd5587ab0e484ab21d64313695bbeb7789b4a9b7536c4dc4ee79dce26d2b4fd69f1391471617291c4ade30b94b784f419e823d12b2ed65d139d43b687689b6a61b4c344e750e1a5224382b86c4a32e19456e8ad96dcab2f55ccacb5165a2ca273ab79d1f92de547ee8fd89c8ae233f34b8850a7943a4bfaaead0dd2baa429a999d573266548d61038ef2a69b4d3423b5711ae224adc4da5647a19e5d1486c9647173d45be4db85f322dd55ce29f957313693c7638e89bf139212a438e89bf1e3a272407d92350e4626e494881ad21ed5116a2289c8a46b272438e89bf139e3c7407d83052b56530c4e253338dbe4cca9a7d1b1272632e465392c9269e513a78ec72513695c7eb8f93e0a2df1b9426c9598ae1f273c494970ea74743549d19062ac8f4adc9d650ff938e368c87f53e9936626dc272882727d2591cb3456d993621ddcb6c56b39b2e41bc657953718824dfc655939126e64c948d891c12cee3e846ce908326ee4e149d08d6928a64334b59916f1e3a48d49ba5075936217e43bd96d8a1e71b94908559f876e567a911c9b30e06488ab4fc2df2d3d41764d986e920b9529ea5390f320ea598ab11cf4d01fe03ecb1189b4a4d33f247e389b32cea4f627f4d3d91fd249a2b81c2172e0557469d291b92ba233827bac8271eea2722932c9b32e9a49929b2c20d26c95a5e1069696ab0b56145c2522da5923064916570f939e1b9cb8752b7970a55ac5c15109a3824e3466f93292aae44229a4cd671abe36049a453f794424fdab60cd7f1afa4e5c6af5701a1de517ab35c9b9041a4462b40d1ab2d02274298fc3012dca28c423a5621ad7258828fdd1fb2db95ae628585032d7226e2b0ec9b9041a5872a6bd4a12e8a4374620937f1816308c61e944f195a46c49c98cb719524cacae594d69e6f)) (q (ReplayFast.packedGroup 6 0x24fc7c98e71138a35c474791cb279e40ec79583b126aa5c4c4dc8c4b2b4e0b644e38da313662da4aa08d192d4a55cc83794a126ee553caa886770cde18d4319862325fe48345138c1925c6300c8f0931b220226ec65b855b0ab254dc67089d12896403481992d1237e54b4620914b28c249249d693a126fe511c86c8cb1181646f46119373187a4c94a279457195a46c48e09677226250343908979173e387c780513193a244c48148fb8aa9f55cc1d889c713724d541d680fb20ee0ed487891770e4226f4b02954f251e279c860931b043a26c4951910113a21ddc819969920494f6e1d9925ca97b26fca5e92feab4f1c644dc5345adba4d1407d89c8a97b4c6c51389d1297a598a9a2cf1d268a569c4dc93db0e4252e44e289c91e463e4c37b91e9247e26ccb9881d32c7147a678e960924ba4d14ad389b90e423c8c1f689c91f2644aca5c91e90762271caf689b101163bb48ea9155144e598a9edcf1d268a569c4dc84712aa21c6497f8a272cc607b439093daad3726ecb4d92850ab615648b5955b28214d1621c93452cc6497476c94d52d6226e4840872125fa26cca219155a7b626fc37b89c91e463e4c1f6918125fd4bf69a289bb29aa26e437b8feb0d361c8492e8ed92d620ec44e389bf076a4bf4b9889b113925c4c791912b1f263f8a840ced929aa5ac484053459db25354b58908124ba3b64a6a96b1137217b44df86f70e424d144de821d25fe0fb4791507b93a21bdc4dd8929261a57c4a22915b13895ac64df80fb139142064dc90810e4247a2a6ac3b324b93b6692e83b30e3226e292ed25d2e9a3b644dd81c92db93b6678e846f1db226f422189d124ba266cba6921f230e1bdca6a892922ce2724b6e971301f65ac412789c520f64d048aa9164a4bb26fc92e80fb1391497668c8ed919c23c742358c9f137e26f492e821d25fe06b462589b908721bdc237844313a2461c0e489b32886457c44588972a8255bc60c950d16d255fc3908b9f21ae308c61e944f194e4d54aa892e9138a3d1465c9329264e4824a50974521be31048088cab27264704b3b8d71273241bc657938527424e449b9932528ae42247388ea128963a3ca3096ff261e11244e48e2f22b653eca7b928d29720b4c16c96ef208250dc9e99077253e26c49b58edf2546441426c943125c65a0c7b9901d2d6e3e9c8048d8b216e3bd43538e1f292e215c2b54f459e3a3b644de846b0dee3d1292ecf1d137e4d5476c89bd08d6461c23786f7137649744dc95832aa206d497489c51e8b4a344e4915b2e260b4ca2289b32ae63d1439096ef13621364b6a55839e3a11bc76c89bd088627444dd8929137e11ac8c386f708724ba44e2958327da51148ad5583a682272292ec44313a226ec49489bf243e1bdc0d68439200e4bfc90c909721824ae492e963523b13b6678e846f1db25b7407995832cc61c3c38581ef137206b497f55839db20724b6e4ed99e3a11ac37b89b32e9a55cc4df9355268952f68609609139e1bdc4cc82171e3a08744dd963512525c3c84b94bd1db13cb64e480fb23aa53ec42a933e9e033e846cd90cd2a6e310484193131e02594471993ad27365a948728f2d1b2e3554ac156738d8a1af434c94bca33f4eec8cf89b6a68b29f4b7f5609894256ac4e289c905be58249a2915b2c1226e439089b4a68b26e44e483050e4226d2956d4492559493e92794b301c55826ad589c51392428c07d83052985428e25089c92b5627148518f1d042a07544db81d71366072c4dd918b2c124d144e391ef07765b94b3989b123f23d342f984d92e794d16b049551042a07544db93450be626c494c81d5136e4d14ad589c50be626c48d089c92146582433c89b509420b7caaf931908621c444de82ab2b49557e4e495ab138a428c0e589bb03aa26dc0eb89b3136a582433c93450be626c48d0862d0bc6473434286712aa20854ab9918b1e9a4884908955f137a3b2cb908555136a15748b5855b0ab24f84aa289d51fe61f6c7e9911aaa8b4f84aa28f831fa6503aaafc71113694c660ea89b7268a56ac4e296091392428c98c8679136a55442508f1d042a0eccaaf541f8ab6507aaafc5f3136211cc8d9871113794d16b049551139256ac4e290a32632128478e821505be0ecc9a2955f25fe59cc95a84732c1e0e4448588f7265e4fbab39c9c9060259ca95ad2b5039626ec0eb89b32ae6462cb7f869b139256ac4e290a32632128410a96092aa2557c97f90c1076626d438889bd03aa26dc85c86710cf252ac47f88f7121a4eccb4f95991faa183436094a9284d4aa60b0925ea56b2724ad589c52146242cb04555fac122724ad589c52146557c48592b4aabf2724ad589c5214623dcb0452b59392040c0788f4d0766072c4dd918b136a075c4d98711137a56ac4e290a303aa26dcb0486792aa2085416f92b523f21024218973d09b2467c4d8925f02be056488b82ab2abd5cf64d99573136e5664b9e9210a56b4d1425089c9042a56ac4e290a31e3a0ecc0e589bb231626d40eb89b32ae61c444de81d5136e582433c82df2e66583c1c893b327de566490886c925694d1625089c9042a56ac4e290a31e3a0ecc0e589bb231626d40eb89b32ae61c444de81d5136e582433c8a752aa24c64a55843912522664b9984732c1e4d147a688f727664aa48869598a68b26644db91b325fe) (ReplayFast.packedGroup 6 0x598ca8693ad21b2575425291d50442087cab9918b279215642af91112e362744a0d8929193e4e6465b90c124ba306c155830522564f647b891591b463a84a2596091d1e518468c8397036a4f6c717915b251a53ec7958f2d05b22664738913307fa0fec7828c4b1e360eb4abc939521d6302c65793ed2e5e308c8de87a3261e1a5c6219011271e35c46708cab27424dcc8d893252382515cb3b8fa1280e53dc22481e9186630f4a278ca726524c9c90496c11aca367484194b3136217ec28384d70e422e7c7738ee3218646e49ba91bb2d56402c6cc940127f64a847c08f3ca9675c0ca59924f287600348a45407a4ba3c7418280fb2b4e06d42529703280d44ae8c5964f2e2655cc9ec93c92b4e4564b04941b2e9a0e5c0da8f1d094a5c6c4e8970322561e7c4e480fb060a49748ea90c1038e26ecb3189292222456c94694fb1e560b64796899922660ff41fd83ad21d64fb4b97930f0d2e3ec490f940788e2501c8579157082a5084a368efb0e425bbc8f34fb1aae63dc4ad3970301f6071c4dd855923165cbc34c8fb10d7e0c14252912b1e565c6c4e889292cc649747c793db212a50947df83172dee40b43f587ed293a51eca4286952b3617ec28387770e423b9cb778ee327f642cc7bf8f89242a45da7d8c0fb060a12948958f2b24ba3e3c9ed971b13a25c0c46f91e311c647647d8911f2dee402c27e87ed293a1c84a4286952dde566c7de93fb1efe536a84ac9bb0ab25c6c4e88929060a55cc9ed9703212a509446f91e311c623948ec8fb1223e5bdcb4d900b09fa5274b7793fb0d2a26c47bf8fbd29b543aeb8d89d12e06244c48a96372a3243aa796d5732e362744b81930d2c1658dc7969574a83758244e751cf894a473cad3564fab4e074c4d9560b939e5c6c4e88915104a4c328ead5a72e0628748ea563dac12569cb8d89d1038e074c4dd950513654536283914ca7b74f6c331963ca7b70ed478e93db2c16538c8fc91faa9c7569c0e989b3038e26ec50e971b1e3a5c0c4e480fb060a4d4423794e32c9d4f6eb04960aab4f5b744db89c924bb12a4182925ca14f10c44e7571bae3626fc85380fb1391429eb8d89bf09225c0c85389b724ba0c144e4571bae3627227a3c9bd1e8e4b9488c5431885e273a8c7cf1d2e060c3c8c7525dae0649744e796092db95c0e10b9703137d497678e925d13925b7407d94312b4e4f6ca0d89b9268a471490d82ab07da271497f96092636289c83d89d11376598c8fc89152c6e597499f847113665a640f6808d0e424f4a8e2c9b90bda03ec37b9445146e47144e289b32ae649429a2d5a727b626e42f6941b28625b744e480fb268a41dc92e83b50dee4f3c7959445238a26ccab99251138a4a9416c927d144e543c4dc85ed25fe5544390870f22ee406c9b5928ea4fb1bdcb6e89c901f650c4ad3941b27b626e42f693cf288a47144d9957324a227144dd966324fa580c87095c11fd5580e92e934513925b74a1895a727b603ec9e791c513661bdca0d89b90bda5114ab99251138a4a944dd96032bce543c16c8f2b20762744494930d2a9e2454b1b8633210a5a6497186bd22cd580ea2286f72c06424c87089d0a4a326cc450925109ca554497192ff2c125b5cb2c51c58dee471417089c51142580c87089d1125207244dd55a7a4ba0eccad3541badba272407d90a713a2506c49481c71375506e9ed96dd139203ec8539431268a41dc92e83b50dee5ca497081b52a1e506ca0e81d3038e4bfcb1b937b1366430435694f2a14f4c6c8535431a4ba50c4ad396dd139203ec9aa91291522274498d90e125fe116c1ef910ea6ab4d5444b9431137217b492e86f72987244cb6e89c901f60ed41d889c729922714a61915b288a4fb29aad431137217b492e83b5268a41dcad396dd139203ec37b8f1d1d424d54a5e91f9122a251cb1b894512763a3c8788e71075a43844e8944b2bb65184a2387210e1e1ab435a89bd19c2327cb44918125fe2874aa883ed22ee4f3c79596052c864a3c4d982d9299946064dc925d075a442ca868b9f13a20ec46d189c7076a4d1483b95a71a3217b462596dd139203ec37b90c123020874a0b929327a626ec65b89e713623e6c8bb9019284a421c314912f136227244d992832642215481d50878bda1bdc843926313665c4c4e24f9ba0de32bc8de9373264a26c4964860b0bda38bc33b86250c42306483892bb1f361db479889c5273e5c4c5b450e1a1c226e2878c9b9133243844e8543187664972a5ed4bd26aa5b744e480fb268a41dc92e83b50dee3c742f681832862569c87889bd2d164bfcb0493e513a2110c8708f4f2c0a5b849268feb2ae626cc1f696f8a7cb457ca2283ed279d5a2e9a290770bda52f492e83b5030643c44de943126aa5b7437b931b043a27444dd83b12d1658248af568badba272407d94452e52456cb4593e5242e27143cc902aa97b4d54b6e89c901f638bc9a2907724ba0ed437b8f1d1d4255443b192ff297a483468c93db2c12289c98d8e711372312c74789bb196e598c4e8944b07620eb496489292a1a442c110821f2bb6457ca3089c71b46511491f9729288e456c9e7968b16d630644e2829f05621c3c9748821193e33842388f971fc63cc49564f9793761a6c7cb8feaa6ab5b744e480fb1c5e4d1492e83b50dee3c7475092c5113a222c450894d1296)))) (q (q (q (ReplayFast.packedGroup 6 0x4c9c904953718824dfc65591b1238259dc8378caf237a4dcc9928d712dba1ddc83c563d936658f437492852cd259d29ebc9b321e620949eb5669903e59a2b61d1f912225b0c9b2944a9e6f300c60092c9027626da8bcd21f2de629248bc55318766128ca988f372bf15abe10683b32d5d3cc68fc891126c9538ea718f3113a144b6ab59434ade30ecc251846aaabb32e43618cb69f2339c47c8900d090255728e8c44309264742aaad555137d5c161809704ad1f0b94b4796f09eaf3d5c89653f3a8e24b5c9f9571ba3b20ffa8ebc4df23ad3bfe77f9030adbb5b74b8d9576ae3f1c44b6e5171ae3645c28fed1fd2e3d3f1e7e396dca45b5b74b8d922ca2c75c6c8b14fab9f565b729d1d71b274549a693496dcadb35b64b6e5585ab0a5b7283ad0752db94fa69f496dca69f5c6c9a7556baad65b72b3ad6752db95ae6b5c96dc9fd71c94b6e5079adba5c6c83c54d7ae36535a95bd2b72db9418eb8d9062a74f5c6c9d34f17ae363c5ab37d71b2cdd4ea6b8d93a8aca35c6cb2850d5ae364352ba2d71b2e893bd6b8d8ef4a1af5c6c86b539fae364e7ab5dd6bb2db94cde99b96dca9df1c44b6e4ff58e4a5b72b5ad6b52db95b4eb6996dca2171c44b6e518da31a5b72b34d6692db9475638896dcaa7747f4a9d5561a3fa558298ed71b2639497639096dca5834b04b6e51d7a3ae5b728fdc58f2db945ae8b596dca1b32124b6e550d8a065b7284fd09f2db9508e2e096dcacc716f4b6e563d8a825b72b73c7112db94d5e2a696dcabcb299cb6e56938e425b729f0d1fd27c143ce4d9928521e5593eb6e907702c2593cb5c89c72d265792b27d07703224fd4b27574393661b942729742ac9f0eac4e354e5a9ca26caabac6df2ae95776b6e87110e425772b49c7212db94fd6b6e90770a164fd2b17c215077658baa71d1ab139148c622e9230ab4f12bc152959ca7ef198483b91cd27ee531a9a6d34d08d55886b1096dca14747f485181d32b4d5c26b8496dca5c355cc9114f93913a3e4a856d5f1215a48627c9cf9323955d3638d96dca837110c2498472a3cb47944e853b19392128c9d855a7ab4e26cab81c9bf21ee26cc0ea95a7904e273ab8dd1fd17395b764da91fda3fa5b74b8d9609139d5c6eb8d89b92b4e5c0c4e496dd060a506cba692e107664624a71541bab4e074cb6e571badba569cb8d944b13a23c74b818ea123161294a0d89c51ade5a4cb278b692e9a34649ab96e7138e368cb0481c72c7a327c4e78e8f137632dcb318e712732508ca3092d11252543486793ad21b257544e48e2f23f60c1492e91d507660eb42388c1b2182312caed904f22164ba40f79395288e302c620891519c232bc611937f227e46fc8de8c3d19564e849b9944f23624c9465391c128ae4ca4b3b8ff5264e53a4904928529de575a9abd3571e3a327c9cc96932ae6462c7f591f92c9e5d3468c8b69283635bc4e295a7036a1294b8d944b13a25c0c75092ff2c12071c974963d2182273c74789bb196e598c8c78e712e5224a4a3092d10d2e1a64a8689c71b46457ca7894e3139238bc8678ce1275a565ca1188a1278a0ecc1d68469237e4364aa0900d209e306c76b8c4b274257547998c41288e302c611937f195e32ac8de91b126e64704992967728ae517470e8e1f227e0c7c8228fc724fd593e0e995a6ad27569c0e989b2a837506cad384a52e525a4aa0dd5a72e362744b81941b2c12593c4e3830f1e92473c4cc930d038e26eab27d6092836569cb8d89d12e06593c1878f49239e266498681c71375593e78e8ea12e36512cb048e8f28c2506cb2797132e9a34645b495732b4e0e5c0da84a523162744b818da322223d3497f81c7193e43044dd8cb72cc64e64968950d043e088486793ad21b257544e48e2f060a4974155915b251a53ec60d8f2b05b2582c4cc8e7122660fec78283fd18960eb4abc8f1b272a302c6578c23237a310c808938f19564e848d8938b264a4f6c7e589152e5e4c3c34b8ce1238259dc7d08d6928a658dca0394f725d211240f48d71186630f4a278ca726524c9c90496c11aca367484192e30af252dc96d9421239a1c845cf94b927a65bbc83b8ee3218646e49ba96ab1b324a84a5352e3aae64b8c2af94b3229958dead393bb007245364d885fb22994f6e8c595a7072e593ca0d96092e265d3478e970322223d340da84a525fe272418294fb05565c6c4e881c71376598c8ad82d92c1626641fe8f1b07f60eb48998f2b251a088449490c12ae644fcb4c93db284a487cb1b84712e5e42bc9878697082e501ca3a93bb06564a1c97153dbac9e5c4cba68d192b4e3c74b8191111e9a071c65b8c9f13762da496890cf2cc654349d690d92baa0e5c8c5941b2c1206d425292ff13920aacb8d89d1060a53ec8ad82d92c1626648998c4b272a32bc8de925d18360fec1d68f052af2302c6118c43202232ac8d8938b264a4e649c793a107fa39c4795928d1c5e24a46d18ea128963a3ca30957327b6452ca8c83cb23c6447c489870f2992530c805966d2e5e33843908d71187a4c3c8e08b9f29724f4cb779457289e59dcb289077194e3e849c392bb2652436c99593bb264e4de4a039209274a53dcb6096ab1dc636746cc90c321064a9ab05c3052e362744b81960b261a5a6486351119392569cb2797132e9a3c74b8180fb038e26ec5b492d1219e) (ReplayFast.packedGroup 6 0x71ca0f529b939e1c0c413929aae0f2724b4997072e9a26fab83d74d1a3226e410a9707095258bc6d18c4d29d23f3cb8894a12e8a3f24a719049193e5b9c4de8ce1043a555c0e4906f13662da46579573222a3d340788103236a072c0e390d7139e3a3c4db8c1921be308c91192291882404461e89c51ae232aca279391194e4dcc9c995d1264a4704993967724123e846b296c11b36365c84190e527364b9478e8ea1243a266471789d125e238cc22194612ace43fc8d493a51c6242fcb4a8d931af2357cad8950925ae506c91a8f25066e0d049189611205a500c0e0917127e6481477490c2a43b26e4b7389bd043a5c1c8da8215039226ccb1791151e9a072c74781c7136e55cc4e79223138a4b94914810301e23f3490e53f393724b5c4e292a927e640c402b925f04c23d2c0ac9414a55326e41d492a89f9b27144dc8fcd1f9e45ac1d982ab121a23fc93a89b124be05640af93ff1ffa4f8483b95e128ad4ffe4e293ff24de587c83b95e328ad49d67e68fcf22d6543493a8ffd2bc94b964de89b9042a12a4738953121425c2c1d992d50712497c972907513a2512c78e95db2d8d48764dc96e7137a46d40e589cf038e26dc88a8f4d042a07244d9957324462714b6793cd13624874a9892f2a43b26e4b7389bd2e0e46d40e589cf038e26dcb8894e9189a58bc6d191151e9a08540e489b32ae6488c4e296cf279a26c47e78fc929c65d3468c8ce1193e555c8378caf29425d145b490d721be310460c8c23202232ac9c89373264a30f4a278ca727264704b3b8fa11b36420cae8932724125b046cb90e5273635c4747810301e23c74750921d13a2512ca269461076638bca2f925f1c6659fc0ac815f1c624a74aec90bea43b26f410e84a913723c740e589cf038e26dc7a68215039226ccab99223138a5b3c9e689b12452462c08180f108860ecc1558f3124be11bc90e815902be0cdc79f848d222e0f8c1309414a36b06b44dc5115ae9a12a410a81ad2b5558be251962f2e9a26fab17c9b91f9a3f3c8b58fc92c5e26c4a86830107765d3410a8a27039226ccb7389bd1e3a41cc88a938123ba5c9c8da82a5035a472c96793091e96579488c9117206255ac77e9436a36b26c4b7391b513a255cc10a974d077654347e68fcf22d65b2caf2953b23f6462c0e581c7200e273c4db936f2c921364b87867111ee1adc838926d1f6e5204909562f937258bc4db82152e9a0eec18080691e3a44548ee96e7245226f415281ad2b0e56acade934325d203c40818159138a4b7412c837f21f55c1eb83974d137d5c1e5139706a83f48a44db5707ae0e5d344df5707ae0e07244d955e5abca4f82b83d6e72ae65c1c7e78fc929c65c444de8ce1236a27449488f1d2e9a5a4c4df8d191372313425295570776327c0d6918b0392072c0e3941f25fe273c4db8c191e9a2724911923906025cd48ee82a5138a4454b93900724324224717892921424b3ca988cb90712572496a8eff1e2d4226b8389c90602327c9cc8c4d1372555c8378caf270a4e841dd84a52e225284ba28fcf1f92538c0e581c721ae401c97489cf136e306486f8c232e1e27146b89229211231048088c3d19720a8471793eb2e5632aca2791bd2362442478b8ef1049a040c653937320b659dcade932928a64c9c90496c12692542494e81592596497c7aa8eff9dfe430ab65d74d137e3d344e4918b0396071c18089cf136e4454b9596caa36b26f49488f1d2e9a5a4c22189bf137212548ee89c8a5c34b844d95707ad26327c9cc89b92e0e368cb8894a12e8a5d344df8d19236a2da486b81c721be26dc60c9395184632bc621937f19564e449c793a129d23f3c7e494e32e225b9c71789bd19c2555c9b98c3d264a513ca298ca727264704b3b967124124c9cae8d3292ba24e9a8dad74d039226faa0fcb6903925d344df52bb936254343bd85f925754e8e4db8c1927455c1eb498c4ca58f12844e755e186fe5782a85cd8b1b12542c3d792c6a4ab5cac18082a507624ef4235919107fe4954b834f93a58a3e4a963c9bb258e507c4ea4f219846310a9e6c9b70be64f32914cf1d1fd25a4c4dc55ab944e4bfa932d6c12ce24d24a748ed71aae3554817878520653fa6b738fe9042a12a475092652b565d3474789cf245226f46708f2123f2244c48a9735236a3f84a259461076611cc8c38447067e0cf41998f1f1c5e38740d6958513a2368c4e39557288a4994ad58fe92e9a34644e7922925fe48f49a3821f043a58d4a0e89bb2c0226649648e7107f64b3c1ff944702aa4764aea93372d2646caaeacc9f273232dc8df93a129425d144dd95d51e6632bc8de9373264a514c6058c19184631044e28d7105c226cc5b49065253e07849d6946f2ca20f549898f151b113f867f489bd24524994ad5974d1e423cc44e74f21937a085425489cf288a457c9f689d122524d1c221910306660ce491a91d125fe05cc79091e49fd35d344df5397841a506aad5d5ab2e9a26faad5d693137249944e792c51f25499616f9265138a56ac4df52298dee1bd49145457a522561a9b7c9b70be64dbaa29d45328ae4e5c6b3568f835a5a3a879c9b30dca43cc7f48fe12ce9564eac996792a5226eab0fd61f229d4b9622192e523355a3eba689bea4cb29fc17292652d1d49a64129268adbb433cba28c0b184630f4a278ca72652)) (q (ReplayFast.packedGroup 6 0x47342f985ed2b855bf60ac96fca5733d1c4e786f725715a3eba68f47139e1bdc252968f2c1e555495cd0c1043a4d1c95c9101212e476a9a8d74d1a313d1eba689be9dd726f467095571dd53d0e7a18f46a72326dcba689bf03a65d344df84a52722273c4db81b513661be478e93511de64734b4989b9238e08541d993f91da65b9c35989bd2d2e4d948d1815b02b2272476d833706820cfc07894b5234e43f441389c5072e551c1e6919b13a63d4cae34ef39de65a4c4dc4ef3a6a226dcba693911de63c744e789b30df255cc4df84a5036a08541d996e31376417488589bd04465a5c9b2844323463cc48c996ff240e42944e4833706820c04a5a91a7138e43f4b1088252ad657929a8c9b72e9a4e447798f1d139e26cc37c9573137e27449a896470d6e5a4c4dc81c7137644fc999869b022a27244d896b9261a2664a9c903ca61b26cc4e889cf0df224a44e49573094a4c3490c95f1288a20947ba94f9258a472c44293b923b6241c47d903324de2584b5193eaad735a4c4dc8115136226cc4e786f9036a1294b7389bd038e26ec49489c9022e0ecc94890772d72593cb3089c70702569c8ee959f13324ee4a8290fd2ce63d84a2292bd2b6d591e9a89391136e5d347798f1d139e591c94889bf1e4224548fc89b30df255cc25281b5038e26ecb4989b90766045c08a96f32da258744d883811ec655d49429445104e3dd495e9591080d3d8e08a83b313a227247b189c72d7254eca6c89c5055654e4aa3899911ba49c2b23d69313a24a44ba68d1926a226ccab99391139e1be44db89bf036a129479081c71376442c6708cb7183624549688b691de64174b2390dd256e4eb486a9163188650e48088cb1237a4dcc9928c9f195646c48e096771f4224a448991f91d1e3c74750944b28c226e462689c91e82471c96a83b32aae057c0ac96f12e6a41dc98096f308e61ab461e82fd138e368caf281e9289e5a0497f8ca701e2040c1a0833f265238bc993966f24125b046ce908329d240bcb54957520fa3e7c41393bb138a0e5ca1091df245e098496d54e987662744ba689bf094a327c7799391139e26dc0da8d19183653a4a9d8d9721ca4e6c71990391c6242fcb4a8d932d56558cb288c011e6e05344e99133080e0f444cc9270a6a35d344df89b726a2071c4dd5351a39a1acc89fc9d12722273c49489b30df25d344df84a51de626dc0da94ef137a272471792f92d2626e47a091c725aa0ecc0af815920ee44fc98692192be24d44a2288251eea4b144e280f1020644cc203890711ea23ec93793eb20e63c6c93892df2a425a62937c9b30df255cc8c983012bca49bc4e3911b1ffa587ca80907ca27f0ecc97c93911d1e26dcba68f1d1d42512ca3089d1139e26cc37c89bf094a266489f9539138a209c8af900724d60d042374ef3ae9a3bcc87b9693137143de94889bf1e9a554c11194ef13793bce790974d137e1294ba689bf1de6080ca2589d11e9a4e4474789cf136e06d4ad590f725fe462c4dd89b3226a4d1c75089c91c5e0ecca30913f26a2244c8bc9641257207a4a8c970d138a5c0ca8295e92e715466a8c81172d264fe29a8d3512be258bea9c89c4a27f4e444e783b3136e5d344df81b5040656ac4dd90f713664b445b490cf2e8a4bfc10f8221268e44d48608c9f196e462caab8d1918362664738953924aa27146b789c71b465c0cb108fc7227e58bc8ea92e922be3384239846f2e124b149358f25080658c478882b12b0a4eb486a9163271e3eb4999538f993e433cba290dd1e6632bc9cc91bd271e4e849b9932528a622546d189c7188240349e294471dae52b4989876d28924c72b17d74d137e4e444e79347218244fc4db89992a7235bc4e28e711a32555c60d89bb25a2433cba290dd1e6632bc9cc8cb7237a4e3c9d08c410766087c1109135040606d48fc89132c82250cb68962f03d207bc9d68ce121aa458c9b98c3d20224c94655945323624704b3b904f2396100c7889503056226c4a248115263a06448748057194e274c9948031264e508490491472bad413eba68d19183626dc1c0838b2062413c8219651291e575ab17d2f9170656140f682fd08e13bceb4989b89e435c7c4de5391936e5d340ea89beada34be4b685395a1ba4e5465791bd272232e465592c926fe302c7905187835a5a4c4dc5609ae9a58244df52f9840e5d344df5317943a468e4df8207234552d6b8f81c7048226f44dd94b5262d572eae592f913755c1eb83974d039626faa15d42b13715c1eb83974d137d5c1e4e49707038e26dab83c4a92d2626e4b8389c7077608544e78301230e3bcc4e8962f136247bc4e2929b24a558beb4989b92c5e273c2549707138e0eec10a8301230e1bdc8568ef313a2249449492291f9e4d5c2f98ff50d6e5cd4b7389bd2e4e07244d9964d09b227140d682a1283e5b3c9e793eb2b7a484408180f1038e4f349f18fbb1f663ddc85b86a5291618648ba814702863d4c4e98f1323d93bceb4989b92e0e271c1dd821506023fd477996e7137958be4e4962f139e5d340e589beac5f58bcb8389c706025a4c4dc83bb133626544df82151e92401c8c8562fae0e271c180969313720eecb179359137e08547a490071fd646429acc9d12e0e271c1809693137226849ac562f939e5d340e589bea83f5c1c4e38f4d139212a418082a1279e) (ReplayFast.packedGroup 6 0x4274aa9539191424e42850c38921415a464e4905d2d214986235926108e54bd6afb90a0a0bf5a8482f92f49eb326ec65b92c91eb151c61d9969313713d66b289562a35747e48d5968113a25d349d0562f93622714b4992a92a72468c7af8f532ad658bc221833f066e0d047ac94712d5e3c7496b92d49eb33d647ab848c9eb33d647b252d782b6462c96689b72ad6110ca9c92d7222e5ccc8fc95dd27e62274a04848d133244a4b04574d913a2664ac64f479e8e5d34ad55255a4aa3d1a8d1d74d23454d1e9a38f46ac1f583c7c85351a6a25b72aaad74d2aa94d369a68f46ae175c2c7a3557baaf63d1a7e3cfc71e8d519eba69466a44348847a35079a6a241e2ab1d3512ac54ea69a893a8a4134d44904539fa6a24e7ab5dd6bb1e8d46ceba691b2a00f401c7a352e9a5d23d1ab99d7331e8d45a68b48f46ad6b5d34b5a50c1a1823d1aaa9d74d2aa55186b079460a6135d3498452d5a5aa3d1a8e5d1cb1e8d55ae1118f46a7eb06b47a356e1849a3d1aa1aca091e8d3d4e0818f469ebf03c47a3523584063d1a84ed09d1e8d427e84f8f46a0bb03fc7a351d1843a3d1a89ad1351e8d426e1108f46a5ff5d3497f5539892a3d1aaacc4a51e8d42868508f46ac5f08547a35445ae9a3d1c97c9555268e3cc4b0451d7a3ae26c2966d2cd288a49744dc54459e625114a77c1d31e8d51167a3944513923e4c9c881c713761b9c4d994ef04464d1c4e893ed1332209cb1754efae9a3d1c4e484a9272226cc92e81a5038e26eca779229288a3e4c37392f925fe4c240aa814f02a655644e295391e3a26644e8844323ba271c84d93ed104a474482e83b3246a0d0419b91df1ebe3d4c88b505d936655cc82e94ef0dce50d4b7093f52ad61adcaf2862f21b258f284dcf47136655cc37384a92252250484d968d279218bc36296fea88b3d1c4e48f9309524e440d281c713761b9c97c8f312b1a582490789d122524d1ca228443262e440cb8f8155029e054c85180f102060cdc19d89c523be50a492e8f1d1ea2426c237817b1e4e47927c9cf471f264e428c1cf47092a4be48c15609ac124862857d609215d483eb04920ea7db58249f64fe99e8e075c4e752cda59a3d1aaa8c38d139d4e061c189ceae8b3d1c0e589cea743102c4e755dd8812273a963d2c71e8d4f5e1c389cea7e74be49f956afad5e26e2765c8cd1d9548c62339230ac7b58f49eb5291a5225772954d2f9255149a693489b2a5eb583c97a5385a6a24e149d051bfa6a246fc9d050cfa19e5d12a50d4a12e8959969a89664adbf4d44b6f5189894a3d1a8cfd143233e26ca798cf312d2626e29d8d391139248a4aac93b09e633cc4b7389bc9e635a4cb738f30aab355647a34f31ae9a3d1c79889d11392244410a84a523f20eccb7289c723120bf49c0955127223fa4b799641122a244c540922301fe55548d981c921824d1c99b9101138a0aac7679699284a5bb4b8d52239e8e5d344e48911042a12948fc83b32dca271cb209391270255444d9957324465d349a88f472c1e24444e483b3042a462417e91f9094a499c4d9929f2ae62da454089151e625b944e393812aa25bccb209301225e313467089d12da2555cb4093911fd24d047178ea11226327c4e282ab2dd226c4a8685f309b24f7c9f18fb5274656ac97f8ecf137632dc86081e9268e5a64916927725aa5bb47c89288a7474d44b078f472722244425293812aa20ecc4e4934123f208548c496412da25ba44d885f31502245479896e5138e5bcc980912f136613649f195732a1a4f7c7da8d71138a3384626955705fa5614a509745193e499c94f8b69275a4e8c993920921aa306486e8c4126fe32ac9a7938d2cee4e648378caf270a4e849ca9373264a514cb408da31fd238bc4898f4d020603c4b1195e5242255844a2907d1f3249947e6933f25c95ba6ba68f47138a497cb7491b2a7035d347a38911122a2a048fc9693137208544e484a927024e444e396e7137a0ecc8c391891e62590498096f32da24d0489796c3043a0724ad5930913664b849e6932d13895b0e9a8974d1e8e327c9cc96e719c25a4c62689b9137a555c8378caf270a4e844889609139212a49c88915042a0ecc8c482fd2b0a5284ba28a8123f24e044e391871e62590498096f3225e30649ca9373264a514c86e8c4126fe32ac4e893412da25b0c6d18913137632dc96491b11816470461196771dd64824b1089992d1e4fa495c89b3138a4bfc9e6932d9362497cb74d4f502b605640af903106fe5ba2b10d351189a26e4aab8c192b0a5284ba289c927224b246058c23187a513c65393292d0238bc738962113624cdc99695691ae226cc5b58ed72b963bd2b10d74d1e8e26e44e484a92722085492f91b32a623d3407f92e1138944be7a3974d13720ecc4e484a92722085489781c7136655ccb109539138a488e99b92231e9a46cab10d74d13a226ec4949609139244bc4d995732c424d044cc91c32a0a585c95c8f75138a4c24aa395e511ba49ec7fc953b0c5243ca8e8cf47137a26e44e493911fd25ccc8e8974d1e8e26e410a89c909520694aaa919308be5d347a389b9034a26ccab989bd139212a49c8821525fe4c240a7815502a6040c078834125c241748ef9429138a3d4483b817b225a4f82ac6d6092b19583eb048e8ea62f5d3498b8f46a87f0ed42f1943f2b87))) (q (q (ReplayFast.packedGroup 6 0x3d64a2590ef28be5182957d0112dce26f496689b7255e50a487d89b109ba587c2f996d2a5eb40444e2918925ea2722847c9c92ae6462cb7389bd259a26dc97c9471211e4f3c7a696e12b853d368c492c720222714a3896e7137a4be4180909d25660a847a693d9269a4bd49c296fea11f0c048c49011138a4acc96396e7137a4b344db92f928e2136484789b127025544a158f1d2e4d4f3e80889c505420c048c492b3258e4f3a7a6cf4d279d4e16b7389bd259a42748c493d52e8a26ea910d34d24424f3a808d25d13724044b7389bd259a26dc8c489c9258e4be4a389385266e271c78e96e4a70b5b9c4de9189139251c49c2974720223c7497c925f02b64b1c239846b23660d0493093d723954046ba38e712dce33848c49745196e272464f89bd259a30644db89bb259254dc84e8b6925a2433c6058c231886404465591b12dbe4e648df86f509ca3eac9c28e2f258e4be4a3890a72742577492e93bd080657e44dc8c4d138e368c6b793951dd63f1c99b966524124adcb40925f28a63e84b608d65275a056c88b8d9d1eb254bc8cd8f6121065aac9ad944b1aaa3664a23905320bd5d1eb738ce123125d1465b89c9193e26f49668c19136e26ec9649537213a2da496890cf1816308c6219011195646c4b6f9399237e1bd42728fab270a55cc71792c725f251c4ba38f1d1372313475093951dd6599490494531f425b046b28d9d23ba271c6d18fc721064adc9d68f5921da4cdc2f185f527ee497c8e9959923f257748d592e91d96445c9ad9709257e4134aca8fed0f62517cba194611e9a468ca255599adce26f497c90ed28e246249638f1d08e61acc97450ed9392327cb7389bd259a26dcba389b923125d1460c8c4d13764b4484e8b690dea13947d5947125f24b1c78e91dd138e3f1c95b93ad1eb2338465b92c92a6e433c6058c231886404465591b12dbe3bac90496c1272a59947d08d9d1b46420c6b295571d424e14ab98e2f21da56647dd868523ae497c961939708e611ac4e8944b03d20bf4a26946126125a04a72939f2cfa517a961d6e7137a4b348c49745137626dc37a84e520065664307947125f24b1c4e48f1d2e8e26e48ee89c72586183487686851f76227c84e91f92e7a3f9c960966324914776b7291dd23f24ba2b3ec9c71b4659f29c2d69327ea26e284ed1891fd15c1682e9704a31346244e4909d138a5b9c6708c9f273226f496689b724ba31344dc955720de32bc9c28f312ae61c0c60c92f928e23e4c71782ab27ea483c73895312142567496a925f20ee47344d88feb0d6e1364750930f27be4f8c8b48fb51f4655744e8944b237a5184b32945325fe3f24b88970729c652844dd90dd2592183c6208c0b26fe308c6558eeb23624824b6f958d1e9a439c92a9308a1cf271c6d1907521cd5636b7389bd259a26dc92e89b91f261c0c79892f927ea42744e2920f2a6255cc96a91cd0d6e4c3c8b489d125fe5c1c4dd892927da51c492f89b109b24f8c35f958d21420aacace907724225a448c982fd200e47f297fd6e7137a4b344db925d13723e4c798870325fe43049a391d122824fb297fd6e7137a4b344db925d25f251c44dc93f5213a2714907953124be26c426c8f310e064c2497f955524d23d0a907d6e7137a4b344db925d13724fd479887031f2638bc84e89c525f2483c40f8825256e427c4e8944b13325d34b049445137644a49a389252e0e3d1c984902f1e3a3a84a308f43136247bcb738ce1137a4b3460c89b7189a327ca5093952cca26e4aab90dd18824dfc6558cb923625b7c7d08b6927ea26ec86b8c231dd64824b608d9d1ae24be47a38f53138a3d7ca38970726123d0c4d8925f2dfa357c6bc8d9921ea058c914944d1e3a41040f8921f273241bc657938528a64334ac982ab2ae655849a6957b233e434c35b8fa3218a4c74ab190532196517cb50968104be103c8bf91df1eb6445a869cce1273226f4aab906f195e4e14a5093952cca514c86e8c4126fe32ac8d896df1f4243349d690d32b2a18b4ae194c7287e187c76b940d121e368c6018d930f7a4394b2896952bca558c9c18f9f20a638cc86290cb20724ea4718557b93725b9c4de92f928e24fd492f815b13763d1c7a98f5f26125c1c4e282ab259a26dc9149573242255ecb4286b7286647347ae929127e63d2a7a1d57309b217ccabd86b6aac35b9c4de844713724fd496689b725f251c48c9845d2dd226c426c950d0be65582820cce1137a4b3460c89b7189a52849ca96651372555c86e8c4126fe32ac8d896df1f424fd486b8c231dd64824b608d9d1aca4e648378caf270a514c86697072b264eb482092f91e8e3d4c7af89c5055635c47a1846f08e647748ce8f2505ea368ca2f9681205a420cad88d5f1af23664b5090532ac6594498e8c0318024db40a492a927e640c47a5cf4b080d427eb7389bd259a26dc92e89b927ea48a484e95730e064be4a38909f0886519c98495551e3a3d7c7a9918323ba464cb1789c709b254349b795e51f9a41f28cec46f08e63c9417a902d2d024672907d6e7137a4b344db925d13723e4c84e89c51e621c0c97c9471241e4fb4548899f22524d1c4e897332306110c79292312206479492d92ff1dde05bc0b8936f1dca3b84902509dadce26f496689b724ba26e4798870325f2209c9c8920f27da2a449a389c913a2) (ReplayFast.packedGroup 4 0x327c65754efa4ba53bc4d95399993e4e62a50d4a12592302c6118c3d289e329c99490632c7e32da92ed25d2d2626e292ed25d23114be697c82f52e5946268c49011138a2724959908f138e55cc96396e7137a4be4a3893f52bee0aac20392af1ec23c744d8925f222e5774a7a4f1d9e3a55cc84789c7231240444e289c9256657dc15592af258e54349f78f3528e25b9c4de92f9259a26dc84e84d92316488417e92f527ea5d144dd85f326122744a26944b22de183c8018da319c2555c626906f193e32bc65b91bd2cca3064964953718824dfc65591b12dbe3e845b492d1219e302c6118eeb24125b046ce90831aca38bc750946108e65b44b7490752db24184819968120f23d6476b9700aa1b4bd4a3896e7137a4624963909d2ae6462c4e493f52e8a26ec96689b709b217cc98489d1289a45bc305908f138e543480889c52bee0aac20392b3255e3d849688e2f1b4631345b492f92bba5bfc88b966b27aa1b0435d925f2d6a598ca11950b254650c49d05309a7ea4b3497c956b26123c749ea96ff272d4e8667089bd2aae41bc64f8caf196e46f4b3292cd183226dc4dd92c92a6e31049bf8cab23625b7c7d090cf1816308c77592092d8236748418d65138a4acc96392f927de4e84aee96ff23563c749a89585222e4c3c75093ad22d2)) (q (ReplayFast.packedGroup 3 0x3cc48df93292dce556492e89b3246a4fd4aaa91d1196e4e64aab94ef183226dc4dd92c92a6e3ccca2791bd2cca514c7f4974d1ce2512c89a8ea128c24304b1a934728e21bdc5b59391276258249f689c91c5e271c6d190071042206c97c96932d7611bc95b8c4d24be0bf4a6b8eeb02b654c4abe96812dbe48246b793ad1f423594aeb8f5920964d6cac54fe9a4ba3fa44d94eeba37e5b9c99494ef136e4b245b589b31832555c775932718465284605918d2e2241fc8674f319e623fa492e89b2a6535b9c67051bfadce26f2b82d7051391528664f94a09eb3327c7ac4eeb993e3baa9ccd399237d41e664f9078a89f) (q (ReplayFast.packedGroup 2 0x53bc4db925d13664fd4aaa91d113765d34b7389c52e164b2489a8ea1218258d465b909b28e21bdc5b58c192aae272471796912e0a41749148f93288a4be4850953105560bf44e39693200e4b5492f8ecf2cf6313423996b513625a6478d9079215e4d5cb078415082e4aeca359475228656d4797832aadcf) (ReplayFast.packedGroup 1 0x1693137246fc91a8f3113a255ac92e94352aa5497692e89b29e6346fc91a925d13663cc4ab5953927ea5552798d1bf1e624ca4aac8fe9246a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000202000000000000020020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000202000000000000020020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000202000000000000020020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 125, 181, 189, 224] 0x100000000202000000000000020020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
