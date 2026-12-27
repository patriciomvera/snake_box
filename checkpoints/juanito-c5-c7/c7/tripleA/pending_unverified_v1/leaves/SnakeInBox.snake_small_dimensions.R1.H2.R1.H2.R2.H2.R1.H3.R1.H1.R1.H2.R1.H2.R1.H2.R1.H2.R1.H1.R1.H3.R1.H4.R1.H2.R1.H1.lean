import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23a464869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10613f) (leaf 0xb355f2bc)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x15226444887) (leaf 0x139842))) (.fork (.fork (leaf 0xe214427849) (leaf 0xcad8e240)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf5de4258)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1021fc3c871) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbdd742e6)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x64048)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12a824)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1a626c4b893) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd65a5246)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1722dc4c897)) (.fork (leaf 0x1762ac5182b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xffdf825e)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1fa1f43685d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xb85692d0)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x2023f4788e1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe5dc4250)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x19a24446885) (leaf 0x13b846))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c244)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622a452829) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfadee25c)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23b4748b1)) (.fork (leaf 0x14621441803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10c14b) (leaf 0xc3d8023c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x9211404805)) (.fork (leaf 0x1c629c51883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0xf15db256)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023f45e87d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdbdb024a)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c2364688c9)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x105e04406)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10617b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xb5d642c6)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xe25bd24e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xce595242)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1021fc2083f)) (.fork (leaf 0x1622a4538a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e22043886d) (leaf 0xf7de83ce)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c22844e821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xeedd63aa)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a25449885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd8daa248)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b9))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1035ff260)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(prev h 20 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 23 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13583a))) (.fork (.fork (leaf 0x103145) (leaf 0xbb56f238)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x129822)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15e23c4380f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd3da0246)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1021f43c875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xfcdf225c)) (leaf 0x1c237c6c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758730c)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2a452825) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xf3de0258)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12681c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x119802)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1328b4)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 3 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 21 7 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133836))) (.fork (.fork (leaf 0x10210418821) (leaf 0xb4561234)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1422644b895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xe0dba372)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13222442809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x121892)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe21a418829)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xf6de625a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1021f43c871) (leaf 0x13683c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xbed7623a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf3)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xecdd23a2)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd75a7248)) (leaf 0x1a232462849))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1622b4548a5)) (.fork (leaf 0x17a2b45282d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1015fb260)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 20 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 4 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 2 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 23 2 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110619268))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xba56d2d8)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x2023e4708c1)) (.fork (leaf 0x1b62744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xe75c7250)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23d474879)) (.fork (leaf 0x19a2b446885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd2d9e244)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d638c35863)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xfbdf025c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a458871)) (.fork (leaf 0x18a25442805) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd212414809)) (.fork (leaf 0x15a2a452885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xf25dd3b8)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x13225c49887) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xdcdb224a)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f4708dd)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x106e0640a)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 9 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 21 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 12 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(prev h 24 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b886)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x2023fc788e1)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x142854))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe45c124e)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1141f7)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x122894)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf21a42c849)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xf8dea3d2)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1e23bc688b1)) (.fork (leaf 0x14622c42883) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc1d7c23c)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1c629c528a3) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xf05d9256)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x13a2644a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12589a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1e2304588af) (leaf 0x63e))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x104e02262)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 5 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(finish h)⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 24 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xbc571238)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x5d03a)) (.fork (leaf 0x17a2744a81d) (leaf 0x1458da))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xe9dcc252)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x340580a012223044010) (leaf 0x13c848))) (.fork (.fork (leaf 0x104159) (leaf 0xd4da2342)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19a31446885)) (.fork (leaf 0x1762b45582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfddf425e)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14e25c47887) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x120890)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1a624c29813)) (.fork (leaf 0x15229c51887) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xf4de2258)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdedb636a)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10960b264)) (leaf 0x1f23c474869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 22 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 25 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x11a884)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x140850))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xe05b9370)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15226444885) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcbd90240)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x620b414825)) (.fork (leaf 0x1ce2a453827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12d82a)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1021fc38841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd214424845) (leaf 0x11d88a)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x70060)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xec5d1254)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x124818)) (leaf 0x38c3986b0ce19031c61086))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23645c899)) (.fork (leaf 0x1d62ec5582b) (leaf 0x158880))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x130830)) (leaf 0x400708de1b8360680a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 17 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xb956b2d4)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4708c1)) (.fork (leaf 0x13a26c4981b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5250)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23dc74879)) (.fork (leaf 0x19a27446885) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd259d244)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622a444829) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xfb5ef25c)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e23b468871)) (.fork (leaf 0x12a23442805) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc458123c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5a09406805)) (.fork (leaf 0x15229451885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf1ddc256)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xdc5b124a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023c4708d1)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x106605408)) (leaf 0x1d239c648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 9 6 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 21 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 24 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xb6d662ca)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1b22644a889) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x13623c4688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xcf597242)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x19231c24847)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0xf85e93d0)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e23bc748d1)) (.fork (leaf 0x14621c42883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e80c)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c230450899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12b8a6)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd9dac248)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x131832)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(prev h 20 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1121ed)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xbbd70238)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x5a034)) (.fork (leaf 0x1422744d88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xe8dca252)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x14224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xd45a1340)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13225444885)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12f82e)) (leaf 0x1c237c6c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1fa3e47a875)) (.fork (leaf 0x12e23c44887) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ca2b452885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf45e1258)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ae2644b887) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea19431845) (leaf 0xde5b524c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb0559232)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x108e0a264)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 16 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 2 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 0 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 25 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x10317b) (leaf 0x10be10266))) (.fork (.fork (leaf 0x18220420831) (leaf 0xb4d622c2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1b22644b895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12789e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15226448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x107151) (leaf 0xcd593242)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1021c420831)) (.fork (leaf 0x10d1a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xf75e73cc)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x114a27)) (.fork (leaf 0x1021f438841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xbfd7823a)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7f07e)) (.fork (leaf 0x1422744c821) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeddd4254)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13225449885) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd7da834e)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1822e4588a9)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 20 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 4 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 11 3 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x11c888)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x42004)) (.fork (leaf 0x17626c4981b) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xe7dc8250)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23a46c879)) (.fork (leaf 0x15e2444780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x123816)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a43c869)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xfc5f125c)) (leaf 0x1c237c6e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3105209411021441004) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc6585308)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a452825) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12c8a8)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x13225c49817) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdd5b324a)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023e4788e9)) (leaf 0x3603c0600b115c2b048030)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10760740c)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 6 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1fa2043e86d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb7d68236)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1288a0)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1181f7)) (.fork (leaf 0x13a23445885) (leaf 0x126645274))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd0d9a244)) (leaf 0x1822f45c8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe21b42884d)) (.fork (leaf 0x1d22a453829) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12e8ac)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23bc58871)) (.fork (leaf 0x14624c42883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x10a20c02803)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf0dda256)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x1aa2644a885) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xdb5af24a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1822fc5e8bb)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x105603404)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 24 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1021fc3e871) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x43)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xeadce252)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd5da4246)) (leaf 0x1aa31442845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d232454889)) (.fork (leaf 0x1d62b45582b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xfedf625e)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x15222443885) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x16e25c1b817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xf55e3258)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ae2644b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xb255d2b8)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x109e0c264)) (leaf 0x1e23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 22 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23a454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11a804)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e25c43817) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15224444885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c628c31823)) (.fork (leaf 0x16e2a453827) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xf5de43c6)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1021fc3c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x11d80a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x6604c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12a8a4)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1a625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd65a5348)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1c236450899)) (.fork (leaf 0x1762ac4582b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1005f925e)) (leaf 0x400708de1b836068060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 19 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 22 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x134838))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xb8d6a2d2)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2023f4788c1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x143856))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe5dc4386)) (leaf 0x3a03c0688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23dc748b9)) (.fork (leaf 0x15a27446885) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd1d9c336)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d22c454889) (leaf 0x152874))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xfadee3da)) (leaf 0x1c237c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b474871)) (.fork (leaf 0x14a25446885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d802fe)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11221404805)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf15db3b4)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1aa2744a885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdbdb035e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1c2374688cd)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x106605262)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 3 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 21 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 24 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xb65652c8)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c895) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe2dbe24e)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x19226444809) (leaf 0x124641274))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xced96242)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xa213424845)) (.fork (leaf 0x15229c52829) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e21c436851) (leaf 0xf85e925a)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23bc76871)) (.fork (leaf 0x12621c42883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc157b2f4)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c22844c891) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12b826)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x10ea1b)) (.fork (leaf 0x13a2644a885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1822f4588ad)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x103e00260)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(inc h 20 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x10e1ed)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1358ba))) (.fork (.fork (leaf 0x107145) (leaf 0xbb56f2dc)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x54028)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1298a2)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd45a1246)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1021fc3e87b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xfcdf23e2)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11e635468))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc7d8830e)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ca2a452885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xf3de03be)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2644b887) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12689c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x119882)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x108609264)) (leaf 0x1d2394648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 19 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 25 2 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f63b4758e3)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18210418821) (leaf 0xb45612c0)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12781e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1922a444885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x104151) (leaf 0xccd92242)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xe21b41882d)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xf75e725a)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10d1ef)) (.fork (leaf 0x1021f43c841) (leaf 0x11662526c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xbf57723a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7c078)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xed5d3254)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1722dc548a7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x101dfc260)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11c808)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x20238460881)) (.fork (leaf 0x17626c4988b) (leaf 0x146685286))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xe75c738c)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d46c879)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd2d9e33a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1021e438869)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xfbdf03de)) (leaf 0x1c237c6e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e234458871)) (.fork (leaf 0x3105209411822042804) (leaf 0x11d633270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc5d84306)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12c828)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fa3b46e8bd)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xdcdb2362)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc708df)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x107607262)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 21 5 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 126 [118, 110, 94] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 24 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1fa2043e875) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xb7567236)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x2023fc708c1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x128820)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1161f7)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd0599244)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19a32c2684b)) (.fork (leaf 0x15229c44829) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xf95eb3d4)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1e23bc68871)) (.fork (leaf 0x11621441803) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc257d23c)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1201c02803)) (.fork (leaf 0x1c629451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xf05d93b0)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x16a2644a885) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xdadae24a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc5f8b7)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x105603262)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 5 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 12 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 24 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x60040)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xea5cd252)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a625c4a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x108159) (leaf 0xd55a3344)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1722a44c889)) (.fork (leaf 0x1d62b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x108175) (leaf 0xfe5f525e)) (leaf 0x400708de1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d45a875)) (.fork (leaf 0x18e29c47887) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc958b240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x15229c51827) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xf4de23c2)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e2644b817) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x10960b414)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 22 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 25 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1111e9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xb3d60234)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x115197) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xe0dba24c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19226444885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x121812)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x15229c14827)) (.fork (leaf 0x16e29c51827) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x12d8aa)) (leaf 0x1fa3846e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x2022043f871) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe57523a)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x73)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1a626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124898)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3745e89d)) (.fork (leaf 0x17a2c45682d) (leaf 0x158900))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 1 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 4 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1fe2043f877) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca12422805) (leaf 0xb9d6c2d6)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd219424829) (leaf 0xe6dc6250)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23d4748b9)) (.fork (leaf 0x13a2344280d) (leaf 0x128649490))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd259d338)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce38c33863)) (.fork (leaf 0x1d22a444829) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0xfb5ef3dc)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23a468871)) (.fork (leaf 0x14a25442805) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4581300)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf1ddc3b6)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x13e2644b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdc5b1360)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c6e8db)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x106e06262)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 21 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 66 [74, 82, 2] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 24 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1fa1f43d875) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11b806)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x112a23)) (.fork (leaf 0x19623c4688b) (leaf 0x124e42482))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe21a428849)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23bc74871)) (.fork (leaf 0x10e21441803) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11e88c)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1822844c821) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xefdd8256)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12581a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1318b2)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1131ed)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x5b036)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe95cb252)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a22c44888f) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xd4da2246)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15229444885)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12f8ae)) (leaf 0x1c237c688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12e23c43883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x120810)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xf45e13c0)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3ec778df)) (.fork (leaf 0x13225c43817) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdedb624c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x108e0a412)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 25 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x104a07) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18220420821) (leaf 0xb55632c4)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe1dbc24e)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1922a44c889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xcdd94242)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1131a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xf7de825a)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1021e438841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc057923a)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1c23045089d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x102dfe260)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 4 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbad6e238)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x4c018)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xe7dc838e)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x11e22c4380f) (leaf 0x12964b494))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x123896)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1021fc3886f)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x154878))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xfc5f13e0)) (leaf 0x1c237c6e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11de34466))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc6d8630a)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xda1341680d)) (.fork (leaf 0x16a2a452885) (leaf 0x14b866))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xf35df258)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd219431825) (leaf 0xdd5b3364)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7e8fb)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x132834)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 3 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 6 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 4 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 19 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3c4768e5)) (.fork (leaf 0xfa1d43685d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3605009912c25044018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe55c3250)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x19a23445885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd159b244)) (leaf 0x1822f45c841))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1d22c4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xfa5ed25c)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23b4748d1)) (.fork (leaf 0x12621441803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5209404805)) (.fork (leaf 0x1c62cc538a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xf0dda3b2)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023f4768bd)) (.fork (leaf 0x13225442815) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xdb5af35c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec5e8bb)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x105e04262)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 2 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 21 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 12 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1021fc3e841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xc3)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeb5cf252)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd5da4346)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1722d44c895)) (.fork (leaf 0x1762ac5188b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xff5f725e)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x19222443885) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xca58d240)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a453887) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0xf55e33c4)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16e25c49817) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdfdb824c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb2d5e2ba)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x109e0c416)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 22 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc479d8b329ed33da47b38f63165a2c745628e8b15a62af455f8aaf15422a64284892e9d173ccc7b48f5b1ebe37847b18f59165a2b145978b171eca2c0c5748e8b14ba29bc7b08a7f151e2a8a7b2cb1d16362bc44c08af29ec33d6c7af8de11eb22c7458d8ae915d62b5c56c8ad115763a2c52e8a6f14fe2a3c54f8a971532023c29989309d172b6456b8b1d1636295452b80910a6a24c27b4cf331ed22c62799cb0b1e662c327b4cf691ec63d9c5838b0915e22bcc7458aa1157e377c5748f5d95ae25fc56c4ddf958a2b4a745caf315e22a5c4bd8a989ecf3d8c7b38aa69ec73d8c7ac8a909ec73d8c6f08a809ec73d7c7b18a709ed33d6c7b44f5f9eb63d7c52f4f5b9eb63cbc5254f5b9eb63cb47ab8a35146e28ac5168a1d1412280c4b18a049ed33da47af8f631ece3d646f08aef158a2b4c5768ad915ae297c5388a8115222a9c55f8aa115462a5c54c8a8f14fe29bc52e8a5514ae025429b89309ecf3d9c7ac8a929ecf3d9c6f08a829ecf3d8c7b38a729ec73d7c7b18a629ebf3d7c7978a4c9ebf3d6c7af8a3a9eb73cb47ad8a1e9e5b285c7968a189ed33da45628ad49ed33da47b18f671eb237847978f5b15822b0c5568aaf1d1629345318a7315062a4c5528aa715322a445408a7114be292c6ef8a1f146a28b4285892e9bbf285c6ef8a189d173d7c7ad8a39147628b450f8e8b14313da67b48f591bc23d9c7b18f2f1ebe3d6c7ab8aa915562a5c5498a8314e629845318a55149a28e451d8a2b144200545018a089ec73cbc7b18a4e9e5f290c7978a449ed33d647b48a949eb32a1c79c8a889ed337847b48a849bc329dc7988a789ed33d9c7b48a749ecf3d9c7b18a6514ce29545278a431bc229127b4cf691ece29a27b4cf691eb2294a7b4cf691eba29027b4cf691ec228a27b4cf691eca28527b4cdd71baa28027b3cf591ec629427accf5d1eb228fa7aecf611eba289a7b0cf651ec2284a7b2cdd51ba627fa7b1cf591ebe28f27accf5d1eb228927aecf611eba28427b0cdd31ba227f27afcf591eb6288a7accf5d1eb2283a7aecdd11b9e27ea7adcf591eae28327accdcf1b9a27e27abcdcd1b9627da7aacda1128e367a7a4cf4919193d4e7a48c8a9ea33d246444f4f9e92321a7a6cf4919093d2e6418f49927a32027a3c0091352002a7a2c009134e002a7a1c009134a002a7a0c0051346001a79fc0051342001a79ec005133e001a79dc0091306002a79cc00512f2001a79bc00112ee000a79ac00112ea000a799c00112e6000a798c00112e2000a797c00112d6000a796c00112ce000a795c949127e2562794c947127a255a793c93f12922552792c93d128e254a791c81500153c86409800a9e3f20440054f1d901e002a78dc80d00153c66405800a9e2f20240054f158fb6002a789c7d900153c463eb800a9e1f1f540054f0d8fa2002a785c7cf00153c263e6800a9e0f1f2c0054f058f92002a781c00b0f8e0022780c771000d3bfe3b780069dfb1db40034efb8ed6001a77cc769000d3bde3a380069deb1d140034ef38e86001a778c741000d3bbe39f80069ddb1cf40034eeb8e72001a774c737000d3b9e39a80069dcb1ccc0034ee38e62001a770c72f000d3b7e39680069dbb001c39580049db7001c39480049db3001c39380049daf1c240014ed58e0e000a769c70500053b462e880029d9f173c0014ecd8b9a000a765c5cb00053b262b0800a9d8f157c0054ec58aba002a761c55b00153b062ac800a9d7f151c0014ebd8a8a000a75dc54300053ae62a080029d6f14fc0014eb58992001a759c4c7000d3ac626280069d5f130c0034ead8982001a755c4bf000d3aa625e80069d4f12ec0034ea5896e000a751c4b500053a8600184b300013a7e00184b100013a7600184af00013a6e00184ad00013a6624d80029d2f12640014e95892e000a749c49500053a4623d80029d1f11e40014e8d88ee000a745c47500053a261a380089d0f0d140044e8586860022741c34100113a0619f80089cff0cf40044e7d8676002273dc339001139e619b80089cef0c340044e7586160022739c309001139c618380089cdf0c140044e6d86060022735c301001139a617f80089ccf0bf40044e6585f20022731c2f70011398617a80089cbf0bcc0044e5d85e2002272dc2ef0011396617680089caf0bac0044e5580120ba40054e5380120b9c0054e5180120b940054e4f80120b8c0054e4d85920012725c2c70009392616280049c8f0b0c0024e4585820012721c2bf0009390615e80049c7f0abc0024e3d855a001271dc2ab000938e615480049c6f0a9c0024e35854a0012719c2a3000938c614f80049c5f0a740024e2d85360012715c299000938a614b80049c4f001414a80069c4b001414980069c47001414880069c43001414780069c3f09e40004e1d84ee000270dc2750001386613980009c2f05740004e1582b60002709c159000138460ab80009c1f03240044e0d818e0022705c0c50011382606180089c0f03040044e05817e0022701c0bd0011380605880009bff02bc0004dfd815a00026fdc061000937e602f80049bef01740024df580b600126f9c059000937c602b80049bdf01540024ded80a600026f5c051000137a6000804f0005379e01c80009bcb00dc0004de3806a00026f0c0330001377e01280009bbb008c0004ddb8042) (ReplayFast.packedGroup 6 0x19bc331819b02e224e282dc3350ffa24ca82cc8b51295415e1f48803115d41564a287170eea1eec829c79b1e4d41460b285e712653b5e43887890e753b3e4a68907120a3b3c76b8950a09f3bdc27c8ef5126e07ac825c905129940e67b784db09aa028c81ec043125940ce48a8761116940ee7a18821207540d64a689011dfa241a813c1e303ba409c81a90329fc724cc08b81191c063bc67388f28a05b1d2c816503b8d6e1f4a81ad035129a243443989371106251481d8ef111761d844974ef18fde05b4499503b928a25344868873126e220c81d88b50ec224ba81dc945129a24344398937110640ec3f388bb0ec224ba81dc9451e8625344868873126e220c81d88bb0fe21fb43f78ef1128224cc7f1892f1ff641242aa82109fc724cc4a281170232380c7388f291cf20e6c141828712861e047f187b8a0771d844974ef1928a1fc43f688ad07460e744a0899d050e250c3c087b91fc719dc3378931016e0842819d02703ca07740f19035129a24344398937110640cc0b38fe312663bc44d687f7207622f44838f1710820e8c1ce8945133a250c3c0835b11e13bc64a68937110624cc7fa890d10e622ec7788f2b117a241c41c8f17108225143ad902f12820ca41ad83a29de325344868873126e220c45d89330b023bc431b85f5128a40b64a6890d0ea640b2822c82f06be250a7f1c32b1fc53bc64a689371de23bb43188f1312013f8e49b894d1fc622fc822903d1e563d144868873110640e445d87e10fc61f744a0904b02323fec49790490cde0842825c94d121a412c08b8e030cee19bc46d8931042202dc06c89451e521ee41a682870735413673e8e830745412e7fd892f209208442aa8944a09302dc2a68930a073253449b8883207224ba81ec94d121a21cc49b88831fea17cc81e86370c6a3b04824904b023e04644af904d1259412e19a83331176250477887571e4d3f8e822894d121a21cc49b8883120a241c7f1894320963cac7fa85f3207a18dc760904f066a0ccc45d89410eb62512827c11f0232257c496904d81aa24bc26d8618a09720ec421832b20830e8c4ce839c9fc7243449b88831fc618dc2f98f2b1076210c19583a3105e0d6c8204fe3926e220c7898f2b1fea17cc81e8ec10c6a3bd48248fe31e4e1e3c4a24fe3921a21cc33b866f1262084405b892f0eb23f8c45d8619135a035408f504989d624ba823cef51d4e3c9a822c94d121a24dc44188bd120e20e478b884106560e8c1ce899d12860d6c82050439dea3c9a820c87311e21e044a25033929a24344398937110622d48198944a07f1e3c793503d926e17cc2c38636a0773fd43f18f2aa07324dc3ac874f206f3c9c2fa84eb0c6940d64a6890d10e624dc441844f116a2514819c761125d40c62c08f2aa05f253447887ab120940b6793878f205722fc48250298fc61fbc79550278c9a18fc49d81dd126d40961ad81630735408e2da85bb1e554086238892ca03f25143c787790f7d407638e8944a037222c4428937079e253280cc2d905aa1ee43888942a02f0cac1968933091e16a280ac7bb1289404e2b585631e554046075814aa01f0fec468894ca01b0544805c127025a3ca2804c1030632047a803c9310f0e1e0405390058096250a801c819119223c2800c43912993ffe2e281291e563d147944ffd833624d27fdc92f005600c44968ff989b6145a7fbc43712993fd649b85770be618da7f9c7190e42250415882371fd13fc638c8f77056225027f7c93701fa06ea7f6c92712893fae4a588b513da22ca7f4c25112813f9e4a2894b0ec2245445a88811fc53f9643d83b712693f8e4a284cf09c23b94793878f0f7d3f8649d816d042d3f7e6e48dd89bbf377c6814fdd9bbe34027edcddf19fd3f666ef8cfc9e6b3cd45e14fd79e6a2f027eacf35177d3f4e79a8bbc9fa33cd45dd4fcf9e6a2ee27b4cf6916a13a2e7458b3c9f9b3a2c59d4fcb9d162ce27e4ce8b166d3f1e7458b349e673ccc58b4fc59e662c527e1cf3316253f067998b109f7f3ccc5874f679ece2c127decf6716053d8e7b18ae69f773d8c5724f5f9ebe2ae27dccf5f156d3dc67b88a9c9f6f3dc454d4f599eb22a327dacf59151537866f08a7c9f67378453d4f5b9eb629b27b5cf6b14b53ec67b58a589e5f3cbc5244faf9e5e291a796cf2d14393eb67968a1a9eaf3d5c5054fab9eae28227d4cdcb13e93e9e4a488949f4b25244494fa3927e1ba27d0c93f0d893e7e4a3840a9f3b24f412f4f9b927a08ba7ccc93d04593e5e4a381849f2b24f40084ee59dca1dd47934f93928a1ee43dd8ee513ce3c9a7c8c19f12693e3e496801912b6006a7c6c48509223e2e00f892c9f1306ec49b4f8783ba06ea7c2c12112653e0e4a3894b10ea0ee27c0cf6f00ca145c243892c9eff252c3298873115d3df64a5864b1ef7220c4584f798af616147954f7792821c4c3908943044209227bac87310ea066a7b9c16102953db61b783771e51377e67c8f3719f53cd65da8f35176d3d9e7b18aeb1ece377a7b1cf5f1ec63db27b3cf631ece2afa7afcf711ebe2a7a7b1cf5f1ec62a8a7b8ca9715323dbe7b7893109b224ba7b7c067125a137c4974f6d95762b145684f5f9ebe3d645474f5f9ebe378453f4f5f9eb63d7c5374f5b9ed63d6c52e4f6b94aa295c7b0c04d1262129c024892c9ed33a2c7b48b3e9d17)) (q (ReplayFast.packedGroup 6 0x3a4c793846f1dd211ca797c17102fa24dc32488831ed740c431b4f33958a2b3a7b4cf691d173a2c7998f5f1ee23d646f08f5b1ed63cbc7968a31145a3d944998f57125a00b45154f579e663d7c7b88f591bc23d6c7b58f2f1e5a28c4516892f091228aa7b2cf331ebe3dc47ac8de11eb63dac7978f2d146228b45158491125d3cce7998f63158a2b3a799cf3316563f145948f6515fd3cb67968f571f5227cc4f88fab140625745024f339e663d9c7dd8ad915ae3ef4578897f15e547565e29051178d474e8e9893923aa24ec62c81e518ad474e8e9894d18b21a2c62b51d598b2449c62b51d398b2449462b51d19a323cf468d51cfa39e250c4a287811a85473e8e789311a860b5c6a051cf9a861e2c6a051cd9ace3d0c6b451cb9af2460c6bb51c99afe3d1c6c050699b6a36dc83491c7919a24e2834cdb7222236d28d2cda3234a252c8348da4a34b368c43a8da4a33f36a46d5919f2217442c4a6519fa33e46944a551c582e2066a8e1cf29211e0c541ce51c182f206628dfc4cd1e4d46f68479000a32b012c8ca5143873605441cf8e5b019e450a8ddceaf1e4d46e680d88831fed46de08080f9129d46d664786ad192146ce6508ca30d861afc4a851b18242045c190912ca35f44ec88151ad8c6a24da8d5c213127546a67a08f26a34f17dc0c18936a34b36a41e18daaa3470344074908ea34337046e1519f9b52406c6d5519d929a43cc8be893b0d1a084a8cdc1d91271466628d892ea32f03cc077894ea32b0d9c0a7519381ea040c794519182c603540a8518f82ce0d6c0a8517da2fa25328c6c0e30086054a8c5caad09f62aba8c4cb4101ce2d0a733c39f1cce0e6a8c3cb530b062d528c2c57f12a144fe89f8150a3070cb4198894b100225028c0c46b125945fe0f181dd03ca253449b917d910645d28bdc94d221645d28bcc24b12c23fa282dc7f920b6252a8bbcf2f1ed5455e498804322ad45d6483894ca2e71ad476b5171926a05c47cd516f926a035489b516d991e1ae4648516b9942328c11a823d129d45a60b88f90a29324c48988f2500c602a28a6d14d229138de71b9102a2cf24e40bd807b03b545960a38143073d458e49890e3014e01a4898516189d613e4793515f880a3c928aec8831215456e0a6898b02a545667b0804b2291455e03290e2a2ab24244a6515382f203340cc515191024162828c16920a224ea8a7c35b029d45364a189b90e05452e4a6890313b624228a4c7011285451e481894ca28b019449651238a3224ba893d1272245450e7338f28a2831c643dc513f92ca053a89ec8030fee0e8a89dc67d0d0a24e40b88936a27324dc31b89c10c5d44de0ce8934a26b010c068814aa26724cc24787ff0b51405e1949017128144c603d80811e4944be4a58761203622d2896c0fd01e23ca2895c93502e20672894c6d90dc62542893c1f90cfe24e27fdc5171ff6124c4a0512583e607f449d91238d0e24da890c04b0145421604390851e49447e4a287bd1dda1ee27cdc0d51f2138be4a0892d0d6638bc7cd8f8304660e041dd511d81ee03ec4a7511b83ae24e2885d10b112224da88cc931008a029288bc2671285401e3c29006a22b04247945113925e123c3b38516a223230c203894ca21f09a44a14df19be225847c5510d916e252a885d01b0792252a6f8c92d1be237dc00d5109815624c2883c521125d3e366f88df71f1a24ba882c8af1295440e0dc8936a2030fbc4a550ff926e37cc6f781b8a1fb075c49c4f7381ae3dca87dc0d7029543e616c82d5128a1ee43898942a1ef24cc07180e7125a43d624285a8a1e7253448b88830d0a241a7f2c3ab1fca252a878c043217943be1108266a1db18f449750eb9c123ca2874c7510e923c9a873c14b02a6382473e8f28a1cb252c3fa88aea1c7028c49850e186ba052a86fc1eb03ba07b44a689391182241a86ec94d118219f44888906a1b709244a050d983c6086a86bc83b10723caa86ac1b7126d434e42088431e5543460f18216a06315dc81850cf8e321c741cd50cd928a1ee44f587c0a19710fc864c1e30429431e141839aa18b036c2b88932a187059c1ad844d0735430608c8932a17f252c439891d115d42f60b3835b0295420e1cf908302de16a285dc1b5126d42e64a589131ef93dee4a589151ef542de4a086ab09161ffc38886d0a15f42bc69350ada15a35ca85ad0af1a5142ce8578d2aa16342b46ba50af9a463cfc69250ad9ade3d146b850ab83c607ac7cb50a983d624dc0f581e303e624e42f88634a0db41b469d50a7a0da34f2852d06d1a7d428e6c7837d1b21428682885e51f09427e4a5891f115e427643988752137065c49a5099927611440b38216a12f059c10b5095926605847c250939e860bea848ce4d1e49423e1b883691e5142360de8936a0df192c329893720de24d2845c9350752065a82fc94d0866417c1b88f28a1130f440c45087823624ca842c527011224e2840c7ff100642044a05083874a26241cf5081850641fe1278940a0fb1c443dc507b849a25027cbc939126e17f47cb50798b06041449b5077825a0d440a6507582a6072c7c850738eee1dfc7935071926a41be0b88f90a0db34dc7a08d38a0d724cc24285650b6541a61d8906790fa24d2832c663025a24e27ffc5c11ffd418e0f5821aa0c339ec7438150a0bf10cc73f8436a0bb) (ReplayFast.packedGroup 6 0x3f565d58fd4a39f2ea47ea4fd3974e3f4a7e8cba51fa548de91b8fd0a3ab2e847e84fb39f66475291bcba31f673ecc5c45235971a3ece7d98b6ea15b2dcc7d9cfb316ad42c65ad8fb39f662d127e4cfb316913f365938fcc9f972c947e551cba3963f227e3cb211f913ece7d98fc6a3973ecc5914fc596023f12918caff1f893f0e57e8fc29f832bec7e151c9a3923f027dfcaf71f813ece7d98fbea3932be47d9cfb315b53cce7d98ade9ebf3d7c7994fb99f723cca7d9cfb3159148be5668fb39f662ac28bbcfb315693cb67969176a4cb49948bb4fdf9b8a3f7a8d2cdc71fbd3eb64f88fac9eab27cc7d6519fa33e3d548d25233a46648ba8e6d1cd239148ce9199230a39b47348e55233a46642c28e6d1cd215948ce6b29232a39b358c8e65239a47248d291dd23b246d47468e891cea47348e4852523ba476429a8e8d1d120d948e691c8d34a47748ec69951d1a3a234c291cd239216548ee91d90b4a3a3474485752399a2e48e291dcd152475474668991d09e9731ac7a55241a48248aa921d24324794916922923ea4af495c9295259a4b2474a928d251186a495292dcc0d24b53cd679a922c9faf3f5c9264fd59faa493a7e9cfd324c13f467e89262a3ab47545cf8fce9f8f2c7c7e34fbf95ea3efa7adcf5b1ee13ece7d98fb69eb73d6c7ac4fb39f663ed27adcf5b1bc13ece7d98a6b1f6228bc7d74fad9f5a3ea450351c7a222471a983d20f12813f9e4df8fe69d273a5c7494ffb9ff624ba84cc9252131489e9138932a40f13549035305a38a24d28fcc1e323f1486e412921aa3f747ec49a5153a2a624d287bc0d521ed45ce79e91729f373e6c49a50d1a1a224ea76bcf3d1dad40268048932a06740cc4a54f778e323dda981cf6f00d54c068c188049c5f398471750cba19624ea97fcf4105953cde79b827aa5fb076c49c52fb83aa24e297cc43312994bde354893aa5eb197449c52f384da250a978c24b12814bbe1f6894aa5db24044a652eb803624b2974c11f12654b9e08e8932a5cb045c49952e38c6224da970c8b112954b7e45c894aa5bb186449a52db8c5e24da96cc639126d4b5e31b8936a5ab18cc49b52d38f822512968c7bd12894b3e3e18944a59b1efc4a252cb9e821dca964c6ff12854b1e7a38816a58b1b4c4a052c3886a2532960c1d312714afe218894ca57b10ec4a652bb8daa250295ccf430fa54ade0cc89349f4b406c7d252b5843224ea959c21712754ac62d88932a55f0fc44a552ad87ea252a955c21112754aa610a893aa54f16ac49952a58b6624ca951c5a912654a862d68932a53f14f4498529d88e624b294dc46f12594a6628b892ea52f147c49752958b5e24ca949c0a912614a461358942a51f3cf4150528d84e2250a945c26f12853e9e80d8fa6a513029449852878f722512942c51d125d4a0e00e892ca50300644964f319e6212e293fc6d112813c4e7908f129fff04cc7ff527d82ce0d5c0a5527b82ee17f449b5279a0d624ba93bc0e3029549d60a7814b025a049c72d8f28a4e7122449752718dfa250a807d111201e24e2937c7f30fca3caa936cf3d0e7549ae0ee81eb127223044a6510b907a20fc4a84ec5908e21144a84f139e263b1280dd01b221549a6499832b022d499e7a2830e9e5b3cb451952659e5a28c28ead1d51791498e8ea8bcaa4c347545e6525f9846309a92ecc231851496e6118c24a4b3312462652579892313a92acc491895474e8e98c5ca4a7474c62f5251a3a6316a8e8d1d11a39473e8e78d44a39b47346b551cba39635ea8e4d1c91b05493e8ea8bcea49b47545e8524b984630aa924cc231859491e6118c2ea48b312462852439892314a920cc4918a948fe8e98c60a47b474c631523ba3a2347a91cd1d11a4148de8e78d46a46b473c6a45233a39a35b2918d1cb1af948be8e48d84a45b47545e9522ba3a63192834d0691b713a2e7458b4ea34b46946d3519fa33e36b27b4cf6916d148a62de85b71e55489e18c80fd023d40164149004a44b033406f8f28a0370f0c80d894aa44704ac01e915aa443252c3b0864b1169390672082dd1e49487e7b0804b0086250c49686ab0f021bf290ec827104640140a6521b904e208c802814aa433116422a8950a42f012c1b3814aa42b44c40eb4fe59fca0ea445751f5928a243c8fa50118ade159c496804320213bbe49a80691ff93bb64a68eed1dde2412909c3f3129548464a2875d125d483e3af89449d8324cc2d58ec10b51483649987f7241717942d4520981ba24b2903c9351ede134c8f38196a40b12144965203891a12044a84f879f0e24da900c933022e037c7f151ff83ba085a8fec7f710060e6a8fdc0d3238147e60ee81e5129a24dc44189049d8b3b1479551f78ade159c2b8892d008605328fac78f0f7947ce3a69072a3e310ac4a691e122f547a64a1804b23d147be49b85fb09d6191c31a51e9a3d2250a845d08b1c0e3ff28f6c9330c8e43d28f5c0631e4947a6135824504d147960bc91e4a3cf038c49651e5819e44da8f1c46d125947860f6868d126d477e4a5833307d9477649b8f2b206217fc31b51db8ada159c84d51d984a609644a74f57890a122449980d51ead475e49089449f7b153c2a882109ecf24bc2a586470a2e448c26b91609f571c5c38990c2a0b71fdc82d89331eaf058408b4f65810a3c92749c92d0a56))) (q (q (ReplayFast.packedGroup 6 0x4306939848521814f561978940a7a724c4269892ca7a32514389935ca79f135426d903d12614f36515927314594f2e5ea91a717ad4f266688ccf278a1b8427384f11e4d4f1e6c88f6d1b1d4f166688ccf27521b6c4a853a3a74625129e1cb5501fe2d4a9e0c939024e060497e53bf925a3d8402591810d72250a81fc797207d4ef6942911580ee01c47925079a0f244529ddcf3b21a54ede06793b7277339b479453b7819e3bc47c453b5a51204f497e53b39286011c87753b1929621dc3f79104a75f24cc4a587e325c23c5495853ad9ede01949029298a7572b640418ad6a75333443738ccea74f328c11d8ca0a74b440c73a908ca7474b344f19014a1df43bc4a153a19c0644529cfc55512893c2e78590d6a73b3b0c81050439d5a410a9cdc7f521714e6676392e2a3c724b48f189b925394e5e44191aca72b40c49535393a0364b5a9c8cf9125d2382c778538f9282121c355927ea71b05cc7c8538b82e644da8dfc4dd237d4e263858950a70f0c4418e8f28a6ff352c9bf8d4ca70b36448698d8ea46f3d840258043246d4dc606a814a9e2344147889058a46f46043558942a0db252c3b390e4a6ff1e9c9bf53119c7e4232986c933090a48328e5c32706363ca2796d0b11e5a3f047e58b4b23963f1c5ba8fc91fa24c347e68b4d16c22dec7458fc516ce2df479a8b97214a4c448368b93239e2fa45f2923718022ff45fc91d32492492c9a3924f2486494c92c931326e145260349148a0771f9c81d5371a49a48b47a68c9d193632646588cad1952331c6618cbf1f6e337c66d9370a6db24cc0b1815126da4ba29c1c227212546de7899138a32f465c8db8f28a7030894792537f8f4a3c9a9bec6ab12814dee07e8f28a6f313a4793537799a21b846675373996632bc98b9372a6eb0cbc1cd4e97a0423a5c4a85373998e330c66e8cd926e33dc47e78d0d1a164c647d78d5d1f694da69b48932a6df127c4a8536d9c123ca418a8e7107454dae7378f28a6d344b49745367a1ae45d29b2c02b12594d8e8288933214225a49745273805a49cc4965361865e4b929afc93b089a4aaa9aed0151de63e4a9adc675029d4d6615a876312954d5e8679355850e25029a9c9430f021c5c9385351a09a0d340a8534f925e191c2479122a69b24cc2b991eca69732f466b5349997a334a7a5cc9519493ece7d98caa9e9f32546555251a4a23d3a91fd23f1e9549769288f4aa16742cc92e534797ea497292dd0b324b53d6e5fa925aa3ab47545ed5237a46e2f82856d0ad17154c765b88b8a9f932dc45c85235968e2d627e3cb4716bd3cce7998fc69f7f3efc7e35261a4c23ece7d99255a4aa48fe91f90b5a16a42ce859906da0da48de91b9235215b42b4858d0b11f92472e79991ca9d2714bc74951c98ec22512799cf33239147fe8ff893a9e5b3cb498e5265a4ca3d6a98dd26526353d7e9328f5ea68b499498e5261a4ca49827d9d2651f6549569329254a47f499491f50b5a4ca42d2859d265216541b6932906ca46f499491b5235a4ca48d2856d265215942c693290b09f9349947e451cba4ca472a8e4d265239145de9329176a45f49949174f33a4ca3cca7dcd2651f714d0e349889ca6831ea4283533f909a1c9299ec84d0dd94cee42686c6a67321342c75337909a20da99ac897100d4cce1018260a6630b84046532f87020a32996c381026d4cae1c08012a653103c2065327881e061a992c40f00d94c8e2078230a643234c425531f91a61baa7b1c8d30b193d7e7af8f62a63b3d7c5704fb99f724c7298dcfb9263545de8bb8adca45f48bc56e4f5b9eb62b7298ed22f15c54c6e7ad8ae29e673d6c7995069a0d236f28cfcd95233d37866cb8de09f5336546f05233a46636327dacfb51b1948e691c8fa8a63348e46aa4f599eb235526efcce31bbd3ede6718fb6a62f33847db5315996e332a989ccb51995490665b8ccc9e933d2464f524fa49e327a923d2472481474e92391d2a47b48f48e9531197da3012987cbeb180948c65f58c069e6b2e6c79a50a79736429a7b4cf6917053f167b48b809f773eec7e24f639ec648c2986cfbb246145de8bb8aca9eb73d6c565522f9eb648ba985cdbf1b853eb65018faca61328147d64f5594063d527d8ca051ea947368e68d8aa47748ec7d84fa9a476355a7d7d23b1aa147468e88d4e9f6347446a94f5b9eb62aca7afcf5b1ebd45de7ad9176a0d336cc834519f9b3a467a6f0cd9b233d48ce6b092329f6b357c91952399a2248e27accd0f2471377e67b8dde9f6f33d46ef4fdd99e63f727b8ccf11fb93f6e6778fda9f9f33b47ed4fd999d63f62931cce91fb149869308ca69f673ecc64b52619f66324a7a4cc7f1e91493e63e8f489ea731ec7a9524d98f23d4a7a8cc771ea148b663a8f509e9f31cc7a74f4d98e23d3a92ad2551e993d2e6368f4c9f673ecc7a552559f6631ba920cc472481474e6229240a487310c921524598824912929cc3f2489495e61e9256a4b330ec92b523fa47e4962928cc3724b13ece7d99250a47f3ecc61c52479842491a91ecc1f248d492660e9248a457306c924524b9832492a857cc172495497660a925ca4bf304c92e50b5a16a497a92dcc0f24bd3ece7d9925aa16b30447d9cfb317e542ce5fb8fb39f662f62836cfb317b93cd65d88f34a14f2ecc79a4fd7975e3f5a852cbad1fad) (ReplayFast.packedGroup 6 0x20caa8dc933125a1214227894b128a1d84222894d2a364ad42aa92cd219a1e3c3cb86f10dea46fc8c0551b9036113c4a589450ec224cc32d8f09088a25348f0951b126e54764418f7b2062488489c90290c023dd2a8dd1e11266113c222926b11c64cb64a5865b128a1d8488290571dda51a27c1c92f089a4114a31892d090a113c4a5865b128a1d84222894d10ea40cc82b88811f064ad42aa92cd0f1e46fc94c4f83929624bc32d89450ec221d488287ff128225348198883126e220482294631e1247840ee81e724d650a449c946912864a4c02582830296053c87183a11cc6033c6f28e831ffe0b447c18135265a0eeaa34c92d090a25143b09045129a206c81485652a323b7476d878f27c24b3c8a385490aa61c3438b86f10dea51a2a8cc92d237e45cc8f1845d1e4d545e68387171a09545679d908eaa2749ec2f88f90aa23012c0aa550f81aa486a70dce1b129d47c606a9216a01f403c8f8550da18a404484d519d82ee182c7fe4f19819e3e4278bcf171e3246728f0d12523c13c267828f08aa17122c93f51fda30647f2a84c6491ef5541e1e28f88a3fb47f4a82c94526ae4a1aa81c94b0c92221c97055018886078c7f054ff86a204b40a754fd837e3e42a7dcea71dd64f7aa7cc443129953de07294f5819e423aa79c34d1e5153c609380cf02a553be4a292d113c24b32a76ceb5235953ae0bc80d31f21524649994912561506ea0d8936a9d3399c1cf831d290549de0239276a9cf23dc96854e587360e741ab834d2771538e2b986b725714e2e067938aa9c30c5ca6fc3bd2201425e49d844f212d537649b864911424b5aa6ac7ef29a9536e141835d0735431e19490c6a9b336449dd8d8ea97725146ac94baa9af341c80e8d04a7774eec7b654d58c92220c43788baa97b0d94a5e54d39946265465054d1991e08ac64854cf83ba4aa2a66d01b255d532e56c852715ad53265aa945f16a5531e5ea817717ad53165c38fff1709530e0a69077024e3ca2a18c1bf286153066a58d4d297f0b7416d8f24a91f426c97790c5291d52f619183ad01ca3802a5dd44f26e552e6358927ea96f33444cd8ccea96b40fc96854b3825600fc0a754b19eaa117c7d654af926a037484d54ada3064abaa55c83922f552a664786b31921529e3f486b1257141ee978899320f53e664a1892d0d723e62a52c93501aa426aa51c1c7221152861e39102a93f1f7c3f58f2aa93b2d547bc8b52a93740fc8a35499994608e465054979e7e44c2a4ac45312a1524e49d844f02ce4aaaa48c9bd254950560ee9414a91f460ca42548d995232faa45c7ad22954fae1d793eaa9133d542308faca90f44c4949548592664a544e592a2a9073a0c7945293a21225b4949548192664a9495187eb206151fe95289cf25414486a3387810f0a44844a1547d859a0b44792547b918e22f4a12547983c62532a3bcd8f1f51387e4a082810742507470f8e651fd151d677d879319a2352c9b9547399a20974667547186260e82a37cf411e4951b655684ff155d51765fc945ca8b714a4a2d546b93be23c2a34c3a12536211c90c54678f0e2512a0bc94d117a505aa32c8c1117a3cbc49c5463808649daa30d0b71285517e7bc8f4720f1517692f92591e995116a22894aa7fb24ec0b693fca8b7421429294599e7e3c9aa2bd2ed10b24b3aa2ac8872219514e88289d925bd5146357926ca89f352c3d08d4ca89b07743338938a8971f8c9705449a07e412aa23d08521f9511682c89d125bd510e49d92b5131a4aa28f0d1e1129950ce2c49432a51b250c13f83a11c3a4a32a20d18325d150fe359927ea87b122c4a053438d224d0c7d2543b89a2138c79354399296253449b888320b2443481687b50fc61fbc82591dd917a4772a1bcb5523262d4aa1accaf1986337c7b88d0d26323ed46ae8faf1a163f3c66c8cdb19a2333c65f825b19523c9465182411941410e77f9042a397472c97254338b0e3caaa18ce151c1a07fc7cb9089040150be4a287110eb64a1a885c93321ae159478985bf252a120c23e910a9ddb25344a588811dda4162a16c04b28571e044a1542983ba19a449c5427a2e224e2a12c94d2847078c49c54219ec212948708942a83f180c97a541d86e60dac794541b83ba24e2a0cc5290a4a3c9aa0bcf1722f950563328938a7f74fec49d541392664ac44db92a6a8233d8494f540f927205e4093919aa81b206440f9030a8170d744a14eb3925a24c4268929f1d664a72a04d1e12569501e9718eb125ad501609d919aa7ff4ffc49d5403991e088c6485401970e04bc5c253ff82ce4ff622292b2a7f7059c22291aaa7f33aac9fc51858afa46129fccea723594fde8c1935723f940e681c84d512614fd633e913b127207e47c450f3a11e3db487953f39ede4a62700c21f21254fbe0b693ee9bbb3e1c8818ddd1c02253a9f8c5c50b823caa9f7c44d0435431686280e712693c267849104a7db1214247892d276625029f5c21d251d4fa687c8f0b8ec225128bcd17912813b069518ec11e154ece4a1828327654f9e189828307414f9643c877d27c71ad493653e1928a40fc9d153df928a40fc96653dd89224a62719d07f1c66436a9edcef51f254f666fe8075129d4f5e4a0828321b538fe26684dd207e25126f7c935126e10040b8912b1f220ecc1da912d211a3e246f78e3f1e49)) (q (ReplayFast.packedGroup 6 0x2d0a9e6c92f145a28ac9e6849112653da65b28f689f774d147dd5403a80652a44a050ef928615a42b1892d24de43bc4a0550daa1a0eb4740541f927214b4a0f5533926612142b492a2aa634ba44b48f84a98b5004a628938aa5f02142968f251e7e41caa96c88125c154ae4419220aa5323ac7c1552793324ab2a92c9b52509548e38c89449ddb3bb486a4f8382ce3e0aa86c943202e24cc7409491254a2504242950d125954864a182d521df0a0c87751dba06241aa877d0ef128545162b4914523b5547e647822919213a064a18933202e5244952894109221214141892d074a011411092f3285241fc74080d326d54c7e8189416a7af2504248848527ae08844964f9d92664ac49539413218a4cca90ad21512714cce4968045285154763159417a8be3e22776c06f00e63c92877c04521dd546e1439286a6fb44c497d51bda37a25329cecf5508b63eb2761c0df064e3802773d29d23023abc773903ea633019484d51e7809612148f39428a4ab208c4a1804b1266503432392a721ee50a27dcc9431e4a51f412b9290a853123c4a08485125a0194a0ac491090a509e496822125014e36067938c9d8f443c4c99290a8374a6c75491809f0724bc7c1941b1d8d531e29892f4a8d325142aa9286a837209c955941b043550268308f28a837209490d88192a1e518c8628933125a195424285e52902198ca0d4f17926615949865357928a155470a4ec793aa3e0c763821a9c37033ca41ce6729060e7a763cec7129a078c70d5517873e265c1d14e1b9f064aac33189389d8f3e0c4978ec729260d8470d89450aaa518c4969517126e4d5c96687970f1e46fc78b892d090a148c8b0940911c649b2a04c6b50d5e250c8c4c9410652536a9abc36128c6386ca8b8937128a1554496874d0eaa1d744a0832907363d5c9ab91f5237e4584883551783ba198c49c4f1792660cac70ad50507353c263b2875d25de4dd619489409c3719543218933126e035419581e703d2052c974839b0746010401e80fb1c353b1e4a283611f0624bc4a587611d8e4dd44998f0903d610bc49b913d1ef53c2649783611f06252c9ba8f0912654dd64a2876101aa4aac0a58555009643344a1942f0e2e4dd44a04f09928a24bc4a587611f063b1c78491e11c2a24dc4418f17244240c446a8871265938567c181dd2556198c49c4ec78cb24aaa7c1cf832a1e3e0c4128ec7089e252a75ccad90a5a2b5a763cf83104e208c4a1804b029e24bc499921b01c624b424280e5218a206440f865b0fee43dc98692a10bd2175c428940d126e4ad44c891e103ba437c935894d228e24e443f88811ffe3cac763857925ea3a4c75c89510f3a25127c1c9d511c624bc226844f088a25146ac90451f062e74a31919101aa052c802804b1286206c70a9517125a45b4672803d008246244a587611a5e361c4a68d99163640cc8828f111102220c8c18f2b11b224dc6058f5729125024a348b6d25d2531c95a85550cde198c9f99426a98f3a2c9e18b651ed22df479a94c7279a113c6d7844d1b764694222930b20d225144a6944f1ab2081ca0a942903ba07a40d681a118d22fc45798939186244745568f91261e3d7c9f88fb9012a48f47e68b871f822b1456b924f169a2e5c7e5926124aa2d848528b4b16f22f9c5ae8b9318022dd48e7922b171e2f8c9218fd117fa49345ef90af193a2fe4929925f245a496464d8f4d196632649208caf1e9e33246628cc11f6e337c66d8f711f9e343468593191f5e35749198fa91b220dfc6c754098d2e502270ac04b128624b406a894b0ec22c6c32986590cb6192c95a89371c2a21d44539137271e068419792e89c2b252c325893703ba30c449c81e924d64f0c70a91e10cb62db432c8c690ca62fc402589432a2e24b48b68ce5007a01047b080d523124f343b08d2f1b0e36bc6dd91a5261641a44a6944f1b3250a45798ec3114621fc4408f2b27e252245c3938f065e45ac7ab92e9158a06b40d0911d155a3e441408f6f012a0e8456b837f1b22451c7d4878f1e5a546465d86ab27394e3e4a08711271d3b0e0f4926b23c224b406a894b0ec2253496f90df2096460c787878f0f2e3d5c9748f2b237e4474a8c837f1d860e84810828126f93e0e4ea8f82aa1b03b4700532d929a501ca2454fba53253ec8914f83925e24cc8229463125a1214227894b128a1d8432d84451f063dbc9d680630aaa466495a91e1265a250c025814b029e063c06780e52a1a238ca1c550da3c224cc227894b128a1d8432d8f09208a1114935904f11c6250c4a5865b0ec22534819912f220a415c44187ff12820a0c1d093bb1d06451c794878f1ce2435427680771e4e51f493686bd222d4cb649988e323c2113c4a5865b128a1114a1c926b26593e0e4978933208a518c4968485089e252c32d89450ec211144a68f832a1a546c77692b50aaa4b343c78797237e148c82e89371106458443892209ddb113c4a5892f128a1d8432d8f09088a25348f08eed126e505ca8e4eed91c6113c4a5892f128a1d8432d8f09208a250c025814b01ca053c0ee89391ffe49ac70a91e1019e3e0ca869463125a1214222894d220a415ca0a94291dda1ffc7fe929321c625040bb8de5059a0a0c97a83a11d2614c429693bb283a3a0c8df8f27228e04d4936879d02721af499992f31f3a3c6c7d18831263e) (q (ReplayFast.packedGroup 6 0x51fea3f8932abc73f3cae34fab8e2225041948faa9db33b644a155e1a38e23c276ccedb1db2431433b893501aa038c499892d094a50ec35a9181090a24baae4ccbf1982572465d50538f26414a8dad4d1236a250aaefc7ff12820a0c14389451286153c3c19286abbb339c37c8ce4abb7439c72e814aa0cf557483355d992961ffc32b9104abaf155494c55d5929a44947fb5403a8064a62a95d52b1295574e5ea927b17ad521ea438930aba325347fb89af257d573e1cd89af07414a9e9538932ab9b406c1ee9058ab9721d44399136ab9332e4a698f4aa9af336c7ee95c329ad48262479208a9af428ca6b95c79a16567a9ccc93711064e649cb4f6580fa3d92ae2cfdd2b3e342cae1cfcf1fb652dc66a55c191021d3c82c55bf8a5a24e29cbd397126d56f649680dd008a00ac1108065250155864a5956125dd3da6aae8f689beb37d479255bb96ea2ddc5b593c3246956e6497865b253156de0b092aaab6b3d1c7944e35a5de38d49565233925e25143ae85552b3148ee1418329074948e698b8cdd1ee2343466c8fcf1a1648e466a92631a1248ec9198d591ab956ce56c8ad72996421449c556f9e520c441de92aca39b47346c94fcb9f9655baa6fc31129bd56c618e83ad255956be93f943f045624b2ad6cb870b722e12acfcd0d24723ebcacf55ab89ae3c9a809c1e325653c5678a9012a54f4a9c4e492a0ab531d2c3a98f26ab4f3abc94b5319926a037498c55a5a306568e93992e4a807270494b54d1a9a2500c49655a1a47248ecacfcd5d1f6951264a688c12891567616a8422ab373db48bd5599a5324f6e9ed9122a41324cc9398487241249a2acbd2991d4e448aacac1eb27f94f2e5ea8bd7279617e449c5453a8a6252a9d9c16d089e4eca96cc93725b2276c96a54a1a22a5282abdc7112af5564e97090cf8c52448aac7d58f1296113c0b390cf125e193ca91848f2556412490886132531563eac7891d128956461b38422ab1f433c497864f10e655dcac7901d128a1c6438889430cea059cab2558fab1a113cabb558d923a25126f0cd5d1bc2356c8e651298afa15fc8949030ab1720a481850a39b32428c7d4558999461b04650558790824b1aac2d07916a5433e49789350c9e25143ae90bf089e059c8675583a07e455285fc94b0ffe42fa867c9450e22250c1ae90ceaae349ac95950cf928a1c444a18719125e1d7449a864f203a433c8c190bf0cea55c2ac0d1990c1246b2a91c6a52a4546a627691a8aaff406c89c557d83ba086a91bc043125a15bc91b55238d4e548a93bc17f1e49548ea91866f126955c60259570a22744d4a74814eaa471a8c4978655203a123c33886731262548c3ff8767222643dc89193ad20fa3cd44a1909f089e059c93b55238ce619c44a5844f12624074a9181672aca250c3888944aaf70d644a155799ede431430a909aa35313f48d49114aaef252c3ff8767220949de1ae9276aaeb0d5418e839aa7a73dbc86286151f2149de93b956527a5380e49b81731f22380c7c45573873a0e6c1aa908eaae343840a78e0529d1386e0a780e51c353f36822839aa7b73a9c9ed4f359d4e251438c93dba7b64052741ce091d05436e366828721b53cb6336804312614f368c183e7220943d6499865b21e952ee460904aaad7054cab5814a9d0324d40719318aa6b54d474094baa6e73a04a9a9372a8eb54d47409474a86b54d47409434a95352a4a9a93cd1d023cb291dd53524754986a5493cd24c142d6a5493cd216942c6a5493cd21613f167e28f34a14f3f148535265a79a499298dd3cd263545de9e69176a45f4f349174fc7a9523f1a799d3cd1e653d7e7af8fcca68b4f349a24fb3a9524f347d950b3a9524f348595239aa6a48e2919ce81246548d6a5492349f6b3a047da51cd9d0247327acd5351eb13ebea9a8faea3a354d48e850ada79a52a4856525ba9524f3492d523fa79a52a491f556fa9522d2aab6d4a916993a2e7458b66a6334c6449a556b9cfa38347945145a28a159c49a5569aaca250aab3d031227155961ae804b029e438406794e9a9d20e6aab1c92f0c8e5502ab0c2b5260d41f64a2878120f9557e32c927b02e244ec49b888322c246b2aaec8750762252a7c3d01b07b64b829dcce7f27713de68188f791f0d556e49987fb091e4a52aacd03f1e4e233c8254ff58ca224dc4418ff4aa172504355950aaaaf251438892d2a6c324cc0159360aaab252c3a7864b11123faaaa9d18310ce3852800d01b11064002aa8c6df0dae2542aa7c62322454a76496878f0f2e46fc94e91810a461ad4aa6ceaf207d552e497865b2a8155264a6888325d9551e42d8f6d2a2d3bc67388e6b074d50fe4a0848b287d3a0e7418ef0aa8b24d41d49136aa8738347c85541925e134c2429298aa7f3d84255814aa7ab1c449ea8faaaa7b0dc418a83a2a15345847938889215154ee11486ad128154e666886e5199d3af677a8ebd1e4e1e344a85383863e4e0a7fcc92f090a3fe2a89d5130be224d2a9bc0cb01b23ca27ddd2631fb24d26a5b93489ebb381479453b386560e6aa05d40b27653da67b78617294949ee0be927b12713f167458fc516da2dac7b48b53130e2d527afd3cd1ebe2bcc5788f5d1f7552de67294b719cd54d66969535128234bc9ac8944aa6b34b49078d2e9d0336248228d869d173a2ca54cb41218a) (ReplayFast.packedGroup 6 0x4f9c2208941129a1d6c3ff95e4ad27251449a81712d260f8c7fe892f23ce4d52b49c6570736431c80e8941091648cab48c04b029d5a3e06a962ca2db24ec0b092b49f774d2c7dd54d1926e2534a5d868923de40faab6cf5f2d0a4f2c8da965b16c22de45c991cf17c62ff4857931b1f823f2c5ae8b75171e3f445ef8bf924be49149168c9b127230cc9d5925924ca3d347df8c99246a32bc98e8cc323aa337c7ad8ddf24ba3d3cad6ccbf2b8b336cae255c7927205ec7e2c93900f643f2ae9cf5f214e3a2c9e591b52cb62e5c8528be7180248c48e9924f16da2d8c5bc8b93239e2f8c5fe92492486493464e93151f8e2dd45c78fd117be2fe49259253245a326c6598cc71266574c92c8f4d193232bc6618cdf1bbe3f1465494b7197e571aae9d3cb2ba53dae7b589369f8b3d7c74590a72cb646d49e5930f172e42945f38c0123a6493c9898b6d16c62de45c991cf17c62ff49249243249a32746588cc71f6e24cc7e38b75171e3f445ef8bf92496494c9168c9b195a330c66f8f712b3e342c7e78cdb197e32a464c8f4d24b2574e92f9347181247549e19235263941ee83d8940a14f3a2c85395d312723f14ad68b9caba73a2ca0090a69d173d7c7458b612ba624dcab693c316d5574e7af8e8b16c255b48c38b6ca7974f2cae98934a36b46d44a094d122da250a853cb97214d5a368d490ba9f2725143cb8f92ad17198c49d56898b4a49cc97256878296053c70294829ebf3d7cb42cb1d20922c6ab41d31b1f823f0c57893ab24c93e360178f8d27024a02b40c92f1e4e45843a69122aa3f1d34793516da2da547c496567fa50637dc792567da0924f7ab3dc61d250959e68c187f729b5502ea338781281559de02396269ec73d8c2f755e39ee23364af15675a14641a278fcef31e4d3c8e7918f1f22e959ce6a590531a9959c62988938acdf0ef44a6566d9faa50045c754d39966331c6648cb929a632b2b34d0492cd159ae4a2875d20f959a69089598a84b232c45f9424accf0d948055665a092484483e5663819e0394794908f06220e8ab30c5550eba3e02b2fc93502e245baae3ccd919aa3f747ed95c6acbb0d241a98f28acb7341c80e8d04a17f25144a0875b0ca242fab2cd1e124d6412ab2bd01b11064402b2ad01b20953c569518f15254d594e83383a928d54ece80e93b2a2874314307909a9e3305e478c4e67a08a213c80e8fcd073e399c18e836f277620ac8059142a977253434494ba9c3740740b3835d1c36589aa84d509129559464a2891d259d593e80d9183114a4ab2b1cc94b0c8a58e2735ce6b0296395c873542799523f3c6628cd8a6d7460c45492eea99f533c49d507fa03a1c441ce907f1cf24daa854c1eb215224dab25c93b129647fc959893703c6592c4a65365a6ca509a7f6c94520923fb4b26c713250d3c2e785892eac972454a95535f9276059c9af564983ba4ad2b23c945122a4f82b22c94b123a590e3b09104a8b724e4a2d92c0ac833e2c4b092eaa6db4d441ad936ca8ab252c3f194549beb0d6ca8b4e3b9c8e38ec6fa563f926644b4a98563da0b2406c9de563ba0a2058497b56399296220c48b9058ac6f07e489289370d1a25329dec937277a440ab1ac939129a0fe421e9633a81e46f2a0ac485125a00bc94094150452250c3be926cac6354743108936ac0f24cc01596069d473a8c4995515a30640a4a8a83a4a86750cc8c9562f929a41cc440879722a94d5632b8f6f2baf24bc3b095d6a71326140a64ea3a44a4da295dc1a9126d4b164a086ab258a4aec751847f27113bd689192991dea46fa80ed01d26a958b602590e0ac57252c19991009c73423c8de8e39258547ae77791eaac531d944a24ec7899a133cade89349cfb250c73e8e891d8d56deadb893aaae755cc847899d0745589e0b390e0ac4725144909622ac4b24bc8b09284ac4725143c29140a8673d1ca195141a282251296bd12d23264b5ab10d5bd1285587e8058152ac3b4bf474390fcac3711044a65619a336393497e56179976534c65c5615878e0ac49575613a2c224dc8d4912d21195846a2f947ea6e341442f085e51266012c9b8560f82c6035487054878aaa24ba8b1c93122c651f41688063290d5836824869b23c24aa2b05c3bf12995826499848709122504b03c33325c9581649992a320a217949555049a09224bab01c3bf242557ce49d95f32b6d58064a68937272e220c821904aabff3c7482555fd82da4d7aafdd5f5229957e6497874f09f24a12afbc713050e520aafac713088a059c143908f073a545c18994f2aaa7554c9434e8b9d162dfaab6ce8b16f93d7e7af956cabe74124497519d8f2a1e644a850498aae412449d5559aab22532a8ed01b2a3937be1ff8deea76f398c9db4e039c0624d2ab8d571127554be03e952e9e131d8478453f58d0a4fd29b1c5e526c5436e8c190daab6356c44a554df8882537a864d0c912755706ae0894aaabb55748ce538da71a24d278bc6591e2d4f5e24793d6a9d753ac49a538ba71624d29f5c2b327d547968f28934abe3121449754e1a9c2252a9dfc043277d4f963a993e4a843128ca10530d8cb24c3290ec8252439413e8f0904ea79b21d49e65595ab2a24eaa98d531126557be4ea88f0a5274a4c4985489a91224b2af6d2e10c524a82af5c3fd084557a61e38f24abcf1fdcaf2c8831175))))) (q (q (q (ReplayFast.packedGroup 6 0x57764a08cbb274e574a905d20b126547ae8f58ffca61b449c97b5311a6223e22872c75b21c95a4e46f86710cde198cb4889351272012c832814b218a035407280e3201624b4b499371261a577449b530d927224d49b8930d129a20647a2881f1e5624cc0b8892f0caa3c5c835894b20f20f147bc93f525ee15544a2530d90323d1440f8f2b126624d498683bd2bba24dc0b881f7263e41ac49750e9a26251f494455dd90323d1440f8f2b12665034497906b92661954835530d92964c3449756938cc624e433896910cde24d4025814b01ca402c06a893320ca049c6198bf111da36ec33988d911c6237cb49894b2bba24dc87993e7128257643ad8944abbb5a147af8e8b214e4f2c8da8daf12965a44093804b029603949e38d99261e2e74a008b97214a2f9c60091d301aa2dac57993ab268a3f047e58b6316f22e4c8e78be317fa49249218f49201624cc8d2958516ba2dd45c78fd117be2fe492592531ea63274aee894119760a0c9f393a7262a5a1c84790f3196225349858c0b198e41a492f92591ea2326c6568cc319be377c8748c671e9a32646548cbf1f523e8e4a28d59289e5712874c20f2a515776025814b01aa24cc4a586572aee24bab49c6710cc624e4b4881270cde24d4025814b01ca4f1c6cc80e3125a402c06a8b6b126650049d5906518662fc43398af3173a237c8d288ed1b76236447193872d2636c4af1930b20d23ea4aee90e909163e8c34f8e949f4719c4b4890650cde24d4025814b01ca035449995dd2b0a198c49c8127270e578c4a6894511d6237c46c8b9d0ce62bcc5f88c33275650040718b6b201636649e388e3125a5a4c6d888ed1b76469498590691f5243a47d194ef0f3e1e5c3c7848b078a513c6ac90c518ce524465c95e51816190434292f70baa178c9ce91b3158e1d748df852328a245829cecaad12fa2aba8d9d0a71ebe3a2c8da968527962e5c8528be718024d147e08fcb16c62de45c991cf17c62ff49249243249a32745ae8b75171e3f445ef8bf92496494c9168c9b29a64c3c8e98f49262a24b49328fbf246a4c748ea934724b23d3464c8caf1986337c6ef95c5197e32a47a791b324ba4e7485a55e5abca19544975585ab0a2d52a48d0a71ebe3a2c8da93cb2d0a198c619866f17e219c45ce893928022e5c8528be718022dac3398af3268a3f047e58b6316f22e4c8e78be317fa49249218c67249a32744a2894d289e366409393c71b6223b46dd88df234a4c2c8348fa9261e474c7a4900b1e8a24cc49a88eb11b24f9c9d38e831eda32c45a993f5228e45d49208b5d0f1e1e5c3ce8b75171e3f445ef8bf92496494c9168c9b195a534ca488c0b1f4e497c44c9259266e4ce499e8f4d193232a46628cdf1bbe3c6c32a892e9e37251478d89e124653e8e2aa892e9e37596c6ac893325ee41f494385d519ce1b347b892a12b3e342c7e78cd919a23c6c7d188311d3a3c0c2c554918c3618aca4892a10d421b3436790cca1d33d7c74590a7236a4f2cb4283c5128a578c4a6944f1ab24c3c5cb90a517ce30048e993451f823f2c5b18b791726473c5f18bfd2492490c7a489411976536c9f393a7089e3a0c7b6931318ce2d4c9fa9175249a2d7464e8b7519622e3c6638fd117be2fe49259253245a326c6568cc319be377cae28cbf195232647a6925924be4d1c60591d50c5a4c7455792351f7e2b1493255ddad0a3d7c74590a7279646d4338969120ca198c49c8127270e251433789350096052c07295e3129a513c6cc93c711be238c46c80d51266038c49696931b6223b46dd91a5261641a47d48d5918662fc49878b9d28022e5c8528be71802474c5b5867315e64eac9a28fc11f962d8c5bc8b93239e2f8c5fe924924863d2480589371812461c8578b5d24a62dd47a98b8f193a3f445ef8bf924be49647a88c9b19664904aee89411976536c9d38cc7089e32b46338cc31e9a337c64c8ddf1952460665f95c4abbb19bc49a86710096052c06a8933126e19048c38c090cc624e4b48812701ca41949c395e3129a36649e388df11c62364071892d2d2636c44768dbb234a4c2c8348fa920162dac862940127562fc45ce86730916577465c8e9518ce579274ac04b2a52113c70d9668abc71104ab955dda14e3a2c7af91b527965a14b2d8663186619bc5f88671173a24e4a008b6b0ce62bcc9a28fc11f962d8c5bc8b93239e2f8c5fe8c09215e494c4998937230e2d745ba8b8f1fa22f7c5fc925f24b23d4464d8b97214a2f9c600924924863d4c64e94d3261e474c7a48cb3248235644a293c71b32237c8d288ed1b76236414194db27ce4e9cae7844f1eda32b44a6930b18ce452ca27868520d23d343c7879d0f3e45d47d48c991952331466f8ddf2bba578c4968933091619044a28cd1246624b4499848b0e361b2436692a1230a3a5474c929aabbb24b4499848b0c82251446f8ce72bba1bdc37d881b1052506c8c0903121d24d743509490ab8b596cae255e5a14e5a147af8e8b279646d4b2d8c33172e42945f38c0115e624e49d593451f823f2c5b18b791726473c5f18bfd2492490c85792531ea632745ae8b75171e3f445ef8bf924be49647a88c9b19663d3464c8caf19922514a27930f23a63d249208d591986337c6ef95e5074239bc6508ca92b59579680e9232ad27251480581270cae5a4c49b90f30746) (ReplayFast.packedGroup 6 0x44129e7d3cf226a5a7c226865f25654f3e81c894b128a44d4b4f844d12724f3c82485552bfa533c8659443126647244a653cfa072138426791352d3e26fc0b389391296468c4a683f903c625143b0844d256624a49d190531fee21cc8975039ad3e059c81c4e3b9c76440a81cc945226a5a7c27084cf207241249e78fab121e3b92a4dd49b126d4f3eb4f93cf129a078c3328938a34725143b09646ad4f4cf4a2ed45d26714f3e9e78945226a5a7c22684e1099e4acc7d596a6a79f40e48249135279e5a7c22684db125a4acc335894d128a113487891a31bea2494b358940a07340e4b4f8167229d56061e382b122013cb603c894ea29f19948a790490c0a519c4a29135279e5a7c22689bf09c2133c49c8f2d23c207740f18937129a40fc210955712820ca41cd901d219a526eb14850d2cae46b2796c4cf09c2136c49693cf226a5a7c8a7904912723cb422692b29e5b519c4a286a71e5a25043ae9018a29f44d4b4f84db125a13547b7914e9e5b25142268f2d0cd61554353869721e25a947d58df51d2a526a8a7c44d2556086c796866b0cbe442449c81c7229d38f64a082b11c7a440278ec94d121e51226f0d6290ec24402931ccdb19aa3f3c9318fa7266e3ebc8e88de09feb4bec70690fca393133c4a284e1207e24dcb4f91e1137e472448a8ff5110655248fc93e11e3a144428490292b0222eab53c9450aaa246c77251b7a36e45d2b52c0d1024e456aaabd55712894df61de83bf20164df2b51c9450aaa112421e892b129625343b093e09dcb251481f93e11dca4b42aabc75d2aad43ee02190faa6133324a2c4fb1925a3ec4984800d001e253aa2ccf4f198a46d4b38ccdf1bbe57127b2cad71eca59c4a2c56a1ace23c9a9ced39d126d5a7e337893aa1f7058c87d569da4c64cdab3ad67523415a6e5c78fc9170e2e1491a85c529395a6691693d0ad2f2e1c9f88b849ecb2b647b28ad6ad2b3f4499e53559e9a56b665f933919513c0e9328fbe9d3b2ab427e8aae9e3746f41de8f28a61f3d3499c5113a016509c068915aa84f402c794834d029d4986b388ad69fcf3f247e8933d17f2497c922922d27a2567c99c8f4d24b2495c6188f5b28024fee98e91d4ac83590449655018086052a7e5c94b089e24ea89ac66f0cca24ec49c8945226a3f2c48e890f129654044a64fcb8cea19bc49d816709b624b402191351ee641147e593fb23c24aca89ad3cf1f9625143c084e1099e19bc49d867502ce199449c861109b624b44df8933226a3f9c47893fb238e47848d590492cca3a54a8f8941203a2534930894b225e1d84a13526180860ca49309112aa3f251445f951f27c13f9e49c893b121e25340f193fea7f73f2c4a28781279e19bc49d867502ce199449c86110c0a136c49689bf09c2133c47891c727f6252c89790270ec246ac8248fe7284f509c9d153fb928a1e0449d8167008655c491c894d03c64fec82496651d2a250480e83292b9e49861ce835723460dc4b0f5239926e22fc9ce5135928a19bc49d867502ce010c3328939208a237c46c935b029644d409680e929063ca480e92392346526c4a691e1207e46ac82492d0a473545c1d18941062255daa4dc0e923463db4a4d894c9f9725143c084db125a010c33289390cde24ec30889bf09aa13842678f6f089e11144a5894d123a1d847f3903f2b8241249678f27221222fc04188f10dde4b2a9cecf2722c24e72a11c0d712654f3e4a28921279d4e7644791aca79f4f3c26d892d09aa13842678043273a508c4a655c992961fdcb224eff9dfe4bd2a11c66f0cca508c49d51b5a36a5722b42d6851f95596eb2d9238aa6b596ca9a5373acb64dcaa3ad65b28e950d6b2d9434a9535a148da965b29514f2e9e59685236a498285ad3cb2d0a42d2858d68521613cceb428f329f7f5a147df4f49a36a3d227a5d1b51e953ece9e596851f653d3e8da8f4ea1674f2cb4290b29eb3596c7ac50adad0a42b292dd6852796496a91fd3cb2d0a48fa927d1b5249d47569e591d4a14f429c9e5930ea4634f2c8539230a67b4f2c5ef5339a36a326299bd65b1a113a2e7458b969ebf3d7c5b1548d9d162e62954d3cb17c53fae9e58be6a7a346d464d539fa36a32727d3d65b1a1546ceb2d8d0ca9233d7c5b053cfa79e52444a291b31296249c7d384cf09c213549ce894d13661d844df939f27a218447f5539d928a1c4c7b795e5273a519c82490e2a303330c6548cdf23014e7e824939f25513e9e3c08fa6ab135624a464fa7a38e208c30888f0aa4f549c90951b38cde425ab38cad9275659c278fcefd1e3d37c64968df71be14e764a28713273a52d2772c74d1dc94e76772874d27c153e682885e526c639ac9724e95a5a2447c77e8f269c7b38f48bc54918cde2514a4887811276138426789450e26059c95a90491d2a52d4a7c894aabcb40fca5a8513259d52464a287812921477e3ae876523be2502a48d2a9099e138482489450e2652d495991d725a2414c1c692c29d2b3c2c7f65427a0a63fdaa5ad4b5128938167028e07233552d648c94b4ac2f24b411380e1250159fe4a2892d207e4f8480a89431eee3fc411082b32cfd567eb2d8cb3195e332466e8f711bbe567c9b98d0b2c2e509a7bcc0d5201941e6195816d089e0e8a7f0c93b089e3f8288ec27f050a447278bd3bb07415766aec875b1295)) (q (ReplayFast.packedGroup 6 0x41d67b794670a761e044a1804b20ea4a226edc93302c24ba470592e51bb647247b7893928d6519c29d91210f0202cc05a894300964a240a9814b2bb637e46f2952f1d06384c9e790091cee253c49b8f970d12062c0c6913926564cc4447808b20e646fc8ec8e471d523cdc7ca826325d55aa6b54928b127624cc4a5958d1f06199c49c892f088a25344a2876126e2419c77588e511ae4c6449684cd207e4f7c8fc904928854dc67b78667127224bc4a2894d2a5645c449b4f83a51624ec4a5958d2d5224d44998f6f1ed20584222968f129a25144a18781125e1d84a95893722e224e4a3590451f06518c824892d1c7e4b327a2c64b2d015ae6ade8940ac372abc74e8ea720e54a2e94584490ce2586ab5ecf6d0741586e945961b234a5af4985894d1b7624bcb54893512662fc47b780d5294a3da47c883df07c60eb489d8db120d214e4872866315e624dc49c8c330c864eac0bc89451ab21554a27963b25ca4ba493996b91b32113cb4793c71f52319c4a1966b128232ecb038ac5125a3d1426684dd23925a02b5cd6a9126a24cc94580d51ede586cb5e894d1f2244ec49790e5126e190c4a285550cc624e429c8f692d724724227839125ee43ec9b8892d2d7f1d348df56b981aa543cb5c90492c755af6220928aad771e0438994689fe31d748a04f45a68a3f04b429401173a24cc822882910363de47a28e771e5632847f856b9904648744a181cb2525586e488961aad6f3db49764ff1a9123fc4ae94f8b880a4852b5ac40922594a2eb5489331ede439494556b39f825a12a60d4c11e7a59ca9aeccbf2cb544761cb911d25d14396331917112714a2e9458944a857118c964537190d60e44a34937128554a2e94596a912663da449a528b92665aa449a80d512964a2c48f8937125e54ac4a690e5088a319c6ac8dbb1b5e46948d0906921464d74828876128a6460c91088890c8a44bc2aa918b17e23dbc29c89d30cc62bcc5ce968f127230cc4a193ab280259ac3c093a3268a2504a348fc1203a5a14ae7904506ae23c48e38efd237e24b40158043231a444c562928124ca08947df96b32bba352ca6084291f8943964a58937123e24bc91088890ec2514c32290e52d6a25029aec94b2516247c49b8645125e15546fb96a9126a36ec6d791a52a564684834876128a6460c9108889129a462c6048bf1214e2db44998f6f01aa4d748518163088a356463392f70a72198c338862115e624e46198b9d2c5a2d54a00923d12865244745924f2cd61e049d18b79214a250465d946917263fac80e91cf1802573c954922b208a2ff492188f1215e49348e38efd24a64e7c8df922d262a24b49e8802b008632cc5628f8b2502331cab68dfb044a53029aec94b123e24dc322892f244222243b0945321ca2504b5acf6f2d6a44844a58761123e4d744a1871328d14d7694596a9126a4d7449956b592961d8494596a9126a24cc9ae89431fdb1e047f6535d92961d842aa891f2b7a3b1c26e935d20e6217c9668f1f11e15ace4a6817b037e5ac6a5f95d0ad5f3aa47aa4df7a24e081c97b528bad5224cc7b7841b294959fe496939d936a448a9aec94526ba252a941d0510d3a4f349725621ac4225029aec4cd0cb215549ae56a9a26a24ba6fdcdfb1f893c0e78192349fe345dc7df535da6ba4162b55d25f171e5a545fc5589ab8a56247934f2d86ca0d44896561f86320c94a9b961ea1cb43944a55081929a40fc70e50bba176263c86a4e1d929a451c97688bf111e3c9a7c9cf93202942fea608f392ce54d6e7df935aa6cb010cb5253fba7f649729add25d246a4fee9fd8f5aa9975a147e08fc315e6532c9324fcf9f9e3e9a8a7cfbf246944d67b784db137e24b489a8943008a453c4a58611128a1d849ad892720da44144a087f71266035c9b2535ba29e252c7b784d5226a136c496866f127625143b08611137e1384267891d220a250c4a58045128a247433a86652c4e24e41ae816701ae0344074935b2966509c4998125217e59e4110828327ce11149798e1d1cde2534840967d0052009c7964ee5997632fa8a7c4cf09aa44d426d914f128a13844df8ee52d563fc44a6903f0c0a1834b5491e10cca4a0c49c81dd24724e748a387772bca59fc42a885925453fc60f1866512714a0e7b78943125a251494190491fe2519c8f9928a9fe3251481f95e527be53bc1959629128200ac7bb5283928a24b40228f6f21c64a4ca3395e50e320cac4a0822100564a0c7f88df728f95aa6b558ee5229e478426d892d226a250c02289bf09c2133c22786052d5225344a2903f0cea1994b3b893902ce0d7406880e903ba53fc9c38f2924720e8c1bb9146ad5b41242aa92aaad57453c77289452d52243c4a656a983c6199449c514f8cde24ea8e4c77723913b963379096a39322fc47850cb82c24acab3fc5150a224f7ab3ed2892212519cb3e558fab1e123cb34528b928a40fc4968943008a412480a9119203a1c641958941044200ac9458e4b2cfd38ae9568e2b22013a264a19183270e56bc744910ea1532ab48d48aaea79f0d441b29368a073251480e8283202a5a7e3ae8940ab5b56b4ae25309a63a3d348ea93391eb632bc92e9308a26b251489a969f209215549af569fad3e059c26784e12072252c8d1894d128a1d8489a969f089a26fc9e790a90eea0d6c48e88732aa6) (ReplayFast.packedGroup 6 0x4d0ab52cc67129a111c945892f12761954b648ea9186644d45f890a712965b2c21e8df1173a24e4a008e8b214a3fac60091d3249e2bcc9d593451f825a147af904925ee37dc49a8daf234a46846dd9069214625143b08d591ede24b402196a501c6456c832933b126e30248c3918b0d061a049158b5d24862dec9268b93273e473c9548bfd215e494c91693d119664904a148ac52a9e565c89187ff09f2188c4a08cbb20e6488466392cd20ce3bac95b967320a65a040bd81cd2ada3d04ae88b6b02c600acb0b942725020f2c9c05429a26a2fc48538e8b214a3fac60091d3249e48ac921924d273e4d147e096851ebe2d745bd8b93239e4aa45fe90af24a648b49e88cb3248224b449a8f6f091e12342409429158a250465d894319ca49940178cc7278a3efc9409235044e2ddc7948b8f274e3f44656933d19862fe4b2d9355a4be4d5299dc92f226a24d4945894b129a37c449680e30086319c6198bf1214e2e7449c94011d1642947f58c0123a6493c7af89450ec235648248447127619547b7817122e2426c5b5906716f255dc78894451726250465d8627239e5904a058c0b255251a4966922b17fa3b4c75f8ef3248642bc9a18fa5249a494c74f8ed111324e7c9168b5526764c549e88b5d1f4232cc5ba8ca3198e2e3c6568fd119864cf466f8bf91bbe497c92c8f4d267232a465f95c51a96109416d82dd1bf6446c7c6959729815b2e4a696cb1289553eaa792e0ad93253422096c8acff0f8c74056c9ad922512a71c86f29c537c6338893aad9336bc4a68447234a4684b648939087a36ec8348af327564d147e096851ebe24bc89a89351866252c945893b0caa319c5f890a71ede15543b096cb214626bc6ac8df1230e462c5ae8b7b291a59fc82885db0baa178c5ce9401224242945c99469259a3fac8e78ed318024aa48e98bfd249e4924921924d273e3cdc49689b5099a1374b39919d245e3efc91a8b77158a5a045c790ad1df63f448ea8cd1267a2fec9a3924b248a49649168f4d27a24ce465992412d9946764968f551f5a115c22d8951233a1e448df4f37926a010c79b94a3231959fe57996c912724eac9a28fc12d0a3d7c9458df1230e2d745bd948d125e462c4a69135126a10f4b658d591b5e111c8d291a11b7641a4851894b0ec224ec2aa8c330caa319c5f890a71ede37dc97b8671173a500489090a517264b347f591cf18024aa48e98bfd249e4924921924d273e59fc60490af24a648b49e88cb324822b149328fbf246a2ddc5c78fd1267a2fe492f92591e9a4ce479b892d136a133426e91232ce65a043118efb25c233443ff959f197633949e5804b2c1e2daa79bc935129a3cdc02180e322ae419c884915b1c5a44bc03d81d12d6159fe4a58761226a24d47b786270c4a48848338f372cfd37c64a6892f226a24d4b648939087a5b2c4d7844712961d8449d855525163dbc49b81711be2448496692bf1c815b36acf8ce719ca4f9c85b52bf927624bc4a58761129a111cb659469203a4a2c82889af0caa41141d088e320ad37c689a8939126e24d40b8894b0ec224ec2aa86551ede4bdc8909469259a37c4720c94b126a3dbc7c88f7501c623c4a22892d1dfa3bcc8df4df19d7e3b4c80e8671126e439449c894d03ee252c3b089350caa238cabb912f288a3c444a08ef326863e9474d8ed111324cfc39196c120d624b479b804301c6455c716910922b637c472081d1257d5b2e497894b0ec224ec223928b0caa44d449a8f6f0fee1794882906721ee426ab64c66312755aa62aa96a8ad8f5b0447856c59d1642947f58c01214e48ac923924f29224d147e0968516ba2dec5c991cf25522ff48579253245a4f44659924116ea2e3c7e8933d17f2497c92c8f4d267232bcacf8cc928b249747ad91d5263a48d47df9265155a2abc280850327894d6e932935aad8722f440c88f0ad83206c4148f2aa6e3053c8cd8f83a08a5782ac6c67112754bae49b864911063f2ca3293f9128a40fc222904aa4c7012ca7f93b727cd495e03f812b25f948fe3ff875b11754d5692c9354a4b74c748ea8b8f1fa24cf45fd9347248a48b49e88cb3198e33747b891b31fce52227cad4d929923e52a44cfa91b223ea46c7938510825224a4e925b247e495c7a69339195e3d3c6618cbf24c53e569e58fa8a53724d407283b3213545464a58f272b52454290cc92d0de21bd4386921925354e0e07493829f9724444868fca9e333c6449a52d5a0164b5479454e38fde20a4a7152d58806466aa80c0e32a014f9e1ae93e69d4f3a9c75592d4a7cf58b402593e701ca033ca1356af827e466a9e5cc33214e3a2c8528feb1802474c92793451f825a147af8b791726473c9548bfd2492490c926939f215e494c91693d1196649045ae8b75171e3f4499e8bf924be49647a69339195e33246618cdf1bbe3eecab693cb2d5e59ca894d12922993cde07192b7008644240e5915aab4341147a18829200a250c0a793e720154d0e9a1868e9f773dc47ee94b719b1570e82880e32a013ece141835d07414f2e8d993cb1f66330466d95c31f763e9c99b95a0ac9b1e04b264ea992764124b54c9dd25ed4a2e945893b089a5aa27b2ceb91ec94766499893b02c245b40d09530a657384c49656a9a51624ec22796a89fe33fc44a24e13928a133426e91bf0e9a4f7a741c8f32359))) (q (q (ReplayFast.packedGroup 6 0x1d847b784cd09ba3e4c9ef91a3203a519c83989431e7e2204025835d25c259f488b87ff226208744a04ef3929625143b08555126a570c071904506ba426c4a190670f024e8c81988f311e145de89a893b0caa25142aa894b0ec23dbc97b9177125a133426e93df0eee23948a85177929625143b0893501c6426c83395772066250447e940b25995326497894b128a1d8449d85552d923f2c9458655226a24d420e96a50bb6570c49684cd09ba4f7c47395c120e55a964a589450ec224ec2aa865525ee23bc47492cd11fa40cab65d12f1f115b2629c894d08825b22b5dd6bb128941ee4a0804b20ee41ec794823721d15b26b64904915e6253422391a523424a2c497893b0caa319c89a8bf1214e252c6d796cb087a26bc6dd8df1128a35648348b9d0ec2428cb5290510baa178ca64893918664eaca0093451d163f0485296851fd63d7c60091d3249e45dc8c3918b16ba2dec5c991cf25522ff49249243249a4e7c77989b5099a13748ce8c09215e494c91693d11966490495f962d12863394b3593a319762b14b40926528ea3efc99c92351e9a2ddcb559258a57f319c89a8bf1214e2e74a008e8b214a3fac60091d3249e4eac9a28fc12d0a3d7c8c38b5d16f62e4c8e792a917fa4924921924d273e42bc929922d27a232cc92084cd128a1374b39918b2146356449a80d516d62dd45c78fd1267a2fe492f92591e9a4ce46578cc928b249747ad91d5263a48d47df8ac524c952a6a9c959ea33b26d489a894b128a1d84824893b0caa3dbc8ce909b20ce448c3169444a33b3dbc89a893922e22dac49a817103ee13344a284dd2ce626d48c5918728024eac619894b0ec23564824893b0caa319c5f890c501c6039406792d5158a566489196812bda1ddc3ff92c9259a250465d8ce51da64e9c8ce94a89de7319cb6496cb2d4a5324619892f226a2fc4945894b129a10f46f88b9d1272500474590a51fd6300457993ab268a3f04b428f5f22ee461c5ae8b7b1726473c9548bfd2492490c926939f2316429c8e9924f1276178c2ea9051126a36bc22391a5234236ec83490a3128a1d846ac90490caa24b477980432b86038c8c68c0921c20d5c8058ac5215e250c672926524a61e04b3593a31f7e48b4a34894119763b4c91a93d1274e4c545bb8cb3195a2e3c6638cc31fa23edc66f933d17f2497c92c8f4d267232a465f95c52cb6352c9d487a3240625442799122a2ef5b24b6596a5299224e49d5928b1276178c2ea9051125e44d449a894b129a10f46f88daf088e46948d08dbb20d2428c4a28761173a41245798bf11ede24dc8b88b6b1de6133426e9177213658b48338943288a1e049d18f1f257e23c28bbc4cd128a1374b3989b518ce30cc853893928023a2c8528feb1802474c9278c0b2456490c926939f268a3f04b428f5f16f22e4c8e792a917fa42bc929922d27a232cc920893702e207dc6ac90491276195407180e5019e4b547299585158a448c5ae8b75171e3f4499e8bf924be49647a69339195e3324a2c925d1eb6475498e92351f7e49948bb8aad2c363d547d684f7259a116c75e4ef3927225340fb9051125e44d449a894b128a1d8421e9049088e4a2c32a8f6f125a010cae180e3231a438482283572136402c4a19067079a1e04b3593a32c8a511447889411de6168c8e38efd2c82565cae88dfb1e4e56b679e94bea993198c49d52c9a3061ffc7d98940ad4b24bc89a89352516252c4a696cb087a37c46d78447234a46846dd9069214625143b08b9d1ab25b248248af3127619546338bf1214e3aa46fb92f7127230cc9d59401268a3a2c7e090a52d0a3fac7af8c0123a6493cb5289b5099a1374b3992c9299224dc604918723161a049158b5d24862dec9268b93273e473c9548bfd215e494c91693d119664904ad693af02c658b44a18ce50f0259ac9d1946919763b4c38a919d245e3efc91a8b77171e3f4499e8bf924be49647a6933928ea5a029d7cc6717e2429c74590a51fd630048e9924f2456490c926939f268a3f04b428f5f230e2d745bd8b93239e4aa45fe90af24a648b49e88cb32482462c5b58b75171e3f4499e8bf924be49647a69339195e3324a2c925d1eb6475498e92351f7e2b1493255ad98ce429c74590a51fd630048e9924f2456490c926939f1966490449d8655218a43dc07280d5019e4a9489987ef16d640c44a08cbb16ea3d1c6638b8f1e523f449d3933d195a2fe4661925f19be49646ef8f4d2b5953264da893b0caa412497b894b128a1d84a648625224553267b7894b1be224e48b88935099a251426e9673136a24ec32a904925ee25346d791a5234236ec83490a30ec22e746ac8bf11816532484d90672b32448cabb96451e22511480e8ebb275e3bdc7d28565237e41cc9a1889920523a6c750933f118a5b1c39154c998ce30cc853893928023a2c8528feb1802474c9278f5f16d62de45c991cf25522ff49249243249a4e7c8579253245a4f44659924102e224ec32a90c521ee039406791330fde532496a894119762d749d38cc716ea32b45c78cc31fa2337c99e8ddf17f24d54ae252c9925e137426689b5226a24d44a5894d128a1d84824844725163dbc02180e308ce11942349123275e24dcb4086230c3e1ddc91092a5259a238cb078efb25914ebe75d893922e2426c31292a5275e419c76894451dee) (ReplayFast.packedGroup 6 0x24cc833893501aa44ac3338938a8e751ccacf561b81ba581aa4bc9450eba152cb114f05a332270c883548b929a5b0c45e948aaa0f24dc89695071e514fae03493eaa21324dc49c893522564c140b880cd01be023c7f79108ab433f2c222894d1f2b54ac4a252c5a2c24e64795547180ca03748b44e91a2625872884d61d1e513a765568aaf1d3a13b47934e939a9635343db87932c493fb67f68944a64341249424ed5a0921554a2156a18cb64eb287ac9330fee43d275ccad71d725a82789c06501ba45a2b5ed14f263952de8b38f249d870eb47614ddf819a05e47c854518ea251427dbcfb71bbe52dc66e52cf8f024a1a8aac7671f015626b03892ca6ff4dfcac4552d9dfa4b327e5c4471f9625329cdc94b0ece4e6a9b9cb8f2d2955e62049214a5d71a149758936a29757c449652eb878a03f49fa537989ea4de2af2d0fd010258f2b55c7750efa3c9aa28c77f28a15b26b64844f2d553b864a2874d1dc213348df91f32392217caf24f43aa52217c8249598ad1b4584b4656abad563f2c497894b1e8624dc4a2876125d654aa945d27b272d3d0e7a19051125e4a2c4a5865b2d563f2cb649135126a3dbc8a58445089a25143b095792aee57044a091a3125a133426e9373237d55e64a589450ec244d47b78935271a414432d90671dd621bcaae8f69213a3dd49038e812af205c449684cd2a5a1ffc8aa8940aa5b251449684cd207e24e446089b5226a24d4072894b0ec23dbc9c690512a5a4b8495091bf20e621fc76593df259e41242aa85490aa64074a2196bd23c217b48a385ef1eda3c4c76a932125ea212474985311e8e254494991091e523a444a1814728e24b128a5d6c9125e3d0c94596ab1f9617944a587f7226a24d432d8f6f128a57248338eeb1eea3a040b8892d12721334460914aaa5b252c3a7952ca29741444a589450ec240fc970888120e657949ef885920924ad48f081eb228d5af689a8935129625143b08f6f220a3dd40b8866712713d0e497894b1e861d844a24f43a5163d0c49b894b2d56220c7e5944525d7419c49791351d0224b44da84cd25d53d0e497894b1e861d844a24f43925e44d47b789352d924e34945894b0cb65aac7e5955f0fee1ffc4a08445089a26344a291a3125a133426e91552b8245449b9d07323924f7c8249528a2ab251481f9183113e42747ba965901ca05c449c88c11e3a455433e8f6d28863ecc82496471285468e49a80e3281642747c8817112722304a3595ef27a74114a31555f92964414b3ed0f721394baeb64892f1dd64a2cb5589371f962514a6a9135126a3dbc7ba92eb23c21a14a2190491e8a1ddc9ef56abad9211144a65309927230c4b4b9259261153260b8951cad9324bc89a8bf1214e24d49458f6f1276319c32a96c91f96469429c8af329925aac82885e50bb636645ce8449088236ec98589451ab2513c2aa968b127230cc9d59401268a3a2c7e090a52d0a3fac7af8c0123a6493cb3e89371812461c8c5868524562d749218b7b249a2e4c9cf91cf25522ff48579253245a4f4465992412abe58b44a18ce52cd61e0465d93d3125a133426e8e132102468c9ef93771b6214348348ac524ca3efc91a8b77171e3f4499e8bf924be49647a6933926e63ea46c7838306ee21048068f43075a40c495b927b25b14f4e63396c91f964a2c497893b0a725324b5585e5089225142aa968b186644d45f890a70bb62e7449c94011d1642947f58c0123a6493cb3e8c092456490c926939f15e64eac9a28fc12d0a3d7c49b918716ba2dec5c991cf25522ff48579253245a4f44659924120a224d46cc955f2c5a33944a1966b1976331c7db8941234a11049858dbb13563dbcae1967f26ca010c1c783571b624f1ca139069274e3ea46568cc319be3e8c65f8ca926723d3492c925f17f24cf47e88b8f16ea2daca52802b02460f8473b92f0aabf2fc485394011d1642947f58c0123a6493c9159243249a4e7c9a28fc12d0a3d7c5ae8b7b1726473c9548bfd215e494c91693d1196649048c58945289e35647e591a508824c2c2248dbb126a3dbc07180d501ca033c4968b6b278e133426e8b75207e2e3c7e8933d17f2497c92c8f4d267232bc664955f1b6241a47d4945924ba3d6c8ea931d246a3efc5629264aabf1a147e5893507c6220c7fe904b117e557ab3ed6c91f964a2c497893b0a725324b5585e5089225142aa968b127235648d28441261636ec89a8935135641447b7817120e24e347fe80e301ca419c1f183af125a36c426684dd20d240fcb3e874d0eba47cc56291bf128232ec96888bf2392407482293d32d7a452a9e9d135126a24ec071892d099a137481f90a90bb63dbcb45893901ca45c45b5938d28024eac5ce85e51b3241445798c6717e2302c9e98f95228e3db4ad0567d928a4f7c9f0907312863cfc02591312cf94f4e34a893aad575b247e5928b125e24ec32a96ab126e1a1497b855512895aae4979135126a24ecb648fcb2516195429c94c91ede5aac7c88ffd27a6419c4d883d3075e0eb47798939128a15546fb92f721ca4fd407190f7125a26d4952945f27423c1409691c925fa525c8df56ab82e23bcc49c52bfa73e48ac921924ca33b0e2c1c1814a9de7198c49d54c9ad923f2c945892f1276195489a8f6f128a1554b458939299237c48bb8f931de624b27c9c94b128a)) (q (ReplayFast.packedGroup 6 0x3a044964eb7a3b224ec2228eb7128a1d844c688710cb65b24a2b894d110624ec7e596c9256a4784782902b929a13ac8b0903f2055515e82495b89dab49ec0d38f6a9d6f24ec4a2876110e211148ec9067126e3a0449684850cb63f2cb648f052b723adc2a98ed523c20774935893928ae227ca2490df1d6213a475692f51d9e3c842df9028a8af31a449d8937126a515c4a291d90ec2419c740892d090a5b24adc8ed503ba30c46058bf1127211344378fcb0cb6113c222894d28965a5c745854b15e649ac782904f10e23ae49a28fc12d0a3d7c6cc898d1ab236ec6d791a5261641a45628eb70aa6478495f8b6b16f22e4c7eb8feb180248ac921924d273e429c91e924f2092513c7c3955d1286199c5ce91cf25522ff48579253245a4f4465992411d96426c89b8069034242a45a9926516ba3efc5ba969b246a3f4499e8bf924be4c247d48d8f270a53641c18385233a15949df4ecb925a121449b90c521ee039495091e328be3b2c7478ec90bda3d8c2c5555d90e221bc83389351d0224b424289370cb60d74aae90d5275e58b286ac937218a039486a945f2541557649c887110de557494993af2d223d549f894c71e4d4afe49c886f2d2e3a2c4388eb9268a3f04b428f5f1862419c5f893c322de2d740d18b7b155a2e4c9328fd71f7e3facadd8c01257e52a2a25c87f289552a65f890a7186248f492789390ec221bc4a6944f23b224b424289351f965b249d79697173a5a3c5c791cf128633947e892a9267a2ff45fc90af24be494c92c922d1e9a4f4499c8cb3248252a42b2951923c61e3c9bb8e8d08b2451cacf8ec528ed52a69c28f2b29523ea2a2bc93b088a515a7aac9392d224a4c9f8852d25e9515ea2b87611289515e8ec865b20ce24d449d89371d0224b43fb94571eaa21c4437894d090a3f2cb648f872b724664824844f131a0e44a2192e1128a47840ee926b10fe24e4b2a909b226e052cb16815124f602544a193f1200e1c4cb285655929a24b42428fcb2d92431487b965510ba250c8a3954d23c53d562ef9532acab24e41c889371f96431487b80e52542177c42e945f2d22451c86a8fff2086557497a50d5926e01a40c791a921a9515e8338935126e3a048ec80d5225645bca2b87611289515e4a68939118249ec49d887110de1fdc49684850cb63f2cb6495b9233241248b691e128ae250c227866707224b844a288e5232221fc38993f12ca3594482192f4a8af24ec49c816101aa199cb1653af8cce24e28ecd067126a3f2cb64893301aa24bc8ec893b275e190c0b19457129611044d59269129a251493986850aaa500c88388d72c521d542759655255d515ea2b8f5520ce4ebc8ec893b18ce21bc4388e92a77f4efc8494e939266058c49a80d52c5a250c562892f23164c6c3218b9d17e23f2c8d296c9128a35642aa95d70ec21e04b359273250a4e8cb129469128232ec2758f4124c21e3c80e8e93065e5a8c932894d2342573c9738dbb1f8611041ab834d2d0a36bca6290690cc619cc851893918662bcc7df95dd2ba63ca4873949922a6025c0509148a8af515c4a6939b0882252a9cdc93302c624cc8ec893b1eaa4e6c9e489449ee33dc48d953c9928624bc7e587612d754e6eb478934a8af476449d893520ce24cc06a892f275e190c7e596c90d0a515c213939b1296426c7408945125a1554b30963b1282582419993c928054e6e499816323b224ec49a90671266035449793af0c864e6cb3f88ab213624b44a296090aaa4fca9cdd3af10e2476449d8fcb2d924e6c4a18e9b12894e6e49a90671266035449793af2736250444191d912761a143218f550096052c1b2835125ad515e499816323b224ec9d7893520ce24cc06a892f2d92515c4a58e81125a58247508edf280615544a2533fa49a4e7a750c9351266543ca2b894b1d42419c06a892f1d0224b4b04913724f6476449d93af0d0a3d547e596c9267e58a48049441128a250c49d892f0c8615543c087131e0a4bdc8a684ef09e645842f585d92aa140264a5893320120c64a669138a67f24d449980d5125e252c740892d2c125b24a01855512893a8649a9067126603548ec893b2256198c49c5457a3b24ebc7e596c928ad4b1645f88bd25893a6e49786430aaa1d843c087132c4a1e3c3e2522fa4f644e2a2bc88310e224ec342892f0c8625142aa876125ee5894472878f28ad3be64a184ef09e64584aa88ef922994b5e4998935226e54c493d92d6a75f476449d893520ce24cc06a89372256198c49c53c9ac524aba9bcd379279148e64ee963aa3b34764222894c9bf73d5c6fd8940a3b324d4833893301aa44dc740892d23b2113c91c5655a07e595291cd6c9247137ee18d9440a3b3113c8ec54418096052c1b2956aa3b32514499893501aa419c49b912b1eaa24e4497909b226e3a04496894b0ec2198cb1fc93302c20354b4789432c7e510c8ec81a128824e3ab1fc93302c23f2c04b966524fa052c4a0834d2c7d574682295291d7b025c0a54f559eaa19c449d5671997e59c27d6c93b0d0a190c2aa85c725ed3d567aa893520ce24cc06a8e81226e113c7d654b1a96224b2a01d403125d3eb67d6844512993eb649696c92473252c441892f0c9649ec499816101aa3f2c222894510e21d847be91831eae4ba494c8f0503563b5427591e1207e48e48254f55926e) (q (ReplayFast.packedGroup 6 0x43dc49687eb090a5842b18d1a91e0951c67308ef30caa58bc75b89351f965b2406a947120a2176c2f285a50b4211244d584412c5a25144a689430aaa58c43c08663275a019449c874d0eaa3c148f1912b1d5e0eb4a8f8f27207e23c434a91f5228e4114414901d1e2d51c649a80d51cc23bcc32a962f23463f2cb648663127244aca3883d3125a1214975949d128a1554782862525ed4bae4a689452c5e24d47308ef30caa198c49c81710aaa19c4975549d926a035449c817103ee44ac7c4937b075a100c896537b926a035449c940f02e244ac8cd8f89075a04b49bd50b1875a489a779d62f23463bcc8588938a44f24e491392e926d24184805949d21cd4bae8d1893522de3bcc49c83ad07a658c406a8e611f964bdc6fb92eb27ea402c896919b25fa418473d80952711527604a92c0a16324d449980d522560eb41ef8e6102c6489c9b4900b069a19c40a856319cc245c43318938ac5f398475b96c912961964b179631128a59142d195d6a4b73d7c5bc8b93239e4aa45fe90af24ca3efc7e395bb24b648d4858949d296222f440d90331e4d4de69bb9378a23b25143b08e8cac6358bc730894b0cb2468c75b89351f9625142aa87612c8a4bdc6fb9445275a1fbc33190e5127205c4b184e2f99ca3f9a835c57720d541be020894ea6df0db479456319f22431407180e5125a58c424292a4a0671dec47856979f964bdc6fb91070d0a5a5ab17ce611296196449a89332c5e24e48b89033128259844a25033926a24cc06a903320a239844a586592d920cbcb4495d7128958be3318e60a0673984819855512893e2e3ac9172a0673f2c819894d126624d4730894b0cb2468c97b8df713ba43940348945126a24e40b88e611296196475b8fcb2d9244bc3b09059250a189c881963d00ee3e2a819ce61206615544a25033926a468c730894b0cb23bcc49c81711d6e3f2cb6492f71bee1a144a58945225e1d848199103250a23fc47e88f511f613b4b1792cca35f3f2c97b8df7235d3a36496852323c64e8c746879f0f3a4dbc94e51a3928a24bc22791a2ab4f5694ad351a39cc25b244a586592bae3adc7e589351cc2568449b8445129a252c32c8761220a460c2aa844d041a083c7ab892d00ca468c89089410d964a1a964c94b0aaa57243b086591266441406a905b24e64a62af3c6470ec2579a803c937256b191cb1f4f2d8ec256e2730c93b1cc211144a655c99296196cae454059272501449a4e619276113c730563f925e3c1494c875522c15036a87921b10465034862894323ce51fa730c92f1cc258fc49d8eb71f9655dc4a08f2d128a3adc49d844d129624d47e596452b9254ac3b08937131a111495a952923c2513493588f12242401c3c096a1012a250c3d796272592451c07280cf1ed93cb64a5892f1d6e24d47e596c92092082478596a12b722514242952b125a24dc22691a2a2db24bcb048f0522c21ad43aa926c9cc324ec2278e60ab4b251449789330eaa500c9399268ab4f24bc499962522c21d7478289412c1256f2730d63f1cc2569c4978935127624cc06a8eb72b4a45b4ad08936a2db24ec49a893322da058406a8eb71f96513493588f1128a24ccb2287812242401c8c18943012a4ba4796814aab4b252c49981611f965b248248f0b253256948824e61889a24eaad3c92f126a24ec227894512961d84ad3540582e25014838563fac7e24ec497865b089e252ab1fc93b089e252c49d8933126a035475b8fcb125e192c4e28937089a2514b1f95a71cc21e04a3588f11272471c935817120de43f404794429cc324ec226894b0c9624dc4998161126a03544a1804b2d1e0d740aa8667289a24e4a21906f28e204ac05980991cc238bc88e91169cc324ec4998161126a035473055a7928a24bc499816101aa3f2cb64904513aa54a40a594632d1e41247b0892d128659ac9d1878122e6250481f90cd065e1bc47ab95a7204158fe49a893301aa24ec74094a5226e44ac49689390cce58fa730d5310c9624dc07e80fb01ee24ec0b0893501aa250c0258f2d2bb60554333944d127245b4837812b201602cc05a80991cc2253c13e9116a9a7331ca698cba9e43250c0258e7d2a213f4e7e9933c9d6f24bc75b894b1e4211044a64ecfa3060cac9054f219e422512a56c94b2cbe52b2a50ce23224e1a1489d94a1126d52b61e394ad25453c867908ecf23b2195475b894b20ce5b242aa968b127241744d588e31d7224b4a2f8485218a164494c9629126a44dc89592af24f644ec9c94eb9a0ce3a02a2fd45f0eba25043a687552c52476449684851d6e252c82e85e5135611042f185d50bb641447e585552d1624e483389352d924794957901b1d72250c8f18e990f621a5446b904a9d33250c3c091f525a24534793879f0f3a3a64a4a4eb9809652f49f38e6d284d517e8ec892d090a19542aa96c9253141767e591d90caa1554b45893920ce24d4b6492f71bee1a1489d893722de512482e912b125a3bbc9d690c501ca43dc2428755254a3c1c782945f2d2f46a48464f219d6e113c4a54ecf9d6e252c227893aa253250c89494129d6f3adc49755ff929a220caff9548a543431406a92a0a1bf24b44a293a30f3e1e749b78ee69d6f47648339449125a121475b5449926a038c032909a9d6f476475b86572d92575c4a24eb7925e47648338eb7090a) (ReplayFast.packedGroup 6 0x563a78acf15126547ae8f589349c7338e44a653b783224eda951d2a312653cb6796892ea34719cc49d561bac3624ca6efcddf126945a68b48934ad77248cb5d558da2d224d2ac0d5811295432e865893aacb307acb2c5609890a5822a6ac90d29a94f7682493dca0af3f2c82b5559a09202e2a0fd01d0511442e82288309f1713747c54f059e0a24ba9f5c2d127d5568622795a0a7070d5c9c15257a4ae24e2872c66f21c95a268289688aa4f549c4a5536ba0ce4daaafed5fd1275537ea6f894aa7cb13949f24ee39f7e42bc91a8fe6a4ff253441d89410e3224e480a928724fe1e5c3cf88f90d623b8c8858f2b283e5562798c4a11e613986730892eab53253449b86851296195ca1c95a925ed3e565c38133170956a644186572c7244348168597280d47768e488f123ba56a28c0c04b06ba530a850c5e51266178482892732c124b94850892d008639aaad1c9330eba1d544a091610666568c7825499928232eca4c91809de724d406a8069075e426a75bd2850c464bda9b9cbf916ea4dca730ce611d6e198c49c562f917e40ca75bceb72c5e24dc7798f952b1a24cc0b1893501aa3984342864323463f2cb6489450aaa54ac7d692f708825a3c934894324e61e048ce963f1e0a569476e91c9117e1e3c8fa84f309de420437786f10dea1c347528ecd1d2e4b2a7cacfcb08923e52ac6ce612c5e24dc779868528024eac32191a31d6e3f2c8d296c92b1a51c44a58db1089211044a28dbb2616155483492f720a2491c8ce922d249a0d74b4991c92c7d49364a28e61234658bc49b86850c863f2c2aa92f70bca36642f185d52d1630cc3398af32b1a2e746048c671d6e2fc4b648f05128a250c3c08ce50eba32ec3aa874d1ab213bc8b0902b249a47248fa888d16d65b042d09218a45b3984b1789370c8625142aa96c925313f063a687551e4d493674590a51fd630049159243249a4e7c8c39491268a3f04b428b5d16f62e4c8e792a917fa42bc929922d27a232cc5ba8b8f1fa24cf45fc925f24b23d3499c8caf1992330c66f8fbb2366513c8c58ac52c7e3c14b62937723c652228ced1a31cc258bc49b8ef30d0a190c7e589450aaa4bdc82884491d6e24d4b649501208a4724b1f5247a346319c5f894011d163f2c730962f126e3bcc34286432b1a2e748528feb1802429c604922b248e493ca38894b128a1554b458c33248649349cf918729224eac9a2867315e63f04b428b5d16f62e4c8e792a917fa42bc929922d27a232cc92092f70bca36648d28441261636c42248dbb20d2513c6ac918b126a12142d2848f125a2dac65d80e30086331c8ce8d8f1f522b14ab654719cc251c42aa8944a8e33bccb17893711063984342864323463adc49a8fcb25ee51c41f189450ec24eb445d8ffd0b2e48baa38cfcb2c5e24dc7798eb72a562512779ce612c5e24dc32196c9129a11044a589452bae3bcc4998163126a0354730962f126e190c75b894d08822514b22918324e64b92779c94d08823984b1789370c863adc4a2894b2c8a5b2477985a32bad3bce4a68441129625143b08fcb1cc21554b1789370c863adc8d192212d924bdc3119284a0d741ac499562fa346319c7308eb717e2429c49a8fcb234a5b24b178ef30caa51c45b58df720a2176c2f285d50bc62e746cc8449135611044a28d591b7625349858555289e5a2c49c8c332756500474590a51fd630048e9924f1dde0f8c1d78db120d24abc0329661032a4eb4562892d197658b43a68755090a250c67290a91e0a19ccb41926526f22bccb428fbf1ebe3f1cadd8b79172a59b49548bfd2492490c926939f262a478c92d8c0b0d0a387a8f1c92d0ae620a48f191c923754abeb1789351cc23bcc4a28fcb0caa468c2aa84412d1624e4b64907101c624b424292af2176387e78292990c5a1d5481556a7a14e3a2c8528feb1802474c9278f5f16f22e4c8e792a917fa4924921924d273e42bc929922d27a232cc9208cc71f6e394c9d39585195a2d746618b7519be3e8c5c78cbf1fa25a9c65450bba346319c7e58e611de61954b178df70bca11244a2855508822534b458c3317e2429c2ed8b9d1272500474590a51fd630048e9924f28e22dac9d593450ce62bcc7e096851ebe2de45c991cf25522ff49249243249a4e7c60590af24a648b49e88cb3248224d483880e3125a12146dd91a5261626ac77783e31b6241a46cc83ad271a4f1c7d483af07c20f4c0b8944f1ab24144b648ac5253258543ae8aad220642ec65d81f51c2e331cab68b552b0a041c084834d284e387c01e906ea55f3bcc49a8e610caa58bc8d189450aaa11044a6968b127241c4071892d090a26ac77783af07a605c4b6491270d0a440cb0acf0525321d548d44eef926a24e40b885550caa4e2c7fe91371dde59849d680e512821d943b09615255d37de6fb8944a5471fac2b992a2a55f4abc89891eb078a402c7948409258137deb178df7088225326fbc9351de63f2c8d18e610caa155497b89dd127237dca38962f2d921a14a5683d3075e0eb49fa91af2d2e41c403293ad125a1d542429630ad2f24e40b890c501c624b424292a5274204b4b0c91151e0952b649a8ef31f96468c73086550aaa4bdc4ee893902e237dca3896c91d023ff489b8eef125a4eb486280e5090a1d943b08755254a52b4b4b93a12af247aab08d0c501c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bda7c1d33712723e0c84f8942a907189c7ba9220a13f24d449986411cc2012c1ae909f0bb658b4a78814f2b860394a41892d203a0a0c4a0848b2465427e7308933129659e4497894b0c8224d42aa876121ee4eb484f56798ffe59e44a04f83925e24cc7c18781126a24e40b8894b266e19042aa8761275a3e947ba952a9f4b24cc99b8641126a15544a58761275a3e942ed893902e239844a681f71ffa3e447ba93cd2c8a4d5c9da813f26e13e0e3c0892f266e3e0c3428939126619042aa93b703ba4bda7c1c939129a07dc49793b7926a24e40b8894b12664cdc3208e610aaa1d849d6955f1f223dd48c19357028e04fc0a49370a66f24cc99b93b724c624baa85c7112a15498e49a89370bb627348288e610aaa498c0349661275a25043b08f09065256048338193075a06546f094db078a250c3c086631272402c898900d1f064b02931c5db139a178c2ea905124c6198c49b8935271a57c42aa8e61127205c48388ffd218a038c1d7892d090a4be473f8e8d28c2250a746c7811d1939fe49c875d12820ca4ac08de122620f14a13900b1e52051c9608e7f2a2d3a364968e8d259a1e3c70952f9875e24dc49c8171129a0f0484781f725f238ec71052638bb62734828866324c5578eb348940a4c71d8449b89350aaa24e483880e3125a1214931894d28c2250c7c595e2a23b24b488e84cd2c8d51862aa89351cc2559480e9598abc7565c9f05263926a24dc49c907101c624b40b88ffd07ce3dd49c695f124c6578ca3053b792664cdc4e6893512964edc7b78065125e4814aeb53b78cc64eda9b7d41d129e0dd49b74f3f9e7e4074a3453b7a76e24cc99b8937125e3e9649a8e61127244844a589cd0aaa1d847d29449213624b4aa084852bae565c26e8f93019e039449c8171129a07dc96a908f079a4be482992cc9f4b252c3b08555139a414483393cd2bb259148979059128259e44a19357208a0d5c47891c71f4a23cc9d14fa5927225340fb9632a76f198c9db53dba7b6575a75fd0452a2d4ede4999337276e24ba931c93501ca24dc49c81711cc207dc84792632a2e250c0a3813f0f024dc29dbc935126e24e40b885db12963dd4aec89411f22038c4968ffd271a27348288e610ec2591489793cd2cf2250c3c093b70ce6252c4e6848520923e4caeb53b7926a039449b893902e239844a681f7276a4edc8de81d126e13cfe025835d2d0d458e189839ca76b02749da5337926e24cc7308935266e3dbc0348065125e24b42aa8655090a59849d695d7128258a44a5832925de3784ac08193075a06541e28663127244c433894172016025c97e95b92619505e805915aa18f0d2c8635577a0ce460c45492aca66f4cdcabb892f0cc624d449991e70caa0d7449b938d1cc224e40b890711ffa4314a0b901702ce56e4a6d839b29c7250480e9668aaef198cabb55f1926a03941d6909aaaef55dc49b8935266e4e344998e61127205c48388ffd01c624b4af895b9282e24ba710c937127205c49db961d270d505e86289330caa4a9486290170aaa24d41d780e5126e24e40b88e6125ee449ca0b93b7129a44c41e38e211bc2448aabbc663128624dc49a9337271a24e40b890711ffa24bc49a80e3125a0ebc07290c5126e24e40b889331cc219542429017254a55dcb3282051282538c9db9581226155de8629017126a0ebc0728937127205c48248e6125ee449ca0b894d276e44c41e38e211bc2448a9dbc937127205c497e961d027e04ec9db83a2a82f24dc96a83c102123e22a71c93707b2538ca0b53378cc624d449b9337129624e40b88f74a66f4cdc49995770cc624bc49c804b2bb2250449a91211296195c49b8e610aaa1d84b2291e71e224164b3c816723464bdc8b19127259a3cfc75f88fd1f4a4d0c44d8e9f2b2e448c9a080770a0955deabb892eab73059cabe5577926a24cc4a593372242250c33189390cae59143f7876120b23c442aa89372aee431407180e5125a1214adc9123254a3bdca6491bf25ee449c75d8ed1243155de49a8937127205c47c85337a09224cc4a58657126a39844978761266e0d748f395b92b2e448cabb906710e2426c86280e521ee033c8999183113e250414183a511ae423c7b69583129955de1ae894b0ec2412432b8935126e3984abb96451e2241644a091832cf20a0c105815f02d60e9475492f71272449c0b8925722ee3aec77b8937129a4d0c7d283791d3e226c9ec93410a094cde49b93370cc6252c49a893902e23dd2a8ec3a5028a0e7299bc9430f02252c4978761209224cc32b8935126e3984b2290590fde4cdc49c81711f22431407180e5125a121495294c9261a547299bd0491d5251ac0b38fb5a08a554a90cd3430f1e47243e292192d814ed68c190490122026c97e93b5028238527accf591f693f667ec9336a91b52347eb4e8b9d16429291ad48d21493d7e7af8b7a9f8f3d7c5bc5491a9222de27dfcfbf1f8d3cce7999234a4a3494499c4fdd9fba46ca7edcfdb1f4d3d4e7a9939e9ea33d449e84fd79fae3faa852d0a51fd53f567ea92a8a39f473c9544fc39f865a1283dd07b12613a261948e88a0ff1c4c83f52c58c964b12a0ac7552829486638a9218a9172794a4554c983ba53227a2cf45125d4b5696a89389e37110478d551f93de547aa7cc5e129f1388671094a09c7b38f44a5558f8c9e) (ReplayFast.packedGroup 6 0x59e44a187812bf63db487990352a92519445e87971f2240a40719519125d452e49a8933266e1904b1994f124661a144418f831272398497b8167221a452c102892f2d5e59f445d56af92723c6434294d5126a460cb3c89430f023854afd90f328ca471cb578f90a29724cc99b86410d0a4bdc0b389350ce653c4a6a88831cc24484a94821b229623c4a3d94a3117640a48189279125958ce2aa892ea4673e0c49993370c8224d449c894d24661a84a7890cfa0a2176cad489430bb6414478c945520fa2502ad4c9351cc2012c1ae94ff2cc658b2919d2330aaa24ba919c6711f0624cc99b8641126a53c491995a91176406c49790cf21ee24b4021915b126a24e4730910d1f2207340df9632ab534cdc7c1893512661904a788671129a24e43ff89411cc23c648a894552bf6262c3c0923b1285433e49790cf1265454678c910d211d57eeafd898b28f1443649a80e5075a426a919c9330c82452e49a893329e224cc83388a9213a3a04862914b2909548e2479523246538167028e5f22c53e0e3318f82abb34704a2a4f839f0615544974df19eda423c8404f8398663e0c6048bf116d624cc99b9187292224e4a008b93291a300491592431be2176c5ce91cf17fa42bc9298f5320a2429c91e8f4927564d146d7894b0c8236646dd8e611fbe24d4aec944f11061a14886906710de454498590692b521d843ad902d158e250465d946d280e4c54932857720623f0c9c28f23117a2d747d48cd122fa2dd46ac86730d46434c5798c6727ce453c71755a9929621c44418f7b0b2e235c99651519296176c828864122a21d844975151926a252c7bd94f10ffe4704a2a8940a21b1a144a5888320a21904b1c910d0ea61d2c2cb87ef280e4544839903f23921a8cad48ebeabb319cc6f89337126657644a5893921461d8449750a3a0ce25342ed9051126a252c32094f123825154851908f01ca0d5cb1695c3128642dc49650a3a0a2176c4a6893520ce1904a7891c128aa2504851835d12861e04a1750a3a0a239841cf901d11ca4a1aa2ace6128aa0d341ae83571286428c8b154f1a75a24baa2ac9351cc2545ca2a80e5063e58b41cd940f9286428e3c0951aa8ab0dc4a7a900cabb330cc7c18c0917e224cc6f885db173a24e4a008b6b266e461c9d5934515e65acc5ae8b75171e5a545fc925f24b2252caec8761125d57666198f8318122fc45b58933266e461ca48893928022e4ca468c012456490c6f885db173a473c5fe90af24a63d4c7a88cb32bb232ec66389410c825154853923d1e9249044a68daf1b7639847ef91a120d2428c8288935129644143f79679128633943c091fd2a3657ec1a6835722c60deca078f3b019e53c435181fb1e56488c0208c6722d654e49878cad1952330c9ae4df192664cdc3208df102ce545434292f70aaa24baa8ad5150aaa24baa51c0e30086528c8ad5515929a36bc6dd8e611fbe468483490a3266e252c6f8816723463e0c338951510de21c447288e320021d844975001a0ce2e74499864102ce4bdc89386830d022bcc633898b127224d4604894b230e40041c483691c9e3944072909325c2188c81e5093926a039483390931ca230244998af3173a1ffc3f189412706380449689430d72250c3418681126619048c3892f207a41ac24291610c3e3cacaeb92a50dba50aa800c935129624cc730947925c2188480092b128264314496804300ca456c0e692b6a8f3460c3ff94790749393e49c8935211e0dc40678179024e4704a0b809525f954564a595150ec224baa8ac9332bb2250499b86411be2059c4a5867125ee449c3418681129a36bc6dd8e611fbe468483490a32346319c4c58f8318124164882901b0c46545449a8933230e19045798671173a393c72880e5207b2abc49c9401275630cc4979123250a121481e9428aa2b460c4a68939126a4cdc4998e612c66471ca8a87811286012c14183a521e60dc40679416aa2b460c49a8e6111e2546c1d2951521e60dc440d80cf2302250a6f8cdf1125d56a6342894b11061904a2a95a923ba0df446c915c9d7f411489e540f929a252c32095d928aa441482c89412cf2406c4a19633281e471c8478ebf11e1503e79d940f2d825782afdd1830ffe0e74a3cd51b128137c67308933129615543b08935266e19049d6955f2cf2250c3c091fd06ae41143ff894112723c646f8947920ce21c444f8e81228624b483584852052448c95291610c3e1b74afd902aa8f324e4a959479290537c649c940116d624cc99b918727564d148c58ac524ca3f0c5ae8b75171e39844a585550ec224d432093ad2abe59e44a1878123fa0d5c61992f7224e1a14a4188711be1433e24290cf2825564e4a589331cc224d4b3c91e72b263e728e0c935019e47028b1d08f22c63ca26f8c94d1b5e36ec7308fdf234241a485187811f0630245f88b6b12664cdc8c3949117265234600922b24863f545fe90af24a63d4c4a587610aaa429c91e8f490c82319c8d192f71be25a6457986810d062e7479f8cb3229e5a546729241263a2fe48ea925f1eb64964928925d195e3d3c6648cc5236a596c6688ccf27524ddc36d91612406448aa41c94b0ec21904a959645225e460cb3c89430f024d5c822835711e2471cb194f838cc624cc99b8935127205c47c1905102ce24bc4a58641126a15543b093ad2906)) (q (ReplayFast.packedGroup 6 0x5a548578bf924a6497cb4c925919664c3c92094fd125a1214a3293591e1648443aa874d1b62250465d90690652536c7d493a919ca4074a3a5465a59a1e3c77a54fd926a463407194fc9e5f171c7ea4f5d92720f1c7ae4ef5925e121477a528b929a24dc44188711eea40ac9454f5d878a44c4b0e8f5d25f957ee49a89391cc205c4ac092149fab24d499b893b126624e47308f19212e059ca4981dd03c658dc8248937129a24bc32396292c5e4a1c80e8fd511065354afd892d01c63a047c893cd24f63cbca32839d1f9a46dc79195869fab24d473093371276059c49c9493209224cc78c909703ba078cb1b9629126e24bc323962f250e40749668c69186630245f88b6b230e5244a008b93291a30049159243267e429c91e924f27564d14562918b24ca3f0c5ae8b75171e3f545fe90af24a65a6465992411fbe4c2c4a680b503be37fc88693c71b3236ec6d890691f52542c7ad8e1529ca0e747e6834d06ba4ab4a0e8f291286419c737966511e2328465d88f3195a331cafd8cc31f6e3ec466f8f331f464c7465f8fd328ba32a2a85c9330c8e443449a8f191cc24ea480b85c92a1558a649789370c8e25348248167126a39843b0935924221d544a0832929b64404b2b894329ca40ac3c0901d235a4b8c968927b207e3e449fc90f70b32441a99bc933126a4cdc32096292466521ca78548f863a542a919d6292466252c4998939126a3c64886948f20a2176ca1e950b8652542aa1ecc3317e22dac4999337230e524449c94011726523460093ab268a48cc4a59629287a2b14497918b24ca3f0c5ae8b75171e3f545fe92492486523c2ed8b9d2d2a2fe492592531ea63984886893520a21904b178f3f1286503c85391d31e923c649e38db11b3236ec7ef839b073a0d348a88f29129a4c2c33986a31cde41a45798c6719423ea48a7969919624c74656924123aa33249a38fb724b24c3c6548cc519be59ac7728fa2a91f58a4a1e893512664cdc320962f0ce2523ab17c92f0eee1e043bf894322c2479c891548f98662fc45b58933266e461ca48893928022e4ca468c0127564d14919894b2c5250f4a478ac5125e462c9328fc316ba2dd45c78fd517fa49249218b9d2d2a2fe492592531ea658bc90186411eb6429c8e98f49221a24d478c93c71b6236646dd8e611fbe503c9668e151e7e53941ce8fcd069a250c6728e2b255a4544a0e8f292cd6419c4a6930b06ea250465d88f10ce61a1483482b1262a471c4798af325ee3ea489895fb016a0814059892d1f62571c02190b3216a3c94944925924a2390c7a88ccf2a69480e320892f1eb6262c901901d281e5664a33878127d958be320894b125e3d6c49a8f191cc24484a07920329ca0e6c1ce8fcd255a0d748a890671286253433986712c5e1a1497b821b294624b424295fb2532223c8df52039cc2059c4c592f7074a1a148a8894c9eb724d48c183e521ee426aa07d01d250d523ea1e92331296443449c8f192c5224cc730892f291e41442ed940f129624d473089412a1659ac7ad53a9a9ca4402a47c92f287a48cc4a5910d127224d478c962912664cdc3208e61291e0ebc7c192f702ce548c4a0940f86524404a6d940f29c93d6e8808943009641047369426aa1725048c18311270e402c1a69691231a250ca85892c9f0724e4b1b8685129a537c794900b080638e2a1ec555125d58a69199337126658a473fd3591296190473089351ede01940348063125a24bc24285552cc21d54b1f910712823d041948f25220256a680d83bf129a1a148155629ac524d64919894b12664cdc32089351272398478c910d2b522534a6f8f292016100ca4783af1c7244940f18e7f25ed38e649c92fb1c7244c2a47c94b1266398474092ef291e24b4194943c9cff270c49755a98ce256a44e1892eab5330cc5f890a716d624cc99b9187292224e4a008b93291a30048e98b9d239e2ff492492431e921a1478c9233129644349e3962926b236c43208d9927564d146dd8e611fbe4bdc339816715e656a4b59930b16ba41a45ba8fa9171e5a545fc924b24a63d4c4978ac523163c243ae87551cfe49948338941197630248a78f8306524c5492f931d29b64404b2b925923aa250c67294e520563d447ad901d25c64944968857d2a6a1e743cf903f27524fe49019106ac5324cc99b893926b248cc32090510bb658a4ad4894ca8eb356449792d128ea3c9c8b2c4cd2c7d56a64a595a912863c6488694df22a24592b14c6a12c514d669ac9306a2cb24d47308f292016509c7a3834d231a05448b29517074624b480e89412306122cac55629a66e1a1449985db20a248cc4a586411272398478c910d125e58a43ae87550e9a39fc4a083291bc2536cb2b94e5128640743c091f522c23c9c97193f90b2a441a73fc94b126a398478483af1cfe24e2ac5d21f2b164a8273fc1711cfe41c27c1ce6111d6236c3c08943009656a4a13902f0622595a919d2330ec224ba829d4bf1e72414a919c671266e48cc4998f832c66433c8a555fb925e121494c912309ba40aa867c5e30baa414449a864129e21a14a6a88831272398478c910d219e57ec45d906710e23dd484e8e8124f63cbca328171218a4e5ca6e8f472bfe43cc7478595270e1e3c820904721be250aafdc939126a1904a7890cf221a3c64828868529aa220c73085a30b3e) (ReplayFast.packedGroup 6 0x579e99b964d128624cc323893512723984acc94032246565c80e871909f241cc96695e7129a52fc7a188f1238e3bf47fb92c3237e0ef41df892d1e52011473c8fb89e8724cc3238f4324a9579e32395e727be519426b892d1c7a0114874547b83c658dca3d94ab12993b864e191c91dc258fa774d48510ce5662b02c94d2902581441c96c328f645ecabb5337926a24e473093371dd23dbc497964b21d624dc8ff96ad2d72252c3b086592bae5a84b30927312820cbc06a92e4ad7324d499b90eb126e24e4b5c80df075a44aab5cd337065624d449c8ee9125e3984b2590eb126e5ab48ff8065125a018c0348f6f2d721d743aa8f091bc225040ca83c7078a58248988f251e823a8c0ee9127035e54c432a926325ed3a8e49c8171125e587475196130caa3c12b5cd337065624d449c8ee9125e3984b2590eb126e5ab48ff8065125a3dbcb5c9609253219549b4867126a15ae606a8934a1d7592c774933721d6252cafcc935125e1d843258f6f1cc25ab4afc8f81280653c4942894124e613ac19792e520e6037ca8d839d1fc60e6a875d64b126a3ba44978065125a3dbc99b8e6106565ab487590c728060354b0450c7926a24bc3218065125a018c0348f6f1cc21d843aa8f091bc239fc0ca96092b46441cad4cf412b523c92875c9351cc24cdc7748f6f00ca24b4b258939125e5ab4875893b1fc24aac0f19637011e025c86350eb925e037c1d696091e12500a863c94d125e5ab41958f6f1272431c9ac875d0eaa3c246f096571282419c0c981952056582478286472a6239d4a0b89d5205e471c960904d21d5431e195892f1eae500a7f1ce791fc5592e0b193369c6f24dc4a583c71c6e4402a25c10f25713ba699b89391dd245c449b52b9926e3d747c44ee992724cdc77492b9289624baa2ad1c30502465aa25c94b126a3984b5687611bbe512cb4780d512864274a95894d28aa41f44a0544b9296192c338894b126a398449d91ff2566512cb2552b982c64cda774c92f126a24e499b8ddf1cc23ba449d86430aaa058c95c90c70eee1e043bf96b912854ae60b1893506564d643b087551e1237841d6901b2572537c8478f29069a0e8a95cc93b0c8624d44a686852056439495c50c7a66e3ba449d8163127239848638f6b1299431e2aa89351bbe19c4b479455128641f44a04f6b927615540b1893506561a148728671294a419c1d680d526a23dac9c8940f073952be338893a9dd34cdc77494af0f02250c49a816d0ce25a3aa57cee9266e05b449a89391bbe0cac73094af26b21d843ae87551e1237844a083ad075e406cabe820522d2431ca7083bf1e5244c4826840325f5431e3218935129a1a1481591ad24f63e6a8b4c935127205c47ae9168aafb190c49a8e61043655f40f1912720564ae68d6927b1f3552be32189351cc205b4b568ddf06564a1c70a901d06ae0e74847894d0d0a52bc95c94651e2624b281cc94d2806448c26e91612056472480d888320ce4ab29d4c67129f93ba649a89391cc24cdc0b696ad1bbe0cac7f091ff03c658dc4a68ee928ce1e143c0877f128641049d49119125a40e4863940326b23c243d59657075a5ada863c32b208249cc2439201218e250288cc93501ba44640e08f90a073253471f84cd20723874aba8f6cad734584b129123136a4824b5c53a98eee1dfc8b08781128624d41958e610c8e4d3c9ac91f32cae4f5c9fc963ea69f191c9a7912312821214ade4ee9a66e24d4730893902da47fc7f081e32c6e4ae4b56894d295e1d744a0961b125a377c78483ad1e160cac9ac96571dd244e49d494db01aa250c97491930b1250cc2c393512d821adc25493529dd324d493d8f9aa95f05b449a832b259a4a1c70a901d073a39e49009273280638fc49694af01ba0eb49c852b9929a5ab432392b920ce52bc784946512594ae6323894d126a0cac7b593590eaa595c81591ad24f63e6a7b5c647126a5ab41959465259a3854496878f208a03744788f9111e622f493d91391ed646b42ce85930b364ae48b08ee928054cde49c8e61266e24ec7ea893702ce47fa7eac933126a3f544978065125a12147b79337127624e473086471fb2252c3b08f2d28ae399c8ff94392355399e0b3893a9fb324d47ea892f1266191c99b8e611fb2419c78494f12092524a7ecc935266e24ec7ea892f1266019449684851ede191c78284f909d641cc49c8e611fb25ab495994f12c7e078cb1b8755284a253484088f11cce47d27ecd33702ce24ea9a4c9432b9f012c70d55f5a03a59944a095f5063e0d5cae74fd592663f544a5893512724cdc497865b127639849a4817102ce43449598fd92c95512e0f18fd9ac6e4a2a9a4c94b127624e449a8f7502ce592aa81c94b0fc6540ab4ed69d26923f62a1cc937125e252c0f19637129a50e4a84888328965354438902b258a4b8c8fc8599207e4fe47824fd5a66e24ec49989391cc23f5482891ff25564acc82481e32c6e25347e1878112863aac90891889d5724bc49b877f0eee458432391232c4a165496c92e31d56223c8394fc3a66e31a46198e6112723f5482891ff18122fc45b58933126e461ca4893ab268a24ec9558ac5125e462c9328fc316ba2dd45ca948d180248ac921933f0c8e429c91e924f1fbe4acc0f1930b129a41246cc8dbb1e5e2e74a008f19221a473c5c793c717fa))) (q (q (ReplayFast.packedGroup 6 0x4dac1d683af203623c477e8e9522d23a9cb1f5169927207748b44f319e6215544974f319e863984af95129928624cc89484831e613d0e49c8f4325c624cc99b894b0fee54242f293a5125d584614183a6a74b252c49986571cc224d4b56876129e2557aa84c94b1cc224ec8ff92b303c63c2c49b950912994b8e971892e9cc71e0447891c71e354b8e7a18933266e24d449c8e612d5a4b8c49b817123fe179432a930d1cc63dbc0328069275a24b43b084852c2a4e92731c939266e24cc73089351e864b8c49b91ff0bca19540b890711ffa398c1d79610a5c724d47a18e612d5a24cc32392e329fa4eb43b08e7ea9fb4cdc49992e30bca3d0c49a864712723984b5694fd090a123c496894129d652bc97b918d0d0a44348f3900b129a0ca44a183bd0e261e046f09286a9d724cca7e8485125a3a047a18e61126a24e449994fd090a24b4a75848f12824cdc97185e50c8e5034b5683ad0ce2463407191e7201641c4a048943062e1a14b5d8f771bc153f699b893325c63d0c32389391cc25ab4a7e9067213643149058ecf241a4dac9ac92c2a9fb24cc49c933725c617947a186471cc25ab4a7e94af25ee3c64886947f218a426c49a83af1cc2548c9ac87611f05548e99b8e612d5a5934b168942a9fb53f499b893325c617947a189350c8e24e473096ad2a462504a40817b02f24434801909b218a3b3c90692ef26b20accaf35003a006443449c8935290205c40bc927b25c624cc3238f431cc253f4a918941266e1794a0696ad0322502434291c91c2658fc496918d20160c5ca4d9332a81324d41d7910d25c624cc3238f431cc253f4a918941266e1794b56894d06524ccc6f083bd28124df2801c67125c5520697189330c8e3d0c73094fd126a24e4a918941266e1794a0696ad1f223ff48628e63075e3b3c90694811e8e3c640718f29125a384c4a683bd29c23784158962f20064852709d1c91c2553f699b893325c617947a189350c8e24e473096ad224e4bdc0f182050ce22534a7e9121125a121483592a32c0a450c83396c3293f527c9ca52e39e8624d449993370c8e503449c8e612d5a24ec95981e32c6e25349718f6f00ca4eb449693590eaa1214883963f09d61ddc8e491f521024dac42c8ec0a5c724ec49c8f431cc24acc0f1894d2c6e24d4b568933266e4b8c2ef94fd125a384c76e8edb0eee47d442c90809c2712143238e12a5c724d4971927b127624e47a18e612566078c4a6963723fe24cc99b8647281a5ab486b848523ce24b44a18e810e261e04b26906711e24b442878e82a1af4b8c49c933712763d0c73092b323fe5ab486b906721364314a3d50d79272078c4a68f43126a24cc99b8647281a3984b5691c928f658fc86290d729fa41d499550d783c625348e4927b2c6e24cc323947b2c7e15ac2b190d72916566443691832935522e499886729163c5476a52e3927624e47a18e612566078c4a6893512664cdc323940d2d5a3ff497190670bbe4724a7e892d090a384eb1f8e13099a47ccb1752e3926a24e47c890c5127639847a192b32d5a24cc99b947b090a038c4964f77891e2504242892d005e419c80d83d727ae3ddc4a187812c9a23c4968850f11ee4b8c2cc886ca8f724cc32394852902460ca3d8de11dd13d0e4999337127224d48288f43126e05c48328065125a24bc704894b0fee43d4b2190c52b953826499893520ca24bc032892d090a01a47b789391e8624dc0b890511cc2382432a85552bae585498693a5a2060f1c898961d274a4bf2704c16712754e964978937253258549ac875d274a42344a08e091e520c8c1d692eea0cb24e449a8f43126e05c449993371ffa419c832894b0fee24bcb21c94b0cb6590a832c93320ca3d7432a892e9c2344444784f5da0ca24d449c8f43126e05c47fe83af1f22398c862905112664cdc730893b125e077432d89bb1eba384440c881f263e04ec94a91672c32460c71b8f249c2324d449c8f43126e05c47fe83af1f22398c49d81dd257238447ae8e031cc2533c05a893320ca24bc32d9067266e556c4a0813b028a495ca02916725fa58646ee91111e4a024c4788e370f020c5c8f4894304aa3ca2aadd0c5126e414449c955b07324e8471b8e90a0cb419449a89391e8624dc0b88ffd075e3e447319051266e24bcb08c939126e05c449985552c224ae4986c1dd2619419649a89391e8624dc0b88ffd075e3e44731905112664cdc49d892f03ba584495c4f43926a3d0c032892d125e3dbc49984850c8e41942aa95d71cfe4eb2832c16712753d0e49789331e86252c32493370fee414449a87612abd3d0e497905112664cdc49a89391cc2191c7a1855502ce52bc97b96370d0a3c648869065090a479c496894301c63a044118f9120ce0ebca16506582ce24cca5789391e86191c828855525ee1a144a6910d126a3c64b1b93371cc251fc8628f91213605ec1d79065243a495447581cd10be4df47fb94bf25a1419649a83af20ce398499b942d92720e5478d9111039a23c4a16814ca8ff1a144a68933290251fca42920d1e8e187c3fd8f29128253849ac9122a6fb4df449c4f1b929a3c6c8328e38a5871fec4a08647126a419c9b58ffd1c6a0acc0bd8f252806448c7a08eeb22c13d0e0b3893aa66724d449c909b075e0eb48338f9102f205ec49993372c9a250caf384852665) (ReplayFast.packedGroup 6 0x419c80d89c30eaa1c4c3c088f10d2e431c8b48f9b24f646b42758e94a7f324d449c93371e8624ec9718ea70ec239844a593590eba250419992ef20ce58ac80d89c30e9a1d5406a90cb02c258dc0ee81e3205640bc8d6942524f63c9c7cd93f900ca441c90295a29d4f3d0c99b8ea71e624e648729067126a0354828950f26323da4a52892d2806598493990a1128253e44a5804b10e2514a872c93512723d0c99b939920a2543c79890671d4e4394730893b26324acc496963703c625347bd832b2072121c4da8941250a13e4763886b250d4e6679888e31e62419c75390e51e864cdc49a9319125a4e6406a8f69294a500ca7892732c1e252cb5d887125ee58eca298f57212a19c40258e6aac1f24d48338f692806035498c892d02c65822b5dd2e10c465494aa7545392861c4c3c090b9a29a1f129ccd0e51e864cdc49c893b273242e44a681e327f94e667a18ea7127624d47989067263224b419593989e633cc4a298f43126a4cdcb5d89430096583a798c67128a74cdc7a190e51d4e24d4a29964d128624e449d92e31cc20354865816103c625348e48f311ede53c4ad34f31809624d47a180d512723e6c0df835d02a93a9e7a18e6120921554adb55ad8d6a4532763c7770f021dfc83989431d8e5892872d0e510d24cda8a6c92f229a3becad650e5925e24d487290671e863a9c79891831cc2155483680d51ed2500c939816325c941b63b09560a1cb24bc7539337126a1554872894b24421d848368f6f25923ada836c939126a3d0c75390e51f3605ec06a952b266e41b44a0894b0ec2488489785551cc2416c97b96370c4654b4891928524e626d449695bd0086250c9408781044a3fda872d0e51d4e155449c8f431de64bdc342894d2c6e460c49a8e611e6a018c78d87612ac237841d6915e9e3724d475390e50aaa4bdc49c8f352cc2018c7b786852c6e4a1427c84eb20e625047a18ef3126a155499b8e611e364e7442f9468a73b25344788ff7238e4df278dd4bd2d76250a79ac9391e863bcc342894d2c6e460c49a8e611f3644340bd8f35127224d47a18f9b02f6529477986852c6e155499b8e612a5a3c6c3fa83d912823fdc3bb87810efe250cb129161273a56f27fbc94d11e2471c7fb94bf259954b642f88eb28d13c6e7308939126a3d0c3388f9b02f644346ef8ef32c6e4cdc78d8719243e5aecb0789429e37253449c89411e36100c2028f291e4a0ac4a7050e59d4e155479891831e864cdc49a89391cc24b8c8728f6f00ca598449689412a5a253433880d502c23d5c86c92e927e6575c04b93592ac25384aed552d8aaa47247ab963ea1cb3a9c798918321c9416e49a93371e864b8c75380d520b649cca9650e5927243940f18935266e3d0c9718e6101aa3bcc7cd8161221a05ec97292732a5a3cd66f0915fa6fa0efc8af552d8aaa448ca0196bb2a5a3cd4b1050e5926a4cdc7a192e3129a47248728f43126a03540b092e524e624e47cd927b129a1a1499b92e30aaa3984b1f949b207224b4b0d93a91282086c38c96689d4f460c7a19337126a24e4730893b1d4e252c3f387dd0fea250449787611e3e419c44f8871263224b4b0693999ed23d5ca01560d92764124b0694cf219240ac4a69399258a4d9aad6d62522c24e7278fc94b126a24e499b8f4312764b8c730952b0ec25554910894d2192078c8248fed128656f4a9689b5264213ac83988f1259a471c78f91b92b8e56b2753c93512724cdc7a1893b25c6460c7308ea71ede0194496892f2be6432c7ab81e32c7e4a644a6935926d64722753c93512724cdc7a1893b25c63cc48c18e611bbe24bc7538ee101aa45c4a528f9b21960584886804b20ce05ec93d963703c607040df92e52a22054c33c894d24e60d4494491c92c7e3ca4a33947d04ca526c7f992869dc33a9c7988943127224d47a1893b125e4cdc97191831cc20354a5295b72196058497290672cca078c939964d1282253477095889d4f3d0c73095f29e63460c7a193371cc224d43fb85a712963cc475394071ede01a403194f12c7e3c1449787552b523782a03cea71e623d0c49a93370fee252c3fd8941230624e46ef9407208a208ca87882510be250c08a811327d63b0c7c8867311d605ec83d9359250d501e49a89391e864cdc3fb894b1bbe3a9c79887fb1282169c730940725ee58dc3428671129a035477994a5221a419c73189432b7a012c83b8f2929c24d64a96d52d125d501e49a89391e864cdc3fb894b1bbe3a9c79887fb1282169c8c18e61125e501c4a195bd27d6582c10292c326b255846f0936b075a3b844a694e11e52100c9be560b925e3d0c8c189391cc2582c3aa8de120360584abe560b9e8624d499b87fb128224bca0389432b7a169c49c8e612585501e7a18935266e1fdc4a5859d23063984389878128d24d643aa95611bc24dac1d683af203645a44788697280e3a52753cf311e8624d499b87f71296169c8c18e6112764b8c7538f6f00d2018ca78963f125e4d646f08f4126d63c948e4960aa5c70584a874ea7927624e47a193370fee252c7538943126a1fec4a095bd125e3cc42d38e6125864d649b58ee1129a078c9fe52c38fee252c8c192c32a5b4a64acb84dd2d021ddca9688f09d4f3d0c49a93370fee252c497893b1e62169c2ce91831cc21c4c3c0964d25a24d643aa95611bc2)) (q (ReplayFast.packedGroup 6 0x578e0258e61126a536c70d95e29be7059c49d56819d4e198cb4090511266398449a893b25564acc8f0892f0c8e37cc822940d13aa5404496848522ca3b7476d94e32c6e57440a8910d1f2238346f85637819e03946f854e3873e545ca714df39266398449a968120a24aac497864720923a9c6f9892d1d02594cb17875d281625026f9c9331276398449a968120a24aac497864725663a9c24291651be658dc76e8edb0eee033c33395691cc25a0482892ab209224bc3bb886b1e124a1aab4c93b1cc224d4955892f20923c249ef9287129a4074afa9568ad033a9c33189331d4e398449a893b2d0240e495592b3209247844978647254a4114a0690352a1a5404ae8814b2c5a05444968f912a26443480289431c1a53a47ff91650f0240744658eff25a15436416950ca06b24bc49a89330c8e503482291e12092398486289d5202e54047e683a3019e0394496901d1eda423c24291652b32253481a93592cad4a96499893b126a398481c92ab125e191c95990491d4e4a946f9892d1d02594cb17875d281625026f9c92f0c8e47840599049126a3a9c730848522ca3d043bb96530cce44dc84d8df3034e3dbc034809729e23cb4792815326b2580ca1852a5926624ec49a8e6120724aac49786472566478475390c521ee033c07280e3125a1214b1b92a52c9e459476e8edb0eee3c74a3595771e0e0ef4ada9030a2cb24bc24286472092459426e963ea2cb24bc323848522c95436499892f0c8e02cc05a8943208a24d4730882510562074818950d1f3a43142b48563228a49bc877892d075a250404d8099044248ec1418f912c823e3c9798e0f1bc64dba81cc1671275527ea4f8932ac6f038c4969653032a1ddc3bf916522415a0649a893b12663a9c730892f0c8e5a048ff92ab25665ab40e49637038a078c81c9045281a58a44ea8150ac5341144a689351cc25ab449990c513aa46340a79691019e24b47b0809712861214b14929d274540e64a68935126640e47c8913700ca419c709892ca07325344998647126a398487b80e3230624b47ab90391c264d649b5568182ce24ea8b2d04922ca5a02753cea7266e3d0c4a58659125d3d0e7a1950f266e3a9cb2f8935127224dc0b8832b260a41c4895892f075a19543389226a60b035449a565fa66e3a9c321892eaa1f058c7a153379d4e3d0c49c8e61127624bc99b894b0c9624dc0b691fea66f24e47a1893b1cc24cdc49b816d23fd4cde7538939125e191c99b8f4312763984195950f2cbe5ab495592b325ca49cc982921d20da426c88ccf6f28054c160f1894d0eba59948a09497260a500c4a19467125a3dbc88c521d926a0eb4833893b12723984753965f2566078c4a692ab125e191c7a1933725c60caca8792e525d249ccb1b96ad13822504b03921d1ede064c047929726b23784b2b8e75205e471c80592c0a43b24e47308ea7256624d47c881bf24f63d0c6ef892d1276078c4a6933725c64724497864725ca49ccb1b92e923fe5ab44e0921d26b21d543a68de12cae3c9c73a92db1e5250cc1a68f792a2205542ba89431ec21adca0d521d929a500c71f84cd09ba405442d9080acbf3d0c0b6893aaa1f3d0c06a8934a60b1d7438c8487202a38fca014ea79e864cdc49a89391d4e24dc0b893051046543c41292e31286414449d804b01aa597c90e907720ce049c497855511d64c34a83894b2c8a1d8442f9468aa0f0eb4a835305925e3a9c49b8f43126a24e498296cb12961d84b308f6f2bae512c06a965f279a5a22a25c93512723d0c7538937260a5b2cb30855512961d847b7928500d205c4986944b2b9644bcb1e91031c4646a490a877f1c21512e49a80d51e8559868b88938ad974c1449a8f4312723a9c49b8171266e5b2c7b7806900c659844a0833328963c4c2f285e101aa42c4b2f4f139ede24d403480632cc22504a258555127224dc789892d261a4dec8959609075a575cac0537b81aa24d2a25c555126a24e449b817120a24c34a25912b075a56043b083d926f63e24b5a93bcab030ccc49a8937127205c473095812bf644c479284092782541ab65c93722e224e2982c9351e863a9c49b893902e2398449d94cf23fe0774982894b0ec25b2c7b78069011e4c8487e91112212572c89788f122061dfc8d4510992961d8449c8935126e0774b658f6f264201a40b88195021e4424846912f10e246a2b65c94b126a24dc0b8958d1eea043cb6553059cc224d449c893723fe24eca67904903ba3c4c496817106564c147b78069011e5874a25912b075a44b4846961524e61214843544b926e24e40b880df28954c1649b893912760774730893523fe05c4982958d075a0ebca254ea7925e3d0c99b89351272398475393590ec21d744e1894b12820cccb1592ef075a4fe486390451046543c41292e31286414497b804b01aa1a14b3794c2a18f4fe449a8ea70ec2252c7308f4326b21d744a0833325de0eb4833962b0e9a4cdc86390510bca1784b0d892d01aa4d8c73a90e70096250c389878122b223c478091bf22d9431e9fc8ea70ec2252c49a8e611e864d643ae894106664bbc1d783ad2c56270c49c90c725ee58dc342894d29c20efc9be900b080a52da863c9351e864fe43388161218e5a3c4a150c79e86398449a93371d4e4d643b0894b0eba2504b15833325de0eb41d793f902c2) (q (ReplayFast.packedGroup 6 0x5a0449a893b28d652947b79319125a035489b81611d4e3da4b298df31e1624bc824864b2bf2500c8aa8dfb28a549ae3338ea6a8d724d4b40893b02c23a9c833946b0f02250c333968eaca71dfc438946a9ed35a04730894b1ed224dc865832b2ca645bc0d292acaca75a04b2990451276252c49a92e320f23da449b8e61219607ac93591e102c237cc75383ad0cce5a3c9c689431eda1e048bd95e2aca73984753968112763da449b90cb2ca61e044a1893502c2199cb475653929624d4b29916f034a0cac9564f69929624ec6f9892f126a5a047538e611ed24114971816120f24acc19591e113aa5a3c8c880d512864134ae887811052206c8868f912a264e44af19031034e55fa7b4c94b127624bc49a96811d4e398406a90cb02c247847b493590eba477c4a083ad2ca658aca33878123e6406c0d989430bf647bc89c953123260d447904f69ad0224ec0b0893501aa252c6f9892f20923da498c94a5125a3dbcb0494029ed3252cb40832b126a252cb408df3209224ec4978f690f02250c3bb877f22c24d3c025878528ce398486591e11de6058406a80b31d4e4b9497492730362385ca018f6f1eea3e44a899289038a37e4a978f97031a4224998820103fe39340458de50cce054a726ce612d02432c7538935127603547b78f91038a058497483ad20ce012c779892f1c9a391c33395db1bb60ef473892bc9ed324ec6f9892f209224d4b408ea728d6594c7b4931906563fb6a018f5712593dd649a80cd1f22382c9744df3ad023984adb56819d4e198cb40894b126637cc32d892e9be724ccb40894b1be61fdc49a8ea71eea41247858fed29e224bc9709105128621c48f391232b2e566477b871f0e1e41cc79394fb259a232c3c8894d2086557cac989370c524a9caa75593927639840f592b2aa9f24d4497893323ce448c025894b0fee441483392e129e2553c31495930c3a13cc95085d712a24adc0a985c3039e4bd2aafd0512abd3dd673092ab02ce24ea6f9c93b2d02252c4998e61126a37cc8248f0b125e196c7ba893728ca1e044a1816723ce4acc891959724d6413aa32c93b1eea24dc4999681129637cc497865b1e1641247538e61250e40740b392b303d62534a32892d1d02419c9e68fcd28d53dd66f99049126a5a044a58f0b126624bc32d962f1ee9573e73095cf12693dd6b40894b127637cc7859049250e24d4499892f0cb64eb47538e6102ce4acc7ba96451f6a51aa7bad1e102ce407449789351cc23dd484e81a71c0e039494595f5211e250c1ae839e9be724ec7308167255559d6b3a894cad033a9c3319681126e24cc730893b1be65614ab892b32bde24d4a94892f208a54044968485271a07ac4a690491cc23c249ba89432d22012c70d90cd2b32519c32d96591d124ab270dc8651c354dd682490450f02208cb3293751c2957be3338ea6a09f413c839557182ce24eaac2cdf311d624ecb4089371cc224d4ac292b303d625348f095711be654a4833892f20924114af7938d29e6578c7f8894110ca0ca485455e3925e412473089352bc625043ae966526924a1aaf1c3291bc23852a79c935075a411473083d522f63db442983a2a71b24d49c680cf2ba156160b3893aa15337848664df3925e24ecb408937126639846f9865b137642a4ac29571256653cc9555659809624d49c583c5034a44dc07296592bc63ca2a79d4f30f02250c0259467126a4e2c7538e611e120d74333962d2d220394b2c92ad2a4e3a244a087191c3559660f5894d20360f1c1e281a52cb23ca47fe91eb0f42095c743808f25fd53ce753946b0cce07ac8f089351cc25ab4740892d1e124a1ca7995772a4e4e3c4a089432282573aa79d01d126a4e2c73083c5034a45ec7fe913710b6025c07294f32d0d56160b3893aa15324cc6f9865b1b6226ec49a893b18d25a0449b8c0b16d63a9c6dd8e611fbe2fc48539653075a0ebc3c2877f1eca42a457993452d663f1cac291ff2ae24acc9558c3123c237fc0f5944d247a4c2c5ce8ac5249e41a491a926518023efc9158b7524862e547ca933f239e5a545fe8bf9215e497c92992592d324c3c6599241129a513c05a8d59126a5a0449b8e612d5a3a9cb2987811286012c673877f0eee1e14a3383af075a419cb13835d218a033c07181950322053c49692892a5e39f4b1b894119721d74a398d990e32529c80a8fff1c7e40fc97a8eb1252d51ce6598caf1992330c66f93c71f6e51cc7d494351e724dfab1bc94306ba053c6f2893706520a0cb1b9291074e3ca47258e711dda4dba73ec94d289e3564673894320360f148bd902f28e63ca46cc8f471cfa217442b927eab0b059c49d4f9596d624cc5c78fc91f2a56148a75473a78e3ca4a398fa89be724ecb408937126639846f9957125665ab48a38e81125a1214a0687771e0a413c83991bf2b2e3cb49ac87ab2426406cb2c4f059e0a5afc891540d92665a0449b8e81125a07ac4a68e612d5a3c24a3251479276398449a9681126e37ccab892b325565ab40f591e112663a9cb29944d0f02250c8f39147281958de4a18e7d2bc70d440a75147aaca21ac42e9146aacb0d7449a8e612aca538c1c395e2a81b24d449d8e612d0224dc6f9957125664aacb5689331d4e594c3c0894323ce07aca2691e1009624d4b1390c521ee405caf1886710ae451eacc87ab228d) (ReplayFast.packedGroup 6 0x546cacc90151286519c3c196ab090a23f4479892d01c6010c7c88155251249ec0b892292b7e4bd2b52c92f126a3a9c1d495e512665a94754cea706b65794499892f0ec2196c49a8ea71fca3aa42d190512bbe412473093f72b313aa6af28933125e1d8432d89351d4e3f941d490671d52380caef904921fa25043fb93cd218658bca8d4ea9abbe4124af28933125e196c83389351d4e0ea489783b312764bdc75491272c69380e49b894d125e24d4af289330cb61d84aef9049275a3a9c1d4906721fa25047f287f7225e4f341da83b31cc207ac701905f237a423c20983a528f240741419015128652fc3be8f3920a9577eaef935f1d4d577e49789351d4e579449987610cb63f943fb93cd1cc21554aef963920a2168c2cf85db0bc617541ad967926ae54044a1877d223958e649a8ea7125e1d84aef9639126e5794499865b1fca554c2aa8e610cc624e4adc930d02e2105c8cd51a3aa9624b28cdcea706b624bc49a95e51266196c3b093ad1cc2466c89091a323fa04f487155df925e24d4af289330cb61d842aa8ea71fca3984aef90510b460d6c9fb9598abbf554c49789352bca24cc7538e610aaa0ea483390fd1282196c8978761279a3f941d995df25ee5aa48939634abbf0d6c3fb90c302ce407414195df2a0a40544a191570eea3bd4496546386b61fdc32d90c302ce518c80e892d090a5662aa9c92f0aaa24d475383a92bca24cc83390fd12821d8432d8fe50fee41649e68e6128ce107ca8d92cd2aa64144a7a88fd21864bdaa7ad467125e1d84af289330cb624d47538fe50aaa1fdc1d4906721fa2504a8d93cd21863984a33892f0ec25794499865b126a3a9c7f28555083e554c82882d51286105483383a9225e0ed497b89dd2ba94a6e49a909b253653d2af2ce612bca3da449c90c923e2514c0b68fc5256657cc0e195f91ff957ce49795e50ec2192c75390c923e24c6449695f328a63f14afe932109d639847b493ef129a37cc4a18f8b2c8d37ce16a835908453f163388fc4a7df05b449a8ea7263224b449c8e6107f2078c9f78df306b20d4cabd834912862504a92951b22c638140bc9136a8a724d486491f11ed224e473094532d4205b495981c301aa44dab50c6711f89514eaf9892f0ec23a9c87c8fc521924c6449695e51cc2108c412835928a557ce4978e610aaa57ca7e2c9351d4e43248f89319125a24bcaf2864b0ec239847e280d502c2426c4a196ad1ede5a848aa95d127aa5494a0189412b5a3d5ca988f611cd547c68f88671127547c6497893b0aaa43247b489392bca192c3b089351d4e398406a816306b647c48c890fb029624b47b0921b236a108c0e69136a8a7250c32587611f16514a864cf69127224bcaf2864b126a3a9c730906707520ecc897952b129a0fe486481e327de46f47fa808f1bbd57564a68e61126a449caea95c7297e4e8a864ce611d4e24d449787612bca192c7f2906707523da449c952b129a43241d9912f224a19c449d5125929a24e406a963502c60d6c89281e3201a4bdc434953c9d7b250ca9295ad0f8a26e48a684dd24d94326824855521913da63338ea71cc2058c1ad8f690cc63af4adb521b92861554a928713243656b27b4c163126a3a9c1ad9501125a24bcaf2864b1ed2250c3b08e6120ce0ea49e68fe5244222249b690492bae409480e9525250d575eaeb8942a6db24bcaf2864b0ec224d47538fe5279a0ecc06a8e612bfa15549b695fd0aaa192c3b08fe50752419c0b1835b2a0224b47b489432b92218caaa55258eea1df48b09524abaf4124389864b0ec2575c7ab9598abaf4124389864b0ec224ec75485d90bd62184aeb89b5250a13acb5587c527c645327b4cfc51ed1555632590670ec20354aaa871325064b2426684dd2d5642e2941c67b0e26192c3b092f70bb217acaeb9273250556b63e295ad24e1575e32587612bae565c89184dd2d563be43e2557b890e55ecb345321a24626d49904f699276155433d866125ee41448f855e59cc224dcaf2893b1ed224e40b691fe9ed324d406a8f68a17b10643c08e149ed33a9c7b495e51276426cafe80970cce42f27e2c16123e13da67b484171d4d43f63ff96429ed3579449d8935126e3a9c7308f691272533c8ff817103ba43f47e2808f01023e447fe810f076a4c447924f69925e1d847b495e51276199c0b689351d4e47c44a193d5259d3da6af28e612be556761b1959cabcb24bc3b08ea7126a155432c95e51ed224e406a89372b1a44ac6f78f6f279a4c34b4492989ed324d406a95e5125e19642aa8935126e1d847b4909b226e3dbca788f8102e64a644a092730cc248e483091ca9ed3579420b8ea69be746d4211536da04a48e480e936d0b4e4f6aaf2c93501aa24bc32c8555126a24dc3b08ea70cc624e4ac6817122563dbc034906707524f3494c9689261a5792b1cd067075258e28dad467203225041978e149e0b40642115681a03a433283ed07d12853a9e75386632d01549649795251e093af649a80d51d7a52927a7cf4f23695a06b408e61126a24ec6f990491ed23c2ca35904525c6058493591912d1e03544a195d10f025994a528f91250e38544a08e591c1a57da935c9d528d737cc49d8f691e1624bc82489352d02398406a8161256651aca529137012e5a84935814b2ca624dc0d092e91cae0c54ab55653a4d6))))) (q (q (q (ReplayFast.packedGroup 6 0x57944a5910d126a3a9c1d4908b1ffa426c87c8e6125de4d64956901b1c6a3f94a3382cf05a6503c79290c32a3a05ec49d929b1eda437449c4e659286399472f959d1c92443a87ccfe5126a3a9caf2894b07523984977935921f238d495691271bf201a403194f1125e3c943238937078a4e2caf58f2901ca566489b55eb869e57aaaccd5e5129624d475383a91cc24ab48938df9125e3f94977935929e2191c49b8655034a425a6fcc9351d4e57944a583a91d0224b47f28e6125de4d6487c92ad224e3ff46fc90510bca4acc49d81a5126e24bc32384852b321c4c42c8943201e56426fcc9351d4e57944a583a9213644348458ffd1d0224b47f28e6125de4d6487c8e35255a449c4978df90c8e195449b8175078a069479492b3069e050c21183fd1d0a59347928e29221d37e649784851fca4d6475390f9126a57944a583a91cc243dcaa087fb12820accacc87131286012c1b39289084637e48484ea9abca252c19591271fca24d475395e512960ea47309561255a3aa4a78892f0c8e195449b8e6122de06948654ea9926a3a9caf2894b07525292893c92f126a3a9caf2894b075224cc98c892d1fca3984784832b255a4aee499832b126a529406a8163226e3dbc0c7960925d2500c95d4f05929638d41e3918323da24da7f2ce611fca3c144974fe5925e15540b3893aabcb24d47538e612bca24cc49787610cb63f9489390511d523c149d693e9129a46ac2ed893b23fe24dc7fe92b3110649ec8f081c3272e44e46f984eb09f2165c2ca89432d5653ec45d51aba7d2253449a8e611d4e24bc893905123563c143b095e512660d6ca80892d090a470449d92ab2aca515c4a18e3f27454706753835b1cc224d4af2893323563aa48939051125e1d8432d8f05275a3f948e0948f0bca0e6c80e9501125a12149ed53e99cc224bc89390511e0a3aa4af2893327d2176c809893aa3573f94af28933125e196c3b0893523564eb4a819679218a426aa81d1ab1d52449c82895e5126624bc32d87611d4e39842ed91ff126e540ca958f7b0b464fdc94c959706b23bac9f08942aa075794499892f0ec2398449a912720a23aa42ed91ff126e540c753893b0ba617742ef865b23564eb47f2894d07f2078c6f989432746414c8228353069246e4970905923061fbc3ff85a312824a64acb91232b323bac27984ef203a3b4c7a28951073a458c77e8efb20460df479d92c7205146e680d91b9237a1e4c8fd8ef51259414e0f183f927ee108c970910510e20b4c82991b8acf324bc49a95e51266196c3b091ab275a3aa489390511fca3a9c730835b2a0224b424293e9129a59e44a18781216e47f4a8d8f7d126e426c8ff80e50bca5a1ab3cd1ab27d259e44a653e9926a3a9c893905106b65404496892f2bca24cc32d8761275a3aa47f28e6107f237cc211894327d2576485b51ab9d52449c82895e5126624bc32d87611cc241242aa91ab1276533ca1c4ea9926a57944998ea9218a24bc3b08fe50cb64ebc9d6909aa75f3984893892f20a25ab2754c9391d524ebcb54866712715aa649789352bca24cc32d87611cc23a9c89390511e0a4eb41ad9501125a5a2c24296a9221a55944a18781216e546cb4355659d4e5794499892f0ec2196c893893520a20d6ca80892d090a398478296a9275a573cab2912121993c16824855525554ebe7548939275e24d47308ea72bca24cc49791271e0a414432d876106b6540449684852d1659e44a190b7242e1e04a8d90c3063e5a1eb438f61253a4e8a90bd1272bca24cc497865b0ec25aa2b3cd5e5126624bc49a8ea7224e41441ad9501125a121432d87611cc259e40259217220a239c07296812d525a1a782d0512d593aa64a68ea91fca24d4753892f2bca24cc32d87611cc2449c82896ad275a426c1ad929b1d0224b424296a92cc637d41fb8f0512815aa643595989d533a9c1ad8939129a3aa48938fe52bca24bc3b08ea72d52171c83153f7a0a2168c9fb9598a0c724d4499865b275a4144a80892d090a418c49b91232bda460ca315063a0a2398449a909b2b2653dc83185e529c55aa689390511cc25ab44974ea98cc624ea893cea706b6579449991270fee460c49a8fe5125e196c3b08ea9275a5aa497b91c5126e5794499892f0cb61d84730893502ce58bc70a51279fca24bcaf289330cb6449ca998e8112594bde89386671271449eb54892f126a5794499865b0ec23aa49d68fe51d4e449c8c19462a38b471449a56a9925e24d4af289330cb61d8475493ad2d523f9449d92f722763ff2754c92f0aaa41249af8ea6ad5324bcaf289330ec25aa4754894d1fca3a9c73095c72baa0fe42119467295e059c8fe55d59272199c75455c79fca57944978ea91266196ca998e8112595aa67539049125e15549af4ea99fca5794499892f0cb61d8449a8ea71d524eb4b5491272306518a893c93521ee426ab54c94d1d523f94af28933125e196c3b089351d4e398449d92f72d52449c49c83f911d237cc21195c712860b3c1698f252baa0efc8974ea9925e1554753904926bd3f96753835b125e1d84af289330cb624d47538fe51d52168c82895df209239849fb95989d533a9c1ad892f126a3a9c1d490671d5254ac49b95e51266196cae087612bbe41249d690fd12823f943f787f720b23c449e696a52186059ca31901d0506) (ReplayFast.packedGroup 6 0x398448e8925129624ec195816d255624bc82493fd2632558495692bb12594ff649a8fe5124a24ec48e894b126624840b693fd03c624e473092ab0656550c72e91a124d239540668f7525d2025c33395daa4d3252c499832b211e0e744a5893301aa0d349348f29048e537a8d0cfe5124a24ec49993fd03c624e433391a0a65f252ca6f83bd265e4af28d0d1a11fca2494730891d129624d449d8933124205b4955904913d224bc4a0832b2a8639743ae9595126e4824a018f6f1eea55cc4a195570e22423c1ce8ce519720ebc5b6918b158a4c6c9fe81e31272532c7e38c6918622fc48538c09247a493c05a81f11ab23f7c6dd890f1b6259d48228b9d01aa487c1a6923525d2456c79494371802537c73b8b5d245632845ba924326262e5499f91cf19622ff466390af1f6e494cb4c8cad1986337c7b8932f1a963d646ae8faf0cd23f3c9448cd91bca333c70c9196a65f0b7416f82b7283e4cbc15d51a19fca2494730891d129624d449d8933124205b4955904913d224bc4a0832b2a8639743ae9595126e4824a018f6f1eea55cc4a1955719ca32e45b6918b158a4c6c9fe81e31272532c7e38c6918622fc460480b503e235646d88dbb1fbe243c8d090692cea026c049809f15ae2bcc9328fbf16ea2e54a468c012456490c99f8667214e48f4927931516da24cc5ce80d5069a473c974915b1e5250dc5fe8e77229e42bc6508fc924a632c4b4a9699198e2fe46568fb724be330c92c8cdf261e32a465f94d72cb6352c66782df1bce465a891c92f2246500c27c91bf09ba4ddc85f8fe6aa873f94492893b121e2534730954320a24acc0f189390cce41e449a8fe5124a24ec48e894b125e243c4a69593126e191c4909099065225042478e612422460ca80962d125a4314a7b96632542420c7a3901d297240c2aa1cfe5123a252c84c832912820cac8c19079126a249449d890f129a3984aa192b32b2624bc0f19211126e123c49c9485218a199cb16d5012c5a24b49c78942aa87059c49d50999fca2474492890f129a24847309099255a550c7f2892502ce24ea84ccfe5124a24ec49a891d12960eb484c890f129a398490092b303c6199c49c52019fca24940b3893aaa874acc21683a2a4ef49dc7c85099a0f224d47f2891d1296249449d8921121e2534730909902ce524c0f583a3209224dc497908f29ee10b43238de102a253c4aa15079926a3f9448e894b124a24ec490890f129a398449990792b2a4ff4195816d06e20da449b842d2556489490091012b624124939935922324e42a07d359281d3f967f289351d4e57944a583a91cc2449c87c8e81211641442ed92b3125e0ca47848941091e37cca998ea9127154ce8ff81c3126e44647fe4ea98cce3a02845cea706b6449c49a908b125e43e48c18e811d52019449695330caa24ec75395e512960ea48a28485252a47b449b806920323984211965d127205c489581dd07fe396c9d092b8acbb199c740508ba03243e449a8ea72bca252c1d48e6121165974a33943f12715976188965ca87f199c740546788460ffc9c350199d4e57944a590f91fca0ca44a090190eba24ba740d127126a3a9caf2894b07523a044969467125e121403180691ede43e47f28e61287e4e2c73494d12bd624e479291e5221a0f1c794893706465a7ca01538b9cc23a9caf2893512960ea47f2912721f23a044969467125e50fc8c1835b084612147b79527242625049ac8f81271e500c32a8943126e24ec025938b221e573cad754d1a0363a9caf2893512960ea47f291271d0224b4a33806900c624bc2428f6f2bd63c941e383bf126e53443aa9402abd7398475395e5126a252c1d48fe5224e43e4740892d28ce24bca1f84851ede3d04af593872716401aa1fc94b1e1250faa33c9351d4e57944a583a91d0224b487c8e612116519c4978e85270e44361a783ff08453a164a58f09287d519ea339051126a3a9caf2894b0752422c740892d21f2460c7308e85221a4d644cc892f271e250c1b3919508463a1c9c3510d92723a14a339051126a3a9caf2894b0752426c862910d21163ff4740892d21f2449c7f28e612426406c7348f29069e57ac21183f71d0e2534b48814f12863d8449784852d1657a449b94d10c8e52ec3aa929cad17449c49a8ea72bca252c1d48e81125a1214730910d211643e49098e691e520d3c21183f72d16406c84d90c51e7a4a3ca6886b91f56506c34c8f1c9d0b57944a589351d4e0ea4740892d21f239844978f09287f0b544a1918306524e3aaf4c1752bd1519e49a8ea72bca252c1d4909b218a422c740892d21f2460c75491271cc2519c49790f723da195449b893b1f564d644cc8941271e0d6c4a184230096443ca1f95cf8e32573a887d10f1d0a4e1a7d5c9351d4e57944a583a91ffa398490981a5212d519e49a8ea72bca252c1d4909b218a3ff4740892d21f2460c75491271fca3984a3382d5059e0b4c4a1892f21ee47b432a8937127605d47d58f25250e3c149ac92129be737cc83e50f9a1f224d475395e512960ea473092ef26b238d495691271fca0d6c861806900c653c4792892f0c8e0b3caf58655126e108c49d909726be0f149c58167034a025c79490bd1cca44da861d0f91d4e0d6c49a95e512960ea473092ef26b24ab47f2909b21164434861842327725474477940ea187)) (q (ReplayFast.packedGroup 6 0x3de68058f79201a44fc0a78933218a24b47b084851d654d364989497128225142a58ed923b625344878677126a271c7ac893927ba5934943951b128621ac43390e106ba24b41d3934d1cda3de29b9c94b26e645ec4a58329128a152ca938de120ce4a1c432943aa6e725142a5885310b650ec94390671e1158461949610ac93592449d4fbf9f7e4dcc9a35325a64a4c0ab00c9450a961d84b264ed9a0a2059c49d51db9eb224e4828893b03c64ffa7b3c92f256a3d9c3a695aaa56b4ad4497534d926612149a691daa97b52f44a15189a3123b6293dc935226e49ec0df96012822054a7acc6690cca3d629eec6790cea3d62939d27327ba24caae2d2732306169c972543b938e23c2793cf2728765712a0ccad928322b5ab38ccb11952331cb385323a64602ea828d0510ce624c29fdc939186650049fd50e181c6011c87055ab899656aa98dd31b2d663f1c5c991cf17fa42bc929969916ba2dd45c7969517f2497c92c930f195e3a2c600922b24864cfc85391d3249e32cc92094d31f6e5264a2c95b326b5394e18e8e53270d3d667f28930a82f3d842559416a8a3138ca285447a88e24e2a69ccb329a5571635d926c9ee33a2c918923d249e30049159243267e4c549a296b31ebe2e4c8e78bfd215e494cb4c8cb3198e3edc5ae8ce512862b144978cad1986337c7b895c51eb232fc6ae8ca91f5e4c3c7e7925919b2497c9bb8bf91d3a5a549328b8f229e2dda828c66f1fc947de0749112a4eb0d7470a4fe386520d6ca058e149cbf0e6c1ce8e5f1fc54f7e9428eb127bd48de19489411fca123c89a9237063a0c44805927523ee414480b5347a4be4d1c60591d5230e5af2b3dd67b20b1599e8bd9100a79f4f3c0a54e6b9cd64b92a9bd04926b25932a7fc04b29fe54dcb3351a582960d5ca0b4f8581b2032c96a56079266035cb0356678096054cb33814aa06f40dc49b4e6b9cd63e12a4fd0c50ade4b927f2cfe51289476e499864723b6527a735c1111cd540ce1de8e6d26160e8c834835b1b75394e72990329f9724bc27584cd220d3f7e4868f7ca6174c2c7ef5033869a403281dc86f20755096a1290329fbf3f7c7e591a49ebf2d747af4fe59fca0d6caa14fe59fca398448e894b2cea4ff4784892ea7fb59d449a8fe5124a3984487891d129a4ff4aa195952b264aac49b9049125e191ca78909b1ffa397c703834d2ade252aacac98b2a8559d649a8fe5124a24ec7308fdf1b762484487891d1b6259d44a58c69129a56545b593fd17e2429c1d78f812b264acc6ac8937181247840f1892f158a461c49c8c312316524491e931b249e532c5ae8b75172a5234600922b24864cfc72e87b324221d543a68d4d128232ec7b28329262a49946f0901b085a47bc8208f27128633943339377173a19a48e78af317fa3b8a72ecfe5124a24ec487894d1cc23e0495981e31272199c49a93fd1fca2494487894d1f02564c49b893b123a252c49786471cc24aac82494f1016a4acc1d795431cba24844f4959506ba0d34ab1892d231a038c0218f912ad63834a6f837106220e7480e92d3265e091c940532f929625341de831106e2537c0f78937265e4ca4086828b0572507c15b8de9047e499c2c1810aaac73f944928c691276243c4a68935123a252c7308f812566078c618959318122fc4aca8b6b27fa24dc8c3949112722b14497918b2636532c5ae8b75172a5234600922b24864cfc853923d249e2e748e78bfd215e494cb4c8cb32482550c490835d19ca250c32392ab209235641d78fdf1b7636c4b3a91652ac61214891926115e63c0a7c0c98b2a8556567f29595121e2532acad54306b624d47f293fd1cc22474492894b12760cac0b69595255624dc824892f0c8e3e04ab094f129493e069fe89351fca249449d891d129605b44979595126e191c73092ab20920cac1d78f8100ca018ca78892d1bc245941df946e9f03550c1a68f811fca24744a58935075e550c72e8925127624847f081e3186224e40b6892f1cc24aac05a9595181224dc0f781f106564ff470591652a823d049ac8de129c20efc91292771e51382e4a5832b1cc224d449680dd00563e440918e0b28aa470c794803b29be4a061219280aa8324d47f2892512762474490816d158a24bc8c5931b29964ff48c38b5d1ebe31a45f890a7247a493c3238e61255602d48248d591fbe36ec4878db12cea12148b29541229a565c76d926115e632ecb399265229e199c5bb8b9d2d1e2e5491a91cf128633946008bfd26ee48ac857924324a64cfcb4c93151966567c98b8cc7261e337492c8f7124be3d645fc8d5d2d2a3ebc5c78fcf170e2e1466c8131198645ac6564f819fca24744a58935124a24ec490816d2b2a24dc7f081e3127239841958941229a24b406e8f810cce4d427c0c9351fca249449d891d129624840b6892f1cc24aac824894124224ff4aca89370c8e3e047f081e31272453449680dd1f220ebcaa18e5d016a27a44878667126a03744a0892f03c605b4730968f231a010c4a18e0d2ad6555c84791c329be4cbc8e3932905720adc7118e251f3e3e5c8448410a653471c0f19329264e3e7c71390aaa29b3f94492893b1cc224d40b692ab2422412449793fd091e500c32389e92a86411426e86672d1e250c388914d2aad4ff67f293fd121e25329fed3fd06b6550a9fec9331fca) (ReplayFast.packedGroup 6 0x53bc4a095272b3637d2a77d051127624c48ed94972a5619dc49a894b0896251476c8fbd1eb224e48ff893725664f748c8954501c624b4499894d121e271ca77848b0f1e3d9a8f6c945129a243c8f6917b2a4e484c4a0920f2c4547b642b885d23da24baa95d49711da23a446e8ed9128a476c4a6890f126219dc49a89c71eb224e49ee9051127654ac22583a923fe3ef495991e5126e47e48bf88830f3e0d6c8c889330c9248fc4a09545218a038c072892d1eda551c6fa913d2c2221744a1903b22515516aa281bf231d46461ad893501aa46440df9544aa57525c4748ed9128a476c4a6890f1eb224e4828893b089a47fc49b952b125d525e49794971db2476c4a68945126219dc49a8f591272414449d854b1efa113c84b91ff23c224dc833901f1e124d643aa874d0eba0eb44a0832929b6595c4a1902f117e547cad592d0a05f2534487902f22ea411441493bb2a2d4b464a2901f25a2476c7ac8939126219dc49a90511db224ec7be844f23fe4f744a687550eba25041948de1292e536c9858dbb0ec236c48348cbb0e9a506478483ad075e30242a58d99289e35645f889c715e250046198b9d18d2471c47b900b1b2239d49d38fa916a63dc2968d051127624c433b89351efa113c80f89450eba25041948de123b625349ac8f5912723b648ff89372cae3c241d683af0eaa4f7484b91e10a96525c48789c725a2412c80e91c7073a39b4805501f9eb224e449890511db224ec7be844f23fe24dc4a2854b23b6253448789c7259a407c3cb95ab28063df44988677126a4f74828893b1eb224e44e3894523b625344878ed9292e152c84b844f23fe24dc943901f259a1e5cad59451226e0eb41d7901d20ce4824b048941125a4d841948e152cee00bc3238fcd128650ec8e3926d0de654ec94f907f1c6642140938179258149b649b926d2c4944de80e844f126a479489b8e532136500c0df927507363d5c8ad894306ae24b400a801720fd514649891db129a25142a5890f203e271c96687972b56419c7ac89390cee24d48288ed912763df422791ff126e525c07180d5125a24cc32384850a464584a289188a0cf3d6449c89310cee24d48288ed912763df422791ff126e4f7484b89450a96525c8ed894d121e271c8338f09240e47949669287203a4cb4a7291831da6394aa72d4e525593b4e3cf8ed30a96431407180d5125a24cc8f68647090a3a9429192a1230a1274773532da3b625344a289310a96243c80f93dd20a224ec33b893520ce481c46b893723c23b644e38f591272192c44188a910e24cb493d916101aa43dc291859512653df64a289310a96476c4a6890f138e3d6449c90511276252c3b092cd203e1e5cad58f7d03ba24dca95864b10e258927bec93123b625344a2854b121e252c3b0901f138e4b343cb95ab1efa552c453887122de589449b516f928a1d84498854b22dd552e7be893123b625344a2854b121e252c3b0901f138e4b343cb95ab250e3b6433b89351eb224e49ee9051127654ac49b81712a9624b40719677226e3e444a18e310e2225049b089d1288a4a1489788f3220650ec8d486f11dad552e7ac8939126219dc49a894523b62534487952b126e552c49980d52c9244aaaa5c94b0ec2152caa55649a7ba414449d89310cee24d44a291db129a243ca9589371efa460c7ab8f5912723b64b2481711816152c4a58761203e271c96687972b564c2c6dd8daf20d2525c6cc944f1ab22fc4578940118662e746348f9128422b14aa592971c624a7c4998b6d25ca4ba47569043278637b407b80fd1e4e3e2ca28926d2bb6250c4a0822312de3ecca5993d9155a4c6c7d48d911e1e4c0499a884111ee20d4885943aa7b34f6403b9115251a3914a234f7d928a24c42a591db129a243c4e3894b0ec24b3476c8677126a3d6449c93dd20a23df4880893702e259248b7943b2c864b7c8228933203603548c8912b22e23fbc8818f8921fe576c0968e311bfa37ac8d89559002a4c9405d516f8cee24d47ac893902e2419c8b7912b1266038c8d154979db225148ed894d121e24c433b8935138e3d6449c93dd20a224bc2a594972c021d844a192cd250e4384432885b10d6219c4969373212e3f7c49b8171220250ec833916f2256431487a5101928a476c4a6890f11ae23cc96f5373928a24c42a591db129a243c4e38761259a3d6449c9051127607748bf893711ae23cc32588baa92f24c44979497128225142a591db129a243c4e390511276252c84b844f23c24dcc46c91c7117e22f488092ed10b6539a880d05112763d6449c89310cee24d44a593dd212e077449b949712820ca42279493128a152c76c91db129a243c4e391011bc254dc96689430f2e4384ad58feca5db414449d8f59127224c433b8935212e077449b91e1292e2504194844f128a152c8ed894d121e406c9768e731e125934a5e934c9ce724c48ed894d128a1e5cad5901b20a224ec7ac89390cee24d49ee909703ba24dc0f091e1292e2504194844f2926152c76c89c7075e0eb41eb934d0eaa1ec48b094b5201639d47398e6d1fd258444a18eb301c6581ca9f864729da4a7a759c943126e24c44968f57094a3acc94f9271218a3ad478695672a613fa61c9835d25e23fa48bc8ded1f324c8caac500b926224e48058f79069a0d747948943019e05e4a0b945b253d))) (q (q (ReplayFast.packedGroup 5 0x5ab489a958f125a275c82291c92c7e121c7ab84892c12250472f949f29b6407496e8ebd0bea3f02822d52b1fca24dc31e8f5912724144868894d121e5ab449d894b208a23ac7e68e152766503c3aa874d23ea595c81b4fcbaa563f94828893b1eb224e44a5909703ba24dc31e844f02ce43444a6890f29265ab4ac7892d13ae1214b328ff922ca3f2c4a091f323ea4724194901d10ca3f32a5ac7130f022514a5a90ccab1f563ca1193dd2a56010c6d8894b1fca19dc5798f5912724eac9a296b313ae2e74a008e8b246230cc8288c691276059c9b2844f0652475c93e9427274e4c549e3894d2616534c8f081dd126e302491e924f2c0e524cb3291870c7641244a28d5919763d7c5ae892f158a502ca279313172644d48c591cf24ca300c8a7922b16ee490c5c7933f2d2a32c45ff8cc7215e494cb4c8cad1986337ca9b90112a023dcc5f792dd16d655b42fa8fbf27f649647a5930f1e9e4d2c66d969d1fba3f6c7d791d11aba356c8e6919f20d236eca908713296a5932a9bd52b125e3f944a29049126e475c4eb904506b60d748e489430e2654dcb26911f2cae1d5481b54d39296414449d8167089e4acaa5ac75529694c567ac893920a224ec0b3844f21a149f6074927cab1f252ca11832927ba414449d844f02ce536c4a18f59127254ac9b28d99008636c47f2867715e64eac9a296b313ae2e74a008e8b246230cc63496072926425c868904903ba253498589451ab224bc56289371812513c48791352b1e193c8c59187247a32ec9328f5f16ba493c8a78b9316ee473c5c78c032d2a48ac5ff9243215e4cfc92993152d32534c87891a524fa052c6dd93a7278e41148348cad284a3ea466192b52ce24c3c92c925f17f22fec5f791d50c0e019498e941516d645842cd92d8a9a741446348f59186624ec49c93dd1296425c0ee8c09173a5004745952b1fca19dc57993ab268a5acca1181672c0e24dc8c38f5f1726473c601922b24864cfc5ae9493158a24bc8c59265229e2ddc5c7969517fe42bc929969929a6113c868894d128a243cac78cbb246248f49279315289e3564985904906524d946cc80431b62038c07480d723ee2fbc9e38b6b2ada3ea483490331b7637847f15423929654ac7f28f591272414449d894102ce524c22790d1129a2514497890f2b1e508c90856659fca563c4975211a0a224ec9ee952b00863f947ac893920924844b32892f128644d4ac7907712660584b0f8e6b279e3fec8768936aa57414449d89310cee24d4a95894b1db2525c22592b323c23d6449c91ff126e4f741d491e5128a3ef446e91db129a243c8c89545218a038c072892d23da) (ReplayFast.packedGroup 4 0x194c4eb8f591272409cac792b307d6441482c8daf209219dc57993ab268a5acc9ee940118662e74634893316d61fdcb328ff9276236644a08cbb125a4ffcad0844d0086502c4a6930b126e302c6dd927d259a5364834911311e63ea4b5388f127a62fbaac7d05102ce24eaa21cf59127254ac7f2905112763f2c81394429f9724bc4a58f591272414449d8fcb126e077484b4fcb9f960d6c828893b02ce54ac7f291351296112c47788dd11c2563c4968f59127218f491b89331fc20cac8f081e3292625148248edd2c7e1224b048f571cbe036406583a3281e3db4b334edd928a253476e8edb23ea420442d93b2a46f3f2c828893b02ce252c2258f59127248dc868894ca46f54ac7f2863d27ba3f2c1ad8f591272252c91b89452b1e24b424290511276059c89a844b11c2524c84b96ad21a245948f08ff9220e3b6c9ac965720553f2e4a2892f2a563f9489a90511276252c22781672b1e24b44eb8f591272425c86896ad03ba253449b890f0c7a3f2c499832b208a3d5cb1f877723ea21948e44f57aa563f9431e93dd20a224ec0b38f59127243444a696ad226a275c2438f57091243044a0949f25ba17d4a5a894306ba0a0c77894fea08b252c7e58933065654ac7f2905112763d6449c909703ba24dc31e844f02ce43444a6890f23c2)) (q (ReplayFast.packedGroup 3 0x24e4a958fe512763f2c813892f1e16251448e95c5212e3dfaae2d051127654aca21892f1f963c2c7f28653226a412494c8f591272409cae290972092414449d952b1f963c2c7f2892f0ca644d494290c513ae4f7406a92dd1d623d6449c91a701ae24b406580d9128a24748139059225e59ec77b8fef20e653fc96a92cd128625348b9903eab9b414449d952b288641247e58f0b1fca24bc329913525324a144a2891d1eb224e481389d727ba5734ac792b307d641648828ef72756571486280d701aa24b496e91a72cf63ac47f78f8520e653fc4a693df27ca250a9d5cfcb20a224eca959443128a24747858fe5125e) (q (ReplayFast.packedGroup 2 0x3f94329913520924a649399285128a24747ac8939204e275c9ee92b32b8a24ccb328ff920ae25044968043212e113c9ff95a127ae502c93e912f129a24dc4a19287259a546c88990db0f1e4bc4a9d82251cee3b5cb465097aa563f94828893b1f963c2c4978f591272409c4a2891d212e3dfaae2d0511eb2) (ReplayFast.packedGroup 0 0x828893b02ce5734828893b2a56510c4978fcb1e16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000200000000000000000020001000000001100200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000200000000000000000020001000000001100200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000200000000000000000020001000000001100200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 56, 60, 96, 113, 189, 253] 0x2000000000000000200000000000000000020001000000001100200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
