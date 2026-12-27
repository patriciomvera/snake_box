import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd4da2342)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12a824)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11a62d26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b45288d) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x79072)) (.fork (leaf 0x17e2844f897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc658523e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b8c6)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x109e0c416)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf1ddc3b6)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x121e3c272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe5dc4250)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12fe5827a)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x107607262)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee5d53a8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb9d6c236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11e635270)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11161b434)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc9d8c240)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x12be50278)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12681c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x5b036)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149862))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf5de4258)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x125643484)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x116e2626c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1025fd3f8)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c64869)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x106605262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xed5d33a4)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb7d68236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11c63126e)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619430)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef3dc)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x129e4c276)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xdcdb224a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x4e01c)) (.fork (leaf 0x1ba2744d895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf3de0258)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13a844)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe6dc638a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1de2bc558a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11562326a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x130830)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x13e84c)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd9dac248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x108e0a264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbcd722e2)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11fe3846e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c124e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1322240c809)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16228448889) (leaf 0x142854))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf7de825a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126645488)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe9dcc252)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11a804)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11862926c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x123816)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1346614c0)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 33 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3344)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105e04262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb6d66234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11b62f26e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2f45682d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x610a212422843084)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc758723e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x128e4a276)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a452889) (leaf 0x175ee42a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10a60d418)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c828)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbfd782ee)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x122e3e272)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe65c5388)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x15787e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x130e5a27a)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x132834)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbbd702de)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc024e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c436)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762b45588b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10d613266)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x6604c)) (.fork (leaf 0x17a2744a81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d8aa)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125e44486)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1298a2)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x133e604be)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeddd43a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb8d6a236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1388c0)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x154878))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a432)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120810)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13c848)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1338b6)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11e80c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x124e42274)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe75c738c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13683c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629451883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12589a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xda1ac32863)) (.fork (leaf 0x1622a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10960b414)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023f478881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xbdd742e6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x128820)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfedf63ea)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x73066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf8dea25a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x126e4648a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xeadce252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb4d62234)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13783e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x103e003fe)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd45a1246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd55a3246)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x105603262)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12a8a4)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb6565234)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11ae2e26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12e8ac)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc6d8623e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x128649276)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c440871)) (.fork (leaf 0x1722a452889) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10a60d264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x85)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf25dd256)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbf57723a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12263d272)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe65c5250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1de2fc588af) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114621440)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13065927a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10760740c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeedd63aa)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba56d236)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe35bf37c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x111e1c268)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xca58d240)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x12c651278)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ce12422)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5d03a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12d82a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc357f23c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x129822)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb255d2b8)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11762726c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x167ec829a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c54869)) (.fork (leaf 0x19626c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106605408)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeddd4254)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb8569236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x138840)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f55e8))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110e1a268)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf025c)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc8589310)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x109147) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133836)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf45e1258)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a8c4)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe75c7250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x115623444)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbd5732e4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c1380)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15222414809)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfedf625e)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x121812)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13d84a)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17a6ed5d8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x72064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf85e925a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc4d82302)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea5cd252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb4561234)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x118e2a26c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e00260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123896)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15224444809) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105e04406)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xed5d3254)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11b806)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11be3026e)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def45e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110619268)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc758730c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12964b276)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x87)) (.fork (leaf 0x1422744d81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12c8a8)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc05792f0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12363f272)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe6dc6250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x114e22442)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1005f93f0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x13165b27a)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1328b4)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b8a6)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbc5712e0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe3dc037e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc5588f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12d653278)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45582b) (leaf 0x179eec5d6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10d613424)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x6a054)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf75e725a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc3d802fe)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126645274)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe95cb252)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb355f2bc)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13466127c)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 57 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124898)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x106e0640a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb956b236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11de34270)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x143856))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11161b268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfc5f125c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x120890)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5a034)) (.fork (leaf 0x17a2744d81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf55e3258)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11e88c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x125643274)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe7dc8250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1025fd260)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13365f27c)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdb5af24a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a453889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2023c470881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11d80a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c668cb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xff5f725e)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcd593242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee5da))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7506a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf95eb25a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x11f88e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13b846)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xeb5cf252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb5563234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1378be)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f84e)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cd675e8aac9e673af45554f319d7a2aa275fcebf15453cbe75f8a9e9e5b3afc54e4f2b9d7e2a6a794cebf15313b867708a7e9e4f3b8453e4f259dc229ea791cee114f13c867708a769e3f3b7c5374f1d9d8e285a78dcec714293c667638a129e2f3b1c5084f159daa2822789ced313e53c4676989f09d9b3b344f04f0f9d9a277a767cecf13a53b0e76789d09db3270c76c8ec313693c3676c89b09e17229c3444f09914619d2783c8a504513c1645081449e07229404e4f01914a026a77fc8a101193bf610e867311753bee45e886f0d0a1fe277cc583125e160277bc50d0b013bd62c284ff0a9d3bce74f84510e2a111a778c10911553bbe5cd8ea317393bb654085051505369645581051b4a042a775c1890aa13ba645a82671b5e09ba773c9e913d63b9622d88ae9dc711b445c4ee194e63a8453a4ebf952a2a5c75cc5170a3222c40ab88bc9d773af45698ad515822b0c55e8aaf15422a2c764ca8111fa2a0a762cab3156a3b060b7853111593af65528ea9154d3b2e24880cd11653b7652f8a5d146223dc5194ed7948e03bc5244edf9dbe29645238a491da23b7c76a8ec714b23b5c5038a1714523b7c7638ed314b23b5c52d8a3f148228c45198a25142a3b745014ed1943623d450e4ed79492291c4fc88ef13f53b7e76f8ed71d8e286476a8a0b1da227dc76689e71d963af47608ec51d923aec75c8d7b1af225da75cceb913093aee75d89929d933b244ce4ec59d8a26aa760cec113753af675e89ca9d973b2c4ec4ed79d8e3b547698ecd1d9e28b45178a1b143a285c5038a0913f227ec4f989e113a63b5c7618ebf136626d44d789a31c4a268276bc9c3137a26fc07c8ed69dbf3b1c76a8ed3148629145188a331db628a450b8a091dbb27c44f488eb13d53b6e5198a31143623cc50e4ed99db2267c74e89a09db33afc4d14ed7898622aa763ca0d1d4e283a76aced31da227d2769ced31daa3b1c7618ebf138a271c4df89b3136a26bc4d18e2313413b5676789d49da73b344f14ed19da23b3c76589d69da33b344f24ecf939a3a944e74ecd93b63a7c4ee4ecb9d7a3b1c4e44ebd9d823af44dc4ec19d8a3b044d44ec59d923b144cd4ec99d923b2c6bc8d7712e93b2e75c89829d933aec4c84ec79d7a3b0c4db4ebd9d823af44d34ec19d8a3b044cc4ec59d8a3b1c6bb8d7512e53b1e75c89809d8b3aec4c74ec39d7a3afc4d24ebd9d823af44cb4ec19d823b0c6ba8d7312e13b0e75c897e9d833aec4c64ebf9d7a265475f8ec11ae235bc4b64ec19d7225ea75fcebb13113af675e8ebf1ae635c44b74ebf9d7225f275ec98b1d7722944c34eb9914225e275bc0091252002a75ac009124e002a759c009124a002a758c0091246002a757c0091232002a756c009120e002a755c00511ba001a754c00511b6001a753c00511b2001a752c00511ae001a751c00111aa000a750c00111a6000a74fc00111a2000a74ec001119e000a74dc8a71146232274cc8a51142231a74bc8a3114e231274ac8a1114a230a749c00b113e0022748c00b113a0022747c89900153a36442800a9d17220c0054e899102002a743c83300153a16418800a9d071f240054e818f8e002a73fc697000d39f634a80069cf71a4c0034e798d22001a73bc68f000d39d634680069ce719740014e718cb6000a737c659000539b632b80029cd719540014e698ca6000a733c52b000d399629480069cc7149c0034e618a4a001a72fc523000d397629080069cb7147c0034e598a3a001a72bc51b000d395627780029ca713b40014e5189d6000a727c47f000d393623e80069c9711ec0034e4988f2001a723c477000d391623a80069c8711cc0034e4188e2001a71fc445000538f622180029c7711040014e39887a001a71bc43b000d38d621c80069c6710dc0034e31886a001a717c433000d38b621880069c5710bc0034e298816000a713c4090005389620380029c4710140014e21800e100c0024e1f800e10040024e1d800e0ffc0024e1b800e0ff40024e19800e0fec0024e17800e0fe40024e1580060fdc0004e1380060fd40004e1180060fcc0004e0f80060fc40004e0d80060fbc0004e0b80060fb40004e0987d60022703c3e9001138161ea80089c070f4c0044e01877200226ffc317001137f618a80089bf70c4c0044df9847e00126fbc23d000937d611d80049be708e40024df1846e00126f7c235000937b611980049bd708c40024de9845e00126f3c22d0009379610180009bc708040004de183fe00026efc1fd000137760fc80089bb705840024dd982be00126ebc15d000937560ad80049ba705640024dd1827200026e7c0b10009373605780049b9702b40024dc9815600126e3c0a90009371605380049b8702940024dc1814600126dfc0a1000936f603f80009b7701f40004db980f600026dbc079000136d603a80049b6701cc0024db180e200126d7c06f000936b603680049b5701ac0024da980d200126d3c0670009369603280049b4700d40004da1806600026cfc0310001367601780009b3700b40004d99805600026cbc029000136560028027000d364e0028025000d36460028023000d363e0028021000d3636002801f000d362e002801d000d362600080170005361e00080150005361600080130005360e000801100053606000800f000535fe000800d0005) (ReplayFast.packedGroup 6 0xfc6cd8d9d1d3a360c6bf83e5116618a47cf852f1f62224c1858fd5117a3e5c1d88fe3116622e434d87210cfe1bac37087550d6e15bc32f883b0c2d3f8e74b85c91ca2185c2ad85509fab3f5445c4fe18a1e3a5a7e5c6850dd53ec63e188ad115218a425d830b1f623944456852f09163f2c2a54fdf9ca215227eec7211d2d3f56288886f0d0a3a5c39087549faf22b474e8d7f0c5214bc7cf8fb10a9639447e5c55f0aba3f2c74b4fa39c96397c74d4fbf8de21bcc4664f139e260f944594f95915a15244a485469d7722e445e882b0d0a21bc7d98f018e461d52789cf13007222a47728fa11b1635fc780809f0032023c77f4f13807200fc01e88b5007622b44548ee50c522dbc2978dad15d2366c5598dab14ba3c7c7708d991436365c4de8ed91d9e3b347898f151e3a28a45188a3f1dce27bc5028f1b144a28ec52b8a6b1e4e2a4c75f8ebd157e26bc78689c11d863c3c4f68a011e32288451b8a5314ce3c945488ebb15823cbc79b8abd159e2b9c57d8fa113f627f478b8a1f146a293c5318f23151a3cb479a8abb15962b9457b8b131f2a2a045438f2b1e662ae45638ae115e62c3c5948daf1826363c5e68ea51b16367474e8d7f11da22e45be8fbd02020c34185830f060e29245258a611e422a147948f31156e2b1456e8aef16162c9459f8fbf1b2e36b46cd8fbb1f453efe56b8ad915da2c1c5908b3b16aa3efc7eb8b35166e2cb458e81c115fe2c0a7ebcb5116d62dec5c483e507be0f9c17182e716ae23046468c2916ca3e7c5bc8b8717323bbc7eb881510423e5c1d8891f1fb212ec25c8fd5103622ec4118821102a22e429786291d3a36042c385850a7e3f3c33f867b1d2e3a6c2e484f109be393472586171f9a1d6c323870d106e233445b8eb31f8e0d9c4434fd59df2154430486470c763a0c33f8e9709ee22ba7ebc8b5115a22a47728f9907ae35741f38d5507be348c46083e516ae329464d8bff1aca2df462788b918f618a45b7852f17d22f6c68085490a96161c2c5858519e22e3468c8b951e7e2ef47e884b91f6a22ec65f831b19623f5c45a88b90c5214bc1d888af0b7213dc30b8e970ac23f2a7ebcd0b071e3f4c6338fc30d0a19fc33d868719a23a5c74d8bbf09ee17247258bcb162e2c0430b8b4317b22c6c581863f16962f9c58c8b2d16c22fec5998b2f16ee303c5a38b45170a30945ae8b5b172630dc5b98b711e7a2e0c5c08bb917222e3c5e48f3b1e722f5c5da8bb117ca2f1c5e28bf717aa2f4c6058be317c230845f98bef186a301c6018c4d183a30646308c33185e31dc6248c451912317462c8c9718e631bc6518c85190232bc64a8c931976328464f8ccb195a32ac66d8cb9196e331c6618cd719aa33bc6758cfb19ee34246838d151a26348468f8d2d1a5234fc7eb83391a6234e46a58fd49d07230445c8fc31d063f3446687551d121c844238fdb9ca63a5a7e7c8b91f863f3c7418fcc9fb322b429786290d621af437286eb0cfe3a5c2e486170ac2154427b88ae9faf0d640e1835c9fab0d841b38d4d19c2354c6728d5919ea358c6828d6b1a223d0468e8d691a4e358469a8d571a8e35427e9c8b51c9a3da474d8e7b0d993f4646088b90f4e1ec47e68fcf0cfe19ec74b8e9b0b92394c3088617108e20fc25286470e8e2334745ce8b09013f3e45c87550e423a5c2e486170ac615847dc4fcd90d621b44664fcb8d363f2633f86e09f8f0d1c48683489f8b39ec74d4fa5843e3e927e1c8b90eba25943ab4fc19682074c5a14fbf9f4622e27dec8a91de2191424283e507ce184a7ddc155075e067a7dcc6e312be1b827ccc8a90c523e627cbc81b10463e5c45d4fb78cda215c3f64f4f9e9e22da7dac8b509f23a5c34d86650d9d3ece45e8f6b1df53e5601c803b1b1a362c7ca4fb1915a15242aa85469f5f171430b4fad8c8a184a7d5c8b10b8a21c42f14fa98e4e3a5a7d3c5c511813e9645b870d0f563d7c33787409f4722f441588bd007222a445f8e9d1afe0f7c4608f9f1ed63bea7d0c099116211bc45c4f9f8e46122c2e584469f3b0c8c1948efb11813e6e1e088c09f3322a43d0848f09753e5e18d838e9f2b22a477288ad1b0235fc4578eff0a0a0244782801b028d3e4e74d8f690cf61ba27c8c08b08ba22da7c7c8bb06860d2c6eb83631d313d761288f5c9f1b22b420c85890aa139e63aa8e790eb53e2e45888730bc53e2675085bd09ee13c27c3c15506a93e1646085bd1f07216c4204f818b3616847af4f7f8a2215ea7bec8b90d061d527bdc75d12ba1d6a7bcc8b910de1c343aa4f739ee619427bbc88910aa208444b4f75915e1bc437985d50bb6215442888cd1ee717ec7b8c5f91ed13dbe42d885f059d3db6460884712ce210a7b5c7d70fb23a5a7b4c6f50dde3a6a7b3c8b9054a0a843aa8f6590de23027b1c4bd11513d7e3b28f5e9ec31e6c3ca88cc9e9f3d3c39f8f5f8ed23a6a7a6c8b51e923d347aec24b1d293d6e28887d909e13d662c189470af93d5e08881131d313d5643788b89ea71c2c3878e969ea322c40e788ff03953d3e45b873b1cf61cfa7a6c8b511523d2417f8e950416099a7a5c2a3053e3a527a4c8a905fe3d1e04380e09e8b22a417f808b01c13d0e14382891d313d066b68d7c9ddf3bbc5d34f3f9dde2e9279eceef17453cee7778ba09e733bbc5cf4ebd9d7a2ac279bcebd155d)) (q (ReplayFast.packedGroup 6 0x3a6c33487429f3f192c3268ef09f3322ac47681089dc7210c4ab88489f433e8477188aa9f6330dc6254fd1994a3abc6534f139a8a3c4a75dc66d117535fe45581f3021136762f688b09fd73fac6a94f139fd63542780cf01116d38263e288b89fb714b42888f889ce739cc7ed4e89899e24b42684fd9843e19c445d4e5d915a152c72e85489fe321bc7f84fbd917e3ef445c87c502023b8c01c88a907ca3f644594fd58906111a745cfdd0ea93f1633d875c9e2b16d42784fbd9f7a22fc1ef88c09f9721ec7e54fbd807600e401f88ab1f423ef401e8e9d1e2a22fc45c87c3116a22b44548ea51f8a22e43e184b309521e9c3d8830b07ca0f9c459852f1dfe184431d85c91fca3f7433f869b0eaa3a2c7f94fc587ca22cc31488930a5e3f1440d88bb1faa19ec33f8fe50c22122c74b8e891d36114c4574fd59f8639247e188ad0a5e22e417182e71faa16142a884ff115d3f567af8fd51d353f1645688b30a5e18a445c87c31f2a152c7f78e5d1f8a3f0c33d8e9b08a622ba78acdad15d200ec5608d9b156636ac52e8f1f1dc200e45188d99143622a47738f111e2a3c745148a3f1b2e26f476c8ecf1d9a27bc5028f1b144a28ec52b8a6b1e4e2a4c75f8ebd157e2b4c01f89af1e1a27047618f0f13da280478c8a21146e294c5338f2515223cbc79b8abd159e2b9c57d8a49149a298c7918a8d1e5a3cd455d8acb15ca2bdc58988ab1f4227ec4fe8f17143e28d45258a611e422a247958f3315722b1c5708af3161e2ca407f88bf1fd622e43e18c9b1c1235945be8c4f007a22d401d88ad1e262fa46d78c131b5a2ba401c88a91b362acc6ce8bdb007e363c5e68ea51d3a35fc1ef8d231d763f446478fb107ca22cc5ab86291f32224c7cf852f16de12ec25c8c7b1aaa0c2c18382e707ae2ffc6528c291aba3ed440a882110363e5c68c8cf1117632fc1d783b1123e3fec56b8d0d19622b6c5778b0b164a2cfc7f38b8d1f9e19ec342867f0d0e33447f28e97177e2c0430b8b050c7e2c845968b3b166a2d545a88b6916ca2dec5bc8b89170e2e5c5ca8eef1e7e2ef45e58bd917ce2fec6078c25186e3a2474d84df1c9639347418fcd1686319c3868d43169622dc61d8b611fea312c5bb8c61170a31dc5c98c891e7a325c5dc8ca3179232bc5eb8cbb17ca332c5fb8cdb181633b46108cfb186a34246238d1518ba34846398d2d190a34f464a8d491942354c6568d591972358c6638d6b19ae3d046748d6919ee35846838d571a26354468f8d451a5234e2741c8b909be39347e6875a9f9f22b4459852f1f9e154477c86090c8e3a0a7dacfeb1aaa22b4459862916de14bc5ab8c8f1d76326c62788b9116a3c4c5608be91b1e2f347528fef1f2a152c7da8cf10b0e39742c588bb197e2e347e98d1906363fec7d28c671f8632c45d4867b0d0a19fc3438fa319a23f9474b8bbf16862c0430b84f709f62c2431f85630aca2c5c5408b25165a343456b8b1f150a2cfc59c8adb166a3ca45a98b4f15de2d2c7988b6916ca2c145b08ab716f62de458d8b77158a2e245c38b31170a2b645cb8b95168e2e4c5768eef1e7e2d7479e8b0317762edc5b98bb316322f2c5e48b83178e2cbc5ec8bd717222f545a28be717ca3cec5f18b5b17f62fdc5d78bf316e2303c6058bc5180e2e046128c2117a630745c78c37186a2f846198f39189a2fbc6248bad18c2300c62e8bc318ee30646398bd1191230bc6428bdf192e311464a8bed194631646508c01195e31bc6568c171976320465c8c2d1996324c6638c4119b6327c66b8c5519da32ac6748c6b19f632dc67b8c7d1a12330c6838c911a2a33546898c9d1a42339468f8ca91a5a33d46948cb51a0a34fc6608d1119a634746718d2719e634ec6818d4b1a1e354c68d8d591a4a358c69b8d6b1a8e3fdc7a04fd5916e1dcc780c2d3121a0b52745c6f31f993f167248fc49d1322b42c284f30aa13f9e297863b0b0e16027e8ce9d11721f0c75d8039007e00f445a803b115a0f7c4548d9b1b3a3a946c58d7f0f4e1ec418583e507ce22cc3148f9f0a5e3f4440a86b10d7a3e5c7f983b10cf619fc7f38fe51d2e185c30886470c7615842528fcd119a154474487471ca613cc4238e8b1d353a2645c875b1d1221127e8c8ad116614bc3148ea51b163e542a585871cba162c7e84ebb917222f475d868510de3c047ea4ffd8b0e162c4664ff99d623fe27fdccdf06ce33827fcc39106be0e9c1dd4ff79ad235446ab8d609feb34c41e58d329fe71bac49786e89fe31a143aa4fef916a1b3c4af86cc9fdb1dd44664feb9a9a3acc6a74fe9875a22f27ecc8ab08563f627f3c6b10d7a1b927f2c5cb0b923a5a7f1cf6b107d3f2e28a85e29fbb1c8c7ee4eff8c26255c30c4fbd9f7a00e46c58d7f1dfd3c0e45a86f3102a1b4277fc8ab1dc622a47728eff011e006404f8f029fb322ac322848509913f5e7278e9a9e2733fc4118d009f7b3ef445f4e3f9c7e3a5a7dec039007622b445483df118236ac6cc8d971f7a00e44548ee507be23047898fa111723ec43e18d9b007222a4772803b115a00f445a803f1b3a3a746bf83e507be0c2c1f388b311823e7c7eb86b10d7a3f644a38fca9fb322f47cb83b11fb13ef67de88ed116219347d7c3e507ce22cc314852f1f5d3ef645483e5116618a42978fbc9f6322e43e1803b115a00f445a80391152) (ReplayFast.packedGroup 6 0x211446050e590822302871c1071155438608288aa9ef73dec45c50df9d3e111a86ec4c91155436e26588aaa1b3186445950d5899a22aa86bc6131165423e30788b29da30da41b788caa17f014402788b5084222b2792cf25217e299c5348a5f14ba3b7476890bf14ce3b7452e8a5f14d213544558a49149a28dc8478a1b1d962872768c8a90232291c5268a37211e3b3650d80c3143942fe85f8ecd1492291c7688ecd148e435c85f90d5211e28e450f8f1720f23b9c7878ec321163c344d688e3135d435e7668a47217e22a45198a3721aa423a768ca31146e3b4484750d5943602ec50e501198ca404463350d3916618444a68614a1a3063c45650cf84aa096c74a50cd8196031c74a4f7991721a147bc50cb95d216345754fb79f6e22ea7ddc3271d2936d66da8da91f75432608588aaa18f3a7434f842908193bde2c28ef69eb33d6472c85891d3543166d98e98a18722fc489838ea117422c4e04ecd9d9a29427facff51a7943067fa8d38a17f3b345294ee79dce27b283cd07913f942f645a804b1b6a09a285dc8b70cda1eb439d50b98cda1d0a85bcc130516305285acb410bee2d0a784c8b71176087c7348e751e1142ce632876b18cd42c645a82671bde09a2857cf4b05f20bca856c6450846160a855c597036a3a6c854ceab1d31429e5bf8edf16f942965a78b5116822d0c59a89051659428e60986f7182942862f188b0a13f09ac45a509d9152038447880dea13721d443788bd044e0d7284cc6450c1d425e24b860ea12b18843085093905a0ec445e5091916a09bc470826a9db308641674f1f843222da76bc85510a2233276dc8bb10b6217c45b821906853b1e3b3876311993b5645d821506c60d1a769c8b108d63e2a76fc649116607c40fa88b10c9e22aa78dc5150af53c7616d876b116d3b8645d8323072a0d0a75fc35711793af674e840c9d93304c1478c14a11b42347648ebd1d7e3c9c5498ee11e3a3c6c76f8ed31daa3b1c5378a5d14e2286c76d8ed7143a286c52f8a5d13d227ac06784a311513b5e4f88a091dae287450d8a5f14ba27e44fd80ed097e22aa76bca17140628545158a3f1dae295278dcf1b144a3c7c76e8a3a9e3b3c7c76e8f1d147e295c76f8a709d93420c55f508d95aa2b4c8468ac11d922b0a846cf27151e3cbc79b8ecfa1062af2793cf271d9e3b3452b908d1e3a2902767ca6d1d9a29445238a4914d6297c47c8a5c9d9b423451e8a3b1db6423e78c8a20a11b3c6478d8a269e333c64846908f1d9a3b3c8458ed8a11f3b9c4f7508da0f227fa845c9bd085a26fa844cb8b1d5a2e32843cbcd1d562f3a828cbdb20a22f6c1278bdca0a322d43508bdc9c1338244558c99061e326a704cc991c12326a842d08520a222ec680881d19fd421645a908520a222ec67f881f1a0142164568cff074a3402828ccff205234027facff51a6641346984ff591763fd469990511a613fd67fa88c09e23357475a8d5e9d8b359475b8d669e3b3c6c5158f1d20f23b545034f1b9e363b147738f109d8b41e45014ee793d222bc4f58ee71f2222a2841cab321062acc76288b30a6e2ad2841c8ad156a05cc45f508191722efc3438bc0a0ff22ec18d8f8ea0fb22bc42c907b8a06175283cc9f91f4227ea83bca5d14be139c2708e9a9f5722c428a863f1f5541d674d90739d4e3a62838c8c110b216c4423506f882a1542836c7a90f4a2332835cea3049241aa832c6f920c941ae1068204a0d31764457506799be0df467050658dfa3a6a831c719089e111a830c29b0dee22d282fccdf06da338271cc57d1cb238e474d505da0ae17ec7df505b8e7222da82cc1b7119539662bd8e590af9415e2ff86031ed1415614e82931d31414e460883f12c6211a828c3c5209a22ea827c54b11593b0676085371165413643388aea08f22d41378ee911760d2c1a18df7208d412e7ab804901c5412642b87cd1091411e6eb8e98a08b37a474c50438c46188431388a9115a01340715041809a22b281fc0b9115540f645d8397064a0d0a81dc36306ca3a6281cc33506663a5281bc7010e0e3a6a81ac8b70cda1e6438988572061390645584cd1c821322819cf4304d140c639d88b6a05f1fb445d502d99be1ffc670502b8f021e1474d5029873222fa813c1411f8d409645d836502820d1a811c8bb06ca05041a450219682076c5a1501f889e12ea80ec5a50b42233280dc5a30b5223327d4c7291f51406645985330b9218426cccd9911820f7c45f4f9f8d463a5a6ccc8bf007222a401d88ad1b320f94807c8b30c52403a7facd311a663fd442e88b69f7b22d47b48e9b0cc21b526ccc8bf007222a401d88ad1b32365c6d58fbd200222ac08488ed11623e7c7d74fbd917e0f9401c803b115a3ef445488b30c52403a80bc8b30c82171430a4fbd917e0f946cc8d971b5600e4454803b115a3ef4455810f116618a429788930c92185c2dc88aea02b22f41d6838ea02718a430850118ef21dcc74d500f916614bc24286451dfd403640088051199402e7ee883ea0131d6445c500795de2c12802c7c11171400e3af89350eb1400608688aa9fff22cc29786189fef1d0c45b4fa38d0a20ac7dc4fdf8706232a72ace551fbd3e9629984f909e13f4e68b8eb11a313a0e66f8ce11012202c74d4e8b91721a144378e8a9c9b22ac7e7c1f7021d3f9e08788aa9f6b))) (q (q (ReplayFast.packedGroup 6 0x2b828e0cac715c1471e8418adaa3932b1c56d51cda396473463f51cba38a472c63651c5a38a472462b51c5a38a471c62051c5a14e471461850a7a102429c60d5081a0a242046025051a0a2470479a8f39176141468288bf0a383470479d91c316e947068df91c116bd46fe8de91bf169146f68dc91bd166546e68dc91bb163946e679091b9160d3c867948f2115e13ca68418f2915b9420e7989083159142560bb88b302d205ec84a88aca097363c6c688a90172412a7cbcf97117d41d614e86fb0dfe0a4c83a50ab8b2206bc8554ff5916614ec32284950c1d3c5629c87cf1d42144427e8f149fab1c8c2268e9f0b7e119c7ea4fa59d421f542e48fa49e2318c475a87a91042218c44b5085912a1a2a78cc31104553cbe7978f18a0f33cbc5269079210a2992798cf2f1e623c4452751cfa39e3fd27e9cfd323a548068e791d2a3ff337467751fd99b633ba8fdccdd19d947e666d8ceca3ef32ec66651f59976332a8f9cc891d8547c66318c78a3df318463c51ed98c631da8f5cc6118ed47a661b8c4ca3cf303c61251e5982230928f1cc11184d47867918bfa9ddf2da477751df96d63bba8eecb3f16a5476e59e8b52a3b32cfc5aa4f2796222c9a846d08d15f93c968468afa9e3329347984f2f9e5e3c645114f2f943e28e27a0cd551e813cde6aa8d58a3af475c5724ecfa3ae2b8a846d1d7211a2b9a799cf331595475e8eb8ecf1e6e3cbc7928f271521475e7998ad0a3ab3ccc5664f419aae3d027f5cd491fd53fd66978ff4a3a734b47fa50c19a5643028e8cd2921813f4e67e8fd2a39f33ec7e9508b99f2422a704ccf721153c3667a8f0c9d87325c7614f0f992a3c3a7e8cc931fa2382464f4fd19fa232aa8e6cc692397314c8e4cc3d238f30b48e2cc17214f3004840d05117d93c8e5dd8f229e572edc7954f2d97663cb2843cbaf1e69414679c9051210e2eb48408bc2a10f421c5e85051a0a22f7a777cb7b1ddd3cfe5bc8f3e9e7b2ddc79e508996e63cea79cd1c31e7242245b890a7170142268448b8ea3872d6c8e0cb45237f2cbc8decb1923772c0c8dccaed1e432b64794d08315893cc65319078a10742148418f311e522a145308f20a107420c55b508594963c4650f8a349e2f26bc78b4ec5935a3c5a7a0cf411d8a3c446b14ec59d8a35aa7a0cf41210a3c446b050859d8a35a27e9cfd31a2a42146844fd39fa63482845d08b1a264214683508b9fa6347a786cf0d1a2242146824f0d9fa63472761cec31c12328a761cfd1195d3c3e7878e0919413c3e7e88cac9dcf3b9c7048c9c9dcf3f446544f239e463b9c8408bca9dcf421c5ec4f23a0a22f9a795cf2b1e4642045e44f23a10e2f5a795d05117c93cb67968f2b21022f1a795d08717a93cb68288be29e6b3cd4796908117893cb68438bd29e6b41445f04eef9dde3cd48538b889e6b42245cb4f3f9e7e3cd48538b869e6b42245ca4f3d9e7a3cd48538b849e6b42245c94f3b9e763cd48538b829e6b42245c84f339e663cd47928a8b1e593cce8418abaa0f341e47998f2b1e462a1a83cd08315713c5e78b90791dce3c3c7618f0d211546de28388aea36b107485f88a8a3670cc445e83290fa222ea8d8cd0b212634328d7c7d509fa16f488d51ad991e0bf464651ab8f8622e2822cea3116a09bc774904504093dce756861d1ee546a6750817502a204ea8d3ce9f0896111a84bc8b30c8a425a78fc8591176217c42d8f1f069541be456858920dd469674f80b5012e020276dc8591db5418e74f9062a04f22ec1b29026a093412446051a39d46083418f8204a03f22a4245901e9f0f21bc45e887310ea3e1c4584f9d86363e7277acef51159468646088590fa621027adcea11eb53bce24e85b71de5467e4558db11b4e043a8cec8af0bb624cc2ec4e559caa22b27cccf99200139e673c88b89f8f3f1c45d4fdb8fb23f6a77fceff1165466e75380b2a3330d5445e51978bd622c28cac5e71161464e2eb88aea323176c457518f8bd222c28c6c5e51161462e2a888aca3130b3c45b51879d46197a8c2ceb11069460e3f788baa3031fec45e4eb39d66221a8bfceab0d3145f63fc88bca2f703944545179897622a28bbc4b9115145d630a88b2a2e7184445951719d4e12028b7c741116d45b63ae88b8a2d71d5c45c51698ebe22e28b3c73d116d45967518204a2c71cfc45b51619d4a10fa757ceaf0f95457e36b88b4a2bb1b5445a515b868622ea8acc2cd116d455e16888b6a2ab0b5c45b51539d5e0c628a8c2d5116d453e74f8080a29b037c454514b81d222a28a4c0e11151451e07188a8a28b039c454514384ce22d28a0ce9d006d44fe13288b4a27b3aac120513b869622ea89cc341117544de1a388baa26b0d1445d5133869222ea898c35d117944be1ad88bca25b0d6445e512b9d52058a894ceb10775449e0cb88aca24b064445651239d4a01da890c1931159447e0ca88aca23b0e3c45f511b9d4213c288cc1c91161445e0e588b0a22b071c45851139d5a07ea888c1cd1161443e13788b4a21b09b445a510b84d222d2884c54d1159441e2a788aca20b1b3445a51038a9222b2880c7f1117543fe36788b4a1fb3ad444b50fb8da622d287cc75b117143de3aa88b8a1eb210c46050f3908e230275bceb7113543c641f88c0a1df185c45950ed8baa22ba875c7eb117543a642488c0a1cf) (ReplayFast.packedGroup 6 0x4d667628cb6a6af3b1465c53558916123474b4fd98f6243f277ecefd1fb222da84cd09911654b0e96188b8a6a70c6c45e5351916e3a5c9a4866320614d0e8528b15163d41be456906f082a16249a1534f8c0a180474d534da28a237c8bd52cf8d024b3a9a5d16712b2458a9a4c7170e323a5a9a3c8ab017243229a2c8ad23164d0e4a1904ea683304c83a8c14a67f10ac41586e0a21b22d4144804922193e467c888aea67b23042e2887321e14cee2e288b0a673118c8045337916e0be4780533594be135452e4ecd94362874766848911514ba691192e91d2d4cce6748ceb205a334466a53318c5e440a997ccdf26263382996d2a11e2e3ca48659006a6571aa4994c7b90f254c9e45f839d02d24472992c8b321ae43bc24a8fe4a64742dc603932197d22fca98fcfeb23a23c4c98e5225a31a253c85051ad8d361a7c74b52c58b6622ba846c7ff06ee22f298dc621115d4ba645d88570cce40ba792cf171e4a4ba456b8eed26364232974cecf21193bb696f8ac09d8b22fc65891b319653c5e5408f1715022a0c7628eed115d3b160a188ac9e2f22ec8db8a82a36346c445f52a1a5423c5c8da8ec4a54322b49508f1725d222a420f8ec4a54322d476280531e2d4b0696088b725424b1445a52f5991e323497a91ad244a22d297ad2f511514c766ad8f40a6373ccc8eb5287a50e22da98cd0cb15854c5e1d69198a62b015c6cc9140a62720444078e9aa623297c08c8a5ca61f38ec7128e969cfb22dc73e88b4a61b017c983530b9cf639d48b45309858a0b2c8bd530780824502982c8b71dfa1164818530392623fda980c6850ff94bfe40e9028a5fb22b440d85031f2940a681488baa5f718b431a8fbea5f3083c97b4e5fa1da397c8c952f7844e459297ad2f50f660c0445a52f58f5e22da979cdf905c23a62978c6811d2d457e2c2850b1df14ad695a915ea5df424c37252ed851a3a6283cc8ad0b0a13fc77a892b2315392e7218e4b21b539162c28e9aa53f43dc94f91691c8a3a6a76ec8b910e611ac87b4f2f9e5e3b7483c52eb90b222ba974cec5217e3c5a973cbf3180d4b96574859f15d54b8e66f881119c14b868bd8dab22914b7e57481a915d54afe45c92bf11614b762338e96a007400c45c52db917a3afc487912ea5b3330c66a52d795d2165c57552d5962e2c7a969c113115540ae632902b18cd391e7278e4722c54b468c78e5b214139267fb8e4920614b3e3319186a59b22f488a912f06c240ec1af81d11195466e04a919aa5971b944ad86e6a59313dc74b52c795d2164457552c597523f645d552c390de0f4445e529ba53622e2912cc8d244a323a960cba91dfa2eaa95fc46321f2393c8c7529586c24a5295ed1691c8a43da95dcb410c022d0a95ccf57228d4ade279911a9cfb19a48af8e7d1fed4ad6495915ca56710ac45552b1808e3a62957cf9108b24522956ca5f14ba4aae09681331d314aa688d8e969cc3398483452a5a54a22aa953ce9b1ebe19ec3b052a583e64382951cc5d18e54a865d49275175548e60309238a53f22e433d91691cfa1baa94dd29b1ebe43e294ecf691d3619ec375529b917224dc23192889c67440c7199106a53325048275297998e335c6744f1d9e3a3a6294ac35f11954a4e2f98e9aa5232c7c59a528f88a2437a946c42b1f454a2e22b8744a51322e47af8e9b0cf645a27dac44d21bd465e458850b0be2465a7a7c8b71e9e3d7c22b8fb4a50f3d7c74d866922dd4a1645b866d10ca40c2941c46721bd4a0645487ab083622a422c862f22f149fe458851508d621ec850527d8c5249aa826c869209a22da93dd0ed1c8e41a285dc8b710ca42ea93cc6211ffd49de05e80bf1d2949d677e821b116d49ce84983b50dc149c645a839d009a450a937ce9724be3af2936c62124d714bc30d523f878648fa893c8ad224a23ec8935269a1260eb43705267826e04d446552658a7a05b48475263a11e252c8ba526188223af292fc53b0a723a5a92ec16b1d29496e413858b0af938e637086e51cee38e292cc5350a663a5a92bc4131d794956190831f1d29494e885890b2219494645b845110ca493e45b866d243549363329186a49722dc22b91931c9e458a924c17702d222b43108ec121b1491e82683c321cd469e22f91a6a48b46cc18d832b1176490e42c90e49dcb3b9445452419dbe07b48ba523fa09a439291ec24d017e48a27ddc3251f7548ee1059164a473010405f816722813d263138623115202f47a45237837a06ec74a5235916a01149155233841e4592918c63d0c3a45d2917c1e103ce45d2916c1a1034a3a62915c8b504320e8c8a14ed9916e413442c88bb116e3d2c17b8ed8a09b41341e588baa453010c0bc9140a44f124c86f522586061eb445b52238fa61f5474b52218fa619fc8c3521fa43e1e7418088b6a43f1e8c45a4efd9dfa19bc45a521d841e084490dc8b70f3240c290cc8b30a5e18848774f77916614ec24f908e9d6b1e7c75a86311eed485e454914b11d2451a90ac395048e4472909c8bd1d3240ec0a4912ca42322a4096920f811245ea906ccc119a53b9e65a8c911dcd482e6358c7ca41330fc62d5207987e3152902cc19185d480e8288c02a3a72fbc601508797de3022844d089210d46ee5a38b5ca3872d1c5b14f3ba3722cc279ccb1b16613cd658d8b369e433c845825083a106)) (q (ReplayFast.packedGroup 6 0x22bc31b81e71151511e4568633115d5116765849911554a3e708928ea337364c8cd54439152044c9e19144a5d34ba445d524ba49622ba76cc85b1db14be6129829f25f14eee9dd88bea6ff188c9bf53a9a09a4ea29b7c3cf26dd498e0f99262a88323042dc91a0a39f22cc32291ce9b2f03ec6cb80f3242d4c3605b930ca59f1a6c967543f872a22faa1ed279116548c691888b2a4431c8491052278b6e114491353c99182215c3e68840a42b485445f522984a248a297bc25525ed503602e940ca6bf1bec82a86ff26bd4936393924ca0bf337c670905f27914e7e1c3939ea6974d2c45b5253a4a622d28e0d1d52381483e90788a8a87722ac04a90c8a8733a8474a5225a44a22c2a1bc86f21d150d642d90e6a86721cc8735431865a50be1978e94a85b16e4872542b90ae2302a14c4f721d9509e91190f4a84b22bc22c862f20f94bde19692f6a847321478754219152010c8a2541f91760e841af913a9c7310a471c541d91721c3443990f8a837106c8da9142a8331c3446054178b1215fa95bc509256d505606280c91d293b2e0618ecb1151504e45590c911ca4002a08d2f523e9503e5f58bf2a81b02dc0b39306a81740b445e5409a7e6418446554079e523c8480392df15ad4fe69fc88b9216622daa02c8ab2192239c7f3540398de50069ac8c811fa14ffe9fd908ea0372ba480d8aeaa7fb047426a88aa9aff22ac0318d7e9c8b162472253fb8b86170474b53f998ca0b8463353339b26364452f8a5d255a0474454933511554c7645d8cbd198633648ff92011fd64c7478991d1266638229fbc64111554fd61408bfea0c3304c8308c14a7e73054609829727e3428c45a53ef9826245460a520ba4163b129f6c8b30a5e4fae31f90eea7d322fc1ce93e89f3f1a947cf53e98a7a44729f3c7bd08561b929f2c8ab0f7a43729f1c2f7116d4f86459908f127643ba9efc11909c222a29eed18f128a4652826d04d115d4f6e45e8365029e4b6a9ecc5af08d23ed29a6d34d11514a3e7a9928ea7af093c35088b4a7ab4a540958131207537d66fa8e98a7a722c459590b51f832cd45a55331915a106c9985363915228cc9b152979c124d5c94b5021a0423f04465519b9eae466a9e8d1991bda44ba7e5cfcb11614f3e38d871f1d2d4f360219142a79722cc4488e971fca12748474ed1822a045c7688f56a14b2d448528b2b16693a2674488aaa09321bc82453c986e6232a7d6cfad11653f7e66f8ce120ce3f7a9e3cb41269e2d0a7ebc8b5213e242488552d1a5a2463c7eb9008a78b22d41ca90329b5f36bc6d9914ca36f46dc28288aca78702d405b8e94a73f0d9c1c288bd1d3220249cf53a990b64ea285ed0b1217a3a629e0cc7319d2321466b8f0f277f4d5c66353bd8c4a205c87e53bb876a48529dcc8bd075e46629dbc8bd075e44ba9dac3750ffe22f29d9c49f093a3a5a9d8c8b7042e455a9d7d0e111e2438a9d6cfa121ed4eae459849f22013bf63dc90f6a4eb49d477e88b4a2af22dc8aa88e922ad4bae0318ef0a75322dc9d4821925d622ea809c8b324b2404a9d4c8b705fe4552880ce0f1c16440445953a78c8242828c1d18311754e9602d8f989dcb188c22c91789f233e4477253a3a6263a9474c5385a70a22ca880c62124b245ca8c1d18312864402819c8b5048e40ca9d0c85b21d94e7e7528e9aa73b3e847d5539b916a22ec10c9046a7331a0c8c3539790b2212a88cc7b91f454b4e24784a125a64e4a926c7d324994446458911111da44629cac8b505fe49c2926c6a324994e4e454804905fe45129c8c2ff26d54e3e760911ca71b22cc2dc862121a5498e4598edf03ee4cec9314efb90563bea9c5c52f1f594e069c088b2a713497c8475379a6f222ba9c3c49711554e1631f8f76a7071f34437884aa5a7123c24b92d311514e0631f9218a6ff22a43108627115a011c8a3537d915a46dc890537b8c42189c89253798b7241f29bbc14106ca0d329bacef11b8243828dbc143236e22ea71fc49f1f5139be7148e6f1c7d4dce5ff8c1d183e428c5f591d2a6e322ac8648f99012a016c81d536f91824b0c45c871d21cd4b1696281b9116137168a48dc5228d4db65748aeb035e06d474c4f6f90b23dbc10c88baa6d722d410c839522854da68688dd522494d9e21590d4a6cb045408b88caa4db19149364fe3918221c47f153639e5e3cc49888a46a4af125429a842724ad4d861f288bea5e320ac7bf92f11f713eb624b8faca6bf3aa474d5305916e216c982535d9dfa46b48c34ee7904e1bcc9655303916e4c0c8b351f39166123c44890d2a39f121486c51b1a362473a97ad2f523e53b1676292f51dcd3c368d88f0c9fa34bd47e851d59e2e4752844d2c12111414678b92c1254241446044f2da5823cb28dfcf17254246fc5b14f2ba5823caa8f0d2c123c13b3e78b8ece9e673c5c7995083a5423c5c84151d79e2e475a840cf1725824a848405203a5423c5c96092029e773c5c9508f3aa37b3c5c95091bca38b4a849608f172389429e9508f172582429c61751c7a5423c5c8e3535ba5423c5c8df8b5c9e433c5c9508f209e533c5c9508f289e633c5c9508f309e5f3c5c9508f2ea3733c5c95091b9166d3c9e7928f26a40346c49004fd3a3623f4a845d1b1211538268d88e08a3ef3b148fb51f59d8a47d2787d2f51e1d3b0e97a8c8b1d85) (q (ReplayFast.packedGroup 6 0x53e2a8fc0d121a154762c885971d35546e3339220a0a32d045a5531d9d4e3a6aa87c85b115d36666cc950e9fa3480c9024e2d9c5a45daa03c803100e2332766c6fb1d3547468e88f12a9f353e476694069cc33984a7c8ecd1fa13b167308ecd29f23b12a7ed4fd26394cb6a7c8ecd265948167309204a3af53e476691d720a146fe76694f9237d47a673091e89f6339847d850839d9a420a901cecd29f2480a79dcecd29f23cea8dececd29f246f28e2ce6129f23b348eb91c4a38f3b348e3535b9d9a53e49ad4f219d9a53e47904f299d9a3ca2797cecd1e5d401ea7c9006a37353e476691b89e4f53e47934f25a9f23c945888b289fd753f47f54f13a9fa3c4aa8cce611865545ea7c8b0caa2b53e458455139cc230d2a88c09522293dc62c59184a50b1eac94253d9a6aa4f6282ed05d1ee23efaa87c05522814a4e2f89292a1c70254871550da36e43b2a85c1e9023650ea853c8b505f649c2840d4f91cc23b34840920529fe429a98fd4fd1fa64c7aa84d3b51d4e4c4a756cead1195470e8e18f3caa0f230442c942caa0b439c4b49488aa0722ac3de93669beb37e46ed8e989b9b37346d98df4a27f22d41d1913eaa0323043899434a9ff4fbc5ff54fd917253f445e8d4110fa350aa7ecd412896350a730cc291cc230a445c87111855398645b82a51855429659d90a4a47f0f0c460904d247e25ac8734e679cce3982a7dc5f703b222c2a7ccaff258a2c029a1c8b1165a2ce49a154f787be2302a7acdb11d3153ce17d9362a52f31cc94b54f1a77e335aa77c6a70d523a5aa76cf611fed4f3617f93cca9c30bfca704ee19176086477054eb82e24972a74d1d329cf46ec84453c5916a3a6402493c4a9cb22ec10c94e4a36b46d402988aca9cb0f0c89d54e38432443aa70c04904e1537e33e86e6a273086489c54dd9682075c5a154db83b22c545a18b1f1f81536648982f29d97297c52e84dd09b623329b1c30b01720bca8c3cecd115629249888f28a79f3a5c9e79186a7c7516c38e870d27c60bca798cecd1e624d8a766ca1b143a3b3476588aaa8eb2c8459a94aaa58b4b14a3a88b2a9af4d64605505b916e1eac22c905aa52f508c94b53358b6a16dc74b4f319e623cbc99a8a48a9ab22dc3cc8ff6a0eb41d47f9509f8d561ab48bc527f9162192c93f4dab9b5636cc84f54d3a7665322a68c8bb1d32085c7c754cf9152044ca5f54cd9b6652faa65c8b30c46434aa64c8b30b72434a8e5cc1320aa3052950cf3d16962d829afcc1326be3052a62d4c521e14b0609f915aa2ab46246e491549e2f22dc22c94c69fa3475c7e88f1725824a848e58c829e7b475c79e4ec5a3ae3b12844d1d721113cfe8eb8f3ea3bf475c8ef4eefa3ae3bba840d1d72101480e8eb9202a14f475c85352b991524da495c54c7916e216c81854c592a643a2a61c8bb1d2a04fc92ac8bb24aa40ec7e354c19f22437c2df88aea5df0eb4977546d915e1164a3654bf9152011c90b51af8a1e46baa5ec8b30a72425aa5dc8bf063652e61cb911ca96f230442d870d21e93e0e46087131f0552d6460889129671c7487854b1a166314296acb4f214a42d496a53b5a76a423474c51b3a36622faa0bc425282d4d3e9a788ae9c731aa471c54af95d2169c57552bba57622baa56cc130dfe3052a55cb4d162a3ce29d1d08d274552a635484290dc1529e1cf92ff116949e62d588b30c7e4e0449f9278a5db192c28a85eea73f337c670880b273d3b266098c151d924bb2a52d18b1256441a8dbd1b7115d4a1e70d8e1f250d528e45784510b7e43b2a50c61f0c562332a4fc4250b1215f2a4eceab1d35526e44885b924d94e8e9da93a2a93322f498b83ad292f374c898549591763b841ca8dd79bae44eaa49c46721b94c5e98b88bca22f0e744564dcb9b96445a9dcc8bd02aa4ee2a48c0952809523e30e863b21dd52362de85bf1d2d40de60990371829522e289911aa9132304a2d90f0a90f41341e190f2a90b22a4272841722ed475e5b7944716d947de8fb91d729062b7a8ebd1d715ed520e5748aeb12062b5a9cfccdf273e3382930c48d24c1520645785b910b611648db862321d951fe26b84d91d354546459863f0a7a423a6f5cde71bd64542a3ecdf91be645427a3c8a91d2a49dc7a3547b84464592a3cc5b907be2302986c171261951de45482ff009a4272a3ac5bb115d51ce24984951d2d51c60d381a3119551be45a82f704323ba2a36c8af10b618bc2de9428a8d7150c2a290eca8d333a4a33cc5d19ae31cca1193bea8cb2b0c8e088ad15e62bd496f8ad72391518e8b1934b05fa22d27bec8b90e423df2a30cc6f18e242cc62892069fdb1db47f6545f8d0e22e2a2ec6851171516e39288b8a05f1cac81754598c82423a8ecc3e5117d47768ee91d916822d0c59c8b2d120a2caaa2bc7990e261e4aa2ac8af10b249eaa29ceff21ae0f8c460545181823cb6a229172a6af304c60a90b70e0a22d2966d2cd116136b645d9137223e43446d6903aa5eb4bd49ab4ec39d864d5a8facec323e93cf679e8f2c9d9f3b3c57b51f7a3ae2be29abd35723ed3c8e9ab8cc8a39b3f446358c829d8b3b1496092a11e2e4732795cf2b25823c8c5fe544f9e562fe29accf2b17ed3f467e893589e1f321c7874eeba36a3baaa26cecb091222aaa25c8b910fe0f4445854499d96126c4555447a88e) (ReplayFast.packedGroup 6 0x66477855f791822244a805093a12622fa8c3c8a91466461a82dc96120b557d66109512abe7539c85a88aeabdf22bc79d95eeabe3428c5f555efa16a539aaf6d1c12ae5576e5ff90a32a75414682888a90c7e511caed9037927e43ba764cec91d4e40da815ce1720554f969aa94caa5674acc9f251bf8f563c5a7a0c88b0c4a43ba7f5cfeb1e8143e687c895b2011444e0e99112a0a322cc311848f20a1573eae788b2abc3578445755e39ed2578a6cec8b10c7e16ac6ce5555aaaa297a946c7c1251941ce4329538a67f1a143e0933eab3b0e74ace51c3a38641cc8df55eb88563902a49c6450a72497ca399492ab3b0134ace526188524982a9cc4572a7157a66378f0eabcf513c60555e598e23c3a8d2c1bd2349578e21286e6abc311643118e5e9b3b22c428585f11b394a2e3b4928aabbf3da494e84252595398e7318e9aa553497c95455dd896a47caacdc4550ed21d126ffcdff2b353c6e92f8f1b1d2d576ea2381e120a1576621286ff25953c6e214863f1e35575e9b48e98a14f22d412690a6abab16ac94985dcaba74df487655d1916616e431191f2a32f14348c05051916616ac31f90d8a6e74dcc8284d9d9b3a24dc8cb53d3a7a6556aa3fca5f28fe2972772c8a90f561044772533992b64ce2ae7cf2f1e62292451991cf8c46473aae6cf2f2391572e60595c99842545aae3cc4f240d571604b914eab8713a452e55c1809a0bec8a4526794be499c52e54adaade5464a5691d3278e539aadfcbe9295542ee6cc8e94a297452c8a392171f2242ea8f4c49d2766497c8d74f2ba6ca4d32aabcc5f18e547fe57481b315d552ae84390a32add45be24e95b6aa2353eca8888b0a9ab1e64a6a893322dd536e0f19294a6e72cb4458937329b652aaab8d57115d14e8e66f93a319c15476574951d15d553f679194fd19ae3fec67491ff2aad477e8ef8f2a9ddf3bbc79551e1a3be478279bceef23c13fae7f58f36aa27544c8f455bdaa263122a8bd513188d3b3e7679516a3ef47dca8b4f3f96ce3cfaa8acaf52a295166a2c88b2a7f74fec4595547aa8e22caabbd57711655506aa088b2a79b4f3445a5505aa0a230275dc39d116a529c1cb8ebb1fdd526e24b949aa51f382c947519b9b22466a9aece131c2a4d72ad4d5a911654a1694288b6a56f14b495b5279a4f222ca775d1b71dd54be618f92f8a4af1a7c92b4f07a8be3c1a782d1b71e0937d66e78df4a113011c08981a500b2448a890d121211156ee30e8fbea52f317494b55b986fe0e047ab55b78f324ca2aa6c8ab26ca5534465534791564d949a34fcb9162170c234863f1f954e9645581132749564e52f8a5d2b264ab2a03d40719c156d602d81231de14e9e458846b274d56ce6398c4f18b956c61109164ab5f3d5c77855ada88e07848b95287812e43829add35b2111438e1c0837f1d31554eaa98cdea7fb22ac9fe90e2aa6321dca9854759696470aa85d50b1155567eacf94749e7b313c62c51bfa37e3cf2772cee5115154f6a9e9286a00f401c79a55ab9e72557c80354a98f7252a2890cb1526b53a262338e88a44b22c443d846b0c961454912511fa23e237c8905465a8ca5452a8ccc1f2a3156a624286412aed5696454804d20865692ad3cedf21dd56968a381e121dd568e31f93e0ab433e449a6559fa0e62d2aacec2fb04e1381e703959b9c06232a785d45f1e15566617b82f2a9b7401c75594db26d94bee52f812314b944d645d913b11f644d2a2cc5ab28e65162913c465244d457633486ef22b9555652e81252aa94176457905d25f6464aacbcfbf0dc9565642d88c0a0e742d45965589ab124222741ccdf19c23a0c1c3838520e5564e755947eaa472d045a181d72a4556460fb90e0a6e72cb45a594ab26e64f1aac7c385227546ee84491bb2b1b2d045a193c703b2075c854554f8346553aac5cf2319ad562678991baab0f557c8de5585a58e4d02766cc13182a52b47665373a5ae401aa93d52722f14fbea8c93ef26e5560e603956ea7ef560405c93f6ab035114060908eaaff51140ef908eaafb04bc9ea557b96ca3cfaabcccdf276a3382abbc5ab0c4645d29fdc63f27f64f82abac8b5009a54daab9caf32a2955c68558aeaaadf3074a8c4daf9b5e3a62ab6d1c9200d554eaa98ce0a40b401c5904f13a00e3ce29abcc13182a4d5c38188cca183430478954e9a9d24812ab5d1d326be4812ab4cbf5180d559ea2f86e2aacb3164ab1cc1d2a32310aab0c6232991557e5748aeb26da3a9ca8e555d98b2500aaadcb611e7955668038b211669555e704931eaaab049c4655553870a0e1c74c55518c7e457aa84ccdf2a123382aa7c1e3224948a602e80b7245155360f58ef0a0af415c82e554b812a3d0aaa4c621115d551ea399540aa8b3a5caa1c467244d5506322909912a2435a901d20321024814a9fd0b717d154f64998f4ea8135024a9dd1d3240954e63b4934aaa6f22d417d9142a75f4ebc455542d9182216ca164e7d9cfa3a6aa9acf571f3141ee457886520f554ce5a094fb168554c63238eb6aa5f22cc2e293eca237143c88d552d85ee4e6aa86d13b226e4134a86552b915a161427f918aa67322e43b49338aa5322b42c48415209d548656b9520aa4f38c47b150d181ba036c8685521a38e5482a92d08b263d4a1622c9284aa4753ec74c551f81a6547aa90d0072632))))) (q (q (q (ReplayFast.packedGroup 6 0x198c87f5425891618a492c93551ca6440a87fce7121fd528e1ef960d1181569e91190e4a0a723047b59052a4930de41bf93649baf375c8ad548b9ed6522a952d2a5249135fe45580631afe569c77856038c52580a8a0c0b72281566eaaa88bb115e188428188652b3622ac1ef88c126f216e4a519425115239948d987d324b222ec45783df118216e4a1288a92b3622ac03188652aaa0ed481794a71036447445a909526c21f4c3ea93b329e60c2ca2d95051bca22e2817c8bb115e0f7c46085b90c424de443285032b3622ac0319555076a40bc3e688bd25d2588c2b29106a5d347648774e65918216e445d88650a0640bc9b0881b11694d8646085b91f064394a2d94f2a05f40bc87256239dbe05a488e8187033e18fc0aa88b0ab3722ec45788650a061884aaa959b2946588c9b085350a6649649a49440a6c322bcaaa959b0c4216e49b05623915e188445d88650a06566ca5183b52c4614d42998e6525d1588e457959b2aaa0f84b074e65a94e24849c7559b87be23027b1cce10fb63d8a6fed2231fca43928d4cfb123d537561e693649bbf05a4916819ea85f4c3474a562d8c5658b2b15c6210a06441a9ccc4570bb937964558f8710e637949cc50cdab5e43347984f6399c254243ef8e32a21316248844f7d90b63d3a9ccc8b103ee4a1a8cac76723293de61128e98a1d31214519523da8be44c2aa2c2572a893ede45d881b0a063eda7c1c8c10b7222447c150cda01e28ca801c8c10b7257fe42d960aa7fb22ac9fe95fea0a721bc82956158c5258526f1c8bb103613e43ea8fb6aa8b14bcaa2543391821714a194fef917a05549db554587be230445c870d2a8a3fbcaaa8de3200646cc18d88bd10de414c86683df2aaa230445c870d200646cc91e8de3063622f443790e907ca3de2866c8ab03ee018c45c831b117a21bc19391b3041a49d418590cd21c23e8404b8fbb1d3a3f949cc86dd1ef93de64548485118222e443786290e1a3de477f50039fde378caa2900307be48f445488c107ca403a801c8ab03ee018c106830b250e4eea7bcc7c10d0a3de480184c10e5a1cc47b14de3aaaa48f445c83df1176230445486290e1a378c2dc88ae9bc7230442b90e523b21f543e99615a6aa45ca9b0d1d92c0d48f61ef88c111721c3491e886f2aaa50d4457523d917a3fbcaa283df118222e438683b5247a4d84455961500c607dc1858261275e025caaa8de3115e50d47c3962b2239378e6f1942ea6c30f7c4609555115e4d84b075615915607dc03188bd02aa0ed405c830b275e585414280971bbe584474a819f065e37646ea93b7037e46a2b16c7a92c593fbe1ef88c111721c34aaa8fef236650b445751958ec63d7c20c91949fdf49d41ef88c111723fbc4548629076a55146fe88ab00c622d43d5830b2b3607dc20d901f2aaa0f94732848f2c4640649438f9f2c4a43fa732c3df118222e43868fef115222d46fe88ab061618a4aaa9275115e16e48df8f2d056a0b041795105a19a0bcaacdc8b508361eac38688bb10ae206cacd91051ed2399445d4dfd91520f9480750499f3e515a7f7d55507be230445c870d1fde21bca1a88ae9fdf3fbc8248dfd2a8950d646085b9286937f66fe88bd02aa22ac0fb8063076a0f5c1ed80b906163e646f39623022e5534b094dfd917a055445581f700c60ed41eb83db01720c2c7cc8de7022a045cb098dfd2a995596a00956518dd3fbe7f783df118216e44574fefaaaa0f94b038621115d4f260b494baac3f49dc1795049aa8a0f7c45c95551176412445e8155076a0f5c1ed961f07ca55141ef88c111721c34aaa88bb10ae41241da9275116a4f243d28fef117a055492b8f87258621ac436883b28be4b6c8c1880d20da528431e935d2649495e1f283df118222e438695551176215c45a8fef0b9643a492b9222ac3f22ac03181f701720c2c7cc8de7022e587cb1493b71bbe55361e692872a9a06ac0cf4fefac0e188445753c9a4ea0f7caa2955507ca23049e485b9115d4126460870d2091399628090eb1cca154a9e4c8b51176206c460885711721c349e4960721ca439c45e87d30faa4b0c0aa947325b63fbc45d881b0832104c2a08e9721d6469c989562d9116214c87e562b9bbe5842b14c8bd02aa44b2b13cedf2809551645c83df118222c443985c50e1a22bc42d955521cd4926ad390e09bfb22f46ef8de1050a44b41798dfd25293bfe31484851dfd588e93a8ddf041a22d43cc9622a06f05dc81b9248a97305a4a5c54298b6a50a27a9cf532a8958460bc9610ac4b529c88e5623916a0a1434e86f7256b4ad445a56218b3a3b1ab0fc36b06e25532b0ec63921dd454e08b9152ac3733c47045619829a4eda8cad01d209d46368c6919512aa22c2b0bc46721ed4cd6310933522e53f067e0955aab5f470486595729bcf22ac6f395aeac2b22ac6f395349bdf517c87b4de79bce37bc142549191560444a485613917a05341b292daa50f22ac0bc81751d2a4334943561182ea3a5291ec0612479583e2dc86212c0d583638688b8a59f1f5c967560ba1ce25ac872560991560444a1d5607a2e624f48774f2d83be3cb2b02c6232c07123c8b9560196963cfaaaac3e7117d438e52f8a5d02464ccc8719554ab974d64ae54ee59152123477255ff82463a62af6cf312bd957f602682fb228d57ee235918eabf3) (ReplayFast.packedGroup 6 0x22aa8d3d1a7117d4f261d793c8a97352e445f560fac1e22ca93ec48524f9580eb0188b2ab6f1c24adb55fdabfa22a277fceff11655816b0288b2a4c314ec93051cfa39e22caae0d5c111515676126959caa7354e445b4f419e8222ca8dfd1bf116d41ce83988b6aa6320a4a985699918243cc4b290e4a7bb4f7445850d7a1ae22ca771cee31181469615391a4acc3090cb304f5b8a723d6a993d327117d41ee76f907aac5b2084b16523984b248e2796d5551e59581eb0388b2a59f1c5c967530d84b64c32abfd5552afd550e38795429e3b3c7463255afab5e519291ac8b505ee48d2a1bd4371181402e7078e15118221bc805569787be22fab4acd8f1b164db2b49cd951b224db289ccbeb0d862fa276dd04d10b63b6c45b891b2271490685f9148a5c3511c31192e0a70f07dc9c39240ac8b13dcb2254d5a9aa22dab48cea9204e408c74d904d1c915a3e454811101064d32b46ced721cd523ea4788b2ab7f56fc45a568b872a3ba2b44cf0f18de31c48598c3b240d45a68269188a9eb53d44605335a66a22caab6cea920215486a90956c9e333c640a3560bac1623027aacf5522d15a1e45985b927c959ce1b39672aa4b33946919524a9b722f489888ff2259483e45483631eae483c0f294daad0b01646ef55978c7615dcacb511584ae59b2a38c2dd28e136fe34292729b8f371c6df91149b9f373c6e19114a07f46ac3e0903f29b15a0e10b91349e3b319c9fc8f1cad0316e442c90f2a36b46d4885567f91763e440449107a07654327d2c4f91f4a156c883567d89be3a6aabec2bd057e44ea9ead3d52afa04a481d520fa97e483c81d5331915a13dc998567b830606048a4567991760c6c94a8fc69bd70444907547da8fa37ac8965677916e0be40439188aceb081ca3d516b88c645aab39d1b71f8d59c610592f6a20b0c2c882566f9eae07549b250d7a1ae2544847566d85f24d8ab33d667118159ae86e811909a541be45686290a5e41bab34c8c111221c74b33d43312d24cf2b32d223118143d62dc885921e9598e45785b9115e140c3109454a34b021c8d253799f224de2a71c8b5072a538ab30c2272345597e62f91f1282247e49008feb23a238246748cd7277e508cb2ecf3d18e940a640f9028a6773b7c0f981f711664cec9f0565b91661214a655659aae6432ca32565782da14f4459556d95ae22b456090cb2ad9525ea4b9198acab0e9c1d59364aca71dbc3bb88ccaca318bca954f6d918216c44388f6cac9f42cc61d4d7f917a35fc74c4f5b8b923d6ab26c8bb1d3208547c7564b916616e490c5649ab3e556ab23c8af2c8b18849d04fe78f723fc2b0cc8bd1d3240ecb0c53ada75a3f9a7e4c7b91f91590e6389400ac8342fc8a2563f9f224c6c87653978b724e5ab1ec1f72921525645d821929294e869d088aeac6758cc4575097916658e484b563b915206849168f57285f02249a650cfa19e50ba993c3b5048e4c9ab1cc53d223958de45d839725834b0445d563590b2488c42556338b72188483e5631810e4d32b17c8bb072e3e3a823d155208d4c4e24e925ea34f0ed4a5c538390b24e0a954c5b91d2e488c27e92a8a7071c749c15629a5fe4472992c8b324be425a9aec63b0c8e3b1aa76cec729d9379e1da8de6a9430ebc99351838a224aa292bc69d28ad399e93d8e671d353e6e7cd88c0a337511c310862328ee22b2a7dd4fb2335553645482ff1b89446e2d6911aa5ab2c7c9a18b3b25a9379eacd94b91159406622c87ab0e89588e7ab934cab3f3cc48ea8adf2ae62c848dc959f115d553eaa788aca5d33e448bd55a3a4be568a6f2cce9263f382498f5361915a14bc83c51c3a37a470a817cb2d26b5501ea038cdeab2322ac04b9590a23f447c45655f9833657e2732c217245947664558a492622471a80fc8a90f56407ab12c3af1f2d4ede5f495daa63f555498f5251916e1c54928536da6da432c456507b9f42131c8704dd39bb6374c88a4dc18c4622ba6d5c8b505ee4daaa7ac5c521e1449e893936929e952d6460886f29694e469c888b4a7fb22fc1d98fbb2185498e1509488a54b0e5c45f55458e1a22e2a7eccd129fa22f2acdc2572b353e6e1e78f9aab3755541ef88c1115e566c8d9942d0e1a22e2acdc3df118222bcaaa959b2c1a400aacdc3df118222bc2dc959b2aaa0ed4aa29095254a551445e83df118222bcacd9555076a4a0493183df115e555446095450b7249b2931c8ab00c6498c185960d286a512cb0980b927f94a9690a88b4a7fb22ac45e93751de2044c7ab8d7fa076089489854a3a4b2583aaa2c8bd07be230445785b90c42566caaa9545076a5114a5188a9090a11644558063061635fca5188a9090a22ac185944507be22bcacd9555076a4ff445c4d7fa58622d41ca938f1afe4a946d58dc1207641eca8652c391521eac20d9176a7fb22ac03188bd1182216c3869433286a22c4a25815503ee3e64b0993d127f9528ea2288bd115e18841ef88c12b3655541da94a31162055445c870d286a4b0c7c3961327a24edca2f82272c4a0f7c46088af2aaa16e449e91d924315896455806303ee3d5ca488f991c9a40ec6ef91ab1f42025c7528fc32c223d7cb12852f1de9528e1ef88c1115e216caaa94a3286622e2ad3c8c110ae569aadbc69d2b6d49f6322927ca1ff047c0909294a84b22d43d5841b284a)) (q (ReplayFast.packedGroup 6 0x22b48db954923153a2674488aaae9723047c1896b2bed5d267b588c09d7f22f40a783651d7d505ea4f8945282d5a8e4568e0f1c16206c20996a2ae8f297c52e933327be4d7aba2c8bb04320e5418d8dd71f1e3d0ca705743a88a077c847534f9c424d3a91ac8bb074622dc10c92c105ee48d47a59046ae8323043869434ae7f085474c4de5a77e37928b1d1a7117557ee43995faaa1f22dca879162a16322d4026839d05f60934858573d91663f94992573b95ae432cb955739a5aa55ea88bd117212d5cde21682831f715cd61d383ab1195409645d831b20495486a908f38aadb55b478e5705ae0a319277ec8b90d0a3bf28f2c8bd044a0d8ca6d51e3a3c64794a7f8c0aa6cf4d9c45551c99e6247228aed15d11695cce73686e0ae63018c18593aeaaef123cabb572d95863ccca32972d2b9d5cbe45f839d22393ae6a258eb8a4ff49fc45c5373a6e6556ab96c56d0ab22b5c575972b95be55cab94c4871465553645a88a9009a0bfcaa690bca7174e2c45957278f9a52d2935c63f24d55c9645a82512799538e74d8f690dfe538ab91c85926de22f49c188b8aa0b512ca2d83bf2a0943168a390b121895c861ef88beacd722a4b35917aae3f14bc29e94bb11595c761f288beae370f9c1f2908eae3305c4a5d5717836e163445657159d6a3efab6bd16726965b5a893d1471b8a449ab89c7c11ea619fc73886e0ad175a2c45a4fff916619147ff4ff7916e1c247fb57118f7219fc87b56f1a10e5bc2a56cb39169d560e5ff90a32b055bc6b7894acae1f2ba457585930b32233298ed4af263941c64389070a74f512c87b5437a86e2302756cc6518ce0b6475696529d733ae40e293a6ac43588445654aba956310a717ce2f0dd5585e38f9616ae1b22bc2dc9068ab63081cad8570b98ca0b6463357098a06154ab75d1b3118252d4448871d2dd55c1e58a91c2ae0b594c6335703a9ba564ab80d4dd21524f1ab7fc72325055bf682683c32d314536096808922995bee91f88bcadf322d417f804d24554cc6456853326615bde7b59436ac43106c8815429a85222ba7c0cf812c4138de40d90eaa5fb22b431092fc9cb722e462790b318b231cc637942328023b0ca7e4ed19da20dac1b89364a56722ac32284972565395e72b8e5aa1ab3a5c8d69260a1572bac5748b41168654cc30290aaab1f22ec10b958e9cb7396c8344e419c82435471b8e9aadeb140cb5150419152511c310904122915bce0a7912eade353fcab756efad9e539ab76d4b511795bae92288bcadd3528445e56ad980e55bcb568c14ad9f54ccb6754a3a94622cab73d3e911595b9618d90c29bcb335c8fd8de49d0b1b8474286e8a02b46cc3e69014adc722f41d3835f29b552ce460912f1172512ca5956e1915222b46c58d8f008e449ca5f56dfa04e5adcb6ecd93285d5b6e3538fc8a7ff18fc9ff56d98e1a22e2b6bd275214d5b5645492810c5e116449c92c2ada723043e69506ada322b420d92fcad9f42d49e388b11d4a537474c51979016465a98ed2e5263a4db286dc8ab08561f04325846b21b55b361869364a18b37148629252ab7356e49b253cf9d2e19fc9e750f9a1f222e2b65d0111d4a3c72b64c8bb042e0d8ca8656bdad7a2302b63d2232a0d5b167b594b4ad87230438b95a6ad83230438695a6ad7f097c6cc56bda4462164b4c56bb9ed23fcab5cc2f9285d453e0428093229d5ade8139682ad6b41341e19432ad67512c923540d84be5032a4bd4971d3159d6b3a942e9b6b069402c8113008e36d489156b1891a122c91156af87520ecc4655129860e0bd4a6c4de99bd244a281ec8bb041e40f28dac8c10e26569a9cbc8b5073a013485856a9a09a0ef48794f9b91820f0c18e8f9a9d7b22f41e7831d27b55aae35487b92d561c7475e879307ce22fa75ec7871d79487eb4993409d7b3af490f87cd117610a4b544ebd9d7a22cc90f886f0e3a10a4b5488bb272e22ba75ec3e5117d487e45f853b07ca22cab54d6a9116a5aac35488bf049a487c34287b9072a20ac45a86e10dda3af414591b4a86f21bca1b895321e15ab6ab794ad0df6304ab55c49f11660f9445f4e23a802571eae38c70ad535aa445f83e511654cae2148fa2ad53127cb5490c711221c7424f932b0d521a143dc86bf1c4620ac37656a99c1e382c92f56a78b7222bab52c3c726c950763f387d30fc65a8a99cc8b908c61da4439870d26725072b41c8bb1d3240ecb4156a3915a496488156a1ab3622b27bfc42b10563dfa92bc7bd24ad5a7e0fb8063033d5a7645d8397204d50be4548f57285e3a62a37c8b5049a51bab4dc8b5049a36aa6edc8ad0282068488f559f91824d24a1654f98892117c86f55219e625482996d32d29f222b2b02c3ab2529512ea2588bd10fa22e2a31d46324ea450aa0ace1f1c3a4c44a3f88aaa49f3e449274fe79f423f9c45c53c3a7865054b0288a89d9f3b3c57491f71e662b0c560890115d5483e1b2920eab2f15e4acb54eda9da22da8cad1951159470e8e188aea30738348c15051a0a222ca8b7c70f22dd517618591ab28ba3ee2790cf212b3d444645e88b1029e44446ed92daa9173834a4556499e425922ad1d5a31165379e6f388bea84b50944565615ac2a22caaf1ce192bc5524ea4988aaa7cb4f94459503f8f7240fa9bcd31b26f15946b2888aca943528445f563dac7a) (q (ReplayFast.packedGroup 6 0x3a647a19252af673cc4b9d8ac2a4a70bec92957b1a196573478956e995ae5ba2bd7d31d1e255e9eae4951729fb53fc603548391560c2c9d24fcf9156025c0318f57016a3f3abbec8b5050e5df28c6d205263247028c7d18f0ae24632770d1b70a0622ec1e18ee0ac4322b440d9620a96714e48d74ebd917a0c6cbba903b1d32053c75e94b30b7222ba709ce111c26172cb0a5163a3661f348b1551587ca22fa798cf312ae65454a4191c8acbb32f462e91f1282222ec6688c592cba597ca118cdf19c24b8ca7e908d2f4d408e811964caf5b2c5445792a12ab642d45968f12af574decae957a98b564e02b4bc7cd2d2e2302929c04924a55e9ea0096cb18dd5e96ab98eed1e5d5e8e7ee9436af431ed43cb8792af3f3c4c7768f38af3b0cb41139316af3722f41d694daa19b3cbc8668a48ad4322dc4329166a64f22fc99396a0af2322b440d9790ac5758ac4565799ae0e4d0a759ceb30eea1dc474d5797916614ecaa057958c5e5b42bc9d1c91e255e4620996f4af1f22e438f8efcaeaf1ee4bab50a1916218fc85050179166125c80b578d875e377abc5cb352c015e262dc83df2aaa5af27e0cbeb116a5724a8b9341180e5a4ca6e8bf3240a3f02797cf2f2ae65454a4195ccadd35e0c56f95152e762b0cae6505ba0b622daaf6c8ad1582432caf65739a38248148658ac2a0b719b4432905b25093c9e7939738af033cd4b8391dd1c7e5e02ad7cf352e0e47749a19780a1075e0c84155179846545aadecc232b79544e6119512a3c73084ade544fa89e478abbfd44f18194d669ac91e29ddf4d646064f3f969a3cfaaadcb4d2ab55dee59d8b4e9d9f3b3c59156319d9e2c92792cecf1e4947de8fb8b22ae0f47dc5924f35a3ee3c92996d32d1e693ce69968f38a3834cb45904f319e6247028eacf3123a93cbe79791c0ab2f191cacb57859c3a5e12ba2c2472e893c867909706a06f05ec81b4d879b0e58c291ad23511695bdeb7b88c0a0e322c445e8dd32de55b16b6288c0a79f53bc9e753ffa7fe22ca76dcedb1175470e79091c2a30738548c1516f8d3a45baae7d5cf116540e681c9070aef314bc31d861f0c355dbebb788b29df71f6477d56458b92591295dd2bb117d55260a09548adcb5b9445f57118e365c42b98d731115555deabb88b2ae335c6445f5727ae4e2302820c62320815a06b4088c09bd737ac45453bd90c24ef28cbd19711795b0e70996c2abc7385caf154c5a98a2302b9bd0932e6d585e45c87bb2c2d5afe06596bea7934f2445f52618d3e49829a7ce19269d59665ab8f3123aa47dc4558a492eee4c44b2c97792ef63bbc2d5957b2efe4cb49c08ac2a37322ac524931123715e1e2978e452e114ca634e9328af0b391427f8552ae43514cb9088c0aef75de4bbd55cf891a4402874d0e914913fc67f888b8adeb22b431096f49edb1f347b6546595be5c04ab95453917e2c54a2988b30b72519429795cf23aa47dc7928b572f0a2fac59191dd1dde55ec96a96592f0e22cc2dc852f2b9e56bc56091d52e7605a4310841b049a555490c9381271a15942b88b2d091a122c59c96e9169e3e245a1961507be22e4b4c900b0b9e22f4b128552af0f28ccbbb95552c1d5196a2988b30b722d5c5618f3323ee3c9458a8b2323ba3bbcabd92d528ca3cbc7988a4914665554b2d5739a3ba5ce2a29c3e5117d5dee777977b2af55ba68d98f6b2dd15e06abd8eeeae735ce4777577b964a4d0abc2d78515863ccc8fb977b1e6e2d5c1f288beaf0b5e148fb91d51e5e3cc45248a332f0222cc24286290c8a14bca2957859e4a2c5459191dd1e6e5e045ab57839e5e4752bc0c3e5117d5dfe5928b21214938fe4588b2b216a52b2b80d5332d2a52bcb80548b8b56384429984f7291549ae44886210b5649ac7ed8e3f1122171443893b32eda1f5c878577d842a4242bbdcf2523ba2c5459157799e4a2c948ee5777915629249889082a0e323048d994311f7622f483888baaeeb22f418d91e4aee722e43428f54aee3511c0f096069eff14e47bf576f8a7242627bfc6451efd5da64578459274157ce8de95f2a76f4edc45a4fc59f8a22e27cec3e52aaa4f82a52d4a511595646455830b2b214c067ad85111df646dc9808f9d2ed14f3648e93cd1f755db61ef88be9df7144477d4e2d9f7e233441286ea9c5738ac716503da07a433a77bcdf322654a7e3f497029c5f38bc94f549f9056527c77b8e9aa05f22ec45a88b704320a8482353ad9de246ac9d655f3abe640ba9e6c8b504324f32ac8c8ab00c65642732c8ad117604fc0b292c11cca447a854d33325f642a483b576b8b9e3e32bb4c3672265518690494609e3720ac78d576780b23932bb2cedf2c955d8e4558e991eae01547cc5645ac8a22babb0c3df2aaa400abafc8b324be473abaed2750cda429a92bc4971122495abadc8ad1c8a14bc31090791d3610647c69759a09e46dca53915aabaf22b4109839d2bad5c0e85f804d22054366877893f21b14aee1cb816921854d6ea73935b25765c0aae3cc3b2412571ab18c8a924ee58c2717ce2f0dc15d5e34e95deaeab0c6c12e820928f55d4e5748aeb2d2a165ca8453efa7de55bab72c3af2dc95d4629e90c29b6736a46d98f98a3a7516c4605519aade5464a7f91d2ae9f22dc38693049da722c4325850f1da55d3646087232ccd43d643790f4aa93) (ReplayFast.packedGroup 6 0x3cfe5968b352fa63cfaa8bd5e72a2d3c3e63282df18cd5c0695097012f593a765968e9d11614246a9194e6a43f2fac90f4dab97e636aa7e0cb2d11622faca6b8fc12f4e4b94bd68bf2a43f487cb5692e51e25487e5f588b5180e5ab4ab7921f1e25378e736916ca36b22ec19188b5072a093481757dda40a5f726c0d205200d47c616d936ca59b02549664dabaefe5e9a74ecb1525223a727d2cfdd2ded5f66460934920055f4e58a8f129d3b5eb4b8092a0ac4322b428196209b4722fc19191a69e1b23043e69680a6fb4df48c850c1a18233c47864daf916e08641e19188a7334644b868f911edd391e45b8e4727315d9e6c78d8d11563d5c05c9766a4431a6c9105063a0c6113c3a78744af831c74be04db18f7e3ada6d3cda71b623e629cbc8a9116a01341ce93971b5e442a6cfd65b0c8a28cc90c8ac31e61463656b96e9238e4632856c58921595f5e1ef97d69b4354eca6e9533239553a6b6794e8ac0719145244fada6864b5493c8b16aa2f57249919516afbf432c90297dea78331749e0931eafbf432c5ab88af24f22cb4beecb352f5950068db94a49bcb31748f68c732822508c6f25461a8c250026e5c8ab116202546e557d782fa22ccb2b97d711822244bee91732fbe4ecc5ab8171115a05e45608f332e765c1ca9793432af656bc56b8fad1492432cb018a33115622a49889649289e22c4be68bf52efe5ed48778b2d1b42367c6cd8da31d3a22e4be997d91f4a32fc86588a914663b7c85188bb1b5622f47fd8cf119a2313c45c878b0f1e1e3445593110c76191c5248d2323e223044488e9d093a33c48518cd1117a22a462788b90f121e2c3c7878d146622ac69190cb1b0636048da90b31bc642448f58ffb063636ac8f18c5d18e647d48fc931f19d2335c9df8f0f18de31646218c4518720be4a2193cf276e4ad4a4897750e6a39a474c51f1916e30ec17c95c918ba47c46218ebd2fb60e5410c82710dee4f3c752828917fe3fcc33d88af162a4f1c7e84ebd99a222f476f88ab1ff60c6cbed93b729225dd41d6830b29063af474c907b050a4f6ca2f93a6afb3595c74e817d2fae5f7445988c1112205e47d68171115a54bcb0188a911725f4c66888bd189e45cc3c68b5715823cccb9d9707268655ecad78ad71492432c51988ab26225924a2797cd17ea5dfcbda849d1b36368c5f590872a3256f462e91f12fb232f465f93912b4e22dabecccf11152127446088911a465f6445d96c7115d3e96456881b1f4939a69b793daa79f22a417c88bd063622ac1ca821904e259fc8a281111d7a4f3c10c8395117a0c6c454903b1f1e59fca6d83c9078e59548a253cfa8be3fcaa21d4431f22591275ec8bd0636520c13b903b2f3536ae52488ab262259245fa956f180e2ffca48977506165d8ca6e8b1523ad5f667fd9391116e30e48598c432fb15f7e0be8b5702e222b40bc8ac11e665cecb8388c111662244beb952f268655ecad78ad72cae3eb452490cb2fba580c51988ab11524c44b24944f11625f345fa977f2f6a43bc6918da11b3e366c6d197df23661f5c3e98e6d117a334445d8cbf19e23fec6d586a711821c9c31d864711563af4bba830b11723b7ca4888ab20f65d8cbf097109d7b428c45e8ffb19a223044488d2317fe301cab795bd11721ee47f986f7212222dc61d82f91886317c8f897db1d7a4eda6d5cbeb2722421ca8c88b7187256f46218c5f23e222e462790b32fb15f7e3538e1502fa2d5c0b888ad02f22b04799973b2e0e230445988912fae54bc9a1957b2b5e2b5cb2b8fad1492432cbee9603146622ac45493112c92513cbe68bf52efe5ed48b9849d1a4636846d18e9d2fbe2ffc6038dab214633c4ab791e3279e5f4c45c53cf91724f3c91088bb117a3fec65f8cd11cd2198c61d8c4318be47c4bed878b276e1aec7f94dab82fa22cc46088912fba368c39390e51b3636ac460872711662244a2088ae9b5736ac42d88aeafb331646398c6f2fb15f86a2593daa1231bcc37888c12c5a3efc7e6884f21cd3af61ca924d843209c2befc8c10e4e22cc4488e151f5a580c4549173093a43bc76f952f1162524445c97d30cfe4f3c93a97df117a0eb4448924d1176520c75e57dfafbe22d445e83ad11223af41ca828921215f7e45d9441115d5f76460817d116616e44574dab917636ac45b57dba412518463a97d99e1e47d46f25775917a0eb4bba57d782fa05c445688b30c4222bab76d1b306365bb2bead0b318a231629cecf99273a4002be9c8b311822244b62849d22e5381645984972a813df67be88b69c07380c7029134aec722ac05b97629bb722b41cb8ddaad8f5b1c46057d19c7e2c5c96a57cf97e63bbabe6c8a911564c445198a4916ae22b48658ac1115e448493c8b2c9c6f38dc45d57cb9dbe18fc6e5cdcb28095f2645988912c95405e4489016a6c34d8445655518a5e55429b0c62126c15f1e45785b92ed15f168e48f1329ce2ffca9d974721015f0e45985b9239d40be45a88bb116e0f0c17b902eaf831e8499457bfa9ce5c0489055c797ea421aa1ec8b30b7250f2a30d4612b8d5ef6acd923911595eee79c8f13266655c2921d24311815ee645b808722b151ee74a8f4b28f548863329220acaf3b04b2b88aca7e323047ee9666a397472c9f857b7916a0934b7c533d91821c8499e57b5abea53f4a895253916a)))) (q (q (ReplayFast.packedGroup 6 0x5a8e5249783309e22ac0fb9641214622dc17c8c3b17fe22e41ef88c10b720f9c42c96992d2e22f40aa83af236633c41f28b571a460f5c1ed88ad1582188428193792c523cbcb518c7b3012600c873980d2b5e5e64a2591e72af63fbc6e38fb11da24db4627938f115a206c28180b92da205ecb10970322895b4686182632da245129c7cbe92b965974621958317e65f74b689186ac8322e41ef88c10b720f9c42c96992d2e22f43e987d52366244c45a94a1115a5904a39926cac8322e41ef88c10b720f9c42c9699115659043f18cbd122622e41ef88c10b720f9c42c96992d2e22f48d988b5294222b4b148c7b15823ccc5248f2f2e0e22ac914984f262222dc28186212e422fac17c8c3b075e33443e987d519e20f945ab8d23294e40a43ed938f02ea338487796151e9628cc8c391c1214a55ec9ac8fb10c4222d445b85b92732177c74e5641b09e02e445b83df1182244c45c85b907ce2164b4c9697117a46cc45a94a1115a4de4281862105f21f4c3ea83e507ae0f6cb7a872321ce512c7f78ed12c815bd645685b92f125bd47129100ac833e549f29640a28722d40bd83892e06450a881c8ad07be23042dc83e710b25a643e987d507ca3a7cbc496f52c664c3c880562987be230445c85b907ce2164b4c87d30faa0f949d9938c9cc752947198e62aca7594c87c583782d222f41d790c307360e4c1ed8dd5306d3d4604b8dbd1ea14ee6460885911722244b91871d2772439ca2f8ee71fe61bc47e654d39182216445c88912d321f54a694defa89637bca6d4db582d207dc6da568195863cbc7988a4914663f54baf584f917222c42d583e707be0f94c01984f07be0f9c45c88b1118221ccb4091b3309a22dc17c97ff117a0ebc61d966728b6600c7078cd12cd231ec1f2974d1a46244c2d59311017259b41798c4f235658a48d98e0f19e22d5c45885ab216a22e4b9094a1115a2b04310850329464404ae785351e6629247128a3321de587479791c1268a440ca0e86432e0e5decbc593d31d0e20643ed8cbd2e0a33846f25629916a5e440b494bb218658a48c788b111720f7cc018e0f2e9a6014460518fa31e573cc25518fa31e32f445a869f1876334467890fb0fba3384b968d9d1ed15cb645a90a317fe2fa45ab88b1216a2cac5618f331e6a476c79b91e71f6216ac37486e50e8e5cb4633970723d638fc9e050fb9b3a43eac27cff5115543ee45a869f1f263da487d584d918221ccba04eb7905e3adac25d379031a062c84e53479f424d1a933d26706d64ab2c24c49f2b594cd69d99334ae1b23042dc96bcb08f14bcc234dc79162371c6e7970ca05340a488e4e5b916e30e46218e5ab08f1594b15584588d243da90fd8132ad93a765968c3b17fe2fac58a8e9d17e636ac90f58439df64352c20d55507be3c326dfc8b9117a5fa46df5599848a5662bc5c8b1165642d4bc557c589164a3aa4ecbff149222aca4e97c4ae4b22d410c97249bd3216caf04ded9bda37a2c1fcf2f2382435451950fb881e43eac1ec8bb042e492489d531f87be348c678931eb07748fc9cd5839ad923a62b86d4fb2e19499e956837124cd60de1ed8169075e3fbc861839b1da160d68d58fb8ad0b07dca9996852a4560ce79291dd162a3b3ac18d25f213160beaa29760a7835044abd91f92782572e5f488b517fe428cae5582d94664762bd7d7af29cd60ae5f99582b053511c95757fd911a5ff2c13c3952dc9609637786790dcd608e95091c725f66084ac6549daa764d3ca6e9340a95f4b94a57949ca9fb478ca7e95bcad73364c6c88d8b115202e4b5c582194be139c52e4de5a89e607c7d88de4a9bf3da4a6f8e9ab03b0924c0e581f97fe579cc03581d809a0e8c1069536b03744fc45d5819a82a4d7ac0bcf1329ce4fbabfbcb3523825fdc90253ef97ea301c9f74fd1abe23f42b0ec61d2c396056c09953aa69f2d0c9a78b409b2b36546c991cab027385c70c8eccb023387c7108eccb01f362c6c691caa1eb23043e690f4b01b22f446090e7248a512c9e8580b91563e641ed8ed0b013230439196bcb00f5724af88daab00b15cc21492a8b00723042dc974d2d79600645f83af06364aeabffc8c110e23c32be9d7d317e95276a4e936cab7f2fa4adf90872b795ff63cf93bcaff7188456157f99e264ccc8e3514da29a22a2bfbd6932b2544fe45a804d05fe0864b7c8911227d5fd6448960e9d7b3af459a4ff78f323fda8c7c8b10b56118c2f9918ea6cb4d949d6578f90f611a4bc757f3a3822b0c310952eafe34eccadb56f1a9ce5bc2a5bc8c110de52dabf7c85b0e1a1d12bf6c3df2fb645aa895c14122555fae46087cd1fba43d2803d0072f595886b2b81692c415fa62bb97e9118216e445f856b1f395fa61ef88beafcf539ca5557e5aa32310abf1cadf2f494e9e40a904ea78f424c1da86eaafb716e446057dd965a5f7275ed1c11dda48128b5d55507ca45d2be9d7d329cd395e72b927b1d354e0e2dc889127053cfe9028f3e9d1b23047b5948b2f45403661d95c89d6755bcade4fd98c46222c42a8fd89c5b22e43428e2d10a217d4759900d1d1a45ac74d57c1891e5f027bec8b70e1a3df2be0c8912f8139a6a2281df22e54f3e8aa96b6acbf0f1c89d5613ac2635fa91dc2492475487e90f965ea8eb3ceca3a54e9a68253a290fd21f1885510eb8091c11669) (ReplayFast.packedGroup 6 0x4d84a2191d10836382467494f128464a8cb6590111b1a14bc90c95290c8e208480e5103a20651f4780944b1b9e5862881d26d165a613c45d88bd30022b045248f2f11562c5458f8b35117e48a4c1381751e965554a3c909504320e541f28b571e665e64abd978d20fe0f7c0aa8c3b17fe0be445686211ff60ebc18d8cd119e232fc45c91032cfe51f47b7952321ce4a84391981f302e461cae784ab1ce5559e455922902ea3d2ca7097670dee025cb0885790aee559c8b24e739ce643b2936c8bf07ca613c45d88bd30025554a3c938111595dde5f488b525aa2c7cabd95cb23de5fc4a088c4323f2560c9008bf31fd65ddc803578daaaa22fc45e9479309e22ecc0088ad11620f949c05777a3a25a54b498e091e3a51a2bf8d1ef18b250448ed9685a3f2508c6dad20129e23fac8fdcce923f5605e63d8c4f23de50448fc92011fd647447048ce929e2508c95191db18ca319c9fc8c5905b6310c9b69816a3f738248e84e61a38a31c473051cd98de4732906d20d19cd3c8e79191faa9433c8c66c53bfa77e47ea814d3bf19b14bae62f8c74a3df31748f751db98ba31d279acf3523b5477679a91dc9e4b3c948ee52019a4648027e9cd231fa5474669191d09b0f3e4486f579191222302716c8711c594f3e9e788b6b01b582cc0657cb8c8a5f2abc3c6212f0d60c6c1888b2af475e8c46057859c425e12be2c5b72f893d467a888b0ac3b16acb0e5827b04e22fa6cfcd9f11655fd6bfa88b2addb0c8cb764e0b9c165e42709ce1311655966b2c88b29b0b36146c34edb90b23b6a8c1ce112305405e80b88b2a4770a7c91d507f87be230286cd0d911655e76bce88bcaf535ea4459532da3824cb277dcefb11795c46b8888b8ad87383cb615517aa2e607a8e0cf31238144be456956d0832407645688bb0636319463393f92ada3c743b7903b1c3240748279549294f529c7e34def9bde44baa1fc8c10b725a64a1f8f1ea20722dc45d96fd05f20c6c45581f7017208641ca910320fe0b9cb04544394922b0479788ad1466461ca215103916e22ec10c96fd287e45547c754afa95e5922c1bd1cf14654cde2c6904ea75b22ac08980592759584e45e83b72c25370e45580b9116e044404494131b864cda726c8ab1c9a504c216945cac53533cb6f557380b2582481d501d98ca319c80887772039613ec2788bea107420cab956419f6247b2b4bc27f04fa0bca926c3a3249953a61ba880f211a53a2c15c8b517d260aac27c8b9309e0f9c1ef83e5118216e442c969923665a5c3ea87d32c8258a4c1b94732206550cc185103ac8222e41ef88c10b720f9c42c9699236658a41f288b72206613cb4b98370faa1f4ca3990990ad61f04a495103b09e22e41ef88c10b720f9c42c969923665a5cb209629220660de45580b903ee60dc18592eaac530f7c46083e707ca22b4b14852f2c1d58a6b20959b116e22e41ef88c10b720f9c42c96992d2e22f48d983d7309e22acb1480b90616018c88a980b2a0a3fbab20c8b907be23042dc83e710b25a643e987d507ca590481494732a8660c2814c8b907be23042dc83e710b25a648d99697309e5904ba0944b1fde22f40aa83af0e1a6034c268b2d21662ffc3e987d519e20f945ab8d2312260f5c1ed88ab149202e40fb8ed12f06313c79a902925be05a4a508db52d0a430c45a8be923b6428c79b91e72fe231ecbbb80b9117a0be49f296b9269a50bcbc682bb24da374abbbcc3920b63ec451991eb2eee5e94bcc957b2b96317472d958317e65f748c38ac3031a062c8a5502991720f7c46085b907ce2164b4c91b32d2e22f41d783e5122622b43108503205205ecc2394a50aca43bac23c3e511720f7c1f39641116a0bec46088590b72613cb4c9697117a5d04a2588ad0a0622ac31091b31fde0f5c1ed8ed101721f4c3ea817b21de58544569379228a42fc2b2918aa05322b481498472c9549b607e82f2ac8322dcb20926d22060f9c1ef88c10b7222e442c96990faa1f4ca3987c11faa119c86e4fd591720f7c46085b907ce2164b4c83e52c821f543e9947330614376215864521b9440e45c83df118216e41f388592d325a5c8d987d50fa651cc17c984f07ca02e4c1b91030e463f5423394c12699440e2dc9830a4db22e41ef88c10b720f9c42c96990faa1f4cb20947324da22b2b20c8b705f222e41ef88c10b720f9c42c96992d2e22f41d787d323660f94c27964130021f8c3f388ad22065bd4b1f872321ce512c7f7833b067e0cf48619189053e5842b20ca492f063cd445580b92c82428c45b82f918762ffc45c83df118216e41f388592d325a5c45e83af0fa61f548d98cf107ca2d5c6918913309e5a8c96f8169294260dc8618be9189e371c56196812e0e477479b91e71f6260fcba697992af6572cb2e96410d3a534ab2ecc7b2cba310cac18bf32fba4f948c3583f98762ffcb2090a3122622e41ef88c10b720f9c42c96992d2e22f48d996a329422fa41f28b5714925e0c79a87d3116e0be445580b9309e60dc1d781692186371cb40970723ba3cdc8f38fb11586313c96f93110faa33c46919789235a60fc852957b2b96534c63d965d1886560c5f98b15200e49848c354d3b09e22e41ef88ab118216e41f388592d325a5c8d99837017259043e983e505d6534cbfe87b91f32187421693b89b8f06340c5937901d5)) (q (ReplayFast.packedGroup 6 0x1a1495e83e50c4243849b08f68a1c343848d68e3d21a543863428ff2a75b0f94179960916ae555415294892c164eb43eb87d910aa2144aa98e55162a2ffc8518be914925e0c5608f2f2e0e477479b91e71f6222fcaaa88ab03ee33c465f92d5163e55ecae591ef282243843df87b720365ddc8038ccf17e6560c6218c5923b6508c9df931f19d240a466194030a5e44ba870c6851ece3e84870842d1f453956b439186a4e7333c6709776a7c7188445b82f92fe622e4bc69781118221bc2dc868525be22ac0fb80b9117e613c45d8395043248a49f188bf115648a4c2788bb072a188445b9781118216e4bc688b90d0a46ac1f295551d0a3d54391872124b243bc8b992730d3e39bc35a86b31ed639547c45273a4e622fc0ba88ab2fe6613c45d88b724520b9caaa9781118216e41f2862111723d54390872324b245cc5ab8a4915823cbcbc1970725be2c5496a957b2f1a46ac10c948b165a3a1461d8bff2146514c8f38fb1072a21bc342931119e232fc8358b5714922b0479797832e0e4b54abd88ab2aaa30ec5ff90a31182514c8f38fb1117622dc10c9311197e025cb3b9767290e1f647b596151c4e461ca2186e91f72607c37a87f7302d41aeb08906b287e1f647b596151c4e461ca2186e91f72607c37b86f50fee5384c0b543f917622dc10c88c110de16e4b54943f22ae375c8ad83531bf23c647825273a18615dc93953e3ac1242bc9f183db07ae55540ba8327275a48fc861913b1bae456c1d495b91d3246dcafc8df91bee0dfc8a9915904e25abc7c880d92226464278ccf191e0d605eac68e83199e605a7aad84f117e22ac91482e7235622e4bc69781118221bc2dc868525be07dc05c93ad1eaa22ec45b8219072a555491f8e8522ae44ec6eb92f2afe7244c45f51fba9e247eabc0c3df117d4b7ebc688b9244a22fc1ef88b111725554c2683e5309e0f6c1eb8913116e22ac96f830b2f52397296fc8bf07be22c445c9555309a22dc4558c4f14925e0c98880b9187623041f28b5712260f5c1ed90b52f1a2cac6788c7b309e32fc45d8bff0d0a4b7c45f88b12aaa0f94bd452df915a2b0c96f98012f6e50347978ccf21465c1cbc091e71c7e3ec4abd8e5d23560b9c18397f3309e22ec45f88ad072e05a41ef88b111725554c2688b712260f5c2d58219009a3a14aa794b92d5e0f1c7019156afe7572c4158fb92fd228ccb5c91872fe64f4cbe9958318865fc466f90672aa63f7cadc81e3297d397645f88ab115a503445d839702d202e48578327027e52e488f8fc7075256e4afc4e85918246cc1938fbb2d32021c76c51019886333cbf8548b8c421a1446085ab2916104c29a910121de587471386431c523a1437486f70de21bd436186c12b3a3b5c87e8e5d1c59522e460948b1d1a11a47454f17a5465a12960c2b705664b0294bd29723a14e068fe93bf1ff6333aacdccc320515e3645f984f117622f4c0088ad2f1a0f94aaa83df118214bcb07578d917e613c45d88bd300222b4bc688b72b3622e48598c3915823ccc7fd8cd119e231ec65f88ab14924c447979381189e0f94aaa83df16ae2304c2695af0e1a2cb4bcc942d2af637547d891eb282247e49008feb23a2382467494f128464a8cae5981f2886609c45b88b90e1a16e4456909509623c5c735946d26a937565ff91e72be24d629c0d78d116e22fc45c88b12aaa0f7cc26578d917e22f4c2788bb300222b4bc694790c425454aaa852f2c0d5e3645e984f11765e3497c88bf075e0c6c45580b90616018c88a83db05460f5cb0896e507224e04a4191e52c7a3e646ea9618a70322fcc2788bb117a600445695152aaa51e49c088b0a4db39e474d578d917e0f94c2788bb117a555445f978d28f2600445686210a5e581abc6c8bf07ca613c45d88bd30022b045248f2f1e665e34aaa88b9117e49b483f83df309a5e64596870d286a512ca3c885b075e0554c06942d12260f5c4559311189e42cc5ff88ad0c423fec6688cf118f632fc5ab95af2af64b3445a8be921464d64a6b95f523d650448fc92011fd647447048ce929e2508c95191e32b062fcca21942524da5e34aaa88b9117e613c45d907f07be613445e9801115622b4310947907ae244c386885b075e0554c06943528964b3445a831b1f0e517c05c817902ea3b0485790ef235615dc2bc8fb8a84b3e5ca1290d2a59b22fc45e88ab07b602e417c9801115a0c6cc138395043248a40ba8ec1215e43bc8d58307259a559c77452cd83ee22f40aa83af06364b34b0c526daf1a555445f88b911620f7cc26578d917e0f94c2788bb117e5e3445e9801115a555483f852f2c1d3b7633f8edcaf1b22fcc2788bb2f1a30ecaaa88bd28f260045608f33115a18847fd8cd119e231ec65f88b9115629249888f2f189e0f941ef8b5724da2cb4bcc95af2af6407445f83e516ae613c45d88bd30022b045248f2f1e6649b4bcc957b2b5e5e3445581f702aa30eca3c82f9115a18841d7831b304e0e5410c922902ea3d2ca3e88bf122622ac05c9229309e22ec45e982702ea42bc8d5955528f20f94c0088ad0c423b048778f4b04320e545ab8ac11e662924797926d2b5e5e340fb815518762ffc17c83af0636428c8f38fb12ace59fc881547d97d651bc9ac967f1f62440a80ec8b517d2572c9ac8fb123de5fc4a088c4323f2560c9008bf31fd6) (q (ReplayFast.packedGroup 6 0x595c734909502ea48a49c388bd309e22ecbc088b5072a5bb445b821905fe22ac89d97b9309e22ec45b9781116a0864bc688b929ee16e445f96ed072a456c8db88910c42595c1ef9037245222f417f871d10e61784b0e8643286621541c6914327225a2c775967f1d0e594c8ac57b9af723d749cd904705d25822ab9d5731f315ee645b82ff010e5ee496991891bea3d42914c8bd117e613c45d9781116a5e34a7b85b90c4248a476f9037304d48a6c2788bb117a5e0445a978d117253dc2dc88bf2dda0e541d790c3117a22fc45888ab309e22ec45b9781116a0864bc688b929ee16e4b7683950e3a2244b5a913b06c6375c7ab8873245218840ba96571cd20f7c873951500b259fc76c551585d63bc2bc0d4f72f02545493585b92f1a224431093871156018c45c871d06163f9c9d7526baf1a53dca8a926b116154564559781117e0ed4bc6984f117622e4a7b85b92dda1c744488621117a54549c381550a5e39a49a3817707b20f74b4f9613274a06b48cf91ab06123e8494a8deea68f22fcbc6984f117622e4a7b85b92dda5e04a8a88910c424e1c2978e690e3a22dc8699347309e22ec31088ab2f1a22e42dc96ed076a018c45e852f11224e1c734949123ca05546ef93ab21b2434c24e8dc32c223f3c1b283890aca50047e35347a92222f41da88ab29060c2c86183d70f1640ec1c89346ac2752448f288bd1156018cb09903b1d32512c1e694db0356517c9b24dc39d463a5c27b856529495456a8a978d24f222c288cc4f729494d1e45e83db02aa0ebc7f78def079a4d1abc0c8bf07ca5e0488c4da3872a3c7abc0c2ef2f194466bc688b929ee16e444891192f0222f40aa88bf075e368ca7b978d117222ac05c984f117616e4b7682eb07ae370cacb944b1fde4f44c059618ab2f22e42dc88910d3a1ee475a871d21ce2144acb580b80b2602aacbd5972f91368e1ef88beaf0322fc1f29780a777313cbf85685a3da555c8fa96849b6b47e46da5781af1a49e44584eed9dda5caa88cd1190aee4862841cf2f1dda420aa7bd4f7117d4b7e76f90d8a2c722dc04482e11e01564616d93b0af1b22e445f978d2b22458c3869760a2c722fc1ef88c0ab235e3445f984f117622e445b82f920fe16e4437959104ae458c45c978d25be22fc83f85b90c425e049dd5163915a458c6d18169072e48e48d383d707b6555419383251f765224b7e961f010e59dc1828f01042e0cdc88f947124595e063ec87d72f024b729ddc8bf11725e3496f907f0b72545443788bf2aaa0f7c80593bb0e46528a9ddc8bf07be43c2ac8c8b9309e5e3496f9591117622dc45f88ad251a5edaac8c8b925be5e3445f907f0b721884ac887d70fb25e0496e559191724b7c45f907f07ca564439187212aaa528aac8c8b9117e5e341ef9555286d5e0645f85352aaa0f94b0352dd8f824b7474552dfa5be22fcc2788bb115602e4bc082572b224eec6f397bd1f754eeebc088bf25be22ac185806303ee22dc88a829f250e613c45d825701720f7c83f85b911725e344379555291246cc9dd8be92a2a2d5c524978322c62b04797970723ba3cdc1ed8f99022e0f5c1da90c3072240843eb87d91caa22d497f97311f421a147b382a520123a04b05885110aa39743108c3b189e520cb1e955319e231ec36f86db0f7e406c90290a52af64d647d8852f21de41fc152960b10aa214480d8b57197e2c542b293ed291e401c5968ed71b562fcc789918510025bc43fa9100af035e3445c9781118221bcbf995552e814656456919509fe3e04a5257f3afe622ac45f984f117622dc9f188ad02d20e5ca0683d71c9a0a8c9fe82e71cb939369f1984f117622dc45f88ad2f6e0be4bc088c12f1a22e481f8e4d0e4651749958f6aa8bb613c45d88b7117e4f8c45697b72fe622ac17c80b905e6600445c978d2f0223044378685105651742b9917ca7c722dc17c88b92f1a5e04460886f0b7222ac05c88bf309e22ec9f18169072e50341eb9259054a0a8c7a58fbb27fa3a8409f92c107ca4aec7e3955505ce0ea4adc948928264d343eb8fa126aa3ed48095259915602e4bf988b72aaa5e0446085b9117e0f9431088b927c63934390872324b243bc17c82f3309e22ecbdb978d2fd220acbc657e98aee5172726c8ab01725fccaaa88bf07b60be445c903f05e6613c45d83d72f6e0e5cbc69781118221bc2dc92df1fe248fc8788fa1236620ac95d945d1c9a0ea4bf4983d1eae59bcadc963b029644aa9f1c8b705f25fccbc088c10b724b7c45581f701725e3445f984f11764f8c45a83951eaa0a9415182e72aaa4f34b04983a9eab4f8c45a88bf116e613c45d97f305f222ac9148219072a5e04460862111725e3443785b90d0a02e4179903f07ca55547aa8e850e461c848239259290e45cc3ec8f6b1cde389c41586e0a7c72b0431088bf115622dc62782f918765fcc45c978d2f02230443785b90d0a4b7c0fb80b918f6613c45d93e3275a4f8c45f97812f1a33c4c2783e521c2555446085b90c4222e4390872324b245cc8778c3b158246ac6278c7b197e2c54bbb8bff21462fa452497831e5e5c1c8ee8b571e6e479c7d888c10d0a1f647b596151c4e461c7dc87f70fe649cabbbc8c12eee3f6c7375777918222e42dc969910a221548d59596a1c322fcbc69781118246ac7f885b9117221bcaaa90f10fb2) (ReplayFast.packedGroup 6 0x3f6c7d254ababca50445f488b5146222a466897b729564eeab12c8ad0616095c0fb8063250e589499b51fb9152545445588af1f1a230424286230b7219148b5508797e64484bbf908723f5462646085c52aaa0f94b6195a2aca72304aaa83e51d0f5b0cb434e1f918255541f28e1e9dd722e47c69515115e5ac445457eb9e2a5faab58c8c110b216e4aaa83e52d325ac4a6557b7989e5edc45c5143918221bc3e688570e1a3b8ab0ec96921cd40de6ca9811263942e645b8857217159fe51897b32cfd36d652488ab2d2a36d2ac8ca312b2222a26e7d5c91b563654c08955f2fb959fe58a8b1eafdf5fbc74d5823946222a4c119006ab2352b4ac89006ad0b470459a529798762fcc6d58c072bca4a5c9dd522999a232fc91490b32d09545645983e5117d3db646088591ed947eeae491faac9f500cb278e22a9574484a555527915222dc9c384590f56549abdcd0ab29cd5fbe22c8f5f2fdd4f66a7390ab224152b680390cb21562b0ca565813b026404288cc8ad1152188c45b938708b21eac772885b25864d4471a9118a967488493094b31fba4f6486a53dd9162118c2f993dca70f22dc3d58f7c9f1b0f7c45f52f382da4bca964c66325923e32979d65727c15fbe33497eeaee728c4bd988a9231a4814ac8ca5f14ba4ccc2709570a9a32cd49b95577916618fcabb5795af2a22b28a7c8ab012e453c6d294d0a817502c65e4e23a412388a79ecf3d25d5579662791eeb02b57a4c0a95e4a11346ac1858e2e9ddf3bbcbd34edd91721f043908edcad3f0bdc7a582f2aa1f3e44a87526d916221cc7ee92bf24d957eeafd88b0a66f22b41d781550a5e4cdcb4f4e6591760e848ad91331be60dec74c53c7a6664cb2769ced31161487ec07921eab330c2cacc55b5ab6a22faa96d52d11694d0645a8395048e0854143910e9eb310b47ac53a78b8a18fc7ce55b5875a52eabacd759294945c68b895b51d3145c6455811d28754f7e9ef91709ffb3ff49d388ccacfb1c3445c4ed38b8e3b4a715c8a922ee38acb3e579395ae5e4a79ccad7146222b456191c91e7156ae6ca95aaa64357d4bda90b726413ce678993191e71601e5ff957b29ae601cae492a1269e4d02a98c7bf2a615e4e4568ac121965e4ab0ac3e52aaa58526dfd3ef188541de3db8eae9b6b4becaf94f39946222a479c8f12aa4b33a4a9257b794be2974bdb8125024e4a8ca118db49c3f1714b3387212e9a568a79cd2c71e725eec70f9076a81b3c4c98c8f38a9433314a5057b7a5f66084ab652d198ca319c16c82df2e693f465ff8fd121014efe9df91fd205a334295fce1f1c2e22c445c88731fba118c95f895b25a1502e7fd940ab02b6054ab65229997e22ec45e8cd11ff648a2ab5c52f0c7e3e72b21d4032c864fe4ab592069f6722c445e851510563f2c7d9522998765fc2bd9d1d52f6555ce460872723413fbe46088731fdd36d645e8cd120be36d29a1d63126853fbe38690e6aa4b4efca92513d852244f288ec8c110e63f74a6250959f625fc2c27d5e7281d47ee8f6956f282247e462192012aae47ea972cc4f11725a4c97293412d96613abf8cbff189e5fc445c57afad9e5ebaac4cc6518ce4fe416d877326da56227c1c8ab14924c44996584fab92613abf8cbf3303e301c8f797f1252f504462191f92ade4804c0798131fd655b494b5845917221ccc22584fa3d63c5abc6d2a323f73faca1191faab135b3cac454ada65a4a82776ceed1e615196596979928ca52b27e2c8b90eca3f129ebd81f2545503eafa97b52146503aa34ce092d9651a2c0ad815240d4e4e0899392af035e0445c93d72f1a125c45f8709309e22ec7c183df117d3e0e4608f83112216e492b91b32006425445a88bd072a09341d7911ca7af5e3445c97810e124f5c7f788c11122400a7f7c3df117d6036a7e8f17a8223c5ab0bd0bf2a554f5e45f984f117622f418d83af11565e3445c97810e1202e49eb961703ee0554c0683df117d603646095f71122216ca25980d1fde0d947ab82eb2ae5585ebc0978d117222c4b0b8ddb91822244c26561787be22fa8cac8ad232a205476353d78b720f7c46054f7918221acba0502391760e8c8115483915602e4a415781af1a613c45d88b92f0222fcb7683232fb55e06bc0978d11721a14a7b93d711221c7443796ab2c2e0f7c45f5617ac2e5bda9ebd07f117d53dec2788bb2f1a22dca7b88ad27ae22fc0b48ddb072e5e0445c86850f7222ac91488910e3a16e491f82f90172430cc0097b7281a36fc9e396b90dee39948448f4b285e5644bb95229a45223029ebd3d70d3a5be2914c3df117d5e0645e984f11765e0418d88beadbb3644b6e5781917a53dc45688bf02d2613c45d8397075e430aa7bd78d29ee526cbc0568d9f9a5a32bc0d4f72f1a22e4c27978124521c7445b8891117616e491f88b504320bfc3dc88bf2dda0e5489d8dd7049a5a2c9cd808922b24bccbb95229b09e22ec45e9781116a5e3445c94f70b7222fcb768395245205dc1d790c2a45322f4a7b85b92f1a22fc1d7984f11765e0445a839511725bb486188bd24520554a7b85b92f1a22443109387117e0ebcbc088b51156613c45d839511725bb445b821905fe1c74b2b83df1cd25ee482696b526de60347f783651eae545402c903b2cfe58246e782e91e015ee6bc694f7112216e431088b9117e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x400c5ab88b1165a22ec65f91b3117a3344c008ffb117e33c456b97b3072e0eb4ae8965b29924d0cad78c4f218631ec4558a49289a122cabd92f306164d6476f905314be4b0c8bb918d238e105c59a937317e65dfcbda91eb282247e49008feb23a2382467494f128464a8cadf8b1523754626460955504ae4e9c8c491cf11753e3645983e5117d610ec2188bea77722f46688ffb2775610e1ef9842a3772b0c5248a3115ae3ce46da91bab08723044579515258a22d445488b907ca22cc31195552992122c2469843115222bca8a92c507ca2304aaa965b11560f6c459862316ae22e47c68c7b22f232fc45d8257187622dc5f488b5146247547fd92f92b8a4e9c4588b2d2c4a22a41f288b32a2a4b1412b9179117657147ce8edf11824e9c45888b725f20c6c1d688af2aaa596c455830b0c465324246848b289a0f5c1ed88b91f1a0e5ca5d97191ba253ac7a58db922523694990886f1ed65e8cb54950b1eb54c867c68c7b22f232fc45483e51166230412b88bb2b8a4e9c51891d516ae6004bd995af17d22b5c9a1957b26b222bc45b9515258a5554b2d8a49115622c4c118bf32efe4c8461d8eef2bca50441858f9d1dbe188ca64944d25f20eb4a5d94eb1b72369458a8cf1165a3fec1eb83db116a3344bba97b72776548ca9097e6ac4b22b456095ed0836432c67897992b5e5894abd8ad726b247247d897dd17e636aca555843917a3dac8059842aa175adc8db950b2cf13e3646088b5115222e4be083e5116545e645788a922f25ac445c517987ca22ca831c8c10f561c3442b866d2d8258742459062ac3b2304b0e90f0aa2b22fc454951522f23e3446088b52f8222e2967c8c1116e4b3c454845910b61eac93085b90c461a14a5b870d0fb23dac818934b26aa3bacbe2909f0d721d2c7f94eeb91524b3c80f90d4a2c322b420d8c6518ce40443b787770b12109437a916109c63ff28bcd55522f149a6ba8867f0d3649a28bcd1792a2a3e3445488b51dd622bc8fd88b91f2e23044379741116e1a1445d8397105649842dc831b07ca532c2458f6b2f461444b3991829f2f230493085b91df65e8c3eb83e527c959ceb3987fca3f745e4a8a88b51f1a22bc45c977991524984a989778a2f322e451891d522f25eccb8391dd116a47ec8518bff1f1a545477588af18f62fa41f28b571e6e479c7cb88b523f6428c5ff8a3123aa45e4bd9970723ba2fa41f28b571e6e479c45495151dd622bc7c688c10b72596c524927d15ae31ecbf6984d2ad630ec561967f1f624724852957b26762c54ac857ed916a47ec8518bff146247548bc97b32e0e47745f483e516ae3cdc8f38ad7268655eca6b95f51152545477588af1f1a23042dc965b149222ec93e88bd1ff63344bf68cbf18f6608c5f9982b267653f461d95e5216650448fc8cf124023fac8e88e0919d253c4a118c4f25453e5e45897d1309a55ec61d967f1f624f4c99d582595d6557c2ab9824b0472cb4b3f8b35254242acc11533bb056310c914cbe917fe535c5f9982b29fa22ec45e8ffb19e248a2c11cb2d2cfe2cd456b8b15304549f645c88b523f6428c5ff8be9146247548bc97b32e0e477445690cb15ae2b048e49205214a47848f388a91f1a2304a8a8eeb115e16e493e8a490a5e106c45d88bd1ff633443118cbf18f60f949d38f9d16ae523c5968f3f0c8e5f7467894d717e660aca0794fd2776310cae1cc4518764edc22c94f72c5a448496195c31ff945e6a8a88b5115249847c688c11dd622bc2dc88b922f254c4bbc933b02d222ec1cb96e4a6773becbd187d707ca4f928bcceeb117622f4c0088af2a2a3e3446085b9115222b48bc88a92fda3e344609515115a14bc99d88b5115e22f48fd8e12a2f355ac4585779918216e44548623115a106c2978fdb2f463f743eb8f6b2c164d54226885510a25de48bc87a71ff9384e2dc88ad24fa14bc20d83af1172188c1f289131f3a384c2bc85770aca462c82784f71f2e43548d6819d1d4619fc37091ab250d5fb645488ab115e54543118645090a5fb28fdd5551dd622ec7c688c12a2a22bc8fd9337072e22a47f488b8a39f14e4ae297d9117957161d6971e9fd318fc46085b907ca4f8429c853b2d0e44748d987d71fd25d4299bc5b9115255ac45651fb9152545477588af11763e3445a88b123f64cdc3d592812aaa22e446088bb29020e5c42d830b1162095c2dc86230e1a5d04b4c9003289646cc45e83ad2e3e0f941ed95c5239e39a49f093051dbe44dc6e583d726e243fc81d5337aaaa22e44548f8d1182545477588af116247ec45b93372b8a22f41f285b9299612342458f6b1df65e8a940d555115222b4940944d0c46106c80f845925865b54772830b118222e482983e52ec9414e460885b0b72414cba096992eea512c8d993db22e1571645d839704ae0c2c1f285b90c460eb418d92f92e3e5a748e795551cd24f8476f94bb2e3205aca758f4b2b8a4414161914ea66f22e41f288ad11523e34a8a88af266e22f44608fdb0a5e16e4aaa88c12b9e384c7d25337915222d47c688c12a2a3bac45791fb116e0f946788c3b146247545ab95ed2b5e2fa4bcc957b26b23ec4456900f0a5e432c20d8ac1165a22c42dc8623197e22ec63d8ffb25f20f6c45c962515ae4724bee8bf31b565554a55c8a91182403c52490cb16ae573c70983d72956) (ReplayFast.packedGroup 6 0x3754bee95e7309e53f48908ad71c262fac94b90b3281d4bee45d8a5f26664bec2519106b047610c46088a9117e0f94ae892b70b725554b2d88ab049a5584a268c4f0916292463d88b92d6222ec1ca88bd063608647fd8b57197e0f5c1ed82f719e255ac59688b114624754c009025162a2b5cbd99823268656bcabd944f1e622ffcc2795e72dfa53f479c852f2196592ca0d86472bca5fe446095550b72545485195c91876116442d94f72c8a58543d5946b20ba46b4bc657f9ad3651bc0c497f8abcb313c45c8cd1146222a4af2941123f25edc90095211fd6539c8e8934f28d15bf645f83e516ae28c445e88a911724adcb5888bb30025eccab58ad7268655ec46085b92aaa596c52488ab1162608c8ea95af289e610cae89561289a3cc4c278bff162a31ec1ca831b043232fc12683d707b60bdc6788b2d2d325bf442d8f1f1db6507c61d836321c6607ca9093bb18864fbc79c94e70312548c810829524995fe676a97f8af1b39ac36c54fd917a3fec6688bf527de53f4af293bb2822310c8fc8c3b240242ccbc64f31917e0c6c12692f9075a5664b9782a329d555ae51891d51152230495b85b9117e55ac5618f312e0e22b445e98431172387c58a92d511760c6c65f863f2aaa4bcc1ce8cf12e8e30ec85a86232dca430cb8e83db07ae45ac9d3824d15ae424c1d683a716ae5744ad4848b24be2ffc793957b18f622ac5248721267a39c46ea94332d6a3ec46d1923506c6438c99692a1303e4eec62193ef304a57caa8ac8211fb140de81b91209b432ffc8908da11fa14adeb8e88b2a91b523495b4f4f915222b4317885b0e1a1eac83c8f4f2a2a54a2ba3c8c110b616c47f7540f97fe535c45e88bb1ff632fc66898431462613c5f9940f23d6301ca0891f924023fac8e88e0919d253c4a1192a329fa55bcba38f29162a5032a31d46322cd42566ea9094a81f535ca078bf323d65ab4c0657f9965a22c4a918e992ff2539aa68d18d238e5342a8dc6a72a355e4ebc996eeafe32ffca6b97f125ca5f7282dc8c110e616c4b0e5515b08622a436391bea9d3337c67092e329d1420e84197b2b04322ec1d19026a86350c4b975585ad265612c27cbff309d610ec2183df117d610ec2198212aaa54540ee905b117222a44578623116a2304930906329923f7424596f6b087610c1ef88beb08722a4c10951520b622bc96288c13086216caf05843916a610c8518bff304254540ee8b5717d228c48ea88af20b64d8445488b92aaa230445f89132d6222ec45e92c527925eccb8391dd1e6e479c56b965b149222ac96397c118f630ecb3f8fb11e6a4294ab5957b15864cec8e48b15200d3cd645a984321462ffc5f4905b269e28c48ea8b2d1e6a5ecc56b934323c2479c7d89821115e4d84b3f8b352c0222a445c88c12f8231ec7d994b2a0b722e4c109843115e22d482d97791dca4b3abbcc8bf07be416c4159821116a22a493088b9115e188ca8a92c511825fac43788bb03ba5554bbc92a52992122c7b597a32dfa4c0282dc8bf07be22f445c88a9115e60843119515258a22d4460926120b622a445c9821308622d446097c118f622fc45e94b3115e188c8518bff2a2a4b145f48a3123aa42a44568ac12f2a57b420d852f21960774aaa956b1f3a2d5c807948f165a5e64ad78edf0c8e55ec52491e71c26535c56b95f523925f74c15933b2b8648a282dc8b720b64e1ca9387ab08b2216c45d8417091645dc9a88e350a724464c0093a11ca63944b4c860d1df142a6c1088b5308622a445c88c12f8231ec45f88bd296622bc31190a317fe54549628be9146247540ee95552d622d5ca64965b1176122c4558a49300259fcbd9970723ba429479b957b23ce535cafa90a90d3646b4ad19823267630ec386942d1ca65da2854c8b53086428c5ff98212a2a07745ab8be91462475445488b9118222f445f88af2d6222ecc0097b32e0e477479b91e7258a5554b2d88ab149259fc852957b29ae57d49308faf2d3a42a456b91c7072e5f0463d9591116a610c8518bff304254540ee8b5717d228c48ea88a91172230445e88bf115e5ac445d98012f665c1c8ee8f3723ce4b14aaa965b11562924b3f90a52af6535cafa92611f5e5a748548ad7238e5f0463d8623083614bc865956b291e5f7499d8c3b0f561164b169741258645747818fcd0f6e38aca4284df1f2556465618b152b2260ac914933b188a30ec9db8a49117222a445798210c46545496288b5146257cc6da92d730725fba7d7c8c106364914c0488ba9f672d5cc11933aa96752cc1ef88bea96722fc45488b511622304c2188b9304222bca5988bb24c23ecc31f97c118f642d451891d516563cd431190a317fe54549628be903ba55549d38faf22d6244c5ab984d0a7222b4561848b27923cdc61d8fdd1e6259fc8f38fe32e0e5f449e98fb12af64cea772c3df117d418e27a8f5aadab23044489572afdf1eacbf74f8da1265d5ac10c8b307ca22fa8ddd4dd254160e6753845330713ce65248f3915ae2b0c4568a31115246ecc1093d8b087610c1ef88beb08722d4c2188af1f1a22b4b6a88ab115218bc20d90631dca407c45f91892f2a22c494088baa0c722cc1f288be9f1b3e341ef88be9f1b610c45c90b3116a22bc7c68ee51152188c22c87ab2a2a4b145f48a3123aa230442d870d2aaa0774c2690632d32)) (q (ReplayFast.packedGroup 6 0x38f4b7b518d9cca56e2a04d7e51e7a3164a118ec3264e500cb278f0f2811421e1f288beaf5f2ffcb8092e72f5d4c768f393591b2a604498e8f3ea863091c1d694309e43562c8f7506197fe579caf84e87916623042dc8e86a117508cbf28fd3aaba4c9abd7cdbf2ac63654c0897aeafe35fc47f551efa3de47f47e9908b1fd54fce58a8b2d25222ffc45888af26e64b9c9f95327ab1647f490093271fd546eeabd91baa7e7558c9f9906130224084ad55053a95a4742ad5cdbf2ac656aca735327a3a2502ea56961b28164b62bf8d80723a140ae61c8dbf18b240aa906c8b30b72596a845d1d121163394a05920ca8cf519ca5653d798764f5a794d423300f53c4a5651bbb03e46ecc03540ba81632fa792cecf1e494beeb188f24a89b3bb4b184f4fafc658c2bd6cd812f5957b662798009c174a8c79e90b31c156006ab78f3d18b25a22815cc39205557c65ff95bd23d657c4973565397fe55a4b295037965a3acc81b9652aac356f48f592e727e6418481092a0a3e33ec48d48dab18ca319c9fc91f12fb95f96ae397e4a14b4294a589512a05740ac70e9642ab0b5c3c3c1951c9b7f2ffc6df502b987222dca01902b2c872ffcb214da19b425614a9d52b7a56e0f7c45f56ef9b2a6044b7756539d6657c4a8c5823aade57c47e84e0b9876558a75ed0831d794a4e9498e9b0a1617baa57cc4f2a2547868ea90832e0e47748e091e12af64d648d48fb118ca319c9fc8dab0ef252ba8ebd1c32be62fd48eb4de9915e16e46f44eeda3aa3bb4bd957e3add25e0cbf14fd399d63f4ab0dcceb2c35422e675908aa78b33a47e954ad99d2586a8f7ccc519a95dfe5fa977ea40333c490051b199e246c2afad5f523dd544ea8991ee9f633ec48f751ebabea47aaaded51323d547b6afa91eca14b544c8f651c1a3824292902d20521495466a8c95bc9fa35464622556faade31128b4c85b22d1490692088a8a4db49b445c5203a4063f428e7c53b239d5ce6b9c94ac9ffb3ff44565759a68a5d62b58c3df2d613ab67878eac9f5f0cac7d75463a696518a9a0d34127895196a3288b0adbb362cb6e579faf3e54828dcd1b91156292498891c0af1f5e3c45c581db03a22d2707ce0f1c155ce68419738a3bf477c6ea4f27aaf63c9c6ea556b909a21ac4255059a9d65cba8ffcae915d647fc82c52b7a56e22ba730cc4f1cc14ade45f88a911724adcab5982318f622f4b2988bb1ff632fc46088b72aaa5d1c61c85b919a2610c51891d507ca2d5cb2d9561149233c4c0088ad158257b429797992b5e3d3cabd8beb26b23ec4a2692fb2e9e129452f8f292fe14beea26956b18720f945ab8a3123aa22e44609555116e5d1cc0095ed2b5e5e64abd92b7115a14bc7a78beb26b23ec4560870d285a22a467895610b72596c52488ab3086594c45d8395304631ec45e8ffb197e46cc3118cd125f63ca4bf8544daad630e41f28b571462475445c88c12aaa22dcba398012bda56bcbcc957b256e22b42978f4f17d64d647d8964b1dbe432c560870d285a22a46789561091a122ca2685b92cb62924455982318f622f4b2988bb1ff632fc8d98b2d116242cc6689843216e0c2c993905315ae297c7909086b00322e4460956b116e555495b88a907ca33c42dc965b14922d5cb2988bb304631ec45e8ffb197e5d1c59697411872334451891d530022b5cbd993432b5e55ec8c6917717d65dcc46088b92ad6555495b88b72e8246348bb8beb18720f945ab8a31117a22a4b2988bb30025eccba38ad7268655ec8ea95af1baa3ec467885b92cb62924ab0982318f63fec65f8cd130864254ba784a514be471cbf85095918255541f28b57146222f445c956b116e1c3495b942d1152594c45d98012f665d1c56b93432af64634ba0917717d630e48ea95af1baa3ec467895610b72596c52488ab30860e54c118c7b1ff632fc8d9862319a24bec8e397f0aee72b0c8e49773166a4dcc84a5177916e216c45484590e1a610c8df934b1c131aec35787490e9a3fca8c6c3e516ae28c445e88b9118255ac45b870d2aaa4adc454965311766004bd9974715ae4d0cabd91d52b5e33c4ab0848d091651342dc965b149222acc21824d304631ec7fd8cbf165a22c422c90b31872188c66895c506163e746278edf20a6297c8c691c7166a4dcca278fb123d650448fc92011fd647447048ce929e2508c9518dab17d646fc3d586c922ed608e46086230b7247cc1f288beaca7230445b870d2aaa50b42dc87d52ca622faab5ccf1117e55ac59688b11182555445492b70c4616e445c8cd1117a610c51891d52d620f9445d8cbf16ae5744b2d95611ff6086418d839518f622ac5248c4f304622b456095ed2196592cbcc95af1dbe55ec97d984f115222f446092b70b7222e445f96b12aaa0f94ab098431176086418d83952cb622acab59823115a592c76f95d1049a513417b88b106165dd41d69215221e610c45c88c12aaa33c445492b7117e5ac445d8cbf07ca574463d85b92cb622ac1269561289a313c5ab8a31304657b4ab588ad21962b0445e92f906360eb490a95990546584456b91c92fba29244588b2d0c4608641ca92fb22424754bcc957b17ea5dfcad7944f2f6a14bc17b941b2ca2592c3238ffb19a24a04a8a9161187647acbd38f16a21f5a6c887946f1b3609ec13b969f26ea484ac27cf2917fe) (ReplayFast.packedGroup 6 0x4f0e1ef88c0a08f613caaa964aaddb22e4ac088b52c72091c45b82ff309e22ccb7683df11815bb645b88b50b7222449c1871d117608641ca96ed247e411aac0c8b92c7222f41d688b7116a59c4123958127863d32ac0d115115651e41ef88c0a8f3613c459864528f222d4aaa920d2c963fd44568faf009a4e549f495809e9b0f7c46053c3ac7222f41d688b7116a59c4123984f116616e4448871d248a0f7cb4588ad227e0e749f488bb212e490c4559015116a0e74026984f1166574444885b902d605c4a7593c31e9a3a7cc249222ad17613c45985b9117a224438e9245075a22d412382ff0a5e1884b25938d29364eac7968edf093a5244bc488bb2e8a0864b4596b2ac73555445f963907be2302b1cd84f116658e441588b5116e0bfc12683df217a5a6cb7c90bf115a14bc7ed8621271a54ac45c903f1c5e38a473791771d1542f61ef984f116616e4b1c88bb0f9a2164b4c88b8ac73555445f963907be23029bdd37b26d2022485e5639989e22e4c2788b32f022b5c45a9639162a3b3c45e8ffb116e08646688bff18762fac5ab88bf072a0c6c126946f214e22b4560852f2f52583c79990cd165a519452492912af63c9cae691bb2f5e47c479e8c591b5e605463d94231d864c9ca018c6518ce56243bc9642b02b22cc456852f2c1e4e3462788b90b7257449d5849d2f9a605476191f92d7a480465f97f09b5f22d445b82ff1b5e4de48175581873a56047eb4f49ad321f4ca495581915a0134c2788b30c8a0bfcb0395812ee23d246e294cd29d6575ab6ac8b30b725b5442c938d275612743c68dfcac7322fc1ef88b5116e0bfc45c88bf207e093462788bb10b2613c45985b919a22ffc61d972117d65e0456b8b572d3246cc3ea87d32d0e28ccbd99639309e22ccbc08ad7117622e442c85b92d321f543e9968714665134bd991d5116a22fc6278cbd19a22ffc45b82ff18765c845f58b57219614bc31097a9271a4de4b079451165a51949d988ab14924764abd8c7b26220f6c98e95592fba47c41eb8fc128224d148589477269a2c540f181132f3e4244a045639915a2b0c026839d23920f5c1ed9639071656b44a6853b24be4fc49a1957b26b247c4892984f16ae22ccbc097b315ae4d0cabd91c91876535c6e78b2d189e22e445b81e3245e2c549d984931f0631ec4558a4926e6502498893d8a24b4da4892954d217a02e4a22914d26cd56b6519984f11665e0456b8ac3239222d445f88ad073a42c4026944d2f66313c45c8cd1117a2ffc45b82ff18762fac5ab95471156292498880b925725b748e081e32b5a4db458a92d127663604b248f272be646a463d965eac7322d445b88bf214e082c519984f11665e0456b91c9073a42c4026944d2f66093462788b917fe0bfc61d8beb16ae58e4b97954702d605c4a7588ab149249dc7a38f4926225b748e081e32b5a43bc58a936d2af64ecc31f8f272f5a57cc63d981923e250229a2d84f11665e04bd48a332f66432c5ab8ad723b25f7497388ab2622292459686210a5e313c45c8ac1268a40b42c485852ee64044c098fd2a68b28cc62788b9309e22ccbc08ad716ae2b049a29121217e4904a048ddd22895846ab490adafca54fcab14fe1917645248a382cb05924f5489a52d78e1a22e2c0ccbeb17fe2b5cbd993432af6535c59688b1116a46ecae49819238d554645b955125ad4a9e3cc871d27664ca2717c8b90d0a1b842148fdb10de38ba883c8bb1d4e115c8834edda36e49eab79c8bd06ca5bca73ec8b5253239f2710c8730b6211ac71055518f4a5c3a99cc8b90e1a4ce4aa8852f1dba1f049538fe12159566645d83950432412c7c755358d3a209c37993e6a9bf22ac74d94df1d5610b4a9a529f9c8a52928b3d167253e518a887c68510de20ac9958e2f9fba38bac27c3e5117d604e95198131c155c0e31085032a0e1f8cb8153199da23de2884d2c725ad5aceb598d7ea76b4ed47bcc8bd25b65e6c0a78f78a6b712dca95565fa3765022b02c8bb2c0a597cb9a5431a86222fabdcc3c72ca9392693a8e489e871f547c252a788d621cc95357b1915a2b04bd853c7a5424f1ca0ad41525416086c108f42af772cb4bdd88b115ae5ee49ad5701965a22c456b88ad15825aacae69700a82b5eb4a0a932cab57558cc0895aa9c6338c4757502d915629249888f3aac3752b4b0d902d19a24b6294cc8ad0832162494c9108a94f5734bd6504fa0b65ad4b4e9682aa9322ec456852f20225b2c20c85892a92413c1b294a69aff4f6c6bf5801989e6002a3ac11302225ada884d10911593876705953b28463f44a788c59295a593c70e4e1994662b5c4558a4926225b7470c957128e949269248f56a38f5ecc56b91c726314f6656b97bb27b1425620c9786afef5fdc9b95293a40a4704b4992c72b255056a0a95709e570f1c1e482b1056e3caa70cca492dd22b5c8ec9319ad0a4c64aac57bb95ae5734a9094152f755fdebfb92c72ab147a6ab991e89c3b4b648d88ce521823faaaf5c8ab0f7a57aa710ce211c3a38643259292a91b523474b510988324422a9ec79908a21d12b77ceb32dde546296bd2d72a7a5472bb9d5632dde5f92b55d6e915ae22b456090cb2b9a55627e9d4231fa55e3ebc796aaafab555cbea92eaad575aac7b5505b91821c7482d57f7948e3cbcbfb88aaabff230438995fea2ef))) (q (q (ReplayFast.packedGroup 6 0x22d4b908b572f022b5c52496e9268655ec9ac96f9187246a45ff94d719a231ec51991d91b9e4a8ca118ec3264e500c9f98c589e772ffc5f5984f16ae22ccbc08ad714925ba49a1957b29ae22d4b90935911564c448588b2d07ae0f6c66888bd117632f4b588a3320be47648e397dd2ac24b9ca0891f924023fac8e894ad29e2508c95196ef162a548298ed84f116623042dc885b2aaa3fbc59690b317fe334445e88b5049a0becb908beb2f022b5c5ab88ad1582432c297960f1e665cac4558a4926864c44b8095cd2af65f3c973931d2b7a3cec7fd9037116a0e54c2788b3115a188429788c110b616e4b4c870d0a064684b818f430fc64dac77a8e331f2a3d7c9879462a06f32fca0891f924023fac8e894ad29e2508c95196ef162a3c4a79dd0cb165a55545ff8cd1117a2fac45a88bb197a5ac4a088a331e76448481b92a328464c9ca789403277e31649008fd11fd653a4829551baa3622fabebc0432fae45027f5d5551fd55fdec2788b32f022b5c5618a472b9a5ba44568b572fed3656ae6973925ce3652a8dd51b07be230271cc53b1c71546ea8d93c3309e22cc448976caa37546c45f56399dbe5242a8dc8b92a360f7c460551ba7861c2445e951b075a22d4123984f116616e444895d110b64dbc9229117115658e4bba966127b6571490a8f572fea53ac04b80b5280a3b7c17d95a4ac734f0ca8d96392c695fd6c2788ab1eae22b4bfa809524a5445e45988910b72526c88b57f5916622442dc852f0c425fd4b258e692c4d58d645d984f11661c2445e88910b72491442d936f075a22d41239635009a0e749f4909707be46847a193b321ae3b7c9d756359176613c45988910b7222b4297964b271a4eaca47849d2c694ebe45a824705f6442c13c827b04ee4ebca4c954aaa37546c45f4d95aac65dcc6ca98112b0d417e05c8cdf19c20ddc7ab95fd03ca078c82f551baa360f7c460551baa3622e2aabd84f11665e04bd98ad7289a47045ab8f2717fe2facabd94d7187222d499691bb23925ce497390a5282247e445c90b31fde2cb4aab551bb09e22ccbc095d114662b5c9e196392a3642741ef938b1586472442d85b9112232fc45d97b3187242cc7f78c4f17d6613c45988b52e422d5cbc08ad7268655ec9ac8bff29ae373cb2088bd1ff6334495191f523f248047f591d1295a53c4af48c5907b60f5c9f9538bb09e22ccae88891271642cc45c538bb09e22ccbc0927914665ecc56b944d1f5a2fac45a972117fe18849c591d9263a2d5cabd94d71872432c596955923765f7c97390a5117a22ec7fd8cbf19a2313c95191f523f248047f591d1295a53c4af48c5907b60f5c9f95557b09e2d5c459978115ae5134bd992d52af6607c5f58bff25ce22d4a9093d92ee6555ca1194f1295a46c47f590c119ca4b64a018da124114276c2788b30b7222449e1871307be468484e93c307be546cb1c92711171427645592b31fea5cf423388b8a4e3613c45988910b721c4c8d08f4327665324312861d288e216c87388b5073a0134ae894f710da093417d9271213a49d47c894ed28c6209c3a6874f29524a3cad3551b917a546c45d8ffb197e4f0cc2788b32f0222b493c95d114665ecc56b944d1f5a2fac45a972117fe2244310938b1582461c98e8b572af6432cbee97cf25ce58e461c981f214a5f34bf28b2d19a22c54a4e920925d647d48fc88bd11763fec65f984f11662244668956b216622e2a46d84f1166224445e88bb1ff632fc66890b32aae47d48fc92011fd64744a5694f12bd2313c62c556babd253c4a5691b11fd6430467292d9239a313c903551ba786613c45988ad112258e49c6849d2c9616e4297948f275622e4b1ac7130b722244b1a88ad0a06488c32386210a5e216ca8d87b92ad65234954855b2c56462c409881929da3f349ae8f610cd6391c74d90651c6158e645f93c3309e58e4b4583df11815a2e45988912ed958e6b1c83df118158e6b1c88bd075a22d412393c3309e22cc2dc88910e264914b45913f073a22ec84b88ab117257fc24e849f2f115a2eb1c88ad2d1622e2b1cc8bf2c720f7c4604e05a88a123c9a65639916a58e40268e0527861c4cc2788b32ba222442dc88b52c720e7402682ff20fe0f7cb618f4327665324a2395ff11561914126950324ca4e548a6936905924e5a702d69b117557fec2788b3112253249e188b523360b241269394a0ff4f0c389984f116622442dc938d275612741ef95a6ac7322fcaaa9639309e4f0c83f976d916616e4bb695feac7322fcaaa9639117622d41ca9725117a0c6c10c984f116622b493c86210a5e0bfc9e18e0511563e6c45c93c317d6613c45988b52e422d5cbc088ad24f22b5c5608f332e764d0cabd935917fe535c2978e0514925c0497388ab262257445199037214a592c76f938d288a5f3445e85b92c7222ec1ca831b1ff6086465f8cd10c4242cc8838c4f2545441e8fa91f907be48047f591d1295a53c4a3782eb220e58249af953b30013e6e4608f9b1dc20f3c1e194e5234a4b140dd9237292a43648ce8f5d2346411476f83512a2158e645f963907be2302b1cc8ad2786613c45985b911224e3445f8713275612741ef96c6a7874f0c45f57f7965a5fda9e1d3c3309e22ccb1c88b72dda445445586452b0216e482388ad227e22ec78a87cd2aaa0f7c7fa97a31171) (ReplayFast.packedGroup 6 0x459c460945b10b249c4aaa9432a4e322e493888bf309e22cc8b397ff1182516c45692d721ea31ec3108c4f0b724d8c98e8ffea6c72ffc5f5984f16ae22ccbc08ad715823ccc45690cb2e564d0cabd94d7116a5c849ac8b2d117249c485988bf22ce5ffc460945b25ae093463d90f519a24d141ca8c4f1156292498897012be24d8c61c906f1b5628cc9519121284640ac97a9555264d4d8e45f88b5309e22cc8b397ff1182516c297969b2aaa5c0a938d84f1166459cbff88c128b622b42979345117e22d445b969b2aaa5c0a9a2c8b92ffe459c460945b309e22cc45d8859268a5554a195345a68a22e48b388c1309e22cc45d85b9117e49c49b1984f1166459c46088bf116a0934bff945b10b216e417f9395056655541768ff521ca4104911849329914d8e45b954326c549c69a288b92ffe459c460945b309e22cc45d90f519a2216465e8bff189e16e445f88b52e422facbc08ad716ae22ac52496e9268655ec9ac94d72aaa43948d087d527ca28cc8ec92712aaa613c4599167118216e445d88592ffe516c87287d523424f9445588b1268a22e487a8c4f117e22d417f957318f6429c85880b92d720acc154936d269a319408b8f3aa4e322dc61c90b324e2373c8d492a318f65044a1183db07ae4c9ca0193f318b14d8eaaa8ff52f1155ce8b388c110b25ffca2d984f116616e445f88b5112255cc87287d52766093486993950566466a9a2d1671182613c45988ad0c424d14aaa952ea68b22d4c2788b32f02459cbff88c128b622ec45692d705f631ec56b8ac11e66432cb9585030a5e22e487a8cd110b232f45ff8c4f0b7222fc5f58b57165a4d0cabd94d72aaa5ac41ed83d705da583c9c68a33230e22ac524931d2fba4c4489088b718764784b29963f28224d129c9d3111466613c459978122ce5ffc460945b117622b496b8c7b0a0618842978ac1117243d46688859197a313c2dc8beb116a2b5c5ab88b7187658fc6d591e130265044a1194f1277e48047f591d1295a4e4c7b152d7916623042dc889127565b1c9adc49d2719459e48b97feaa6f0ad49ca4f599c36385c455811129223e6476f8f58a0df22b4281984f1166188429788b710ca22d422c906f2a6e459c85f952b1ebd54de45b8459309e22cc45686210a5e518ca9b8f5f26b65d3a789d7732b5642ac78957ff916a5ffc17d92d7048a4d8c45593c32e96613c45993c31162445c46085ab1eda22fc96b83ad116a5ffc17d8245222e23049b188ab2ce251e445c4f6d916e216c45c95551fdd5d2e45e92251171445e1ef88beafff613c45993c3116249e445692d70b565ffc88b974b1eda606c45b511787be22fabffc8b525ae22fc123984f11664f0c45885ab117a0eb4bff88c111224e1488b984f11665ffc9e188b1236a613c45997ff1182224445a92d7117e091c9e188b124f222b42d5913f2aee47a445d51b5916e376c45c5117915652f488b8fa924895ffe1ef88bea5af4b5c45f97ff236a5be4c1788c0adf30f7c45f51b5916a093445d984f11664f0c458863f116e46d4b7c88c1208e22b2bffc8bf25ae4f0c458984f11660f7caaa97fe9c7f01347f052d7a5ae22d412688beac9f593c45c52d7a5ae38fcaaa93c31162613c45988bf0b563fd41ef980311714b5e45d9555309e4f0c45f88b12f5222b4b7c83df116e5d1c45c4e3f917e334445e8bff309e22cc9e188b10b5642d459588b52e422facbc08ad716ae22ac52493111e9e38fcabd935929ae4b5c63d82fb01720f7c1ed95551172313ca6c88c12f523674ba3830710e622b456188b718764f7402690b124563b3445d8cbd2b9257d4b5894111466386482f96b925ce47e49b695ef1c3955de45a88bf309e49e4456839d2aaa22d417f984f116649e4456804d0c7e16acabb922f22ea45449bd9476a5af4f0c96b984f116622c445c8ddb07be22fa96bc8b9116222dc45f984f116649e445688b505fe013491588bb07be59a29e1c8bf27864b5ca8d582fb09e60bc45952d7b09e22ccaaa83df11824b5c801551b917a546c45a824d05f64f0cc2788b307be23046fd94f31156191482388ad009a0e74885926505f60934460984f116653cc4558645208e22b445e83ad07b616e4a22848509261254a6c92d72aaa0f5c13992452d8e5e6c9f488bb27aa5692932d55524c937ee6fd88b8a4cb22cc32288c10b725504bb7979724ca5714acf90151175431645e831b116a22b41ce90c5224e0e2cb794dfbaaaa37ec1ef88c127861c3442d984f116616e445e951b116a0934a6590d321ce3fbcb4c9245271a512c45690b120a622b41ce804d288e0becc2788b301724ae4a6c9043071603d407890711ead414e45595412ede10acbcb93e92aeb424cb894dfb916a546c17d83df2786613c459944529b2313cc2788b3118216e442d95551fde42cc5ff8cd1117a22d412682fb18f65c845f5978115ae2d5c98e804d073a442c6fd95750c8a1214aa18495243228ccb608ac31b3e472445d8cbf26865be47fd957b18724d64a6b91a91b9e414aabacc7b263a42c445a824d073a55d4c2788b3118216e442d95551fde0f5c1ed94452166334417d88ab14924c449b588bb197a3cecb5896952d26432cba98a33285e2b0caab5053a8224a8c8fc9423240253c48298feaaaaf2c54aab536b91825be481b84b12e9d40de5f5984f1166)) (q (ReplayFast.packedGroup 6 0xc2c88a80b9215e516caaa8dd982d6587488fc8ad11760e5c0a0911f1bb23f1a88ed69d11794bb631f955522d65874873969d0b9a4bb445e50f3a1e60f7c45f50f3aaaa4e4c2e28edb24c643cc7fa88ab222a22fa879d0f30a72447445c4eb99d7244b2879cedb0b8a43cc31f90ef0ba2446c88e88b8a72718fc2e28edb112222bcc1b8f59309e4e14bd49393298a43cc39387291f52497c88d85d121b14e4e9c28edb272622fc45688bb028246ccb4e8397117a3f1c3eb87d91bb24f2cb2b911ea727488c394961ca3075e04c1b4edb90e622e2a53cf2f15ae432ca53534590e622e29c4c8b310721f4c9c4551d8ef61df4a8e4effaf663bfcb745841a392573477fca331dfe29229e3cac3278e22b28b3d837115d5e06c279781116560de4549837117222fc95b984322ce23044379841268a22ec1ca955507ca22cc245848d0b723dacbd190f31db646dc8c15841a10e4adc45c9167118222a4c1b88b3091612347b595551df65e8a9a2d345256e22e48b388c110de610445f5345a10e22ca8b3c3df117d60dec1b9087116560dec1b88c11152188c45f955507ca5322c1bc3df117d42562538a329c37386c40d9094ad0322b420c92fca01f22cc2dc97b32dd228cc524900f2d015c064568ac11e665cec459852f21962b5c5ab97012fba2924c1b91c8af0f338466f880f2f0d480e5198b1524053d661ef88be9d072fa4ae3578790365e1c20c932e9f1b31946338f1d0ef23aa47c696f2aa7f55a4a9f53a5a74a338474195530fe63d6299ad335116553fea8b94ff2b9154fe759953f2a313ff64568c6518ce40443b78777253210644108ffca64747ac99195bcaf632b5cbd84f13965a2ffc948937325ce3c4a9f5c5ab27d5414645985ab20a14b7ea2392deafff5ffc8b388c128b6613c45985b9117e22d445c9345048e4e4cb9083952efa5554bb09747286a50b48e788bd1162512c8d983ad27b60bec17692532c7222b4c0e90591b7636f46db97cb208243bab1cd84f2c96583cb1c572191724e4c85988b5117e4d141238c4f2ffe459c460945b309e22cc2dc972117d65e0456b8b57117632f487a88bd19a20eb4aaa97471e864684a8292451d0e28ccbd993432af64d648458beb309e22cc45a972116ae22e48b393932aaa5d1cbc08ad711765ffc460945b1e863a1c51997b3268655ec9ac8b2d116222fc2dc90f5117a4914a82942d268a0eb46688cbd2166091c85b8c4f05fe54dc15a82bb115a2b0488690cb0a5e188496b964b23923d8cb078f2d18f63b7cbee88ab149240b41ed82e707ae5244be793112f7e3de48f595c71da25044a8c8f99284247e47a58e1d02a64fd48cc508b987246a4845804d073a4fa4aa388ab05f6429c1768de120b236f4b4791112065422ec278b5711665e0456b97b3268655ec59688b1118222b456090cb0a5e4b5c8e4960f18f65f744558a49205a50446d593112f7e4a8c8455393916a22fc9a282472ffe459c460945b309e22cc2dc88b705fe4e4c1ca913f04325c949c888ad221a14bc31095551e5a5c0cbd4964b2c1e22c476f949126820a8c7a593cd027a54b492a96faa6b722cc46085b911224eac9ad96c4a72722dc45d93932aaa5ffc45a88bf268a091c9ca8de11172459c460945b309e22cc87a88bd075a16e492282a320b14e4e8b388c11176216445c97ff28b6613c45993932aaa50ca9c9d84f11665e048b397ff1182516c45d88ad21962b0486688b726f2188429788b921ea22f445a82ff268a16e445f8beb15ae2d5c4588b2d268655ecaaa82e707b60f5c17696b12a0a490cb2592452c1e4e945198edf11562924816949126225c04bdf8f792b8e3b449c9961722894d1645c9167268a5aacb4d88b721625554ba350b191724d14b55969b116e22d402688bf072a5ffc8b388c128b6613c45985b911620bec12690b124e2191421595552ec20bb4a1a942d241a3fd4b25944b23664314bb885392aea5d42938c8bf2d5649c485388b5049a22e49a2969b116e42cc62797ff22ce2304a2d984f116616e4aaa976107b60f5c81b936b299549c617797fead3722d4026969b117d5aaec2788ad2d565554bd456ab91725aac8599271309e22ccbc08ad715823ccc45690cb2e56188462797ff22ce2304a2d88bf116a5c845f58b5711624d0cabd935928de30e48d4968b18f64c72b45cc39309e22ccbc08ad715823ccc45690cb2e56459c4608beb116a2d5cae8968b29365f34519918723725f7c8dd8dbf291951beb559271309e22cc4568621268a313c45c97ff22ce2304a2d88bf116a0ae415d82af28de613c45986211182526c45582191182216c1ca984f116616e4448968b2dd6532445e913b22b64b4c81d91b729f641a2a37cc7b263b5554bb0931d29915aaec2788ad2d565554bd456ab916a22dc17f8c3b24e232fcc2788b32f022b5c5608f33115a432cb9586210a5e22fc9a2839517fe313c45c97ff22ce2304a2d85b92e422fac5ab88b1165a4d0cabd93592aaa3cb4b2596071dbe2924b8096ab2b9a4b9c6d591f128de31ec126969b05460b9ca0890bf279a5824a95939b30260aac91f942318ca2c5466893272f5e5572a37cbeb17fe30ec45b88b3115a188445a88bf072a313c45c88c10b722244ae897cd275653246df849d1e7a3164b6288bd19a23feca379814a4e3613c45988b92ffe) (q (ReplayFast.packedGroup 6 0x50bc927917aaeab22ec65f8ffb2eaa548c95097cf228e22f497b93db243a3d5c974514797fe58bc7c690a325ce125c8f58eb314924a8ca9091f529ce47e49db920130463fac62c91d12bd2601ab17c8b52c5e230277ed1672ac2011c82a82e507ca3d6405c88af209a230445c871d2ba25bac42c885b117622dc1cb96df117a21bc77e5561a0aa40d45f488b507ca2d5c1eb83db05ca3d6446088b90e3a459c05c9311112245bc56b88af162a5744b758ecf1e4a28cc79b97b325aa55ec9ac956122de3d6446083e5115e574451997b320aa22e4b75903517d222d41eb82eb05de0f6c172871d189e459c05c931111220bc456b8f91228e3a946c58d8d1b1e603c089937f21a61e2c3c78497093a127ca418f9923b2369c6d997632d8a5b1c21688bd19a222ec7f88ee71ff63fe46f18b57162a3b3c96a957b118222bcae88a33092e2924b9c97cf17fe4b9c7598c4f1e4a3cdc9ac951311721c74448849d093e5b1c65f88bb0f16216c42a88b71876361470593f323ea31648fc90f710da3ab4af494f1278a3faca5691d0a1ef43dcb88945f276648cca1c4de3ad3243b472f91931ca63e4c9d98e4f1bc5451e7c8916f11820f9445795d114665eccb758b15116a0f5c17783db05ca1c748b380b911222b5c6e2944721a61e2424e849f2d8a5b1c45e88bb072e451c8125561a2924d34a23811321a61e2c3c48497093a127c52491d92d8a5b1cb9c88bd11760e5c8a38f7b91760e5c45e8ffb1da25f3c65f8cd10222044c46088b90e3a313c98c936f204a2ffc7c690a325ce418475992a323ea47e49008feb23a252b4a7895e918b2558c61c8c3b2dbe1cdc3998f7aa28f413442d96df116d409645d839711821c74b4c902521da394c9a896c9285d371646095d1116a1c7498888911b8a451cab096692e4e5874a838859288233443ea9319276658baab0c8c12ba2451c6e28f9117d22d5c7928f371d9e4b54abd935914665bac45a871d2622224445d8cbf2aa644cc8e58f1d1d32486c826960b2866439c98c88bd19a22cb45ff92910f721a74a6b95611e4e125c52491d92e724b9c75992a323ea47e49008feb23a252b4a7895e918b2558c61c8fe1187558be3dc869d1e4d486e45d83971f224ec4bb0885b117a5b7c90d962ea76322ec45b93b11bf255f2899c8bb072e0504812904d231a44ca812c8bb072e582c45e969d204a486e93a921aa633582cb4c90e7117a46cca259318a0ab3d6446085b9115d40d617782e507ca3d6446088b90e3a459c81a90550b7222ba81ad167009a0b941f28f59118222e438e80b9112222bcbff85b9206a3d6446088af0b7222e4b75916707ae0bac1ed82e507ca1c748cd8f59118222bc45c91672ffe22449538f59118222e438e88af2ec222f48b397ff0f32216c7798891285a16e4afb96eb07ca574402683d705d60f6c17280b905e2412ca2394c9092e127cc148f59118222e438e88af1de622441f2916705ca0f6c1eb95d10b725bacbb095f72ffe1e64825944729921e3c3c5886d289622f442d942d29ee0e74178811302323b448118f791f8a5a44a2388af2ffe0e7493a86c71cd61aecace91372a1a43f492f91b702fe1cbca4790ef29763abc466909325de57642b08e6723095a467bd874d1fe61bd437b96912e7e5672c14d34d1f2243b47299351249a08641658db32c5d466e45b919b304221bc77e50359176541ca2087d523364ecc45b90353052434a82ac0b920aa0444460889121a647cc3c4849d093e3814b5c8f911b9222dc45793a127525ffca168e5326a141560889043115d60861789167009a4934ae897ff0172224445e969d304241543dc869d1fe6517cb7196a5288e078ca6484971b66408c81d8e99078e37fca6d913d2e695a9605c95fd2d4a56628cdc8c10b725ffc38e88912a0e51043ea93b321a6466ca60922324be4ca436590c69ef722e47bd97b91fed412ea2588bd10b65ffc02680b92bfa412c9578fe11da2531c9a58f791c1141464608edb0b8a02e445790872ba257dc82888b705f258a2850c5c51db64282983c171017e4c1a793c86d10d62cb445a97c11466513496a8b572af63c9c38e889121462ffc5f49457265253249c688b718761e5c3cf94470c3a2b0cae5970f1f9a533c8e48fb12a6a3b9c7898a49084a316479e958d2ada57a47308ec51d863c826f6cded29b53fc645c8f590b725bac38e903f1fe222f444892b30c7e3b6c6ed905b21f25c4445b88bb22c6413ca679051262648ba8e6d61d264e1d3c63391ccad1b5a34460516fa30622ba953c8c124421a743dc9457254e45bc24f85c92d81420e4558a492622420aa8ed51d2b0a1dfcb874e499f8e44cc89b904d1c915616a8e95849cff39fc73d90eaa27b085489e523d8e3a23027bdcf7b247a45b28afc63f22be4d1494d4db1911e20bc43c8db0a727230476d94f4a87b4b5479354279182215c9a49426a1e743cca1e9166a1e70f9445f543d915e44b6896943d117e43cc9c9911d11564454a2d943d288a4e4c87988bf07be095c8d985c51db64c341859555215e5ea46ec512d915a5554bd4511da366124c24a8f6b24464472a1ec63f272643cc45f83df04ae46cc2e28edb287a22b489690f30b8a4bb441e8ff52ede3f7445c52ed8c7e50f445690f325da11ac45c52ed917e0f7c8d985c51db64bb2896c8ab261a) (ReplayFast.packedGroup 6 0x3fcc95a8e6d1e1239d499a867709ee4214a528f0b0ac615849655279a10e49e2b94c8ad21962b04799973b15ae529cbd68a492e52472293cd16f115a2b04799973b15ae4becb1890cb0f221e347ac961d117643c48d988c117d21e2ca2488b316ae3eb424b849d093e123c79b957b115629247b58a332f9a4d64988830b117a3344b24977f2b8e54641d68ffb115e2c54b259279286a46f476f88b118765dccb049483295e3cf481d8d7f189e5e6c47f8c591bde60549fa907a9bd722ac6f592df2c1145be8b79087116545be8b78f5911822244b7588ab092e428495982f1115e421c2dc95412f2e5b1446088912b8a22ecb63846711715b1645e88b908ce5b128b7d6eb11564acc8b78467117145be8b796eb1156191424b95eb0f7a5e8471c8f59118222449f397a12dd622ac8b7842b0c8a396429c925f29de3f2445c53e7a7ce1a9c1f2973ca7cf22ac21587bd27ce1b8473b8e40af435bac45584971eb2230444890a122ce20bc41383e5115e5ffc2dc92312992189434e97a12d1a22e298ac17126295baeb758f5911815bae8b390a125662244b758f5929ea22ec42b975d115e5ffc2dc95f728823d0c9d988b90e9e1d44a9e9048a9eb5bac85094f52ec222baa7ac8b9117a0c6ca7a82eb05ca0f941cb8f592dd6224485092b322ce22bcbff85b92ba2216cafb8da50f324dbc3a787511bb602e408896b92a1e4d326edd03b1bb63de475481412de6424c34e92a71c92577a6edc2e529ea22f48b388af2ffe45bc1f295d111223d642dc82eb1b4a5bac95995f7162a2d5c51991d51bb65eccbcc957b2b5e313c59687510ea642cc7fd831b19a20f5c1ed931115ae472c74c977517fe375492b869d254e29248ec8ff3197e5484b9c86f52bce4184ac694e72ca655a495191f523f248047f591d1295a53c4af48c592b5655bc61c9821276d53d644888b121423d6476d96eb286a22bab75cf5905de22dc44890a105e25bac2e28edb29ea439cb0e91b3209a22ec91a978f07ca0bac80b578f917242842e288911db6587445d839721ce4134a7a91b322ce0be405c978f2f825b7c45e5017872e459c05c92b31f42044c80b94471b82533a80bd1b30b8a18fc44890d3202e43643c5878f093a4004ba8925f085a016c8499732add722e48438b5722de22bcae88a3323aa5eccbcc957b165a2c5494895af116e5ae42dc91672ffe22c417883db05f230ec44880b9262242849598ad72dd60bac1eb8da51e02021c86496d510b24e0cbfe94412a0e5c8cadd961d158622f466887d50e9e21b443591c92766313c633937321a6513ca23861d208646a490b8be92eaa58bc85f80411b5653ac74a83ad26ae4c9495195b502a6119c2308cbd262e4f445248f992ae247d49fa95231b2a42048e28c592d124732864c8b722ce0bc41ed889105f222c445790870b720bac6d28f01010e5bacae896b92ffe2c5405c90a125663e8445d8397219222ec7c8889122ce0be42dc82eb1b4a0f5cb75916f2ba228ccbd996b92ffe0f6c05c90a115ae035c06a9133285e486c91f9821189e3712864d0c91f464e349869675117a48fc9d88e99223e05040b5903c9f471a743dc80872d720be444880b92192434ca239217008259d445e8fa3267e10b49ce5675a04e59d4a6150c991763e44b5c8497093a127c8648f992d8a22f4813903b2d0650bc7e382c72d9204fca3d94471b2d3696b759167017242849598fa102264dfc8698497093a127c6d294831f325b1c76f842d117643641cb925f2ea2424cb6d4f01a2ce02e445b82f9210e22bcae8934d022e04542dc96eb2d7222c485092b307ae56ec45d83971e0259e42dc96eb2ffe2244b0594b522d21f5c3ec8df127663a6486985d3226559e645e90272d6e59e46e68e072cf63fe2addc5b92ffe224442c97fd2882541cb0e93190faa1d4c436886b0ea24ecc34e90d32b763fca850d0a11eb22302850c71d11714ace959916701723d64460889105e222e438e83e521420f5c17582ef07b60b941f28f59118222e438e8c4f22ce02e444882f1206a22d482a9561217e237c02080471dfa582cb4c90e72366512c4578b152ba25d54c198d87117a0eb4ae88891072e5dd49ed8d7f212e3d5ca17968f2c1245ec45b8e951dbe3e443cc8ef31d423ddc9a84d87917651043ea93b3264a361c928934d2d724c62c19d03517d20f945ab916f15ae3d64460889111721c7477e943330663cdc58a8ecf115e574451997b325aa55ec9ac905521ce512cb4c91b3165a582c66888bd22ce558402388df116a0f5c1ed82e5189e02e49888bff2c5e1ee485194d70f12125c24e849f14924764b6397392a4222ec65f92e72dde0e5c7fd8f8d2a264a8c8fa91f924023fac8e894ad29e257a462c95632ade30e461d95db2dbe4c249ec97fb1ef5428645890a11f5618fc2e29669272650cc9c2850f0a1622f445d91b3209a4144ae285690ace5b6c95f8e9727665d5c6c390df245e22d4aee95c0a0a322ec1cb905122cd4c9646088912d321f549d9871d21ce4c947cf938924de3b7c216949126323e62baacbe916ae45bc56b88c111221c74a1998331e6e3b3cae88a332f664b54abd9359165a4a44a2591b319a222f445a916701724c44baa8ea311825744a2591b319a222f4448871d286622d498887d5276658bcbce83ad25ee053c84d8df31da2))))) (q (q (q (ReplayFast.packedGroup 6 0x442445b4e1baffe385c70d5701b09e460cb80500fb09e460c80755d187be22fab2cd84f2cb260da7accf59309e574446051d1a3a2492c9e25201a3a2492c9004f2f9e5e5052badd75b2ffd443e45c910f11815ce6b9c88aea5273cbc9495475a8ea459a9d3c3df274e2302ba2d74522cd36c63218db0a23f447c8b35787af0e5ffa991d3232be15d7ec27975ead0f613cb4388c0a0334064bff53e5b09e4f92a2cd84f28b1551ec279546a55f4abcc1b530784be4c1a98ac25b26295a06b4097feafef5fdcc1b4fb7affe3edc4605299a5325ffa906d84f241a2302705ce0b11713af675e91c69b3f613c6cf4fd9affe3f6446057c3b09e5f0c46052fda5fa5ffa9ded3bd2ffd523ec27948e9cfb39f4805565bb09e596ab25d84f2c962302b07d84f2c1e2302a9cd5392ffd3d06c278f41118146febff91bf118141ce83997feaa83613caa054cbb09e532aa64d84f2992230282bd0572ffd4e36c27938d118141e683c97fea463613c9185219b09e4862856d0ad1b7d54fea9f9652ac2358446df5795af2a5ffa9b0d3612ffd383e70797feaf53613cbd45285a50a5ffa788cf112ffd514ec1b9453118144c645d839728ea4d32adbd7152b6d3ae675c9130a94f2b04a5351d1a3a23faa792cb15115e460c56b8f249d9f2c54457918315ae3b3abffd7ff306d474692591d0a7574eac46050cda19a23026d8cdb1118143ce87988c0a2bf457c460508fa11e2302896d12d11813b6e76d88c09dff3bfc460500fa01e2302710ce2111814ce699c88c09bd337a446050b9a1722302936d26d118157eeafd88c09da73b4c460567dacfa2302c22d8451181488691088c0ad4f5a9c4604efb9df62302bc4d78911815d3eba788c0aa0b54144605257a4ae2302b7fd6ff118146be8d788c0adb35b644605663acc623029bcd37911813d6e7ad88c0ac6758cc46052a9a5522302aa2d545118158b6b1688c0ac1b5834460552faa5e2302a60d4c111815206a4088c0a8ab51544605349a692230276bced711813a2e74588c09f173e2c4604fdb9fb623027eecfdd11813f0e7e188c09f9b3f3446054ed90d62302964c72111813df63e988c09cfb1f5c46055e990a22302c09c96511814d6e39188c09d6b21544604e8f90da230298dc83b11815f363e688c09e7f1f544604fad92d223028fbc85911815cee44588c0a30f223c46057298fb22302bc0c5c911815b1eab1955daaba22e2925c3df117d557662790b32ab94eae7699472b08314bc84c50cda19a2b5c5ab88b3294e5eb452486453081423e45985c50c7e423ab8ad7152756492c4574fe59fca23029d5d0871165492e7ac97daae2b5c547ac88c1249622e43c688af0f223d648b788ad210e4eac459849d2d8e22ec7fd831b162a5e04b9497a91582123c24b91871e665cec8fb8fad21963cfc56b97cd2efe4c6c5f495c72a3247745ab8f3726b21e243c797151182592c7478eb5295e2cb44588cbf146622d49b0862126b65524668981311564c44524978115ae2fa49db908129065dd4a9158139fa2313cc0991f523f23164af494f1278a3faca5691d0a49722f443788b89d6b421c45788b3115a14bca4793ab116a230475a93610c4222dc42d924b1cfa205445c94f71efa4b24a76531bae2a3d64460931b117a21bc45c531ba6365c547ac88c11db622c43c6878f0f221e243c5916f115a22bc84397ff275622cc24b849d2d8e4d84310852f2c9622eca478e8f072a49d476a943b1f2254341b2964511760e548b788ad0f2222cc24b88ab0a5e5ffc9b082fb049a1e3c3c4878b1c2e3a9c74c8049290609c445c8da920ea3df4beb945f0cfe021c91d943926695916b22808911723a647529483253a15d47c95645916e216cb229350a8775c547ac88c1263622bc84388b30f1a1e448b788ad27561274b6388bb0a5e523cb258e8f24ea0e54310943b25a651247538f8f2076413476e8fc6a89350ecb8a944b1eb2230476d88b1263622bc84388b30f1a1e448b788ad27561274b6388bb0a5e523cb258e8f24ea0e54bff93610f1e1e2ca248dd7247e3afaa24d087116650ec969916f1eb2230498d88af2ffe1e343c888ad27561274b638ed5092e14bc24797151db622c417d94491d320bac6f54ed591760e5484388b3115a14bc45786211d563b541b191b71b4649ec94f543b8f1a22bc3c88f5922de22b484393ab11661274b6388bb072a2304b258edf0a5e1884bff9361091e125c98d97151db622c4a25878f0f121e2c45b885b2006492c75f943b1d563b547229400a87722ac17d94491eae45140248e9905d650ea75fd3db1d7e517cb5d5275a2de22b429786212ffe230475a878d24ea0864a6a88b7232a22e298dd7151eb21e343c891b32636490c457531b918222ec18d88bd10de22e2b8acf59309e22ccb8a88b10f2245bc45688c1263654bab8ad7151eb2125c24f849d2a0249e4126878d0f22512446090e721e258747b5904d236622ec45e8395115622dc45d82191bae44ec1b18f5705f60bbc17591551f3259346d494e0ae2b421c45955018f223d64a8088aea4f349e48c188aea4f31e443c68f592c3a43c4873878f0f121e2c8b792792e2a22bab94c8ad21962b5c560972916b2125c24788ab149228cc98891c2ae2b230445a88ad309e592c9d5950110a222cc31d894d0c8e181c24e97151ed6) (ReplayFast.packedGroup 6 0x12b4bac984f1166123424595552ded5d6645e98070636508c951981f187658b415c82b52eb2162c2c38e96a80f60dc456918311564c44524984f21962b045ab8ad7162a57ca9c0ccbf11761efc3db984f11665f6cbff90a317fe594cab48e0b2846601c9c0984f11665ffc85195632ec230ea9c0cc592806566caaa9381291e582c9008eb5280e52b29b0c8b91fb6613c4599445306e0be4bff88ad230622fc7e694d923a622ac6278c7b2622292456b8ac11e66432cb9592fb2e0e43a49028b572af6477c297936117fe5e5497e96811c1e206c9bc962b2fd628cc85f90110b16161c6689649228a579c99181132a123d7c58a95f29ebf1efc3db97ff309e22ccbed90a317fe594cab48e0b28463b0c8fc9201295a562ca018c592ac630ecb168e97aaaa5a327edd84f11665114c1b82f92ffe22b48c188bf1f9a53648e988ab189e22e49888a4915ae2b0479990cb2e564becb8390e9240a2d5cabd91df26c22ffc7ed92212f2a4bf4b408e0f1466404474b9649165a579c99191211ebd3f6e45c9837309e22cca2297ff115a460c45f88ab1fb622f417c8fcd29b2474c6278c7b2622292456b8ac1219643a4310852f26c222ec65f831b2a9238bca08980728464a8ca0b8b152199505e4569183309e2d5c56b8ac11e66432cb959707116643a4902957b303e30eca0b882f104e555484a4fcd917260dcc2788b3288a22b48c188ab2356313c9888a4915ae2b0479990cb2e564becb8390e9240a2d5cabd91df26c22ffc7e697952d0228cc80896492bce4c8c7af8b152be53f3645c9837309e22ccbff88ad230622fc45591ab1fb622f46278c7b2622292456b8ac121d218849b088bb197e0c6caa48e2f2822601ca1192a31f9a5064a0b882f104e555484a4fcd915a460cc278b5715ae2b0479990cb2e565c1c45990e9240a55ec2978c3b303e2c548664f5faffe313c63d90a317fe594cab48e0b28463b0cc1b97ff115a313c17c8c7b309e22cc2979361214647dcbca92fd2d02383c40d93792c565fac85f90110b16161c668914502260464a8491f9240252b4ac5940318b2558cab78c3b276e5064b16866d1ebe1b2c362928b1d5e3f349444e978a0647dcc2788b30c4214bc76d91af1d2e4c3c71e8e792ba9425645697ff309e22ccb1694192fb62d5c8c18ad715823ccc865972b2e0e43a4902957b0a5e60dc5ff9219291e5ea4a7b968d26ba2cb4b808fbf20da579ca9f8eaf212a4482a0bd84f16ae460c56b8ac11e6622b4865972b2e0e22cc87492052af614bcbff90a317fe505caca984f11665f6c5ab918315ae2b0479988ad21965cacb8390e9240a55ec29793612ffe2ffc8af984f116622b429793612ffe385c94c86b32bbd457e7af915f165a5c04af3953f224228cc24590190cc61b1c86a93312ffd505e5f494d71d664b9cbee941722bd38be62788ad230622fcc2788b32fb62b5c5608f3321965cac97d9707240a2d5cabd91df2352418461d97dd2b2a0f9c7f74fdbb09e22cc9b088ad2ffe20ac7ed8e2f235a38f49958e8a9c5f38bc4605807997e22ec45e8cd11ff6601a92dc8b9309e22cc249918308565ffc49e8495115a14bcb07900525e2334424b918724b65f6c7a08c7b2f8628cc5ff8b571d9e2c5456b8ac11e66432cb9592d52af643a4bd695e711760c6c7fd943d0c424d8465f90a32a9247b4a3f95f3148e131462791eb282247e490094ad29e2508c951981f1d6630ec973941926723f145f48b2d2f263b54460547f94be12fca3f8ecb0cf61dc47e151ed98f65ffc8518bff2ca655a48f6941123f24804a5694f12846313c70556a79876313c7d852b7a56e474456196a721a6511c5198b5717fe334461d9099115e423c4558a49165a4c449ec8dbf2ad23cf4a5794231d864c9c71193b7116e086445c88bf072e22f418d92b70172533cae08c4f18b2500c6328f1d057e4dda8e8d38d115d505695b9415309e474456b9841282a613c8e88ad716ae22fc45e831b1ff64adc6688c3b116e43a45608ac32d4e0e5cb8b84af095654bc4588b2d07b64a444579633254232fcb4e96c9269e22e4a9196cb189e46a4a0891f9240252b4a7894232546572c10c824d29c20a6414a83d720416106b5398412d4e532c4575841946647248ec984115855c5e56b90e9158614bc51991d92c1e22ba8e8d183115d43a68e490e92b99505645c88bf117a0c6c95b88b7189e505465f91d117d62fa417f8219072a22bcc2797db16ae5eb45748aeb2d2a432cb8b88ad21564a849488b2d22b2474c91e935b25924f3cad1925f078e0f241268a3327d64fdc17993c720865b3452351599b623b6c86588ad15d62ba42c985992d2a22fc1ca88b704324adc17f88bd06365ad4a1996b7226a3ad4af48ed71b2602241b38fbf0f6e557c8ac930b0cf61dcc8bf51d197fe535c8e85415a56e22bcab2d7ff309e5f6c8fb922116ae5a64bd68f3f21965a1c4568a3321564f1c9508a4925223fd4c018b2ca3a3613c45e8ffb19a230ec5ab97ad2d2a5a4c78e91a9282247e44578f1d117a3fec6688c3b2ffe428cae492a3284653c4a5691d0a10f4a448434ec99d925b2cab25087a542421c5ab53c595863ccaa33d46724013ca6a088f28b00f47e4c034f29a3f23ca2c03d80724013ca67949200a7b3460c9ec9836af7760dc8c197ba9ffb5ffc83c8ffca213)) (q (ReplayFast.packedGroup 6 0x5f6ca6593550cfe5ffc34d84b1095612b4311831b072e3fcc37986f50de25d44bff984f11665554ae897db249622fc94688bd24d252fca6593550cfe1a6c7f986f10de64834455983706360e5c81384ab0c465b247ab97371dae5ffcc2788b32aaa5744bed94cb26aa19fcb9b869b1fe61bd490688ab306e22fc94688bd0636492c1cb90270956188cb648f5724d24984297860b2d6e0b9c8008f991f4236749364ed7a91e4fac87788b10c8e3e64b4682e71fb22084b5b5751a1865d44979948f0c8e5a3476b8fd91cbe464c3618fbd1c86393c7e150edb03e5eae9518d849b4f60dcc2788b32fb6532c2558623241a5ffca4793eb21de5a3476b88b11dbe3f64b0488211d32011c6d397aaad6f613c45991832aaa5744bed94cb15ae2b0c87488bf2ffe1bd41eb920d115660dc25586231eb2492c94688bd24d244a4b5b88bf0716424c94688bd0636492c1cb984f11665744bed97ff306e413448690ed1cbe58148db929d03c63a9c6d65605923e5812b5bd18315ae5554ae8920d14925ba497d924b306e613c45997db299612ac94688bd117e0e5c18d86232d925ffc377955f1e9e48145ab957b23be1bdc7ac88ab189e409c7ab891307ae0be463d8cbf21462ffc58a97ad2bce5adc65f88bd117e011c891924d03622fa496892e726463acc7058d84ad6f3c74b5b93231d4e50447b498071bd24f5ca114d85a8223612934c31b072e5554c2788b32ffe60dca2282f901720bb4455903f085649a4aa054bf917e492c8b7967b946622fc94688bd0636492c1cb9555309e22ccae897db2ffe60dc63d82f907ae0f6cb3d842b0c8a1f04b258f2b162a52fc8c18ad714665134c278b572f664a3445e924b11665744bed967b2aaa1914b258f2b162a50f456191c9306e291c949957b18f632fcbff90a317fe5ad4bfb97bb2bce594cab494af2822601ca118c4f1c1552fea5f918315ae5134c278b572f6650f4ae8955511661914b258ac3239260dc52392932af622fc94688bd0636492c1cb9027197e2ffc9ea9135042e086495692ab17d24cb486d94d726e65eec9739653276e52bc7e894111e7a3612a5fd34d01125adca5f977124d349a4a494d85a846601a795c8bf12260f6cc1b82f906360e5cc2788b32d723cac07b8103060e0b9c6c2934d260e483c7c896751f8e51d402394cf26fe41340c0817f2ba559ee45f891307b60f5cc1b82f918f6460c51997b3251a22f418d924b072e409c65f8ffb19a25554c2788b31156313c7958307241e3f1ca3a83c72d6a22c47e682cb269a59ecb2a96cd1bda3d5aa3acfc7027e51d4b6f91351b0a533c107817f21753cae17c88bf06360e5ca6c82a3053e53ac86183a71e565b7c8988d992e514a3645f9555309e22ccae897db24965ffcc1b88b91eca39f49468f0d2e82403c45588bb197e0e5c8b78c7b05f20f5c1ed891301723becb43932b2a625ae4a1b923f235a1a7c8d98e9f1f964af4c2788b31f9622ac8b797db1cfa3d9478688bb072e3becb4396b9306e02e417c902728ea5b7c8988d8f26fe434c71e8e8b235640fcbb19728a57b333c95e91ab207e38046c681411bae39947e382b32b724d32700d837117e5ffc94688ab0172313c17c8c7b249622ec1cb94d9053e53ac8618e01199e5ffc94688ab24965ae4c1b88bf11760e5c65f86852ba23d9441596bf2ec6554cac78fcd0a2a4602700d0af027e4b047e3934d1c0256e295ecc4f2ffe4a3434295d11eca4af4c22939f1f9954c6c1b924b2ba2555445f88b922de5ffc94688ab0172313c48983db07ae0be463d984f11663d9478688bb072e32fcbed8e7d201e5d04a989687265650dc91f96732ffe4a34455924b2d7260dc05c82f9117e22ec1cb868506363c6c1a7920f21865c64183816b215d3c6e92588bb06360e5c7e391b7309e22ccae897db2ffe60dca3a96b7226244d49bf8f9105663c6c7ba88c0ace746cc6679673199e574445f983705f24cacbff928d1156492cb5c80b9189e31ec45d8397197e403c3428f651056465c8879089207e0a8c14f94eb21863804adc934d05664b046eb90af2bc65afcaa98fccace7337c7e38fcd0282578ab94d2c1215d3bee45d86851eca20acc2788b31df65ca47ad8511063659ca995d7ff306e474c7ee903f26553c6e81f8ff2abc7460c41597ff0d0a578c9468f65309e22ccbed98370c7e145478d846926b63f2cc2285ef235617c42f994de9f9b5ffc8518bff309e2d5c52497832b5e479c8c18ad7268655ec596983711564c4461d924b146647648e39373303e5a9ca0891f9240252b4a7894232546382cab48b152b11492e92588ad1f9a55549c64fcdaba222e4c2788b31f9a124cbff842b092a22b429790052fb6188497891f724425a0440d85032c564aa42af8fb90cf6395a978d183309e22cc7e688ad0a5e24f4215900509265ffc24a92f1117a496c45f4fcd917e60dcb8a88b9306e22fcc2788b3288a0be47e694d91fb61efc9b09381309e22cc45691831582432c2978b1521994e069c088bb309e22cc4568621230614bc6328c671ffa0aac15487730ef218eca4f93532eb54e069b08cbf117622e47ed87bf0f6e613c4599445306e0be4bff88ad230622fc7e694d923a6313c63d97db15ae2b0479990cb2e564becb8390e9240a2d5cabd91df0c4214bc5ff95e7264650449c094071466) (q (ReplayFast.packedGroup 6 0x4f7ca9f90b32bea4a8ca08942329e24efc90094ad19be3384abc8ed1101e1f7c752937f1ccd4e8e8c18ad72ba25554bff902711764884b438a332c7e2b0c8e488bf249660dc17c900f2c6247dc86a984f11665f6c5ab90a317fe523caa388ab1492596498896dd2382479c627957b274618948308db130063fbc8478e29085230ec77397052352410c58a9564a0c360dc92595d12aaa22fcbff90271176488417c91832d0e551c45596dd2746511ca679579309e2d5cb1f8ac314664c4456b900f2c6229248e0957b189e428c5ff965923ce472465e90d5251a33445968fcd2d0a42cc9b990612bce5044a9f91f928cd4e8ec278b572c7e2b0cae891832aaa5ffc81388bb24425a1c51998372a8e22ac9888ad7201e58c452491c12af622fc9258c4f21462ffcb2c91e705f25b748e488b32fb647dcb4c8cbd21aa4a3466893eb165a5a149b995e727be42cc99194112a7e4a8ca1194f1277e4804a568ce127461f7ca2a553fb06e22ac9888a491466613c5ab953f162a4f62b1fd83724965744aaa88bf2ffe409c45d922105f25a1c80791f7197a43549468cd1309e22ccbed852f0c42206c28197a9243258fc9c6948f2c1e5144323934d20fa22ac089811102325c24abc858b189e3f34aa294f72c5a41b4763968d1f7e41da813d28d117a22fcaaa984f11665744bed924b2ffe60dc934902723ee4884b4c96870fc6599cae891832aaa5ffc81392212d0e28ccc2788b32fb647dcb4c87e3201e492c45f928d117a49a46688b5721462b5cc1b8bff2832474c91e981326b63f7461d8c7b235a497c2148ff505f20f5c1ed948f1dce22ac52491d92cb240fc98896b92252479c6278eb70c7e191c5969343238e55ec9b9981f2d4e500c61d984f16ae460c56b95d12ffe488480788b30c7e4d0cabd924b306e28cc8ec8a4911564c4459691c726e6607c5ff95e721465554b2c91e72fb647dcb4c87e7251a2c546df9521256e4f64a73860715864d3ca2a8e1b1f25500e62c8f3d28463b0c99394032c9e31946338f0f2e0a1d1c3bc91ff0c4a4ef43748f690d821afcbc28fed276d3adec1b93112aaa613c45995d12fb6460ca478c3b14662b5cbff9221201e58c492588bf251a22f49348cd116ae592c8778eb71e822b0cb8291c1235255ec7a297ff2442403cc2788b3306e2c54ab24f45b03e410c9518b2d28463b0c99394031e8a3162b33c2f92636313cb338ac30a5e18848e8921920fa5c24bc285630ac2598cb198f691c7646b4965566797fe460caaa95d1309e22ccb33924b16ae5ffc910900f15ae28cc8e4983711564c445968a492d0a4dcc45f928d11625b3cab493432af65dfcb2990a323aa56bc8f397db2c3a53b474791f72d321f8c3f0839721aa334475e8eb11d223a4c37988272e1e46142ca95f507ae0f6c489970b30464edc901804d043209c481082952b193af68c195552ba2613c459966724962d5cbff9221201e60dc56b8a3323b229244559311165a3af49b98bff268655ecaf388bf251a22f493496cf2ca655a485191d52b5e479c1cb8cd127be42cc1eb83db12264c8cab7924b2ba247dcc2788b32fb65a643f2961d1d1e53b445596dd251660dc9888a492cce2cb45ab97ff23062b5c5ff93b7009a086413886f724062d045a185fd20da4ef4b468ec70f6e3abc3a281192b4155beab7970aa0fb4c3c83e88c09ee35ffc37988271ee14c6ec2788b32fb65874bff92212d0e47dcb4c9837085619143e09473263648bc23394c12cd54c6e98d9389118143568b78c7aa5175ffc5748aeb2ae2164c836928aad9f613c5ab8b1527b14f7ec1b9311251a3344aaa95d12496613c5ab918315ae2ffc61d981f2d4e4f7c62c8f3d28463b0c99394032c9e3194633877305b6557cb6753df987628ccc278b571e895c2ec1b88ab26222924c278b5723062b5c62c8f3d28463b0c99394032c9e3194633970b1e1e1dcc16d91ff2d9f5b3c9014fed958644827a2cb1527b236fa821d705288e60dc9888c3b14664a3466895552ba2492cc278b5711665ffc851918315ae2ffcc0f92a328463b0c993940318b22c54ab18dbf25ce57cc5f49571009a410c7a28fed0be6118c9ef5027a496574445f928d117a49a418d8ffb072e3344aaa984f11665f6c5ab97ff2146460c56b983717fe32fc813941923a648f49ad92c91fba30ec63d91ad21aa497c80784291fea0be41eb83db122628cca4796311dce22ac5249659262244a462791e7241e3f34a3a863f1b625ea41e38f41158647fcb8291c12c9246a4abd90eca04f22fc94688bd0636492c1cb90272ba249a4aaa984f11665f6cbff9837297e532c906862326aa12ac45596c905f23a8c34d8f571fe646ac81f82a329d6430c84990010f7e1edc8d5918315ae5554ae8920d14925ba497d9837249622fc94688bd24d2313c7a797ff309e22cc48982f92fb6532c25583970636188cb6484a7204e2d5c8518bff0dde1bccaaf8da70a5e182c56190e9240a55ec8ef90571d6a3f64a1991392fba535c7ac8c7b197e613c45997db1d6a3f6487391390e924b9c6338eb3295e5eaa82bd7ff0de61bbc1cb984f11665f6cc1b968d20ae3dcc2c7859329c64df475392b09ee7613c4598f732ffd4006965842d20023e647788fa111623b7c7c58567274d3fcec1b924b2ba222fc94688bd24d252fcaaa984f1166) (ReplayFast.packedGroup 6 0x2924a13981f2cca5344baf8a331586188c22c87ab2d623e74ba7841b1e225b5c75d88bb2a1a4d741b388151ee1607ec278b5723062b5c92588b7284e555445997db2b2a22e47f793432af622fca0c97612ffe60dcadb8c7b1872428c5ff92fb1e6e479c8598c4f2352607c951942325ea54e4c035701ae02607ca9c92a3221154e6bff88bf2aaa60dc92588b7309e22cc45c95b718f630e48518bff23062b5ca1392fb1e6e479c8598c4f23522d5cbed95951fde4d0cabd981f2546508c97a94192ec23344a7b95392e823a3c9638b2d2d325f64a478f7f11564c4452496b1264e28ccaae8dbf22422b0cbc38f11103647e490094ad29e232f43f08f711d8e41b485c57d9affe428c5ff918315ae492c45b942725f63cdc8f39595306e3dfc4559311149222fcaaa8c39309e2d5c459852f0a7214ec4568ac32fb24d2486a95cd19a250d476d8b2d268655ec45c8c4f216653dcb3295391d1e46a4c0f92c72546508c97a9327300e5574b588dbf146644827bfc8bf249622dcaaa984f116610ac1ef97db1fea244c7bf88bd2f1222ec92b85392e3e567c84997131171495e45f984f11661914aaa97ff249622dc1ef964b115a495c1ce9837009a0bec48995952fb610ac7a0948f2ee255fc95788b928321f04ba094f71d1e518c7df874d1d8e209c3715789b09e22ccaaa88bf07be5f6c7fa9789249622dcaaa88bf309e22cc1ef97db2d863fd429c8f5311715e26aa084932f1222e292bd7ff21462ffc8c18ad7249622dca1392fb117e613c45983df1e6e479caaa8f7f19a2495c63d8c3916ae2fa4b508e7f25ce558c91393432af6572ca6b97d5214a508c97a955d264d489ec2788b32fb65b0c91391af28b15a868c18ad7309e509cb188b572d4255ec58a92d4ad43613c45997ff117e492c45b83df2306555461c90a317fe2fa456b942725f63cdc8f38f7f2d424b9cab18cbf19a2495c63d95cb29ae5f54852942323ea55749934f37b09e2d5c79b945317d139fe8c18ad7309e22cc322964b1586483451991c92cca22e27bfd183309e22ccbed8ff51efe5f62b50d24b2aaa509c45f984f11660f7c8c18ad70c8a592c561920d1466472445c9665916e5654c2788b32fb62d5ca0c974129ee3fbca9c8e8f258e5f72a13d55523062b5c77697e31466292490683df117d489ec2788b30a7214ec9a497db1db6489ca1356d9b09e22cc8c386472c95383e45b9595309e22ccbed88ad0c4214bcbff88bb1f6e383c33696d91036140cb3284512d42177473f8e4f1cc54b8e90092e32959403e45b918315ae5ffc8078eed0cc646faa68d84f16ae460c56b94d0a58f4b1caa85109a84644228dfd1bf1465442697a9806aaa322dcbff95510f524422bafd84f11665f6c45b918315ae5ffcae691c9149228ccaa191bf0cc65d7a759ceb31c15492e92588b8afef291c8c18ad715864724c278b57306e5fdc85a93c6a497492c45f90d5251a22f4aaa984f11665744bed8b5723062b5cc1b90271c1a384470a85391f5e5e2480788bb197e5a74b189269299659642158645241a1f04a5e960f2ee228ccb3d8ac31e564724a0c9813148e30ec9498b152af650f4a0a981f2d4e5044c0394231e7a36fcbdd90b50a1e436c2358e210bde539c90895931c9655c48de5659a49622fc8b78a492f06492cae888bf251a22f4c2788b3204e3834708978923062b5c70a900f2c62555465f90d516ae5ffc8518bff189e596456197a928ca56bcabd91e72bce5ffc8518bff309e2d5cae890271c2a403c52497832aaa596456197a92b5e479c8c18ad72c625194abd88b32fb613dc45f8e0d1c225e2445d983724964744865928d21aa5f748ec8a3309562c54a0a96471181579eaf391eb2822601ca118fcd309e22ccbed92190c8e60dc8e886211c1a3ebcb4e8539291e5ffc20d84ab1f0a50a49518eb52d965c1440a97849f9b492cae888bf251a22f4c2788b3204e38347089789117649a46278ffb197e385480790d519a259eca0c8fcca9970be4c1b5659b06e492cae888bf251a22f4c2788b3204e38347089789117649a46278a492f060e5c70a900f2aaa5f6c7d791830a722d5cbff90a315ae2ffcae696592996188c9fd93e1095622c4ad78edf2d92479cb2997dd15d64db4aaf85630ac2582433d9834aca7613c5ab918315ae57448138e15201e555470688b30a724fec9a1957b165a492c45f928d1c225e2465f90d52ffe428c5ff95e72ca647aca08980728463e149518b152b115966524918315ae5734c1b924b2ba222fc94688bd309e22cc8138e0d1c225e2445d92691156313c9888ffb1c2a403cb1895552fb63ebcb4e8cbf0a7243546688b572ffe428c5ff8a332dba59ecb2c91c12832479cabd8c3b1f9a42d49f59447299e2c5478e8f2f21d93e16c2788b30c46572461d95451f0a394cbe388c0a3d747acafa90b32019594e65f96532d0e57d46c2568797fe594cab48e0aa1db46a48765027aba2409c45d88bf306e0be4b439221affe48848fb9555309e22ccbed983701720bb4455903f0856551c7a488c0ad0f460c56b95d12aaa5ffc81388bb24425a1c519963f1586472445f924b07b60f5cc1b82f923aa403cc2788b32fb647dcb4c8cbd21aa4a3466888bd16ae428c5ff93a30a763f74c01931b165a4d0cad788ab149255ec8f393112dba5a1462793732bce)))) (q (q (ReplayFast.packedGroup 6 0x2b5c8ee8f372ffe22ac18580b92622520c75391672f223b24af68ffb117e0eb4b748a3321062924bc19707162a4b54457984f16ae55ec8c18ad72fb622ac18593112906445445c91d3189e3c7474c97911d92459c45588bf222a474c18580b905f25ba4a4194352ec2512cbba942f1afd3a6661d8e991b263aacbba8363042e43d491f9135197e5d6cba288ad1582529c70b8be921965ea48f08dab2b1a57cc596941125464204ae3942321593a9e45b8c392cfa50d4801944b1db63344bba8d7f165a22e46278f572a463a9c9fc96092a42421ca7b8e8f258e3b7ca73944f2c9643bc7a0977f235222b4561944726ae53fcafe91d72b662fa4b6394232102562c76157e19d9259f4a1a90032fc13a66764916705f222ac05c8e99285f50bcb0488ad1dbe592ab74c8bf1d9222acb7481ef1dbe095ca6488bb2aaa22e4bc08f9d2fb622ba7cecf9d2b8a22f49f288aeaf0314e4bc093e0a99322e4b5888aeadd35ba445d88bf11725ac445756e9a2ce3b244579183115602e4a488b151e4a3cdcc278b571d9e2924b7492d52af65324aca88bf11725064bb05595a2ce3b24aca97db290622f4b3e88bf075a0c6c6bf944b2aaa439aa64d79122ce3b24af6984f16ae460c31197db2ffe22aca418a49116e30ec45f9555222a095c45c8c4f2992474cb58848b091a5bdc45e977520760c6cae28e992a463de4b4e907927d6512ca539549165a439c923944f23525ec46d1910929ce2fa46d58f3c9e5353fc79453e59cfa4f92794d5ed1f6256cc794566daf22459c12b966d2aaa498aaf6cc7b2f235e44c2788b2aac730ecab195ed277d3b26c278ec8a43f313c61c921f23524422a8cc8b92166313cae395192b7a481a764d55522ce22cc4588ec9117e5e44759825727fe474cb0688b72cda22ac7d38ff51da622e29ffc8b111663b247d38edb2aaa5872759d0a3115d3b2645d8ec91d6622b445988b11f4e18fc45f93ff04ae56d476488b1117e22cc9ff8eb30c7e3e9c93f951f2cae3e72a8fd167117e22ec45683970c7e3e9c45786232a3e520445b82f929b251148b5551fa2ce547c86894d8ab6b22f4ada955525e55366311863f2f223e9c76d94d923a655549d3916b298a14ec2459748a7ff428c457574d916618fc7d395552e365d3429d93fe9da722c476993f09d9322bc45f916721463acc45688b32f2222c47d38edb04ae3b2445b82f9225a57ec05c830b261a4454aaa90af23a60a8cb0e90e7207222ec82683972c6e4b04b1155fb916622c47d38edb115657ecaaa9831259222e2c18c8ab30624d6c45c5831916622c47d39831275622e2afdd5552c3a439c45d88b9214622cc12b88b11f4e57ec91285cd117a57149f54ec9916622c4b06959b9db65554a1a4eb391625554bd488aea3d7313c8f58eb31e515b9e29796e69c1732f445d8c4f1c16508cacd94f11d9247f49714ec39d8647babc8d791115d481ead99108a15b42b4a3092071e46482ca509200af23459cbc888bf2e2a45bc45f5715915a5c549c64f3d987622dc9518f3d27f25f946df974517d1584661d96112ad23cf4a3095ed281547be903920b23dd580e77f9602abf73bfcafd4f659dfe3d92aa2ceff2a895b6677f96d89e6f3bfc79b500f9dfe403a910ceff24414eae77f93aaaebf3bfcbaf4e7f9dfe39fa707ceff1c1d43ce77f90f2a6333bfc98c512d9dfe44b276dceff1db53ede77f8fb6a41b3bfc90651ef9dfe47baba3ceff2e8d473e77f91ceac3b3bfcb0e57eb9dfe5faa8a1ceff22853b4e77f8ed2acfb3bfcb3e55259dfe54926d1ceff1b462302a7bceff29ed5c3677f970cb0133bfcc0450f59dfe43d2a5bceff296d4fc677f93f0af873bfcbe154c59dfe5312ba6ceff2e995bde77f96f6aa0b3bfca8256ff9dfe5bfab69ceff2da55af677f96bca02b3bfc80a88c09cfb3bfc73e53799dfe4de2b4cceff2d313b8e77f8ee29eb73bfc7ad564b9dfe592aa1aceff2869583e77f960ea8673bfca1950039dfe400ab05ceff2c15583677f960c9e833bfc7a0542d9dfe50b2a83ceff2a0d532677f94c8a9033bfca40538d9dfe4e328e9ceff23a53f7677f8fdc9fcb3bfc7f254ed9dfe53b2964ceff25913df677f8f7cae933bfcba455e99dfe57a2acaceff2b294d6e77f935a9d6b3bfc75a4e8f9dfe3a3a7d3ceff1f4d506677f9418af9b3bfcbe64f3f9dfe3cfa8d0ceff23413eb677f8faca8573bfca1551f79dfe47dab9dceff2e75461e77f9186af233bfcbc850e79dfe439abc0ceff2f015f6e77f97dab08701040229842a43f22dc61c8dab2b655b1eb6388b69c17313c705540b9d86502ac16d82d11514ffe92f93fe9c17382c90f92a2a817562c8fe940b24014efea30959bab364efcb0d9200a9435284a564eff87be22faad9d5b311713bdeafe8be8ac6f22ec1cb9637027e3bdaa53d4a71159580e2978ad72fc6580c77f4eedae563bb4a8e9302aa6754cc45755fb91621904afd55b3a16656ca8f5c8b9189e47aa981d303146549fe185927f11553ec67d894b12c815b1e61c96c6a14722fc1ef97ff21462ffc8c18ad7249622dca1392fb1e6e479caca984f11665f6c45f955518722d5cc1b88b9189e42ccadb94191fde46a463d9761268655ecb80984f116622fc92588b711725064bb088bd2aaa5f6caca8fef165a5a648d997ff2fb260dc7bf88ab2622) (ReplayFast.packedGroup 6 0x5dfc58a97baad3322ccbed8e7d117650acb4c88b89e7f613c45988af2fb65e4473e88b71ff622ec79f8f7d2aaa3fd47a988b89b3f22ccbed8ffb2aaa367c73f5791aaaa22e4bc8984f116639f445d88af23ef5f6c8fb9698af235e4473e88bb1e7e22e48b388bf1cfa22ec17c9221115d5e46bc89167117e39f445d97cd117a0eb4c2788b31ff63df479f8fad2366095c45c91152aaa5f8c6c18d89053e56c411390af23565d348b388b328e60be4322852f0a76497c4568fdd1fca4a0c744922f21ce434c25a92112896525aba6d541115d5f8e76491672bda613c5ab918315ae22cc45f9115148e5f8c73e88bb11723df47fd8f3f28e65d349a1957b2f0656bc59683d72aaa313c17c83db2f9a22f41d68fad2366095c3228cbd2b8a4054be1852f0a765b9c92f88ad15863f747f288b517d23a7c23392832b9a3bfca6055cdab9a48bc87390d326b212d4a258e8f29da28cc8a49843030a3a5457481532fba22bc58a92db27a25f3caa192312f761894a91926718764d5cae3908123e25724a089562af8739f445d9555309e22cc45c8ffb2a8222baae2d555309e22cc45c8ffb1cfa22ec29e9541115d39f68b38e7d117a22e4457984f11663fec32297db117e095c18d95c52f865af485988b705f24be4b0788b9115e613c4598ffb117e095c73e88bd2b8a5554aa0560faaaa583cba19607115a511c1cb969d1e3a4b8498a96e1010e4972b5ec8af309e22cc7fd88b9117e095c73e88bd2b8a5af476795552a813b3eaaa95ed22ce22bcc2788b31ff622e48c18c3b18720be45ab8b151d9e2b5c88a8a472fc64b54abd88bf04ae39f445e95c52f8628cc18d97db0c8a3c9479b960f2e86581cba388ad15865fdc1ed94472f76513cbbf951907ae38fc5f456bdabda459cbc88c4f115e613c5ab8b151d9e460c56b88b3222a291cbf192d52af63c9479b8ffb117222fc12b8e7d117a5714be18a330c8a0eb4b5e95552c1e5fdca2791a9158622b4bed9743063644241ed83d7254636aca7f8be92efe0becad297bb27aa3b6c75c8da321ce474cb4b56bd915e613c4598ffb117222fc12b8e7d117a5714aaa9541b09e22ccbed95411fea124cb5e4e7d9cfa613c4594e7d915e5f6c7fd8645117e22e4aaa8e7d2e36497c9ad84932506582c2e9916aae375f6c45c9555309e3fec32288bf2e36125424997492c0e5a64bd185d11eb55e8e77f97a2a307460c4575115a22a22e4457955522ce3b247fd8645017222fcb5891f72fb6613c7fa921930125af4456954309265bfc91783db116e3e44a6782f92dba45ec1eb9318a22b3fec4578645222a5554b2551159d9257b48b388af309e2d5c58a8ecf117e445445c88b72832403c96a957b1e4a3cdc4568ac32ebe3fecacd8b2d25224dcca2790b32fb622ec12b80b92aaa5d84b2d942d239e5dd490f91b32ee25f847ab8ef6a22b5e448b38ffb0c8a5f6c45d80b905f2555488a82a3053e0f6cb2d921907ae22b4986839729d6433c7dd911f258204fc9a692491f8d3fee4578ffb1eca22ec8fb97db236622e4aaa96989ecb22e445797db117e3fec18d88bd236622ac7b294b72cda22da7fdd55522ce3fecb7488af23062b5cc16984f16ae5f6c58a88bf146622ac9888a492e72459cbc88ffb117622bcbed88bf115644548e991a12a0e3cfc97e979122ce3b24af696e91466420c52497832e0e2c5496a88af309e2d5cabd91dd1e6e22ac45f911523a63fec45d91f7017222e4a198b2d25224c448c195212ab6513cbed960b117a0eb4668830b07ae313ca8282a3053e0be41ed8ad729064c34b5c90cf29d650c498c815317d23e649a693d1262e5f3c9bc82bb055a548c9b693f504ea2b0c61d8c652102539ca8b93231826584297ec8ad25fa4e349878eff2c655ce645b8c391c1e5ce4b3e8ec922ce420c52497832e0e4b54c278b572af6477479b944f115622ecbff866d23ee460c56b93112906582cb0e8cd128963b6c5968edf15864f64bbf8fb1abda32f4a7f8fb1282222ec45c8f2919be3384ba99579211a54cc8eb8e0a9dbf459c76488bb23ee5ffc45580b92906592c2818edf1c6e52449da4ffb9d925e448b388af2fb622fcb7488ab0172520c7fd88bd199e5554aa282f9222a0f6c8e9829f05460f5cb69923f2bd20e5cb5c90cf258204fc9a6918d1f8d57a6bc891672bda3b2445788ab117e551488a91d32da632fcbed960b2bd23ad405c88b9286e5ba4519908314925e0cb838b1525aa613c5ab957b23062b5c8ee8f372ffe0c2c9889483115a2b04a53852f2db2188486597a9274a57cca27948f26ae2cb4bbf91eb23ae2d0cbb5958ca86f3bfca1b5545915e22dcaa290029ff7555476491672f2257b47fd88bf04ae22bc8c195c52dd228cc8418a492f065c1c58a92d5309e2d5cabd8ad7305a477479b97db11564c44a478ea71b225a4ca6e97ad1172313ca2797e1116e30ec88a90f323a62cb4a9094e72efe53fcb5393db21ea48fc65f969d1e7a5d14a0888ad1582508c5f496d90c42475c8408ffd21594f6e76495ed29ba613c5ab91832a42539c8e98c3b116e313c1b296931ff62b5c66893db289654148739247197e5a7479e8da328222b04a118be929e25f94840952528c24b62753cec922ce57b44579183117e095cae297db291e0eb4b748a3321062924bc19707162a4b54c278b572af6)) (q (ReplayFast.packedGroup 3 0x5c3477f9802ae1b5c34bf59809148e595c59697dd092653e466890152242513c997839d2efe3a0c8f5560391665e44b4a918315ae580c9e2972aaf23613c4598e7d11765e4445b8d9f228622e26cfd84f2f2222bc6cf88b71cfa3cfc7db8ac31e662d5c45d97ff0cda460c56b942b2d32583445991872e763bb47078ffb2b3656bc9a1957b289e4a145198c39197a334488a8a472af239f4c279791115e367c45b8f3f1f6e2b0c7998b5711765ffc336918315ae50acb4c960d1166461cb9d8eed2b3656bc9a1957b289e30e445c90731dc653b49639115148e3344596928514664ccc890977f162a3ec2abcd5791e52) (q (ReplayFast.packedGroup 1 0x4ab4a41980f2d2a3a9473e8cbd1176460c56b88b316ae1914b01963125f622bcbed964b241a3cdc7fa88ad158628cc8e492052af622e488a91f72a82) (ReplayFast.packedGroup 0 0x22bc8519555309e3b248b395ed117e095cbc88d8d1b1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000008000000080000000000008000000084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000008000000080000000000008000000084000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000008000000080000000000008000000084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 123, 175, 207, 234] 0x40000008000000080000000000008000000084000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
