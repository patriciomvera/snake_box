import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf7de825a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc39867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12689c)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x1ba2744d81d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615428)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c43786d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd159b244)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1035ff3fc)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1378be)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x120890)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfe5f525e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144858))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe35bf37c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394568a5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x113e2043e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd85a9248)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x109e0c264)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5602c)) (.fork (leaf 0x15a2744688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb956b236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x121e3c272)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23746689d)) (.fork (leaf 0x1d21a433829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f88e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xfb5ef3dc)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe0dba24c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2744a88d) (leaf 0x2b7))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11161b268)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc31833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x106605262)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb5563234)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023846f8d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcd593242)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xba16c0e81b)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130830)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3946a8c5)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1368bc)) (leaf 0x3a03c0700d119c32048050))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63ac6586b)) (.fork (leaf 0xea1cc32835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10c611266)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x72064)) (.fork (leaf 0x19a2744680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf3de0258)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11d80a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643484)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc3d802fe)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x18620c21803)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12e82c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdfdb824c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1318b2)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13224444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb355f2bc)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11be3026e)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xcb58f240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xff5f73ec)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c1380)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x114e22442)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1d439865) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbc5712e0)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13a844)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758730c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xda1341680d)) (.fork (leaf 0x12223c46889) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe25bd24e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13583a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd65a5348)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x20230440841)) (.fork (leaf 0x1722644b889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1328b4)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7)) (.fork (leaf 0x13623c45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11b806)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11fe38270)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcf597242)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1025fd3f8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe75c7250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac678cb)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x117e2826c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x10e18d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf5de4258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc05792f0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b846)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc357f23c)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf8dea25a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2844e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1348b8)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021c437831) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c336)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e27c4c897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x103e003fe)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb255d2b8)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xca58d240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1541a815)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfedf63ea)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe3dc037e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2dc578a7)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x114621440)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63b4758cb)) (.fork (leaf 0xf21d439855) (leaf 0x141852))) (.fork (.fork (leaf 0x107145) (leaf 0xd95ab248)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153876))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x19a2b44688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba56d236)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x122e3e272)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc6d8623e)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1340e80d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x10d1ef)) (.fork (leaf 0x1ee1dc39837) (leaf 0x145683286))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12781e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x111e1c268)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1722d41c835)) (.fork (leaf 0x13225c4a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x107607262)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5)) (.fork (leaf 0x11e23445883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb6565234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xce595242)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x101dfc260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c668cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11762726c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdc5b1360)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x79072)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf4de2258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x126645274)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21e434867) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc4d82302)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4780f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfadee25c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc31833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x123896)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x105e04262)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb4561234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x138840)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x121812)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x12e25449883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xffdf83ee)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x102a03) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1288a0)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba354668c5)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x115623444)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdb5af24a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133836)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12c828)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbd5732e4)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124e42274)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc8589310)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12f82e)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021e434859) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe2dbe37a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11361f26a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x124898)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde19c27847)) (.fork (leaf 0x1422644a889) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10960b264)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb8569236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1398c2)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x122894)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x102dfe3fa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x118e2a26c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdd5b3364)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2744d895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14426)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12d8aa)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x128649276)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc2d7e23c)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf85e925a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdedb624c)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744a88d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x134838)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021c437851) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd1d9c244)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x103e00260)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb1d5c2b6)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a62d26e)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6789f)) (.fork (leaf 0xda1942682d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc9d8c240)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x16224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfedf625e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe3dc024e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a8a5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11462126a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd8daa248)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22844c889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x109e0c416)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf05d9256)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb9d6c236)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12263d272)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc658523e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x13a2544681d) (leaf 0x2b9))) (.fork (.fork (leaf 0x10215d) (leaf 0x11161b434)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe618c29833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd55a3246)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x106e06262)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc60881)) (.fork (leaf 0x1922a444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xb5d64234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e635270)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcdd94242)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1308b0)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c678c7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x116e2626c)) (leaf 0x10e1d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdc5b124a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d81b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ce12266)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x73066)) (.fork (leaf 0x19a2b44680d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf45e1258)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11d88a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125e44274)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a433829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12e8ac)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744681d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61d439863) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123816)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x105603262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11a804)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcbd9031e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xffdf825e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x128820)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11562326a)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d439855) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12589a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10ae0e41a)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x6704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x149862))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbcd722e2)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13a8c4)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b43582d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc7d8830e)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a839) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe2dbe24e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca15424845) (leaf 0x124818)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x87)) (.fork (leaf 0x19626c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb7d68236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x139842)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x122814)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x102dfe260)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x20220430841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe75c738c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c6a8d3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11862926c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1942a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b324a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac33863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10de14266)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2402803004003004)) (.fork (leaf 0x10f18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12d82a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b8c6)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235464859)) (.fork (leaf 0x1d21c434867) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc357f2fc)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf95eb25a)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdf5b736c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2844e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c434851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x131832)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18628c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb2d5e2ba)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b62f26e)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 5 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcad8e240)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16228448889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xff5f725e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe45c124e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e2226a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d439835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2744d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5d03a)) (.fork (leaf 0x15a2744888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xbbd702de)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12363f272)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc758723e)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2340e80d)) (.fork (leaf 0x11018f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023c4778e9)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12789e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x111e1c436)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xd5da4346)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10760740c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x85)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xb6d66234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xced96242)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1025fd260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1458da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc638a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac668cb)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11762744c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x142854))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdcdb224a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14a864))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf55e3258)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x126e46274)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11f80e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xfb5ef25c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe05b9370)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2844e81d) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc31833) (leaf 0x140850))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd45a1246)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105e04406)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb4d62234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1388c0)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 21 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10d1df)) (.fork (leaf 0xde1ac3384f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x121892)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1005f93f0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da394668c5)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13683c)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xea1cc32855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdbdb024a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1338b6)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x6d05a)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c8a8)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbdd742e6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x125643274)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x120810)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12f8ae)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63d479873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe35bf24e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x113e2026a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd7da8248)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22644a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4f01e)) (.fork (leaf 0x19a2444688b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb8d6a236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12163b272)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd0d9a244)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x112a23)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13783e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ea1d432835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf75e725a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11e80c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x128e4a276)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1a7abcef515893d5678c8abc9ea73c045324f519e02298a7a7cf0114c13d367808a5e9e973c345214f079e0e28ca7a4cf0714613c267848a249dfb3c245114f13942a3c4c77e8a069e8f3c4c5014f4591b6181a7a1c8db0a293d0646d85129e7f235c27b4f3d91ae13d279dc8d902ad3ce646c80aa9e6f235404a4f35870623ba799c25f0e4e23c2798c8df014a0eb407b4f2f86f20d9a796c8e30cd626443344f2b85fa3b3a794c27505793c9e2e985d5120137f66fe8ece9e4b03ec46f4f2397b63b745ee4f218d721aec35e86bf1daa1e9c3d589009e3f064c4714f1d91be03dc6e380fc9e3728ec51e8ef98a86024c4764ef38aa602a44724ef595823b6c5614f0395be2b8477fceff0c0a23940aa88f29dff238c0a988f29df72b3c4a08ad09def2bb47718aee9e0b15cc4734f17955a2aac53f893915013c4654a80eb152d3c6678c8aa7152a2a5c7858f191e1e3c045538f1114aa299453b8f191e023c345538f1115522a345478a7f150229cc5318f1714a53c2e534893714d53c4654b8a95149624ac5264f199e323c447808a671e1e29647858a491e0e28e47828ef71df63bfc7818ef51de636646cb89c89de73bcc4eb4ef59dea2792781cf0313dd3bfe77f89fc9df73bec5064ef79dee2872782cf0514553c467808f0f1e1a3c1c7848a7b14fa29a45358a6514aa295c5258a4d148a28cc5128f111dfa3be45028a07140227d472f89f29e2328545078a1101da3c4278ccf011e1e3c345488a9314fe2a0478a8a7714ca295c78bca431476248c51e4f15950229fc534893314d53c4e78989f11dae27ca789cef913e93c462d788de9e03296c7708a5c9e1f3c347858a469e1b3c347878f011dfa3be450b8a19142228145038a0113ea39744f94f0f9e12289a786cf0714693c2e7858f091e0a28a2785cf07146d3c2650f8edf14413c1e5168ed9145d3c1677b8f0114353bde77d8ef714153bee77f8efb13f53bfe7818eff13d93c0e7818f051b2e36544e34f059de62752781cef513c53c0677b8efd14113bde77d8ef713f13bee77f8efb13d53bfe77f8f011b2a364c4e24f019de6274a77fcef513c13bf677b8ef913ed3bde77d8ef713d13bee77d8efd1b2636444e14efd9de6274277dcef513bd3be677b89e71df23bec6c78d8d137d3bee77989cc9df33bd44ed4ef79dee3be46c88d8f13813be677989ce9def277477ac8d913b13bce46a89ca9de300244c2800a9ddf00244c1800a9ddb00244c0800a9dd700244bf800a9dd300244ba800a9dcf00244ac800a9dcb001448880069dc7001448780069dc3001448680069dbf001448580069dbb000448480029db7000448380029db3000448280029daf000448180029dab236c46b88fc9da7236446a88fa9da3235c46d88f89d9f235446c88f69d9b002c46980089d9723440054ec99182002a763c89b00153b1644c800a9d87225c0054ec19062002a75fc73d000d3af639d80069d771ce40034eb98e6e001a75bc735000d3ad639980069d671cc40034eb18e5e001a757c70d00053ab638580029d571c1c0054ea98e0a002a753c61d000d3a9630d80069d4718640034ea18c2e001a74fc615000d3a7630980069d3718440034e998c1e001a74bc60d000d3a5630580069d27179c0014e918bca000a747c5e300053a362b180069d1715840034e898abe001a743c55d000d3a162ad80069d0715640034e818aae001a73fc555000d39f629880029cf714bc0014e798a5a000a73bc52b000d39d629480069ce7149c0034e718a4a001a737c523000d39b629080069cd7147c0034e698a3a001a733c51b000d399628c80069cc7136c0014e6189b2000a72fc4d70005397626a80029cb7001c26980049cb3001c26880049caf001c26780049cab001c26680049ca7001c26580049ca3001c26480049c9f000c26380009c9b000c26280009c97000c26180009c93000c26080009c8f000c25f80009c8b000c25e80009c87002425d800a9c8312dc0044e3f896a002271ec4b3001138ee25880089c7312740044e378936002271ac447001138ce22280089c63110c0044e2f88820022716c3bb001138ae1dc80089c530edc0044e27876a0022712c2850009388e14180049c430a040024e1f84fe001270ec27d0009386e13d80049c3309e40024e178492000270ac2470001384e12280009c23090c0004e0f847e0022706c23d0011382e11d80089c13058c0024e0782c20012702c15f0009380e0ae80049c03056c0024dff826600026fec131000137ee09780009bf304b40004df7825600026fac129000137ce06080049be302fc0024def817a00126f6c0bb000937ae05c80049bd302dc0024de7816a00126f2c0b30009378e05880049bc302040004ddf80fe00026eec07d0001376e03d80009bb301e40004dd780ee00026eac0750001374e03880049ba301bc0024dcf80da00126e6c06b0009372e03480049b93019c0024dc780ca00126e2c0370001370e01a80009b8300cc0004dbf806200026dec02f000136ee01680009b7300ac0004db7805200026dac027000136ce0028025000d36c60028023000d36be0028021000d36b6002801f000d36ae002801d000d36a6002801b000d369e00080170005369600080150005368e00080130005368600080110005367e000800f00053676000800d0005) (ReplayFast.packedGroup 6 0x40a4476904709264122826c8eb073623ba825cdb70076237401e88e111c641046da8dcb203a40fc01f88e9008236ec7e6900312de23ba824d02911da3fec47a504785e223ba822cca10692328a821c8e302a23f7c11a88e70ad618ac7f450418dd6239a81fc8df0462040281ec6eb11cd40ee1de88f0a0733f2447088e90a7a14dc7db871920723b54768866f0c3e193a81ccfc911d214f429b8fb70e323b442f58ed4a06f23bc1b4896b06c93bce0538ef311bd40d66398c889fa7337c7748ce0a04b35a4812501da03a3f4c47a84a911dd40767e988f5203a36ec6db88ef05f60d92819c8ef05f60d92818c3c508a940be4b6845ca05b1adc472502991c21bac7e488e91f6e1c6429e8537205140ae7fe8ed4a0533b4476a8625201d409e46e853d11da0ba41b24fe58afa16147f290169ddb3bb46b950259dda35c280ed01d1196239a811c70111cd408641583af11d53fce1de8ff2a03f11bc22f501b88be254422a50199fca16ea7fec8e91d723af43ad4fe5931a16f280ecdb71b7600ec46e803f11d20cc4801803d11c2010443f901d1dbe010401f803d007623747f28ffd11d20cc480c88c711cd406647a88e110fe0cb480c901b1daa404c473501d9f9223ac1cd88eea02723843759012a03714f44768475064240461309010a0331c6c38e871911e223b42378320a02f15f42c285baa02b23a47d487430ebd404e315900ea0231c94478500f91c2193474e864aa01b238431385eb0c95402e7518e9f0c913a5674a88e0a0130e6c47550079056142c7f150058ace14ca7fecffd1196239a7fec3311ffa00f4470803f11d200ec0208dbb1b6e3ffc4735003903a40061b388ee9fff23747f388ef103a0d9a7fec92911bd3fee23a8ff9838e116a7fbc47508b53fd645b89009fe723d42478fce9fe334642008d1a9fdf357423e8d5e9f9323a43ae89b50eb53bb66b68eed1add3f967f288df007600f47e48fef1fe2239a7f1cfe311bd3fc647088dd0dd615ac4778ff10e0223843158fe89fe312a447a4e959d2a3a5c3244fef91ce23bc7f7803b11ba3f9446f8ef31b9a36e46da882b1fda238c7ef8fab128e23ca7f7c39b11d53fb646f850b1fb53f863df8fe09fd7237c2bf858d0b753fa64d586de9f933f9401d803d11c200fc47480411b7636dc7e44fe38b6a26742db4fdb91be1bf42b585b49f9b3f3446e4fc991be237477c88e71f923f9e46e86eb0ad6166a7e4c8ef103a3eee4b783669fcb373c6dd8db51fca24a47e388f29e77232c4734fe59fca24a479d803f11d21d0c01e88e110fe029c01d88dd1df2372c0208edf1b7636d46db8ed71f76249c7e488e511d2238443f874311ba3f2c3af87911df208e447386eb1f66166c2cc8fe71fb615bc4768fb71fc63b427e4c8e30c46223c43989bd11ea3f244774fe59196239a7f1ce911d1e1ada73ece7d1da13cee79d84ab11dd3cee6e78dbb1b6a3cec4948fc711e53cee79d8db700762374020803d1df200fc6dd8ed71fc603cc7f288e69f773eec46e4fe791de0d9418683689fcb23744748fcb11c21bac2cd88ef0ade0d941b4896b11da21fc7db8ed10c4a3a3c3254fe38076237477c803d11c200fc4748dcb008236ec6da8db712523eee47386eb1f753f863de8ed09fbf06744714f3b9e76239a7eec8e50d6e26a43574fdb9d163a7c76a4eb786ca23ba7ecc7930f2a24027dbcfb711d13f362cd899d0b313f2e40e8fd586d223ba79dcf3b014e00ec46e8ef9007a238401f88e900823b7c6dd8db70dd623bc05288e50df20e7c7ea8fcb0b3223d47e686990d6e1ab47458e9f1daa3f6417f82e9113a3ada7ecc4ab06c93f3e47a81c71f9d3f5e4778815103a23b417883669f733a3475fcebf1da93cde4758787136a1e1279dcdbb1b6e3cec0798fcb1fa623d279dc8e30076237477c803d11c200fc4748dcb1b9a01046d58da91b7236ec6da8db71b3e36740ce8fab0862029479d81590032025c79b88e70dd63ee27eac815103a23b4174836c9fa7231c4734fd193423f427cdcf9b11d93f4647485f11da21d0438a875c9f9f11c422e4fcd9f6623727e5c8ef094e3f2617d83649f8f23ac7e2895d05813f1616288ea9f873bb424f4fc1874623aa7dfc1410bf623c27dcc8ef11ba0e7c1748f251f720db27d9c8e10dd618ac7d94fbd88b223d27ddc8ef11ba3c941b48fb98ad620742cd4fb78e823ed6389875c9f672384276887f0c953ec64758ed51f521cac3c64faf82a20fb27d6c347068a3b4a7d5c19711c53ea63cb87911da93e9e47484eb0f2e1d827d2c59f11b93e8e24784549f43125445e88e49f331fdc7cc4f9f91de0e041b38f9d860a0c1c7674f9b9d6e1f447ccc7fb1da93e5e2d188dc9f2b2394247809f03f13e4e24784910d653e4608281071da53e3e4728493014607e27c6c9550d4d3e2e24984549f131ed43dc8ed09f0f11547c2c30306023b3a7c1c38111b93e063c588ea9d6f23b43e68eb70fa13dfe17982ef1d9d3df630188e5091e23ca7bdc2f705ea3b3a7bcc2cb05a23b4a7bbcd8b1b353c8e7918be69eeb3c8c5f24f739e462f8a7b8cf2317c13dbe7918bde9def3bdc57c4f6d9dee2bda7b5cef715e93da677b8af29ecf3bdc5784f039e062baa7b2cf0315d13d8e7818ae69ec33c0c5724f5f9e062b8a77acef515993d7677a8aca9eb73bd45644f599dea)) (q (ReplayFast.packedGroup 6 0x10dc83c4f519dae13727a9c6390c623b427dfc13f1f7e238277ac8e90e8621ec3b24f039bfe385c7674ef791be3c9449481009df7313c16f8c50a1bf437c77d8ef71e063d7456e8ef51ea63d4478c8f0d1e1e3c0455e8aab157e29a478a8f1114d629a45568aab147628f406a857911b93c465218a571e2229ac5348aad1556292c52680e90b4e237a788ca6514a6298c53c8a8d1e222a8a7a8cf5114e63d5478b8a889ea73d5478b8f53151a2a9478c8abe9df7434458350df96362c6486f8b091df62c2a86fcf5d15b23d947b68f09a1a22c127aecf5d1e123c1c55290df1ea62a3a784cabb1e0e2a7c54a8a9715722ab449d8aaa9e0f437c5458a891e2a438e7a78a6ea1bf3d3c7a88a749e9f3d3c86f90e31e0e3c248708f12a1c73c6c52050dfa18e2942870d0e121be237c507850f1421438647590e121be237c508850d141d43864718a1100c6283a86fca0f1fce284286ecbcd1dce2f3a86dcc071dca302286ccc1521b2305460b828f11dd436647490d9182a23bc14a8c16a1b323ac3a38c16a1ab435446f8cd50766334a86accd32042335286bd0d721aa23c469b88851a69435e47490d721aa23c469a88871a6d435e4708d35085234da86acd351d2a34da7f7cfef1abe41bc6ae4fef91e23fbc6af90811ab93fbe7f788f49e9735ec7778d7ca1a7360c7788d849ea73d4453c8f53218e3c3c52a4f519ea2434c78d8f4aa1a7431c5294f1b94763c6c46e80911479434657d88e70c7e2bf2867cbfb11e609dc5fc50cd83f22392865c8e3034a014c7d550c9970608645c250c794963bcc52650c595562ab42f085df1da9430e6248c5d18be313c6288c4312ce30e2860c4e10b3542fe76a8ee11da542f62738652a1771c643b250b99026203c48050b78d7a1aec7d450b39dba0a2485950b5911221dc43950b384a6092a858c53b0d4d407646e838306f240747d250af90fa21ca856d073213942ae4788ebd1d6a212a854c56909c21372759c8f111d61c7c4288eb31d7a1e1a853c743214b21ec43950a385ca42863cc88e8a13f23cc1de840107e142763a99000a13734642038d1aa133238c33390911cee3b5284bc8f1109a26c4427509591be3a1474685b6a1271f2c476509191c639e474b8666a11f0b9c1708ed2a11b238c38186031cf1422e47188df0e0639e47f186010a8a3b52811c8e52046422604e8ed2a10f23940a4904ea10b32846519045101623b2795c2f91e55420e10188e4a10311cc83fd06f11e141f622d88f4a0f71bf42da4e1b866e386c19e507984ea0fb283bc83710723b4283ac64d11c141ce3a188ef070223a2838c30911dd41be454847711e941b646f85b91d0241ae2e28ed4a0d3070c0e28ecea0cf1b9c37286e911ba238402480dea0cb168446e5063838a020a830c74f0ea23b4282fc0c711bd3f9e7f3805f11c541761fe83ff1da5416e20d841d11fd416681088dea0af1e943d78ed4a0ab23b43e889b10fa53a0646f85b91d0216d2829c7cd11d9414642488f0a09f0824100502383f207fc7008fdd84163b4a805c08f01b94036403880d1da93a56212888111d139e633288e2a0930fdc4a383f09fcf018428888eaa07314dc2cd504ba09640e447a9043895223ba6dcc8e70dd636e27f7cd5d1abe3fbc45688eca04f20043ff8ed49b73239c310856b0dfa3fa26e6c945033140e682588c911cd3ede3668900a09736dc6dd904b1f6e23d475b82fb11dd407629e88ec9b9f3ea43af4db5858223aa7dbcfb71b6a412c6dd8dcf203a3f1c479503f966e2d327e5cb83041e2e1280ec03b008236dc6da8dcb203a412c8018dbb11ba00fc4748fcb007a238481f8fcd1dbe3b5c43f9039206e23b27dbc03d11c200fc474887f2096373c6dd8db51f6e373401e8db91b9636dc6da803b11ba010480e8ed71b7600fc82590272086400c4708fe7209239e474a86eb11cd3f9e020803f1b6e36ec01d88dd11d2412c7e5803d1b9636d480e900311c23f9c4734fb79f8e23ca74ac8e91f963a547db900d1da13a5681b88eca09323848248e95201623cc7ee9023201d412637588e6a087400c47088dd207e410c47950279b6e36d46e5901d2096400c6dd803b11ba00fc01e88e11b9e010476f90270dd6239a823c5850afa405c814c98f0b7d409e8138fc711e5409e46e88e91f963f347e488ef206e409c47687191da9400e07f88dea083239c31086de9fff1f544764e7b9cf63a44768501f877a407a825c03d11c200fc474887f2096239a807c8e31fbe251c7d550159fb21d7a805d00b11c1412e82588e5007636dc46e8041007a00fc6dd9015201e404c46e88e911c23ffc37d90210ad623ac477839f12de41048018fa90e861d7a80ac8df073e23ba807c39b11dd3ffe7ff896f11dd3f5e2f885e8a097412c475839b11dd410673f8e870b7541366a48eeb1a95412e6db803b11ba00f4470903f209600fc0208dbb209a410447388e111d2237443f88e911c24084477850b0dfa15ac7eb8621201e25bc8019014a083237c1cf88eea09b4134473503f8dd6239a7ebce7f1d0e1702826c03d11c200fc474803b008236ec6db88ef209a25bc7ff504d91de0e7c46f504ba03a00f401f803b1b9637340208db91b7636d46db8ed72096413447088e911ba3b7c7eb88dd11c2238c81f9041208623ca7ebc8f510fe3f5c47a88dd11ce) (ReplayFast.packedGroup 6 0x3dca86ecbb51ee13dbe9108f6f21ba2ecc88a8bc2a1bb43745e85221973a487e5c3921d96e2486e5ad92199696485e59a8f5796423d7e8688b0c9ecf2ac486350d1a1ae43447b38f5f15a62abc7ab50d1a1a22bfa86bca991e9729b45414f4d94023d32869c9ff1e993dde7bb90d31e963602869d0d31b113dde7bb90d71e9635fa86bd0d31b0d41368268d4721ae34f2826d04d1aa143868708d4521ae34ea870d04d1a9d3d1e7a38d4321ae34e27a3d04d1a993bf677e90d519b93bf67e98ce89e933d2486a8cda9e933f4c6734f1b9e36435466b4f1b9fa6338a7accf591e36433c6024f1ba1b6304a7acd0d918413d867b08f59219e300a7acd0db18213d8686c8c1e9ec73d8c7b090cf18013d8686d8c0e9ec7436460e4f6b9ed63d8c8678bfe9ec7436c6064f6ba1b2306a791cf231ed644545e54f6ba1ba2f627bacf751ed644545e44f6ba1ba2f5a7b9cf731ed644545e34f6ba1ba2f527b8cf711ed644545e24f6ba1ba2f4a7b4cf691ed63d6c56b8f629ed3434458150c7a18e3da47b08f5915a9431e8688b009e9b3d348638f1b1e923bf47a390e0a42b13bc89788dca42720f42f9869322fd48466648f35198d408681083b311bd42ee35c88e90d7a1afc35d8ed5217242ea854d0e920c23b4428390a8a21f1d343a18fc11d6d3e1e47a848d1f0d42166508ca3210a443a890c37d2241483e47782ff073e43da906ced9010e020a905c8ef06f243e2884c8f3091a442282cc36b0752416285ec8e10ce242f2904ced90186027c04152079dae42a27ebcedb1fad418e76c9062a09f23940a2904e9dd33ba44018832a0bf23bc412882320be0db27f2cfe511bd411e82388dea07323742b79038a00b3b648025017a02e237a803d00711bd481633a81b9155a2aac2e885cb222e047446e5203867a257c19f4de39bda378c19d52019bca37c419d51ff868224a419d51fd91ba16744ca8f96a3f723840b9893d02e947e647a845d12e211627f4cfe911cd47de33388e2a3eb117447a51f388aa23d28f8c45f11e947be1f688f2a3db1ad447251eb8d6223928f4c6b311c93b9e7738708a3cf19a447151e58ca623828f1c31f11d9478676e870ea3bf212c47851dd9dca1cfa8edc78511d53bbe77784aea3b3038446e51d786de23ba8eac36d11dd474e1b588eea3a3166c46e51cf8b3223728e6c59d11b9472e7708564a3931f4c47651c78f9e23b27a2ceff1e893ce67798f38a38b3b7412551c38fa223b28e0c76511d146fe3b188e8a37b1e3c47551bb8f1a23aa8dcc78711d546de3c488eaa36b0f4c47851b39db604d28d8c32111d946be19188eca35b0c9c47651ab864a23b28d4ced90105469e07288dca34b037446e51a381be23728d0c0e311b9467e15788e8a33b3b5c01c519b8332238a8ccc2ad11d1465e1eb88f0a32b0f54478519387de23ca8c8c3f711e5463e1fa88f2a31b0fcc4794eeb9dd611228c5c19511c546260bc88e0a30f05cc47051859dbe01ca8c1c16f11c146060bb88e0a2ff3b6c2f4517d83fa23928bdc1ff11c945e60fd88e4a2ef3b9c1205175840223928b9c2bf11d545c615988e8a2df0ac4474516d909a23c28b5c84f11e145a632888e0a2cf1d6c47451658c9623828b1c85111e145863ae88e8a2bf1d84474515d858e23aa8adc2bd11d5456642388f0a2af03e446f515581ee237a8a9c45711e945462dd88dea29f3b64299514d8b7e237a8a5c5b511bd45262de88dea28f16dc46f51438dbe239a871c5b911bd3bc677884b8a28b100c20488fea0df23c4441906f20a144be026804b11d213cc4704f5b9eb644bc55a8ab7155a2aac78b9145225e2ad478b8aab155a2adc2e58a9715362a148718a691e0a29aa8a2c8dd021a2a5454d8a8521c63c2e5348a6b1e0f033c477512fa25e3c1c54b8a951e163c1c54a9145225e450c8718a8714da3d348638f1b1e923bf48708f4713fe245c50051459e0e2a5489788dd15022a148a190e29e1729fc5428f0b21c5450e53480c914d5409e6509027194545060b888e0a27f23cc24b88f302a23c6289ec0d301a23b3a89dc8dd0dce15047d25139870e3f5289bc8df0462015c07b5135966219cc599513381fa237a870d0e114253c1e7838a9e9fdf3fbc6b151319fde3582897cf0715413c6e78d8a3ea18f431c527512d91ca029411890cca25723b439088170f9944a63af88e8a24f34fc6a0843911e544960f9894303e9448e219842b11fd44864768381070e23a439087d4a23f313c1698c50a23b2e0c3608b84a23732843fe8ca2a2332e0c3638b84a22f19ec0e08ed51dca3b4a88acbc121ca2efa889cb9117262e0c5c28b7712ae2dba888cc4f0f323142887c8051201443635688e4a21723bc1b2893106dd442613a83f6a20f05441fa51059fce143c46f510387ea257c1f951019f5242ec76a50ff8336238a87ed0e50df21bec47188df086e017478f50fb829e053447286f911c543e6174836aa1ef0dac4b08364a1eb223c47550f38ff21fd448050f18f6e1eec7d1cfa311e943be46e80e5122a0382876c8e5040e0802875c8ef06e60e5c1b750e98c4e18b476850e7919a13e2872c8e721ca08e437f88e2a1cb1c0446f4f1387460e9446f8f558aa216d280dd01b11e93c464748e6d1cea1d6a78ac35d0ffa23b2780c2c311d53c3e31d863d1da13c361f888f29e33))) (q (q (ReplayFast.packedGroup 6 0x4cba9adcbe920222faa9acccc7251633229abcbe91e662faa996c3fb26594cde929928124aa32fc92b8f49266d4d567798336a6971ae49a55049a09223ca9a9ced522021c644c591bea6a323ac810839f236e142c46f4ecb91d21c8477a4ea99d523b2c480534f955a2aac08e81231da541261399048a69b41dc853534b8d7e24029a4cc9919594d1e04291a8a13339547288e6b21314d161d188dea6872fa49758beaa683016c956533f9cda39948a3533d91d63ea476a872b23794cee1be90009cdf45947379168a673220c7d35325a64a23aa99bd25b19e64cbc99acd01266734446904f159e2a3b4a998cd3f08763502997d26321aa3bb49168f6d204a3dda996c3f911fd4cae35e8ed4a65323bc8e9896320014c9e5b08b76a64b4c6c4d99320a63f23a4275931ea64721fc894532191d6140c4478f80a63f21fc98ed129135a457a98dc8eb0a06223c8db53198a72453a98bc8e91f523b5438d8ef4a62b1af42a491e8a627237c41188df0aa2142c8a552f391ba23a4274912925e639d44c99064a62314d48a7530fa0a23a848b14e7789d644a473b9074a61b137c7a8530b91ca180435d91eca6133a9c74d91eca60f45344cc90e2a60b23a443d93038e4239c68b08e7123814c0646f85c30a8e454297fc47522a54bf64768721116a414a97dc8e909da220c8b052f98a9a453a97bc8dd102a13b446e85410dde4742837c8f10e4217e4837507f88fe41fa97ac8e5092e054489652f39cea39c48e652f191ba170c29d8fa4a5ab4b5419b501d91da22d48954f839f060e042e1901ca5df1b9482052ed8196033476752eb9e660974476517ba2fa25148bd52e98196033494c52e78bee218c8ac52e591c2461c49f9188a50f3ea43649286a5c7049c09288fea5c323d42498ffaa5bf229447a9081038e41f296ec1cd03964a2296dc4e31ea14b664728209028a420a96bc6330c5e3b4296acef3014a452a969c7110e524782968d1db236e3ac484c52cf8c52189476852cd8c82191482852cb89ca3d4295fc043201541a67679069257d4b2641f88f5079a23ca963d0e51de6452a962c8352036123447952c3827205348d952c191ba032c94f506385fa032c83152bf827205948d952bd91ca082c04e917c9d073a0c7459150a577237429e85c31f494ae6478916322d61c6c2fb8ed49d7345ac75c9050a56f1c548f052b584da4a4a880d10111d14ace77c88dca10723948ba892d210537364718dcd1f55402e46e822120154ac6116823311fd4abe12891c4a55b010c0668167233937d613991c4a03f407c47a4df79bee37d48f952ab91ea11d47fd907d0d362392954c8f508ea073483e4ffb9ff623d2953c6fb11c94a9647a849323e64a8e0e881cf1d9d4a8647a84710396454a94fc8dd0442021c8d2529d834206947d6529b829646ca94cc3cb07923b3a94bc8e1084604f48c1d1831292450294ad189252706840d28ed2a523023c8f15049a09223ca831c0a3010e418a947c8e1044204e48a0528d8aea453a945c38d102e23b2944c29705323b3a943cfd90d863ea2942c83b25071cb48f04f339e661c8c4745281995a32bc8228c9518ee320293fc8f307f6121c8c8527d91ba469c49091a2a4f733ec6864f1b99de332c78d5279994a32e293bd223192d49d663e8c96a4e731f4648527198aa31aa937d0d9187d49b66148c3ea1b730a462250dda1ba436a935cb89173d49a65c48ba4a433485c5b9522196ba2dca7b7cb5d16f13d5e7ab8b4ca1a343445944f6b961e2ca27b8d0d1164548965878b22a453489c9148ca6a44f488c9138c92a447488c9128c7ea44744549118c6ca22b433c88a8c56a19f43648678c40a1b343647b88f6b1ede2fc286cd0d918553dc690f8f7124422eda90fd21d243e2e8290ed21b243a2e2a90dd21724362dd290bd21724322d7a90bcf57242e2d3a7abcf5f1eae2ce27afd0d11ebe2c92868cf6721a22c42933d021105942fe173879d0f3e0b8485f51178cea06e488b5265917e18227f7c8cf0a2d3d2e46687b2a1af10fc1324f4f895a0e4a7b2cf651e9d431e7b28a9b218e435c5594f679eca3d9c7a58a9ca09b41347f7522ba4563fba917d04d245d498e915922ea4c3345c693525f9a2a349a92ecd171a49496e68a8d24a4b333d4683525799ea341292accc31df9494e64f8cb2a4a33274659524f993e32c2926cc9d1961492e6398c8aa49331d4644524798963182922cc4d18c1490e6258c62a4833134631523f9eb230d2791cbab1e4548f65d68f22a4772e045ca523996fe2e5291bcb81172d48d65aa8b689ebb2d5c5b550dfa1be2d127add0df16853d3e54d8f669ecb3d947a78a709ecb29b45434f779aea3dda7b6cd751af148ce9198b2c9e1348cc59550dfa466437c5974f699ed22c4a919d2331e123db47b28f5b1eba2b6a919cf69162d48c67b48b149eef35dc7bb4eed9ad63bb27f7cd5b1fdd48be6ac8feea263355c898522d9aaa44c2826cd33209948ae698904ca1c334bc87050d59a5a43827a3cd2b1e8d3bf66688efc9e93333c7a44fd3999a3f4c86a8cd89fa73f4c6725229991e489e63d922598d2488e6299115987a433e86c8c269eb32fdc7ac4f6197ea3d827b1cbf31ec5436e5f78f6aa1b33dbc86c90db17da433c5fe50dba1b6302a86cd0d918313c8e5de8f229eeb2eec7ba4f739772) (ReplayFast.packedGroup 6 0x5348f7545f91ca45d4493917ca8bb238c8cd891b21fd516e09c822103e1516643d93c2a8af21548ee545584623c7aa29c62122d1514605291569cfb3c946f291549cc7398c7568e7ca89f30e44758c5918b64444612926c9d7747047388ebb1da9513646f8105013644ca6f5d1a51bd6468aa25c815274a23b417491d6a8932cc459981b903823b4aa23c3ad288b029419b506b8b8641aaa21c8df21c6265c8a44e0583e238140f954418a16438aa1fc109021623fa957c2eb04e64abaa1ece251da550ee47085f910fa4592882c063220a23aaa1ccdef1bd607baa1bcf651ece4f4454a539588e24e52a1ac5770c52141c965539b88ea478a997c8e3028e06848cd54079dc63b52930c0c711ba3c148a151c79022206c48053bb91da4eec8e35127a24e344c9309407265d4ec62b59142a423449c90893b118be31c462c939a9ed34cc458f88e311c22c2c9bf8f69164e2cea99bd12724224ec499b535da24e4d72a19d127265d48ae893922aa4ab484492a4f1ba762484478d4f47a24e3d1a7e9d2111fa548c69989230a1bb4d5c86e50d9a6624d5c9a190d918893d8e9ab8f62a43b4cc49a1921d17493d869ab8f60a47f4d5c91f4f09a6623c22a18d3311ed143469a1933121a148ce9989232a4474d0c9ab933124463242867d33126ae4d0c867526fa6864cc49ab926ea4334cc49a19218a4374cc49a1921aa44f4d0c9ab9331244d44569a1933126ae44546354f71a6864cc47b8521fa6624d0c90f542fa6864cc490e8b9e9eaf4cc49a18f569ebf4cc49a18f5e9ecf4cc49a18f669ecb4cc49a18f64a42f4cc49a1921716f148d67ad92349ebb3d6c7ae5277a6624d5c9a19276a4c7449c931504da24e4132917d127245d438689390e0a1ab449c86a5259a762496292bd3b124ad3d269088f489dfb48446628efca85b4ec4678542ba76233ca808c56f0ae23b42799cf33202223b2a14c14f2365509e7678f2b04e60cdaa12c15122e9508e2b4863925b550867e58b90a83f21d443c8900a823237c72a84ff20d942f647090bd09ce19c4a08541d8daa1b4c76a541b84ea0cdaa0cc27711e546868d0891323b1505e8e389ad2385505646f80c72265504e70f8ed2a823268483a50bf989e42fc628540f9706085c5c2540d85120a34767532191c623ac4479099264143e6477837d21f13fe647a84931ff143de87b88eea8172ab42e58aaa9e1729a45358f0b0ada2372863c8ed18f24114863540991ca125c0a89178a80f348c6858d0ea80b238427094038dde4592a00cd1927aa346a9ffd34326623d7c81f8f57226a2c7a9fec2cd059e23fa9fdcf7904d645729fcc08f0122414a9fbc8dd2346247c8d053f591ba01241c4900aa7e730ec4758c5d18be4fc688f8c4327df308c61653ed8e821d1476853eb91de475c994829125d94fa625488f5118e239a9acc74310e54d6e20888f2a7130e047ddcfbb1fa9437e1cd82e9066d4f96375808f11b9434e38b90509eb74cc47ad90d3163a3d349f290dea1a73c2486f4f4da6fe2c229d8cceb259233b2998cacf1f7e2b42893d12711d623cc6a0933127614d0e9a18f4d242a434a9a1c8e126863d349c488dd09e2434a9a1c8e921a6013c7a65357a6ae23b49a1935b11d148466648cc727ce48449ac88e8a7cf4e9446e53e59ed248ca9f1cfa920ae3f1a9f0d13516154f7e479827527bb10bc8f753db91da14fc9ecc80d21253c6678c88f2a7af23d4246901ea7ab218c4308ed4a5cf4b9c47853d384da0d148ff53d1955a043455553cf91e223a438d91c11d7a45629e6c27507360d0298ad31511c94f2e45c88bd23e14f26021919ca78f1e5c3d78fc6a6774cec4774e5f9cbe39748a553c5a2a2399c8a553c391e223a476a92b90e363af48e04ef99df215048d553c1932647329dfc5c70b9224029dec8df0b8615148a653bb932a3ffa9dcc8df1daa140483653b791d6238c447850b1ea64b429dac8df0b8615148a8504ba09601448ce53b388621062802c54b20093f3646e86ef09da3f329d8c88f11c54ebe4428e9511e14eb612a93a8a75723ac447850b23b53ad68948eb522c14ea613891c4a74f21ec47853a5a74a20741c588e8a74b206447653a391be14049d0c8df0aa23f8a9a3c099268d4e7e2e785cd12014e761cd910a9e5b238c33786011e594d4e4748fa926a54e6e6379337990e326499b539991d23ea476a871b23814e5e16a8ed2a72b123c23053938cde3b5273fce871cfe451a9c8cb3103622cca9c7cb830d962e129c6d135163e4892863cc811e2f32546544f659eca3c5c8634dd79bae478a9c5d12f09da46929c4d0d3225e3d329c3cc59270b30b46215383966219f459953819a32218c68d4dcba3b2372c8d2537f966206a4599537d99420d5465152e591c23b4c949804725c94c96475879726494dee24b8275066e25cc1a1537991e63c344ae918ea6ef33f4687537591be02948aa5373966219ec599537196b22d82751c8e311ca18048f38ea320594dbe47188e50c0247b475191e6a6db04f40f8531f8f2e4c7a774ce8b0d8a3f647748900a6d72e0c3678b84a01b32848068ca29d3347a474c910c9d133ffc7449052a6d31c8443d930ea6cf09cc8f753658876238a9b1c29305223b3a7c0c8eb236e26cc7c053618a0246da9afcb310cea2cca9aec8f31a163fc492d8d111a42)) (q (ReplayFast.packedGroup 6 0xcec810941923794276477874311d20bc41bc909ca33b034c02b919caa9b239c46193bea66b119423595029c0723cc13a91091c0647ba909c6032425477e8ef8eb91d4e3b526f0cdd91bc20cda6f4c3411bd20cda924cc2d1892430c9208c71249232149268c99296e32b492d94c5266a50ca861cc4921853d4e7278e4b11c6142c7a9554b907252e2aa4c1cd060602849065547a23632329b8cb91222644749b85545a93a231c47782fb23e1550e4748fa9220213ac98e5541a8e24d6c769536f91ca3a8c4cd936eaa7f239437c94ad1da2180c816553d966219fc599553b91c6142c37e9090aa73313c3cf8c50aa6f3f2c5c6553599ee33f2a32d35b28c952ae73794ab22d14c4e989870311bd54ce2368eeeaa63313c6288efb272d47968f2898b22d13e6e7cd88ecaa5f3b9476a5465a8e25192a96ce03232154ae2a6914a9f3751cc7cd54ed91da1fdca7653dda7ba23caa94c20d040e23faa93c8e504120524a2f5057989e415c628552591d610dc02e915a9f5f3ebc4795523886e23aa7d7c4371f5d3a5674a842911e221f44705521918e239aa72c8dd29ca261c95d551f814a0e7c19b5233976247845d75259a4b248cca8e8b26a46748cc59f551d96622ccc58f894d163953be63394ef18c9546e9b288f2aa3315c496d551785e24ceaa8ac8eb04d20d047118fc4aa2717442eb8ed4aa23231c473550f86e20e141bb88feaa1b099c8e2550b8d0a1a3c34888e511ea123c17884a72061542647086e528753ebe479848f1f5d477e47891df135e45aaa83c5750aee3b42a82c8eb00ba0e8c8ad5503834e068c47f514f8a6e453aa80d49720013c7646f839f1e393c664798f19086e09d44bb9192a9ff32146908c991a2232b4a629476a9fb23bc174839b29cd53ee5858f6b11c22cec59e937f163a489279acf3511d153e647783a326c640daa73c8ef050e539a7a9c8e31ea639e2a7bc6fb0ad64542a7ad4b129e732a4655911b191a49ca7f3c8e10cde17d48b45105a20a3f9c46f54f191be1bdc2e3914ca9df0bfc47754ed8e3e4eea903ce49240d53ae1bf88fea9d341ac8a654e786f2475a97dc8e90e2a4beaa72c8dd0a7a170c83254e391be208c9d05207a1d2481a91bcb83042a2e128d6c8ed235624948d6523ba47648dc5c18b8516f62dbc4ab8b6ca9c3473474391d09fd33fa4a4e88f49d934144764916ca9bf41fc45290fc9ec736846d38f2b04de0e6c19b4f0b91be2a547858f64a857313c628911f0f5a23a2774c6cd1dd1495692a942a9dfb3bf4a1552579dfa495a7b9cf731ec53c267848b3ea4b348cc5a0542ba85649627acd42b1a053f4e7e98ca519793d867b093571eb230daa6ecf61186550b67b08c309fa73f4ca164f4999823d22a6dd04511da403433c867721094d9621c88eb11224d928f0c22511c208a437888dca98341dca6054bf9b4a52fa726ce4d23c14c667259318a58b4b2496253ad85220bbc9d6529191da11ec94853b191ce1bf49d854119ca65042a6cc8ef07360a1c8ea53a784a223a412b8255274e47029a8c39b26a1535e2b586f50b8e438a977d2ef11cd4a163de9284a51b1a3429c928ca5870594961510791e6123c88354238e96508a9e4c057279153563ce908f0f3e501aa3fcd191a36426ca3f5417a82e23b298ed31d11d1534e1df82f904e642ca840d49d2102227c83e54d1a5d623541314f6ba4623daaa67c87f1d695336390887b22c1532e27491bea9930f1447954c78e4223a2a62ccbf1e91530e2858e78a9833b447a986030d0e52e2a5fd299275152f6474887f09da4582a5dc8e109c250eaa5cc5f322fd508e2829422a76f238c47593ab0e5a4eda782c3c107863b3aa4cd49911e13c1e7838f0511b9400e39092faa267237c899891b200552de92a9256a94b309461653c9818a059c9e454a3a946529447f54b59ebe3d5c81f937f16394416882850d11c552ce65494b1a85a32ec7e954af90b2346a6f9c333191945ee8bd88e49bdb37b46f981f2a72719c49c954ad8d2e1a5476854ab9d4a3b52a54cdb11b5e2ab4555934f02222374a0588dea94f1bec46f54a5989e428c62851e1a0ee1c5c8f054a398a2313c16c82e3294323ac88888e8a93f313c4b38c50a147428c16e88eaa4f349e478d51b78a1646daa4ec4a911dd4606470918912324602a4dd1e9134a47aa988c6890a9e4c428d0d1a111b952662fc887d20a14c667c49318a92f0a5414788eb0e8e23a2a4ad32d0236048482e54939c463b4aa48c8e516da44745bb8b8ca80723842769402a86f23745409436a91f435499ad42b2669430e86193f2a91b39f49494fdd84123f728c7c2f108ea118270ed1ef1c3a463a95fc8dd06fa237406692bea91723c42fa9050a1fb23d424781c723f143ee87d90fca9132e0c5c291190da224028a2c109021645147c851139726444c5b68b76a90f23ac780895b1b69406680c88dea90b0f741ef8336a90713847a85481a71e4dac76a547f881a23faa0ecb83283a2e12a3ec1bb037e23faa3dc0c3018a3b3aa3cccad1a4232fc6888f4928ef50ac68051ff84ea47faa3ac14f26f151ce29e8ed4a8e3103c479546fa2aa24bc8ab546d8a6e1c5c7684f33867a256c19d52eba5d63ccc474546b8df64432a34c0a50679519e373854123a14ace04892b2a8cb4f5476f8ed2a8c73b7c1a88ed2a8c3) (q (ReplayFast.packedGroup 6 0x54cab23cf9d1d6d591676896438a9a4a32b20c8f12c7f1c8443d88b520a149be93790cf24e258f688f8c22a76f237c47188eb276e142c411952aa36b46d4478563b890a119c8fa56398bee214ab1bd26d24e158d63fd9416a33f23a41c0919ea4f3231c473522791be208c2a89150a46748cc9138c8d223649e2b19d2d9204547f627385c523f942a68548ed0ac6314dc87450a99dae42a27c5c2fb1f1558be3909092a29f1a5c8a7562d861e0c6caef5627ac4e23bab08cb1d2c22238ab15c50b211a41827d2ce6d1f49589e47388c72c4d4c6e9d58eb120d94e1e61d88eb11d2309488f9386a133238c84c931aac5318c4301954aac4f23d417d9626a29f153c8a7562791e6105447a8413091a406ab12d021073e4ee2b11c2a523f558868f09142ac233dc4b08561f9f3214f482a55dd8ad65772b0ec6950d2e4184a56907725071c5c94152fd8a824bf2b0dc8150e424582969ced125a6581a9dbd3b711d5586646388e6ac2f231c4735615a6fa3b4cb09cca106a2328ab08d03f27c255eab07c8151f523b2a9dcd3b52771583672a93b8a8c73284651937d28c64032802c5372009582ea768f9aac1314f49ec56078cea19ec76a560591be1bf488a56039cb2395c835914d131e4ed2ad9cb832b662e12b00d06b282213fcaffc99922994ede83093b6abfb2e0c5c655fb85f6406aafcc7172ac157de7338e7323ed57d67ce901aa5ff23d417892fea4534c742749100a6633b8476a53b791d6238c28588231d024eda9a1c2b71fa94d5e3cd93be9e37152c83054b5a4de49c2a9ac9bb21254d763ce8ed4a49323d4231848123e156f693c923329d7411463b522da45a4092ac9c8ef11d2564ca759170ab2723bc71894eb11fe389c8eb55d1aba223baad6d5ad2b2553bea7795bd2491449eade8f59224e4d74a9a557bab5a55eca5a5233a9de55ecad692331e364d5c9a19331245232e2791d4ef2b7a3c8aaf9d5bd224d4846a7795bd24214ffead6957b27fd4cdeade9336a86756f4a195271a9de49c286cd5ad2af648cc86c521daaf656b490e524ba9de492a81ad4ef20694346abd90d0a44753bcabd95ad2466488a937d57b2b5a49ba90cd57b2b5a486290dd57b2b5a486a913d4ef2b5a55ec91992269ee355ec7b8521faaf656b490f542faaf656b4a174f57aaf656b47ab4f5faaf63d7a7b2d57b1ec940fead6903ea42f56b4abd9216a46b56b491a4f5bab5a3d6c5aa8b6aa4ef53bcad6957b246649da776d5bd1dd94096ade9024abe353bc63755efab5a2d4aaf6d5ad16a157aea778c70abd323bca7588ff072a475a705c8e52a5223fc70581bd22ea3bfc8f352fd902a4bf2af3c13d08e20f62af2c8df0df641ac814d02922a1578e7d48f80abc323ac411850723b54c468089310abbf23d48f8895322a5577646f83a31d6d576e800893523ad5766022919ea6571aec99555d7808a46728dac13d08e246d2aeac8232755574e89e8eb6aba30e7c819511591be15ac41193012771433ead694ef2af6433c93895bf22293a4e7e58b6ca58f550477093d4a10f23940a488e50412421c963917c9d233a447499050ab9f558497755cd91ea406c0e58f84ab972e3c5ac9220ab9316548b052d18a163a0496855c7842623faae2c8e30a16223c8fb530d9daa13f49865269a4d23dcaae1ceff1cf13746470804911c204ec21191409c1338247694dc79b8e374480755c187563bc2841c8e502a2420a8d9c143026e46caadfcc39293e30eaadec8f31aca12646b34f5dab5a2d4c7ae55bb96fa444aadcceff09324de2adbcfa513123e5a9a2c8ef1e0e15ac9a29036ab6b3bcc04d914c9e2323a47888e75136e46faad9c217042a3b4aad8c8ef292e3c1c75b839b073e23ac46f90ad0ad62372ad7c48d11e54a6e09d929aab5b2d1cad58b48a84323945b78b7b284156ae473869b03922392ad4c8f505f6124cab255a7a1c616247a8556591ea55948f95157822e455a7b3d28b11d1554e6878ca92aa550deabd8f0b2b4a50dc53f8f66ab4b23bc1c0958aab470e7c46f55a1aaa250b2acfd4771a21567693590dca42b485402788e0ab374ff48ae5599a4e649e2acbc33f125a0d02acacfad05da0ca2ac9d57b226a2384a2494a92969564688588dcab1f23bc8ea896523a5563647783a3018e3f52ac5c8ef0746562606391d4ab0f41c475b5585892644b2ac1d57b01de03a454b8aab1ebd56069d291d6aaff55ec46f8a9528163d7aabed57b1ece50daabdca691e0e29aaabccb6316ee54daabbd42d188d55d647688150a82424aab9c8ef06fa55c606391d2aadf1d243a58ed0aadb4acc0f8556b9d9e55a60518336aacf23c443d9162aacb25e483e556386260d02ab0c68b0d1a3b427b3cf671eca502c54b546d91da4eeca369054a8c323cc94c827528c145fe31d917eaabf3efc09e9050a9d70dd4a75540786a2201ca035445892e5112aaec275092e511aaadc3470136480a847cc4f211e3142a7fc0a529fd55667b98b8d1745555e6279555a9aa3142aa9d4b119f953fe19b896906713dd686394b09ee748cc7b94f23a46648ec5be8f23172248fc5d392471eea40d4a16924d188e52dc62e925b18e253fca1950dda4664372aa8d2331ee948f6919923c9d2b48cc79150cfa466433a937d23324dd44569199114a80f501c76953afa75e3a54474554f867a) (ReplayFast.packedGroup 6 0x2e6446388f5091a527447782fb20360ef467b83c907964b246a989a72a3634a4b1596a9275e5b5c9c38049210e47ec7198e0ead9b0e7cb66538791be502c54a88e31a160f6c68c83e711de2c2c4708a7f270e55ec28593371cf255ac3559006ac5723cc47388c711ea1234a4e88ef05f6406c47494972daa58aa969c8e111e623a44738b99118e23d4246949d11de0bec80d83bd19ee342c1ed8d1907920f2c1f38d53184a2c2ca1892592bde3d74694828d008a5b5446e8a7f2afa53ecaf68b6724763a5491f96d911be2a5496986fb0ad6502c2168437086a55ec4758c3916c656ec5d39551285a5654623924111de0bec65b8c2511d232340e389512cea2e8c7b98c2d2aaa430c6218c772bd60de4925917123ae48448108c51276a53541738daf1bc5565683e966308da57a40d1821b23125a940f59594a5a7239c47186f911e623a446388f5293a123447782fb20360a34b6a88dd11c2011476b8b99077a33dc47892c91aa6269ca8d8d2911be58ac2b5900528165aa49c393af2b8a142c8fd908d277a4b4aacacb591edd378e6f19594ad4b23d447782fb196e354c47488e120fa598c23a95e918ee068caaa91891ee65a94afe8ba2adb323bc89e95d0adab23bc1c092e91f7558ae46f88e311e6239c5cc88c711ea1234a4e88ef05f6406c1de8cf71aa6269ca8d8d2911ba4014a05962b270d5b5e47488dd00920e04b689086acff2e9caa85685984a2c2ca1892591eba48e474a923f185a31249208f0b29f657b44708a9514fe55ec5b18cb711de23a41ed8d191a165a24b42911f050e0ae4b3f5387963a29fcabe94fb2bda2c2c4708a952af62d8c1ed8d191a165a247e59337984a2c2ca1892592bde3c2ca7d95ed16ce2d8cadd8ba72aa250b47ae923b1d2a48fc58e88e3196e23a46468b6d2cea2e8c7b98c2d21863124af5924124964cdcaf893872dae309461690c32bd6323465b8b0b286249647ae95ef1e1653ecaf68b6724763a5491f8c492482492c99b95f1270e2c7447188ef11d2447c14394fd057231dcb3f96d529dd5b5e61c9685188648dc9c790bf24215b5691b938f28c540268049032ada73464aa08d1aada34b04a06540786aa501ab67c8e5038e4bd2a99c4a106fe54cab66c48d07ce5b0c94c508791d201248cf5523aa46238aa93d527210d47561cf91d4a92737a46e9cdd329255b2e59d95ecad934dcca4056c794fe237458588e1207e55ec9af90c4aad73cacab556c5a8c652ca8dac8f1077a46d2b61c3032d59445e88b8b32aad30c0cab455e78846579ab60c1eb16b15afe1ca837723a55af662c95f09e6308c47985389850e4e22b5dcee32a25383e477828907020becb2488e1009208848fd928f281a4bb40e6808723a6039cb318e3d072a383c47f56b9824a4542b5bd225207d5ad6a4b96b0ad67072c0e68ecead6323bc17d939da73a23bab57d12f00924582a4bd49711dd51f66508ca32c2a0d4c1a6947cad5b028419b5229902a48a2b55cba31ee630b2802c69720095aa64d38872a25b052c89656a7873e44f487b5181aafa53ecaf688e126fe2c2cabf903f16c63dbcb4f8b59163e07a40c09180ab9729fcabe94fb2bda237458588e111be2a54a05957b16c6572c5cc8ba2aaab311c9209035184a323461694ef188632846519211101a313c6239241206a30944748c8d185a53bc621937d2aaa4842b52c1d503c241f2b51cc8d217e518cb39cc5d249a57aca5b8c8524b63264b39558394fe2374ac1957ead4340fc5b14fdda2f6386e70d8fdcad3f237c54a940b242d5a7647188df0dfa238c31a8c8d1a52237c54a940b2a765714b0894db2af259aca77569ba07e4882844c2e91f5a4222a15cc4f18a250ac3d48900ad3359d45c6903f281e5122b4bcca119464df4a0356038a8a580a812cf47226344c48125695a4da555c9385693985e310aa03c80d280d5a46ae1917cad0b30e46238c8d161623844748c25185a430c62195eb24964cdc90895f1189e3144a2782e10f3a581cb42567fa48a323458588e111d230948b88379185a31dc62494ef206a484486d8ca11946584c86e88072c0e59fab47cc952d1b3164af88c80ad17313c16a8c50ad1330ec4758cb711d23094a7e911f18ee59f2b43c7212acd5a16b3f90dcad0756ccb40cee5290159feb34926aac0f2cc459994491dc2581ab3ecb0b28624964af7957d29f657b45b395bb174e5544a168c471eba48ec74a923f248e40d464688e11e4648449be96131886512461692172ab159ee6468b7b26e22e9caa8942d16ee2e349229679988e2e8c62e8f732bd630b4925967798864842b3acb632b9559cea3c9432ace33b94862566f9ee62d8c5d195cb96da52445bb95caacdb3254a59508986820cf41349088acd72e8c7b9543d868237a4a1e566994fe237446f8a9528164862b33c0a5226d45c68b888e8accb120c71c8340acc7120c233907cacc337a47bc5533844654ca8b7d3872be145c68b8891922dd487e90f90dcacbf23c421191b4acbb03440509154acb7496ca3b9333a66650ca914cfa9245159662749128acaf4b24b2ad0a711e13cb647186f91e593eee7dd88eea58f34649638d1aa9d7320c64a94f329d632a2b29c09b22655946a838ed10a0e3d42b1cc72110f658e2b27c22f1e4959369e48f9ca537073c94d564b9fde13eab24c227071e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc4ab9564f91be50fcb2788feadf30ad415b910aadef032c066893125da4d8c7ce91c505764faa9d5caad15564eac9a756f59f7e5b8ab79c2f106fa4ca2b78c0c7294e572aa35c8e50aa251aab77c47122a55aae5cc96aaabaf0a34aeb56ed85f65a9ab75c1cf03a250328eac2fb23a94a3e4708165251d5ba646f86fb22295b9e0b381651d9d50bea1790dca5370a1c1c095a512e25632aebc1672bad3c161838f049bcf43346f39174ac470a8cb114f059f3a3c1494d56e591de0becab84f73971a49a2acad5952af1580646f8e552c013cbe1788f2ea43b48747b95467a8ce2372ad0c6852b415b8e478887b0e4241428dfd1bf136e459ab70c4711e0a454a99bcc9b266e3202836c547239557fe46f906b2bfe41b29b6c08708e24db2999d25b26655b7e78295dea3931fec8e456dda07e3dba935d2191f9649aab6dc2f129cd57f62828e789bc7043477b4f179e2e3d227b4cf692bd94dee1cd937aa9f753ecaf655f198b657c26e8cf0725da450c6fd8dd0a9ab0a1c9ce5427891a0bec46f951f04e60e7c0529585039e074489e9137284d59e6a169678ab2b3ac45c65493a9260d0299bd4fd18ed4606a6294b11dfa449a9c4d38911dd448e5988b33289206f41a5834f2245598613a96609ea7238c3818f529c6338c48cc56c189fe45328cacaad022e2aaab5dcaad15565aec9a756c3875a5b0a8cbc8f1232e24fc8ca4e0f8dea572ab52d3632d614a362a5928cab431b9cae5c9a7228559f646388f4ad1321ec39085f310a540263a1949720115a7647a82fb2ac938ce7719530a1174efcadb4f319e62237a758d11d16dd56b6ad690dca7573b94a89526fa18a49ba9a8d46f11bd426653f88dd1616238446f8a95281655ea94dc165253556261cf9588a31308c48aa4f0391ea0becad492a503a23c0aa37c0a5046251baa9bd53711c955c61cf95709ba347846e84e7b9eb23442ad1cf070ad6568c87b4f43a20a3d0a705c79d05c236de86e96072b5b5a6c93556c794fe2c2cb63903f1dca56b2895cc2511d223ac61d911f2c6d4d766278c512a724d72b15c50128853e967d291d0a89f2c2c47088e3163e4dfcb5b549fabe2527ca274e3d91ce231c71e500598865af271ec8e111e638f480288e711de239424b951b11ea071c17d962b27d24204ad495fb1ff2598c7fd88f125920f9c1e483cb08da21ec39090a72a3e5aa4aaf905111d6237c3a4874b292e56c421b842b08660e6c9e691d72066238cab58e2b22561bf46e08db71c1639ecb109188ac57269c473500591ce231c802569f8e86525c9ce88ea9ba759d47e58b8ca00b239c71e88f311ea40146e9949d11e9374eafd88eea00b1234470951b25920f9c1de83c9079623c443d96a90e861d243a5949711de23aca5682fb086e0e6c9e688e31bd218d437c949d2b625ad4b6c90332c42237446f8de1200a4a64ab78db71b7a37043018fc523ce45fc7df91890372374aa77d42d29dd3d4e3018f52ad5b0e7cb5653879942328c1a6835311fd59de4758c39222259daafdc8f5091a57ea969d3e322cd3d7608f94949c7b23cc47488e7118e230c46288f51aa623bc246949d05f6406c1f383e907960f2471e88e7118e23d4479848d293a23bc17d901b077a33dc68583db1a3232dc6a98c25161650c492c95ef1eba23846948b9925a64e1c21b937f02ce06244758c3925325b3458f8f6925523c2caf68c77244a2d9c81f923b16c63a54add923f174e5544a1695551ee62e8cb3a8fcb20c62e3446e8a7f2d3d4e1e47088f311d2239c5cc88c711ea1234a4e88ef05f6406c1de8cf707920f2c9648d53134e546c69488e30df24e1c47388e30df24b4c47988c711ea1234a4e88ef05f6406c4d388e92a3637046e290f72ba25b54810839b11be58ac46e88eb21324d449d5850b1d62422a9c3d2992d9a0734b1596a9275e5b5c9c3838125d24834a6c8e3323a538f647281c71ff23fecb31846d18ee38f4216843521da23fcaf48395051a55aa71ecb0b28624964af783e711de123417d88e52a3e3c2ca7d95ed16ce508454a88df08da071c7e58b6f077a33dc68583db1a320f241e583e9196e30944708d29163a38f46128b0b286249647ae8fcb247248f491f83e711de123417d951f1e1653ecaf68a9511be0ef467b8d0b07b6346447488e12a360a34b6a88dd14fe502cabd957917525544a168b991e1653ecaf688df28162c2c4708a952af62d8c58e8cb7184a34a4b4e96889c7b4a64ab580a320c638f41cd917d11ba29fc61c8207281655eca518b632cf943b6472822d21d959f65cc967c9c673bcc80388eaa5a7238447988e911ce2e6446388f5091a527447782fb20360ef467b8d0b07b634641e58cb7134e546c69492d325320734954907d18ee5b3446f8a951e1638cca7d842d086e10d4af688eb1872572c6128b99161650c492c8f5d2bde2d9c91d8e95247e1bec47a88ef05f6123483e846d2cc6406c1de8cf7259223a44708d29275e246443994972b621d443a796d52bd252b446e8a7f0436450ca05957b0dce2d8c5ac95bb1ede2e9cad096a4ab975b5cae58e0f210d572e46f940b184a2c2ca1892591eba57bc78594fb2bda2d9c91d8e95247e2a546a988e911c229fcabd8b632b762e9caa8942d2aaa3dcc5d195cb1f962e347b796c1230138ce47388e30df24b4c47088f311d2) (ReplayFast.packedGroup 6 0x503494c92c2ac3b237c41186fb0aa215aca7194f70a0e163cb0e9142ae1f4d5c47088e9226223bc1c088e7118e38f4479949d2e1e4ba4b91570f91c6237ca8d934311d63d4c9898fbb2a0e525cb94c83725054d0e474828726854d5e474913111de0e04a4e96e4a52f1b9c9d84e3191d2107c71853c59eca4892b3acc472e633174af75131a2625cc40e388e4ae63239c4638d53196e269c89895ab161629fcabe8f6b11ba23bc61288e91c7a446c4798d29293a50c492c8f5b11c25cc421b937f11d630e4b658b672476071c5cc8b6d238a3db45bd80452bae4dc446f8a9521323d1cb3f940b104615442b586fb2cea2c7ca1693c526025884ad0966b188e500494b8b592e2630b4861924119ee49b462195eb2be25c0c92794b71a16496ca198d211a2251dca628cad1936320c93890cf271e4d72b98c8e7118e354c5858a7f2afa3dac46e88ef184a38f44798d29293a50c492c8f5b11c2238c58e86f9244a57b45b3923b2e62239c46388ef11d223cca4e95fb07920f2cb76573191be42647a3856b16c623ac5be9113247e57ec1de83db1a1633dc68c9730a38b073494c81cd039650347678f9d23895cbe1788dd386f2576a898cc25161650c492c8a7f2afa3dac46e91312afe57b45b3909916c62df48898dd316de55e4aa8942d1eb648ec91f972f1872311c92088f311ca123c47788e91c7a446c694949d11c254cc7e588e7118a231c4618cb72e1a5b2467b8c77206a4d5c1f483db1a163464b9388e3163e4dfc21a90ed2cd249a461690c318865ca4b5e82fb2cc6528a9abd49d11de23cc47388c72bf55c9e46f856b11d6208ca8d97270a161bf439594ed21c646e445793569ba7238471e913111ba5cbc4758f4711c64dfc53f9099161655f47b5957f2bda2d8c46f940b152a2c7c90b88f30aa23094a1892591eb62d9c91d8b7d222648fc4118c3911de446c694949d1ba65544a168c4724825c3c4be83bd07b6342c67b8d1911ce269c463856b0df632dcb64914b278a31dc28390352c3a2e64ad091432cd65c4c8238feb185a430c86d926d20aa57c43ef8f992e523a62b87c8ef11e6527447388c72bf55c8e17d9722ae673e747d1513191de23a4479949d22620f241e596eca263239c46388ef11e65274afd56c985e23fda6dbd5ed26e22db45b08db716ee5a626dbcc3911d63094474967f285a311c9209035249a52dcb358c2d2186310caf78c99195a5314a3b95f319fa52c46548c9519025af4af88c4f18a254e4936879d05c252046db56999ba65a645c6903f1dca5b22826ccff1a1e348c86a904d1dda44c47bb572f961629fcabe8f6b11ba23bc61288e91c7a446c4798d29293a50c492c8f5b11c210cc21b842b223e0a1c4718b1d244a57b45b3923b2e5e237c84c8b6316fa444c91f924b18ee239c463856b0dfa354cb99897d07d20ef41ed8d0b19ee3464b9888e516de55e4aa8942d248a40d4b558c3b0572208cb87917106fe0dd4a945733a93a23bc47988e7118e57eab98d24b18ee238c474911f11ba309488d8f471876491c81a96ab2b425c72b55ccb7223e5544a168c4718ba57bc92794b724b650cc6908d1128ee531465693372d7a5aac621524b91d20a1cb6d837924955cbe47988ef11d25274473972f07920f2cb76572f918e57eab26c0c72c9a4002b7ec8df2dfa5632b96c049070246928e2d1c507d6406ab95d4df20a55ca66a99703249e52dc92d94331a423444a3b94c5195a326c64082fb25c231dab93c8df1046546c31a8fed2c0a3bcca9d818f03164332b92c8390d2a17b42ff917eae4712348f94f4791be142c38194e2a26344c47a38d1d1a3e3fc467b927aae43308cb8b54f5a4ea53d2b8fd1a7234649f4959901cae3b2d645b08f6f1ba55c6e64d8cacae33014c82e5137a27a44dab8bd0db2d7a57c48888c3b24d943f61de847121f95c56472848f038e43f40f3945eae272d6490d959d1d2650ba7cac8e52bae3b3c0e88f94ae2311d487e4f9591ca08c47ca570fa8be45f47798feca29f15bc8a755c797062e1486495c6ae1b0ef4af3847107c647e2b2fc8f1077a597ab85cb0b11c25674a17936b222f445c5985553aaa63472b84cd212e0f3464a328d1aae0b23bc1cd9032a6874d0c8b8524b856e45c29d4c30527513d8676a8f9923953746ad58dd0a8c3368c6cf9460a01340244775603ac06237aa25d44b11dd48f691e8f609d2b3a547b0523fa47a48fa7b6ce95247d3bb67768f6cabd757ac9255703abd6321aaf7d5eb19093c2678495eea4b34964af7555197525542af6cb3d2bd95c0624c88f2adff0becad156a7ad4e23baa13d42711c948a691488e8ad4b5a9447755dd9e0e5772aa7cf332a9d5beeb7d88eeade75bcc47751d5a3aa23ba797cf2f11dd3c46a8b88eea9ab53544775571aae223bab2ed65d11bd598eb3188f4ab43568447351fda3fa2372941c7b5250558eeb1d88f4ab0b561447255d5abaa23aaa7bd4f711bd481e72292069c9b392472653199c8a4c62a5fcda1297d4a6e94d88eeaa67109ca9955cbab96239ab14c6872c514bf697e88ecabb7576c47755b7ab6e2372736ce6d1e2155260619548a75b0efc9d654358e8a50d2a6bd4d711bd3d068828f40ab2b5654b3a54eba9d6431aabcd5792ce943760238107034a014c8c2526ba4d64372b7ec37d20393e7ea068f9eadf7)) (q (ReplayFast.packedGroup 6 0x4d8cb6c5739a53e23a47cd8e3720e2239c47188eb091a406cb9bd36512f618d4b2a57359bb60cda823c6e724c14b8e3da92d6acab4b24b2a4e3f91de0ddc1cc91d2ac7714fc849529f9f36228c71bc8f5118e239a8bed5311dc2415a713ce5120194666474881509c63f22b93d5ab2aca41f48f988f120fe4b24390887b1d224292b2bd5652cae47cab2ac3bd2ca94dce1c094d89b6f354c4728b5925fe31dc6db5681a6e25a049b996caa07740346544f9b91e63e6c47a88ef293a40ecafd534391d21d0c9144f9b918e239a80ec72d2ba95a665ac8b6d11ca57b49939698ad032e44b40901ca0775c3c81d53bba7763e6a969c8eb1876447c8024f618a7a3d82852d56f214938c67bf8dd2a1e73e6433c90f2a66f0f8c8cb53a985224ea29ddc71927753f96621968ca03b2e449b8940f203950aea408edf2b6547de471850b2a76536c8fb4fa1a4b63204a198c9b28f15c2ead5868f23e5423683f88ab2bbd530647286f90d0a530296bc8e311be142c41192d726264234a8353f385f64fcaa95c54b2295463e0e3918eac6b22d4b1a4eb1a4d23ac490e52d78dfa18bc96b95072a554d5e2849518a7e70e7ca34561d8fba4482b1ac53f2c693a267448ebb1ffd4f1e0639312a7f3394cb00555fa9d63d22afec8e30dfa57f2a94d4dd188d38ce7199056a413074490454c191ca180435d94c0a27323ac7d4933d0a063e02b7ec99b2059472629e91c8ac5b14f43fd87d6a13f30ec4758c2f2e2e310c611911f2d7951a62499468ae1f589cb87512d91ca124c0e7912c9eef4784b44532b8d0a4cac353567bab8e59ea776ceed1eed5a2647386850df2450ab51cc47248223a481a95552d464e3c9344e0b984a23a4b5e95f1189e3144705926ca03b5124b655569892655a27fbc2ed1fed563629b9052aadb1234ae68f86ae1f5274479951b2e1e21ec47388c72ada5aa496495fb11dd57deafb8ed4aadb23ccab688e5091e5c3c47388c7134e38f4a4e94970e961d243a1886d11d62574ac69561203a22d4b4485f32a965b8c77f909ea03b55bc76c96430a72237c47783a3203a0bc481b95db01a64a64b16558d91e65c3c3a188eb292e55b447288e7118e23bca4e81c725fe5634ab688e511e65c3c3a188eb2dfa239ca4e88c711de071c97f90fd10da525c71e96b111d610dc47188df0dfa123c46e856b22720bec96f5139902a5b8c2f69138ab1b55bcb58848f0e42237440a853720a60bec96f501da5fa4074ac688dca2735804b0556fda93a23ccb8788e7118e23bcab688e5038e4bfc3a188eb10da525c247872110f62384b7e88ef074610ac21988e50e42563411080c722720e141bb952928be0fa4a6f955f27f207d2b7ec8dd2dfa3b6cb87874311d6239c479956d11ca5274463895d10da525c71e88dd278e0f24b6c53c7902a3b6c47588ef0746071c97f90fd091e1c8443d94df2752406cb7194ed227a3e742f68f9b1faa016427493c72c3a3f12b7ec8152ade14dc82982fb25bd55b6479970f11ce231c477887b2a365274ab696a9259257eaa60d02d13364c2aa48d4912cd5544e5569513155555b647388ef2e1e23cc71e949d292e1d0c475956d2982453c29c96432dfa2372ab6d70f0e8623aca4b949d2d6255b2b60c8df11c657dcb60556d961650c492c8f5b16b22d9491d88f32e1e1d0c4758437163a2c9c47388e30df230ec3a58749295a21b4a4b8b99118e354c65b88ef1186269c462887b1c7a446ca8d8d29293a238446e8a7f102a453cabe956f244a3b6c30195ed22fe39e48f38b611f7e17b48828e6916fa444c7cc967f247a55b440a88eb11de1c8478393450ad6415446f853d0af60e8c7ea93e32c3a3f1aab6d1432c421b8cab68951038e2db45bb96992cd65374623924127e657ac9ab88df152a42642a8940b28d65c2c7d088b71a1630bca158c432d7a5c0c9278fe505e2407c9e58cf707b652dc68c925b286634846889477298a32b464d93371c62320a7f2d0550fe23f92ab6d2ff2ada582a718cc232c6d4d5e40a88eb11de1c841d18fc726ae23bc1538e3123894d5e9ab88150a7a16449695357a0aa0bc481b94bf227938c60698fd4aadb55b482a561d854e459aa91c8df0aa2208c72f9650a8cf237440a84e328cd55b683f956ca9831d2c3a487432982548a97fd2ff12fa5b22898c97d22a55c2e910959d281e5c2ab87d70f11ce231c89888ef11d223cca4e961d019a4712b0ec8e7293a23bc47488f32e1e231cb0e828d23895876a4e88ef2c3a44c2b87d13111de239c46388f3293a5c3c9749722ae1f23ccb8788e5091e23844749131009223bc1c08e3111ce231ca8d949d26ae10d44a3934325920f2cb939497051a5034b548f9d0852474c83e91991c4e239447080a31f1e45f40bd8185045a38dc8c3822b11fd5c9e47483811f754d0e47388ef293a231cb9188f2a6af38f49ab88df11c2527447788e922620e04473934311d65c3c46388c3134e2314a8d88f311c61bf42858e791dfe237c4748381268623ac28586fd1046239424780491c620884a9996c92e4e4a7c9fb91a52c760f2ca068fbaac7723948fc963b03c645d48be8e3f1de64b8c8a3561d91d20e047dd570f91e6239c463913111de5274b8792e92e455c3e47088f311ce23a4477913126ae5c3c21b88eb134e0e040248e3d293a58749608fbb051a) (ReplayFast.packedGroup 6 0x237427485c5239937de646929ea8cf23742b89466ab2338dcac8843711e5483e2b595a0a2831ee43da95231f114ed6787883920ee548e46f86fb2a455646a8d88e72e1a5be488988e111d6564447793b520e24504063920f11d221ec96296a8a283239c47288df0df638dcb86911311e623bc83888a3228223a46fb90f720420e5447488e1210e0a341c0804911be10d421682212bf659248e2928f2dae4a64b31920d0ad6021c47f8ef32d72039a9dad4970e86421a6fbc48d1e0e4ba46fb91f323c256acb785141aa36239cb8696f922265644838887b258a5aa26fbc0cb11c201246fb940d1bea4bb26fbc8e102ca37dc8a052e380920e048d1559191e623848da970ca2275c3447088f32e1e46d27f2cc95185e3f929dcc8df0df64ee2b7cce37086223cab86c8e7118e23d2a1bc74311d15cde47388c711e94b966d592e4aaeb26ecaba52e59b5236b4972568198ba57aab2fcc7724e559a653f88dd11be2a54b34940b2b7b567488e9712a447488cade4fbd91ea0ef42468fbcab074444612529f91d623a46119111185a3174af596769c6f38dc4795699a44a5a62a63d4c722c14d9639087669f3723ac61c91112c6d38de71b949d1f3638dc83888e311ca239c37c9365161650c458e8b2716da49647ad88e1253e560cad586990d0a1a5434b8b591a16597c5b28b7b24765a04b9b842f223e34a431a88ef050e4bfca5f943718ee4894b4c9551247a5c3488d8f891dae5be447782870d2e1be488986dd11be1414a118f132b215be661296f9285a237492295dd206a4b8c47783a321ee034494c95faa5c7237c971855118765b049da570d91c256ac477970d19ee0a1ca5f9533085e34a4219842b1aa64d9458e88e3091a5354afd96632bd25c9c46e83cb1732390c61296a72cd6571ca1688df28165a12b9bc8e111ca238c4739583253e38dc34b86950d3256ac7cd907126ca23ac477970d19ee5cdc7c4850920c25b42b9bccb711de23ac47088e511c62c2ca188b1d164e1a145b6925916b22d945bd96811eb648ec34c95ab0df24d9464695fb12f60f2c1e497371a525a9c612863511be2a5491f8f65118a230c5cc922523ee36dab68c7e50fd6476aac1d29f1f3638dc83888e311ca239c37c9365161650c458e8b2716da49647ad88e12b063094b68842f223e34a431a965f11de492cb7c828718ee2374a1b95dd244a57b45b38b7b24765a0491f96f722361edc9b7960111de0e8c87b80d301a24a64afd5601a1324b8cb0095791876342c923903527695bdeac18c25161650c492c8f5b163a2c9cb688f9b1c6e41c494f88ef050e50dc91295ed16ce48ec47088e511c62db45bd9681247e239cb7c88dd2bba29fc9258c772a6632dc2178635223e10cc215895d0df24d9464696f7208e12341cd88df152a2d64b4c93cd066e37a48eb940b2aa23bcc8918e2b285a3a8cb60921d2b8e49148068c2d243e40d486190db249a57bcb5e8c9919024a0464a94c519523bf4a588d29224e228c6a95171a6d65aaea079116a76b354c47787e52bf64ed41de940119ee5aaab7cc8ef050e5be41c09170a08f238c47286f920e218d482388df29aa4a5c46e56d19f365b4494f8e3711ca239c9b288eb25c641c4b1383cb07925a9ab13cf9b2da223bc3db95faada3560c612929f1f3638dc83888e311ca239c5859431163a2c9c5b692591eb6238424688ef2dee2a547b288a3244a406caf683db077a0f2c5b38d1919ee2dec91d9681247e5b44471936511d6589c47288df1146354c31a8d0b2a7634a465b8c8d1872309437c856b2c065cfc9ae96991732491caa89678ada3237402483812da25b52b7bc8ef091a483c06996cd2a22406ab9fc8e30c6a4a5aac1d29f1f3638dc83888e311ca239c37c936511c2560c21786352e7e1ee49b788ef050e52fcb2f911311be1544b7b88e511be154443d872111de0a1c3dc87b5137618d437c95dd2c02508c7c4953f20ee180c46288c310e651ac3aa87e70fc622dc74194f71daa515c9df56f791ba0e04885932920423c1c97496f722963b6c96d573f91ce238cac1842f0c6a3e6c9b28e371146257494f907111c21234b2f901b10f64b14b2a887311de525c804839b23ae3784153973f25314b6e2828f88a22721ec47782870c6a4a6caed91130746237415388732bba41dc9ab92db2e8344147e3504791de4a6c1d188dd208e43dab9fcdbd1f8d560e47188e71c6e23acb9b8f9b20e21234463901aae730e04aed529f9f3638dc83888e726ca238c47288e9253e5ce421786352b061a5c2469726ab07239c4719739085e18d494f8c2311d23e6c71b907111ca4d9447095830f724cdcb9f88df2e824b2485286030fda51aaba0d29f2bf623bab9fc8e92e7210bc4708e371f3641c494f933710f6239c611958311de1ee4471863526ca5cfc96483c9222621cab9fd29f2bf623baa77c8e90e422054474887b10e645842719076a22755bc8878edb22794cde47883bd08e24cdc80d558391c610bc31a8d2912ba354c47286f926ca2c2ca188b1d164e2db492c8f5b11c23234246901b25920f6c1de83cb0792342c68c88f119ee21ec4778cb710e60e6c9e694972d3e4024ad8833723ae5b6446e95831de60c5446f8b99252e57b475196c118ee2d64b4c8b6716c24034b358b7b2476444c7b6967f29dd5cf680895a0ae77))) (q (q (ReplayFast.packedGroup 6 0xba48005141a28223ba792c1a500aa3732996c8df20ba4cb4029822f02263c9281fd57d24622c9cb659225207e5c745ac921b243a3a4c9345023aade3934768568ba46e4eaa9a5d34b0f463c8296cd2d92d16408a83ac4ed20e95b5e9d295daa72f0b7c9cb501591d21d0c80a5337a1ca4cdaae9c8ef1f3a574aaaac15111c9576638b92cca38b016c76754d987024bb4a6c559391ba0884b9650ab81463d8ab45c2cb2d1544360e38b6caa9b40d49265309846e3bc2753cea72dfa4c228a0d2ed2001476e37285f922d13bee29f932aaaf355e4477568b84d2457273bce7711d1427eb5e909f2d163becad9959ca4e34e4c3365579aaf2231c47a50c3955a17645555303a60623a2b77d6b32ddd400e4748815200623a2abcc8c71d5a55e447950c991ca52b4a3551bd8e2e52627c1cf832042475aa02d4051da152aea55916aab2345244cf91469f9320542768fc8a94f08c4472567b872e3f1a70cc1af1da538867108e189b6b01546da4e3f881a101c47f4e199c32464a9dac1ad035623fab47d4b12d1e32a2924ced31ef2015416456459f12591299bceff0cb63c7a71dc8e504623d8a961c1cb258538be9c68f4d2d95428e46f805d21460b64b274e0391e6123470153a3aba623baa57d4af1a31538e0e6920caaf30f14afd53afab56450aa1bd67f2ce94f7e479848d27bd570624595c0ad47441402e914aa227478437591a49ec72394247815121995096472848f28494e367b596cb271a57b27aac6fb1ea95186479848d28c14de6479814707fe4de2811d023290f015416894869e63237c02e84931e6202947b1913caba70e8cae956f991d213b443f956f22c154e61cd8370aa0b01741d195050f320b22756d49d118e23d2a5cc8b50be652e42a086e71dfe3e348ba4eaf9d5e3ab4b545243987223ac9239243189e3144a9c8c470f3a50b4a40970d971a554271ed2212afa513aae4c8152b91524e0d09492ae6f1af48584e379c6e5274b9b4e379c6e38f421b88f29c7b38f471b970d2df2444cb51943711de1ee43da87b720e24ebc69488e711c24dfc47288eb18721d0c3a888f320c223a461294ad1db6108c47888392af223ac4779497215a4bb49748df4aaf355e4afd83c92dd955e6585943124b23d6c53f957d1ed65b2c5b3923b11ca2db45bd9371247e237467b88f1196e1edc6a9911b11be2a5484c8f470df6208c2b5940b2af22c7ca7193a32c0655443b49401285a3144623924518ba57ac71788f1116a17cc37385411d724caa717cb59243a30b462196bd2e06493ca5b8d0b24b650cc6908d1128ee53146568c9b19021fb463b946b0f8e1f147479050a86f2384479970f086e23c44758423286d5a8e71b96a3086e23cab51d51b2df2444c9d788e72d525c34b5190711c5e4b1447856cd853e0aac8004e2faa36239c71e96a30f725be43da8f0f0f6e5c348389113275e38bc71b88e108461084b6690710f6e546cb5492c9203638ec238915311ca1ee43da8f0f11de23ac11088f3266e492442093b529de031ca1f8e3f11fe540c117917703ae469c8d083872d5d5b3646e94ef266e23cab51d70d11de0becb515675a85a59d2b51c8e711c25c34b8788f3118e4cda8dad64b1e8538f671b8e3d086e23ca71ed70d2df238f44708e3711d646d43a188ef11d2228cb5195d72d9a23cab51d6f911d646d43a18c25161650c492c8f5b11c238dc9bf8a951eca3dacb658b67247623945b68b7b26e248fc47388df0df65c3471e9071222623a421188f1258a4ebc4518d5319ee109cad88cb711de525c61c8e2f1a5223cc68584352bf65b541ed88dd21323464b01957916c65544a1696a320e256c4ad056a396b24884b518c770f8e1f141bc905122c6475c5cc8ea1072a4d74b3d56cdad9a57ea8dad70d2df238f48389113275e546c47388a32d524b24479848d203537de6238df6a22738dc889843711e5444eb7c970d222641c48da92c5294e1f943f787ed196e1edc6a987b90f6a446c47788e11c6e4dfc585959114fe55f47b596cb11ca2db4a18925916ce2dec9b88f5b24762374694951b11ce23ac61c964911d23094a99923f237a525c3a8906111e652b476d842d086a57ec86483bd07920f6c67b96ed1a16346446f8a9521323d1ca7b86fb2816170cabc8b1f1d3248649ae955124d2491ca168c2d2186310caf596bd2e06493ca5b925b286634846889477298a32b464d8c8324e249b45cc9668a37b237483892c511d6592447487e50fde1fac3f687b50f723c3c3db88e52d5246f48ed8875118a39ac47995fb077a0f2c1e496ed11be4504a7b86fb0b861a54aa68e991daa44344578e8f2155529e71b94a7086e23caa53d70d2226228ca5350c997062e1486482132b25529eb8688f3091a529c5ac88e11c6e4dfc585959114fe55f47b596cb11ca2db4a18925916ce2dec9b88f5b2476546c47396f9236a444c83892c511d65924612923f11d232dc61c88ef1a52354cafd83bd07960f241ed8cf72dda342c68c90992af24884aa8942d2d4631dc97f837925524714a0695d8ad475a8caaa923724d1529ea8d88e72df246d4b86911320e24b14475964911d223bcac888dd11ca228c47995fb07960f24a53528f9ca617dc995564990f61d0cb5450878736439437d88df2cba5cea8dad70d11c246d447954a7adfe5bb4a5395a0a39b) (ReplayFast.packedGroup 6 0x7cc0fa907f2de9586eb0d88e89fdf3fbc7a0575591da023c23a9754af27237c2e4881f22a15e468b189a322d94c1e98388deaf1f4dfc81f508987364222bc6ce171b863b3a7dac8151f69530ea6188e2af1714ecadb515791be014c8ab544b8736512abc4c4ed22c95e1e4798df5079e4122836c5c30ff641b2b12c39b2c4a23aaa1fc4e3299945168a28405081650faafbd53b2bed5e1676893ed26ad5166a2c88f0af0726bc8944e7f9d02438c73a8ed4a15742ac4725367a6ce23caab3c2752325550682e95412acd425684a8e7f21255e0646f88231ea940c62469030ae4f5c9c477538b86fa4e2a7e4cfc911d13f7e29f91caa1ff238c87f891d1fbd45e66f28def22f14cc69c1933128915dfead5868f1f455df6136834506754f4e24682ed27a55dee98a933caef3014c77b558f87320dccac7577791d60eb413a9524a6c323ac3cb93609d7323c42fc887d1d714fee9fd8ed2a8675d8485f54579902326c92994b724b6515ca195775a962411465457739c26478ab94c74f2e5144c647a913120f9465e47883bd232d5dc613a83ad0685465e4788ed320ba465a9b2c81509da220c9b2576f91c24b3c8b2576d892e55aabb5c8f5078a129cafd557b846201740cf575191d25d448e05215a42a23a27e1cfc32eb1412e8258ecea76705a49d95611aafa58429ffd3ff2af62382795c8ef1e565a9abb4ce591cae4f44a8988deaecf3f2c9b588e4aecb13b437585a49ec339647288e571ec13a9e7468e852b213c267848b3124b250c45858b0912962cca749c8e311c206a4340521791da3cd41c84f3d91ba44bc79e4f3f91ba44bc79f52d9a5b223aaa5cc68b29713a867388ea0a2030e048805087a10e23bab26d64d11dd3f767ee88e49d633ac481f53bb91da20549dd5715ae2a23d29cac1c72729594678796509eaf3d5c90b573f9eae5cfa874c8c711cd5366a6c88ee9cef39dc470509fa13e23aab77d6ef11e95cf6b9e88e6adc35b8447a55c9ab9223a2947ce5b251d55b6ab688f4addb5bb447756f19e0e5bc2b1cc8b52c71393e72790e8aa333914a8c5747ae8e23b2ac5d58b11dd3b367668e929e4b3c9447154cba99623a274dce9b1d4d4b8e97188dc9eab3d5446f5655878a59529abc63326ad4a5e94b88e6a90f521c475572dae5a2372b64d6c911e94bfe97f88f49fef3fdc47a51c9a39223b2b91d72311e95cbeb9788eeac6b58d447656dbadb623bab88d71111e947b6a8d8892a8530f2c0e79428a05f23d481791f2a937526c472574385ee5d0ab7ec8e52dfa47b290ed0e524395646ac888dea6830a4c9a050fda1fa23d29d4c3c92751453e3dc914eac871ee4b215059a7ce416278acf1519414e369c694faa36f46dc47557639b5a36a4a2457619b6636bca24575f91e64e448835523aa463b426e4c623215d433687286fb219946b64768259068a46b270ace151c2e47bab33d66711bd3c7646f82311e39386e70d8204ab2f3eb4acb4dfd9c2e37146fe515da2ba37248ad4f1d91be029478e5183a3062382b90d72111d13f9e3758fe6aeab5d544764f49a9e63d22813cee3204d5d76475966104ea4572b5bc8af11662402b08d6112d6d3f164758fc5123a4572badc8e110fe13b480952cb9e1e3b44ab795072595500e34f869d2b6d43a647090e910fe500abacc37b06e6540a8cbc25b232d3c56651937d1e295d5e46f906b1daa151c8a4507b91be14142bb907aaeab09448f14f5d918e239aa4ad4951eba046482e54038bde500a73ec8df0746017473e54d591c605a476794d500ae05b48074eef89463bbaaf1c8eb111e578aba9c8e91f521d0cb2c9316aa1b093ca8657519312457a79bcf3711d554663a58f0f2a313cde284888f1e6d5d3e476847505e2478a907d20f11cd5d36117810f22ed43b647281c721d94b6e96d88f2a3574bac8d55337a66e5d2e4a4918aae930ef44795747811a0d1c8d7558b86fa562aba2d14b021a1702717ce2f29f542f647086eb0c4242f27f3c8e10c423f9aba1c089241138c671888ee9d7f3ab4473548ba9163afc8b152db84d63ebaa2bcd211a2251dca62904519593e166d38da11f0a124c19b4e838c6e239ab5bcb1d11c6238458491352d6d54b6a9691eea8eb23cc2479474aa7f5c0445c91f2acf30934a86573fa42e59aab13d40f28913a8e65594b0a247238c9498ed3028e5172823c15104620812790c18102fe456a9a5d34b0f423c82717d23111c62c7c5938e2ea6e32d84a108b7d26e158066d78da901363eb419e55638616558ab7bd497206d492e7838eb69e6b205c79a4ddd892e0d0a6eccdd91bba3ada6dbc8eb04ea0e6ca9280a126c559468309650a3ef0e6c6f4c2751bd15a1eb4388f0ab2b0154b695217aafa48c459396cb16c6485caca903ea88b09cca224e19a1aa3862b68c4ed11061952b42c8f508e20ef48a9562d902a58b2ae3c8df277e53da880c81706fa3a22941d3ed25053a8682891631d4244026fbcc3929ba37da721c0a12265532e3cb94caae4f0ba4ab84eb1a4363ac2b29c8df020a594aa17cb6f285d462646f809f23115356767928923395ae646f8a9727a23dc2934c8dd102a40e2749c6c5250d3e6e6118f9a9c3348bc9168ead1dd94e4696483bd2dc54f9e1c393e6a8932cc4599944911c244d447193911c31487677985b322a95c7647792ed06fa)) (q (ReplayFast.packedGroup 6 0x23ba778c2370916129477857dfa7ce474abeec8ef073e43e2b7fd6ff11dd5f6e79a88152dca2372becc37d2e4d5d2ea4b907323a946b647682e923595f36471843702a25f34118805d2e9558be45a962ea18f323486357d7a25e01248b25079891a41e28e5c53f0d7a1fec8e557d5a1ca5bf2be9c8e909d239b48e754e191ba13b4a704ea59a32346c430947116622cccbb19331258e238433d949fa6fe238a969d2d3293e5af2991c8e92ade4c8a74ece9d1d4a425a744d30f1d1149b647388c72ed623cab16cf892c5957c6b5e95f12b7e49b2ae0c2332b815d56baa88ecafa35674be7d7632a7a5a0abe6c8e300ba10dca2a57cb886e3ca2be4c8f304e23ebaabcd57911cd3ef647a84711f795dbe46e80872b25419623a88eca7bf229c89855f399ee33f475695f29ddf11e4111837b1ddd5326a6493dea7834f048324e4591c23924722888309ca5dbab70d51b220a1e0c79457c78d96083c4724e3b91e62394a8d888f11c608c471d815101e23adeba58f1ea71b23d42478ead038e5b2447757b9a6c64e8ab1ecc3b11d64904923963d28594db617d9570aeab0e24baa50f5a1ea2c2c37588e69e5323ac1cd8f28a1eb43d437388e6a1eb23bcb0b90f51ed2239c9b697b9271a23bcb0b88f511ce55f453f83811eca2a5417d8ead2ae15ee647a88e911d6223c31a88f32caa5ee280ec8eb2ca2418480e536d91de585c47a82fb11ce3ab49b654cda99a23a29b6c8ef271a3d9454a83a32afa29fcb0b88f526da23bc9c68f65152a0e8cabe8a7f0526442a9b6d36d2d660a44885536da71a55f453f961711ea43d447091e126da23bc9c68f65152a55f453f85970b2a585c1d188f5018e5bec87b8eb72f8e23b29b6c8f126da5b82be3c8e9292e533287ac6eb11cd4dae285936aaa4b23ac1d19524a133238c58e91352d315e0e9b8967ea7f718d447a81c7111e0bec24993fb2ed623ca9fdd49d2cad5c66475839b25b1513647793e726513e4646f83fd07fe3e441cf8ef7289a5c6274fd2a31f45477e47891df1d3e4fec8b15611ac224882b63c8f505da48649708b6ca4d323a446e84ed0dd6400c934956eab8310f4ae052458dc61bb44804f1591ba23c440a8721257647349878ed49f0f369c6d088f507923e1a813d0271e294b0e1e592c2a3eb11c41de91f4a483490492295bf188d5106a2088deaf7f5efc47395211d5a23bcafd88f2a21b2e448868b7a9f0b0eb4052826f1f094896abe9224af73239ca888ead2bf551ee2a8936b90461702b2ccf9320354a3e3738541116a4a3a943c0db1ded3ede25084a511fd3b363ca87931d9a3edc943566facde23a285bc8e90d7642dcb2c538f91d24e3c9b5966ea67b23ac3a1933ca9f71be4b14973caa3f0beca8f544f9b7e4a8ab37cfa92cb359649cc57c585e2407abdfcdff08a2114cbdf97c511c63da4b3788e7289e55f453f94fb28f55156471815128a951ee4708f65152a55f453f93c9292e2a5c540856b00ae1144a3d8f652afa2a5454080db2dc951eea3d83bd11e551ee22880c511de0e7c87c88ed11d256ac478887b0e425724ae597b121ca51eab39d42d248e311c81a9672a8f723940528102a9f736846ce97b6af8b239c47983c5077a23c4bdf8da11b3a114c2288dff259218d4be294fb1eca55f4a3d8a9514fe5ee46d08d9d2f6d5ee64748fc12f715f16b3788f3078a0ef447897bf1b42367422984511bfe4b24be296c711d221ec477978321325aa4b8290f4af8b23cc1de88f1078a5efc96497c32d8e23a2be1d49710f65aa444788ef052623aa84cd13d25da4262b63d7bf1b42367422984511bfe5edc53f957d17325b1cb355783a92e5b6484c97b72d3e23a2a9bd5372cd5532ea65879709d25e0abe0c7152f215efe0e6929911e55ef60e3968911c95eee5ac81c716c22e644728b6d16ee59acb418b8cae735ce4477547ba92e3d94abe8a9514fe51ec85693a311d55ee6477913d1d6e43dc9b188e911d6223cb2a529591c22e0ca0781d5252952360be948cad332c9cb65552b91be541ca958ed0ad8f42640e3944f16163dac47095ab0c6a23bcaeb96c7163a5a62b63c8e121322374a278b0b2bae2c7491296c7252e2a5a7e0c87b2d5223bc4478fc0af6f23bca06838122815ed65cc967ead2323bca0692ed1e5d5e46bc888f0a32f4b24994900111d6105c44796a8acdf071c5cc966eab174d8cac54dad9b6236cc6d688f108de465a8a2c8df228a44ca8bdd17b2d215ece47386fd2081533e47484ed299d5ec647386fb2b955186479843728c15ebe83b8dc8af5b2dec5c857ab90ae2174480507590fe41d2bd3c8eb04ea12346f097a6af5323ac61c911120094f5e47a82ed27ad5e9e1e592992f1a36f48ad52718c4249c2a61c88f29854cc6a9e9330ab2f0ba4acb57a5aaae5af2b06ce512c1943362a085a4a2934414a4b8275073610dc3bc915aac1b394cb06578f963e238c4708b0b2f1d5e76835979ca1c7237c87191491de64332818d03111e95e8e17d88c711e95e8671292489f173e2c47a579fa26a2382bcec6e72f15549647582712a495e6e38d9750af135e244705799918e23d2bcbc5890b06415274cc8e50df6154474c579591c60174471814d086e3c7a7a0c8f5091e40bab99d73311e93f9e7f388e0a7f71c6c76a4db591d63de421b8db527f541b629e906cadeb) (q (ReplayFast.packedGroup 6 0xa2414688ed11e6231cc18539da6c64e72bb2c3cb1d3d433624683bd23e1420e2a088ef0cc2439488288f321062054866899f0b561becbb288e511c2054424b8eb72a3610c421b88eb25ee231cb2488f525920bec80d52f791e61bec47288f1118e43f2866d083102a23cc2a088ef21ca1b9c88288df073e597486686db30964bdc46388f505f64a1c24695b71d764a3c77b80d32532406a77bc8df073e3bdc8aa85df262e36da75dc8df21ca5022bbbd77728c24d8a6f1d2992bf54bde88290e511de420c47986db25ee238446f839f2cba575c46388f505f6123494c901aa19b23bc47988f1118e23d417d848d077a406a841c8f311de439488288e921061becbd188df073e597487b80d3118e23d424692992035420e47988ef21ca231c47a82fb11ea23940e38ff903ce420ac10d7f330415d3e975974ea5ef13b446f881525ee43340638de29d1b3a3475d528791be4a1cb724dd391de0ba46e95479a4b651e2a2bc8ed18f2515a7eac8e10bf23f52c25ce671cca4332af7c5f92da1430647a903112a24302943c0d7250d430647a848d078a47c27cbce651f2d3fbe7f784fa9c9323cc246929923214a163a09284a8674884ace8c2511d258dca1990cea8831bf4a204e479c8e3924860581d963a238cbfe8f7130394816bfe8b1d11c62a5446e8a7f28163dc490255ad91ca2dbc7e595aca7e35cc49f895eea8f351e470c584996ee611e7e59558b08b2d64c0958438912120447f5841a236323464a539b811e4e6a7d6cfad05d20d0ac1fd6ad2bae4a62877c8dd21de469c7b3912f298d60f6a549448a30b069402a9184b0775f9c5ac93709c87237c477839b274644f47219362b0734394ae55837a0fe44c2c1ac8c711ea1234aa2516f985a45ba866c6e7219960ce23795deb06323d4b5992fea5234a444764f2d8c423cb26e7c8e70d1e4a5abced79d11b9538647494e11b9d60be61790daa31b23cc8c9897d231960b6910969b2952445a9efd07f27bd4a1638a92849d0705ac74188e2a3d7215476a4e2f91be142c7179440b01360244735337a3d2526c99b91eaae7323bc1459738a9432e64b3f5205ad422ccc59888df152a4814c0e508f9a32217c68d535d991a53aa6f4c48d1bd1415e82b935d11d2447c4755531aa62423ca50582bad0256fcaf54e0f8ad61b8c707575991da540cbac982986b246ba96cc8eb073610dc794818d25b1609eabe9099161553fe13a8497075a53fac12d13530474f14b4d57fd963a5ff2998d3312d356086b9895ef2b7f56fc621581f98ee1f2463c518189260bec19e54f3a4ea32bca799180b03b5a849f08f6a9fab23844419788a42718bc909500b91ba0df4805552591d6369c6d293632a495de646f81072ef154763bb87712381502647280a525ea253ca04521589e24852af6c8e705f6231c47a557daafa5b2caf6951d2449417e477902120be25c47ea581b83d207b48d24eb79d6e238ac0cd063281942beab291f311e24b248575817a0fe229c83e538b811e4e2ac0ad59d28925a6ac09d6dd2ab259acc08cfcb30094a461be9290b01f237c54a940b1ee16036b658f4d1ec9422e84588dcb0175a6c7a69220a3cb4a4c76981af23c9514646f823128a142260d281a121114f761e3827127b960263759040ad87123413a96c2a8371234a0d55fd91c618ccafe50c1a0221bac86051dba3b62382c03d6f5284160165b6969aa7db4fb495b564f86ee593ac01c8e516de3f2cc00cb772e195fa6bf488f2afff525c83995daa5074a0c7684f659eca5b2caf6951d27895ff6bf58b272bda426458593c4aff755d447657f991e22384a84949909ca41daa4fcf6b2d422c2c89a949f161155d639088b52aea4bf2bfbd7eb24622a5c9078a80af0748d4bc14e959ede5bd491d97e71d293cbe477838111da023c797829d2e9d5fd67b796f52476508474a5459a8b223a285bc6bd216d4346bf590d0abdf317caf7570398be5c0aaf5cc5f2bd5490662e9702a9bb537492057f3a9ba3122a16d42d248145bea168c48aaa32e3caa8566b971e59aa784cf0916c93ac67848b669eb73c247ad5259a4b22d92b7ad25916cd3dbe92c8f5aa7ff4ffc7b75221a7fe48827b5d3ff16c555f6abe8f6aa46355f49184f659eca3daa892d1252de937d66d28df4afa75f4c46e4e9f9d3e23d2a7dd4fb11cd52360bf948cab17562c47755cfab9e239a7abcf571d613bc61d88ef0ac5f58bc4765079a0f223ca8fad1f511e93ed67da88e8a72b0ef49ca509fa13e45babf8c8c711e9393e46388e6a05340a446f51cb8a92472a9e0d3c111b9546672495189c97392c7274e9b9d3623929abc74526ad4db61c0936c9c5f3a04afb546f873e51ba785cf0b1c5d5fbe47582871e515e0e91d97829d2b59fc74a5783af063a52bf6c88f214d481e3a89206a987530c47157eb9eca48c2903c507240d5fa60a88f18afcf23945b6911d2f595f9646f8a9727a24342bf1c8e7241f1bec90753879e122d647ad8b6524753b7e76f96d2a8fb51f40da81b7270d36de47988eb28c236da6fad2991be950beaa4940ca437486ca174f9b9f3623a28ecc8e111d22374a70975b299e3b528f2d1e511c13d9e46e90ef1ece47628c4c8df0746462299bc8e321ca3bfc99b57e1811e11d4a2dc1cb28b550beade942ea313237c02e9188a37f46fc4745373a6e6) (ReplayFast.packedGroup 6 0x36de4728b6f25ea2a54c0698072dea48ec97f88ed20de2384585937f244a36dc5cc9849247a537492983812281494e63b90351a1623b4b4387210cc62c7c67b90eb191a21ec54088dd184630b494397f31932494c65b8eeb253e23ac68c917928e24d6c640934f29e649ac7cd564bac96398443d9723259243ac17d90312d52198c69483cb22623e1c6a9848d302e1c848378d0b27da16c4bed96ed1e854fb696483cb11ba4ba4b4393910be64fb4a8d90eb05f6123446e837d08d6119418b831d23424f34475876f0efa5c74b9390f911be0e541ce95072a064adc3e18ecb2e5a5b3414d8e0d1c7e23fa9f6cc7726fe2a049188663163e2c9cb65906f16164894b508ec310f61c8498796f5223a33dc87582fb091a32347b788df2a0e15d42d785a9196e4fb446e92e907960becbb797b6a7db308c77588eb187244443b7877d111a14049f691c1201a42ec3e08fdf28022e64791564ba5fe23b27a1d30322c23d0cb258f3e9dd74c3ca2693cd26064f6ca2c4e3f9c7e3baa841c8ef220a420c783856b26e9420eacb90832b415cde34286e711c252ac2fc9736ab2f239447795970ad63c1c8829374ab2f23cc472815111de420c373984f2b2e1a2c346985d2ade542caba85411186612c96483c5077a0f241e588f1116a21ec75d964927225a1c444876f111a615c7ca88df1e023c5442d908ab0971a3c7c55575ab2e1a3c3739083309e23cc47792ff11d9542ec2e95970d1e1b9c84188e5309e23bc479910511d6542cbf488f11f160f241e5957530ba23cc47788e50dce420cc27959711d6542c40a984b2fd223c475d887b0d1e3e2c1e2868d0d1655bc96496a90cc65f3446f910525ee22d4390930f07960f241789131218259ec97893c2aaeb55d4be5839b04ea0a4cbb6550b987623acacb868d0d166174ab7868f1aa61b9c84188e5309e23cc24788ef1a1644144768c7905e2407ca85902f226223c467b8d2925920f241e5907f08d6119443d8ebb2d524dfc3318b1f2f9a4bdc46f8a95046608b4a0597eb1732528c59396cb300e5fd4b3f9247206a32dc8608a7f1ee26124a9497312cf6308c6168c432d7a515c68c8d1b270251fc430979d20d60dccb8395b728060d6482892eb1df159ee472822d0466119423582f111d610dc0a8848f2cf64ff4a7392b1266a0f7c20f8eeab0bb565c3478d530d1623cc472815116de23bc68588e9184a61748ed92cf18ee32dcc2f92c9078a0ef41e483cb1a5223c467b88b528762e649bf8f9511be2a54a0585010a0e142cbf59561265a2c7c38b8c8d164e526478096cb161629fcbfa985324d65cfca168c2f21b657c494390351902326464a9253250252dcaec585fab2e1a3c373908311ca613c7c588eeabb35314a3b9127266652c49c0903aa59f565c34786e72106613c47992ff11dd476e47488f311de441447584372fdd50ee346868b0dce2384315887d0bf250eca5d91db259e41dcaec585dab2e1a3c3739083309e23cc47792ff11d9373621b8dcca28360648a054ab91e22384315887d0bf23ae4a5555978dce420cae54f0187966064b6a57cbaf9623aac11c8e116124e0cc1150eb8e86452447554e791d60a1ca7390eb1e020e8416582cf05a24ff495891751bce0844769567b91d60a1c9fe967a9e0b3c14ab2546fa8de237a792cf252b2d3f56b6e9846a6eb237c1cf93749d073a0c0b48fd49b9b124c8448dccb0b757c46405859964e6032c2bc843108a5d42bcece592f393caeaeb8f2aa6eb237c1189374b0932dbcc2488e4b0ab3dac7a696a0b0a72a547b288df281655fcc28d7eb300e36dc9bf8b091ed6600ab39d8072fea59fcb39584fab56572ac26d2eb273545e63b7878322f1514e470865928a536deb509802a5e7237c89e91891d9d429e9d1915591be0e8c9b180d122a938c66d38da5281a38c28e3d6bd2e0537764088793225157be9d2837d29c145566ed9154a1834bb4b7956df91ea11bcb6f5451a01e4a4c89e8e7ca2f331448bc4ef7916a150447285f9284b3e340e394249d635bac857530989120e9c9844f5baa524fc2943cc2d304159767b896a09f2f141cb225849ad426122a02d6a12db94b3e47092cf2809399e7338f96a1073ab4841532dae525912bf4c8f3092e5fa282ec8df20ba0454996508391de420c47682e92cba1bec47288c725c14bde0a884371d6d597647790e5220a237c1cf965d118e23d497b9776a56b52a4a9852f7934e441487292f7256a3aec46388f511de237c1cf965d11e64a1c0b28167253255b2943d2871846198458f8f5b152e5fac593980d1d6248ec88286e721ca420c47692f7256a21ec75d88c70e8623cc36d8b991eda23146858ef719ee44446a988f526fe23bc17488df073e55cc63c8cb7201e4a740d281a928a21bcc8608d292bde23d424688df073e02949ba94551bba034ca8d82732546595aaf7d7e72cfe50b481a95ef16164f14b509491185a471cc1094572d7a310c61c8783258a429a8e3cd191a3652bc963885f238e4bca860c8ef05d2430277bd3d711e53aee47085f91f654ad6478908311da231c9eb88f2a2f330e4802545191be2394052945102a2125c6ee917925695dde475977711e54a1e47788df210623b46e988f305120a344639830a5ef4bdc84186fb11ca23b447782e91c9e4b8297bd08311da23a447788df1ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23bc17d88e111e612344728685293a568cbd888df073e575c87b80d12532406aa69c8f505f6534cb598fbcae9f231c47a949d11c223cc47782fb091a4ab446388f5293a23bc17d88f3091a5d3c63b88ed196e269c46388f5293a2c2ca188a812afa5bd4bf388ef05f623849bf88f3091a342c61c88eb1aa634a46468b991d2a59fc8bc88c711ea527446e88ef05f623cc246972d25d2406ab96c8dd11c2088447788c711ea527446e83811f760a2417d88e111e65cb496180872f6d45e64748c23222250b4abb90352e623264928950f185a310cb5e8c8125023254a628efd224e52c46548ca119464df440697071bee33dc1de901aae9f23c41de901aaa1f2c2cabe88f529225efcb509657244a3ede4478b1ea96b23d424683bd203550ce61c88eb28664444a5a57798bae5b4ca3cd69728f1392661c88eb2a523d62799c09d068e3cca792c39b086e09d4792519f8092108c129919ea38b09d421b915b2ad24712a23c49704ea57b4a235589ab1223ba825d36320953bc647983bd22115ab647982752d5a031c02e839b086e518477892991c924d8ca969665287a0b24bbc82d705b608bc7db950ea5a730bc62192d2a8a731dcb984ed3ab0652d28d9d1b31da55f1e5c297c7170536ce6d98db12a615cd67288e5320ad396e72c8e5b20ad5fc66d48dab2a6157ceaf997f0a82f23b47cc94169eb35cc4ac19286a36b231c47a552faa5e5122873d6a1173252426dbcf9b24e54d769ae94b0ab3323b463c90452b3157ceaf98db711ba439c0e881cf2d49439eaf990e711ca46d446e88e111ca1b9447798172de63d6447651b591ba238437288ef302e4e2447455f39b6e071caf988e521ce36dc8da973511c21b9431595091cba23cc46388dd11de605c17d8f59091a23b4be2837d21f20cbca2990772e9e41fc0ee91aeae6b237447788e90702238437298171f760a2414696b2a36b46d447254538dca56ac2ba97b0abe757cc46e88e521ce238437288ef302e32dc5408b091b6e17e443e9453163e18aca848e5d118e46d4b9a8f5911da5f7454a8c8d11da4114918957d2dea5f9c7b7923b2f6a48f461c88eb2222491c63c9035249a23cc9eb8cf7296e342c47286fb1aa634a488e8b6d2b562e648a185750b524d345568f6b292254a4b988c99195a5314a3b90c7266645e47529219185d5cd646e88ef11d20e047dd8289051a5acaaf9d26d11dd3d6647988c70bf222d49c895faa36b439c47088c711de0bec46e86e5302e17e446f91b52fba23b447988b5091a4e4480d50c79aa623b486394b11eb257cc4795219a4322e64ace55f3a7ae57ca873cdb711ba23cc47790e711d64d04b9a81d11eb95cd66db90e711d62374b9a88ed2de6377c72757359b6e439c47588dd2e6a377c7275735a20a36dc47790e72e6a237447597ef11ca592c945944d26521544474887b118623144748721116a2394882973511e623ac21b95ab091a5f2c1cd946104ea45249b191c11bb64d2c1a193370ffa1fb48905167a0ee4292732d6f5221a5ed2b1dc8b5270250047cc963a9cd739ac7329166a5175e8c47756399d3658e2b9ac8eb11e6123417d97cb0736518413a973526c55fbe47990e711d610dc47791052fdd592e47790e711be23744758db7268223cca9296b2a4a7230c462934aaeef23ac47996c32eed3cfe68c8d1b295e500442f939e9f4340d4943924f296e3e82873c8ef21ce23b417d88f3091a231c956d01b257e0f24c1850e79b6e23bc4d390e705f623cc24688c711d2237488281dd039a076c80d965525d24a643b78043255a3b2c8d2835f2fbd439e46e8db711e6231c8f652af91de0e0417d92ae9f2f4e04806577b9d325dea957c1d1039e5bac83292af2f6d393ea3096a4a3db23bc17d848d0396073480d940d2da9596ea628d532cb53d7694c97c9254536de6db88e911ba23cc7ae91ed11ca393c780c8ef1e025c8a8f6c8c711ba238437288ef302e18ac2fc887d2fae0e0417d981b22613b0e47783811f3a4194b99516591de0e047ce91409ebb23746db88e911e623bc17d804907023d74b91913125d2606a8dac8e10dca17e443e862b1cde514c8da91649e7b5d849d551b59cba46d479e506591de0f241e591409b6f36dc4795855b0aa2ddac0bc6852de136de6db88eea1d71b8437986b91dcd5d3e476837d11c2220c2fc9051011e5d3a95cd3d5257136de6db83bd118e5c8a995c539282e1fdc99554178a721ee4a0b4db791ba36dc463887b091a0bec875972320623e1c83e981725920f2c97496a90cc6419439096e32d0e41bc2f98ec3118a47b43b78f9711be5f6cb538ef4a3db546c88288eb2fde47b4a269303299a225472e90e71e7d3e5eb948f96a0cb231c97f88ec9b6f123417d8db7118e55926dbc8c7091a0becc0b90eb10f62a049188f6f11ba354cb9190311f0e44c496483cb25d234a4b548663163e2c9c6db972325920bec898906524a6592c342887b2e464b2487582fb20625aa433188dd25d20f2c8988f87091a605c9c8906f1f7e17cc9458fef00925b348c191e12f613fbeb7688dea51741bc390887b25165f6c98194cd2382397479f876f1fdd4a2e17d848d11be4a2c18b93cd11d6141c3b7877d1d961f0c9469022a51721ec39082fb091a237477588eb0ede3b2c98e928b225e606a929d2ff11d94196470906f20c9) (ReplayFast.packedGroup 6 0x2c7aa3ccc392afa6124a9494312fea537468588f319ee23c46a98c8d185a310cc1592e118ee4a1c64c9251296e51e4b5e921119024a0468c8d1b27025b12b39d2e111d9449e4748c2322221d0c43d9127241e15ac95d88ed18f24114b3994af2702423cbce8fa921165c1cba9975125660d1c9f391aaa57715ac47888e910f61d0c37388ef05f6527445a88150e424aec9628ea0a24f374c46388f505f6449c47486e70a823c72893d2e111d95b1664a94c508225b14893544591ea23bc17d839f2bae5114bb296eca963231c47a88ef05f652746e994b12c02231c6e988f5293a23cca37920f16de420c68588ef05f632dc4d388c3118a5d3c67b88f1161650c47b78b99092630e44758d531a5232349fd88e9184644443a1887b102a1c84ba894cb0f2a1e44a0e92391eda491cb678a951eca601cb3f8df71c1e535cad5876b2cad37de7ec9085211e59cc6fb8c772f7e455c1be8fa3163e4ba48cb54b1a5c223b2a0ac88f038e595a9fdc8f311ea52740e38f00ac0323cc47788c711c2374cb0088c71ba623d4a4e88f311ba51bc58594311ede2a04abe96f5247623bc17d8cb7134e5d3c67b88f111c24dfc5cc8493187223ac6a98d2927f6231c6e988f311ba23d40e38f00a7f723a461191111eda491c9fd8c3917322c2ca188f6f2afa5bd491d8c231eda23ac4749111248e342c47a88ef05f632dc4d3949d19ee23c42498d531a524474a0a8a9529624f147af8b1f29525da444797072fee595aa58cc3917322c2ca188f6f2afa5bd491d8c231eda23ac4749111248e32dc67b8c8d2d4256ecb3f95772d0252c4a5b9251249a32648229452a963308c61c8b99161650c4abe96f52d4256ecb3f957711ea23aca4e88ef282a2a5447491111a1623cc17d8cb7134e33dc47884931aa634a464694b12f7e595c447938d163e31dcb9f973119325de2a58cc23187255dc342911d173250c47b7957d2dea48ec7b688eb11d2444492387431a1623cc47a88ef05f632dc4d3949d118623142498d531a5232346fb8c2d1a32346c9c08c4310c2217c20895132d7a518cb818c992502531489394b129d632a47cd8c952b3a320463b96c7163e223cb1497ed2caa595c41b954503ee3cac18b86e12a9d4fee5b798072cfe4fec474872111d61d0c45a88f302a2342c9f997d92b0a5f6cbdf930527b650046fb53fb952a4fecbdf91571f6e595a9fdc8eb11d2444461c94311ede55f4b7a923b18463db492395772d02342c4798d53191a37dc6168d191a364e04621886108225af4a8994632e06493464c94b72502531489394b129d63e6c93593fb163d5806b0088eca55f23d49578f00aa9f3f64aa7541591e223a4390887b0e8622d417d93f32fb25f6c9ed92c51d4151be47a88ef05f6237ca378231014a0e7cb728057282a511406c8e9f24124a6278ec15105f6124c46f8f1d046202941cf81c71c35455e470937f1616455ab00c8dd11ea5c4495f906325315de667b8aad155652a40919778a8f333dc47897f12e6a4b1ca3c5157b0925efc9e292f5152944de46f80a5073e44da78ec8df073e02941188f1d22ae3c1cadb503ba07652c2ba7c8c711de374c87e88f29e57541cbd857f7af7e39946fb57c5870256228cfc289233d374e46388f511e612344778dd32f8a374c8228c3917322db4472911d2fee3dbc91c8f2b18463db447588e92222491cba7862b0dca342c4798685118e354c47a8d29191a17e465b960120865ec4907943527ae3c1c2ba88dd15024d3467b90772fba223c54a8b1f164e6034b7a97e72cfe55dcb40924d296e58fc63c9731193232b4a6290c728ee5af49998c431a32346c7528c2d081e2184a4896bb2cb9580647588e50d0a5d3c6e988c711ea23bc17d8f2b11d21d0c31588f3091a237c1cf93d32c0211d4ab98ead1d7660d496292a925864a4c1e4965525325fb489e96e72a36015c8e9945d1f564e9477f90e525f6552cb9e5573918e23d417d88df073e2374a4e9572af8b23c4a4e97c49ba723cc46388f51ba623c41de848d11de0beca4e901a9ba75d3c2fc88ed1e5623a446388f511e622d49c888ef05f61234a4e901a9e5723cc79588f111de231c47a82fb077a1234821901a9e572394ba788c711ea23cc47797d711da3cac907949d11be0e7c6e9920b1b8638c2795c8c711ea527446e974f0dca239434288ef2de2231cbeb88ed11ea23cc7888289051a60c2bebc8f511de0bec479848d116a5f5c907949d11be406c96283bd07960f247959736afaf23d4479949d0dca21f431585f911ba5f5c34288ef07025bc447a82fb303647b489853bf9a32346ca5793812e0e5004430885f277e0d1c28096252b6a480aba7d74f118e23d447782fb11ca23cc90788df216e23c41de88f511e61234a4e901aa16f42dc47788c711ea23cc246949d2f8a33dc65b89a718722e645b688e5223a2c2ca188f6f2472568c6118f6d11d623a4888924705f623849bf8d0b1aa634a41cf93d32c0255cc9498a7f2afa543cb7a97e72cfe37dc68c901b258a4aa41e483db07c25fb4b73945ca16f568c474887b11d61d0cba786e7118e23d447782fb11ca1a144768541251e22d446188150e4248a4b178ecb260a42dc85888091d0a3a343ca85f3118a52744d38fd9258a1bcc87597ed205a3a4c7a292650d0538c67189830ab475d3c37388c711ea)) (q (ReplayFast.packedGroup 6 0x23cc21b88df07464b6cbe4815123125f34a4696e72af55fa64759111187255dcb408d0b11e23fc467c8d53185a5ea4adf945722363e849eb8c76b06723d41789832a2bf137c8af54838c52520a9b9c8c726e53cfe20088529f23237c1188f909e4f52bc8478f271e7d59d661188e911d630e488896749c47237c9e88a972d72602a998d3312b39580661697a8a84f346468d938108224eaa6e9d28f24514dce47a937311e6374ca1383c5091a406a9b9cdd311ea129c477505b845e416aa04d3a506f24bec3a088e8a94f529ca044f8391be23bc7c18e80accb1c7c8494dd39ba6231c47a966511de0e6c479937304ea2394ab4949d1c9d5996b3296011ba6231c47a88dd11e65184711843704ea123447297e9227e23c496483c90bf221f4477839b05f644b4a8f956b066e071c37e856b1e76016c1498ef3118a230c840959722b63f6c8a68eb922d620842e397ab20d559966e988c711ea23cc13a966526e62394477839b2ad252747275665918e23d4479848d1ba609d421b946111ba388c47297e9227e054496483c9231a5994b0088f110fa17e446e88c711ea12346e982751d7658fcbe688ed11be0bb4799856b2f3a5194bc8871b11de0e6c84495692dcd4226249908905da09d40a8955d1e4a373486f90ff1dc6441477990e529d1599647488ef07360bec8fb93cd050e5db4b328e251de2492402d84051c0e462c1648e2d25614dceb0086e51ba6231c47a868511de0e6c17d981726e623a4ab288f10bf25ab4bd890430aea15dc87c90772c7e23b2b56c8e911de0bec479848d04ea10dca3088df2d5a5b0cbbb958b052623b4ac495051e6a3b2aab2c8f511de0bec4798275091a0e6c19b90431c9e376cab24e23918e23d4479848d1ba609d421b94612c02483c46f88ef00ba0eb4bbb96c305f647dc9e693630592388c8ff88f304ea237c21b88f511de0beca30887f09da1d0ca8293a311e609d421b88df2a0a01741d682c911ea123478c81471ef23ab4a259128a74723c475693652bb64e8c4768311297d47fe47491ff288e4924476952d25920ef447888b52e6d4e0e9c1953d2a5d44b646f912d1e61511e75694fcac03374cb009447118e23d424988e111e644fca30827507924de44775447918e23d4a2388ed1ba63864a2388ed208a323463c88dd2c02374c46388f505da23ccaae88df241e2a545858a7f2afa502cabf9851173250c4bfa88e126fe6124a6e9035249a2dbc13a843702a2463489f83c925925fa467b88f128c2342c2498f331aa634a4bce887b2e0e5194bc88715304218d4a119561252d3866474949d29f96086176955d152a09d4822849326fe323458f926b185e608464c8cad24ae496c70c8d211a2251dca628cb5073655ac02d81671b995e7646e856b1cae5e72a23c8c711ea580424988e11ba6511c477839b05f623ccbf4913f28c210dc13a8151279a47dc1e4956926f255ac8c693632dce237402d8e251c72471416492931c5a38d40cf92b11de24aea940cc8d25013bc6477837f0942475a9bcc39b268255aaa23d6011ba6237c477944711e558066e988c711ea2394b00946111de0e6c17d9379118e23d4479848d11de0bec6e991f7073609d421b94612c02239490788dd1de24dcca6c828725d259e4ba74ef1ac0223944638dd311e63bc490788dd11e222d447a88ef05f609d4246839b066e5184474887b0e423bac463949d11e93bae72793eb2d6a032c6ed837d23e64b24775537991da483c46e837d293a4faa778c8c711ea23cc2468dd304ea10dc47296010df61a141de8ef11e324de493f8eff11de0e6c17d93cd307e0cdca1e8ef3205a1b047e788e1034a0fe4252920f11ba525402391851c5a23fc10f92e5030645da7e7d7231bb6483c72788dca5034a04adf8c98a9633234928924d1932411463b9286ab7f4904adf9702a0bb23cc21b88df075a417477856019ba6237c1d688c711ea527447782fb2c0223b44799461091a5b0c9e6936329f2475c9d180d3062237d2b00c8c711ea23bc17d8dd311be23848ff88c711ea237ca4e88e92fb623bc6e99601118e23d447782fb293a237c6e988f328c21234b6183bd219a4d8cbc393a2ac0323c447994612eee10dc13a96c31d964d8ca82583f91ea128423490cca3ff23cc24691ff00ba0eb421b82752d8651849b182c91c4637a4c1f974f9c064922a13c2fb11dd374e46388f5293a231c47a8dd311de0beca1388c711ea374cba7960111de23cc24994b111e25d247e75427a5c223b2bebd4af211e2402a58c8f511d217e445a93912bf5580646388f5293a231c47a960111da0bb49708dd2ac03231c47a949d118e23d4475974f2c025bfca5888f111de22d43728dd311e65f5c0a89427240e60e434691bd2ac160e6c1c8ef6a37b41dc8de54b1918e23d46e9849311de071cb4e560191ba231c47a8dd311e6071c780574f918e23d447782fb196e527446188c52e9e33dc4788b0b28622e6461c88eb1aa634a464688f31a16580437394b114fe55f48938b0b296229fcabe960111e6231c47a88ef05f632dc4d3949d11862314ba788e126fe2e646e996ff288a237c54a957f241e502cc289673187229fcabe98492a5250c4bfa94dd16de502c3738d0b19ee23c447a849311d6354c6948c8d0a8251e46129111102a56dcb408fa51e7e59dc617926b282a) (ReplayFast.packedGroup 6 0x57cc4d39729187222d4bf392cb26e623ac41185510df6590c47793e9302e57cc4d39729116a46d484e93f511d221ec77d93e92fb93bee7aa95232b221b642f98e751df54b2e965937311d639a441188ef27d2605caf98e732e5254241c0976f11de0e049f496e523695dbe7aa95071db65dbca068fbaa59723a4611887b0e86444491f924725962c2c91296a130023a2c47591cb11d21d0c739887b196e231c6a988ef27d24dcc4799509236a34a4b88963b19ee5e8ca5a4e8b9eaa5644a9186d91cea17cc74591baa59723ac47487430e4221ecb219729116a1b942fc92cb1f4e3bea9c8d07711d622d443d8721269a4e44b1f88532a361004881545fa06a493a77dcefb23754fd647793e911d6605c9fa95089cd3231c4d388ef27d223ac73988f32a1246d446f8e69163e223ca2f848f2bc64f9c1c09073299a23a489796552586071c80d973306c2419aaf1d1b511be23bc9f496e4a0cf059c8ce545f9cd22c7c37c945f0d0a23bc9f495f32396269c73988b526e6530483388eb0e86578cbf69325282e4c54b1a90770fc61f9c79b506791d20e048da88df11de4fa4b724e69a8be2a049188f6f2a124dfcbf296cb2dea48ec46f93d1152e472c65b88c71aa623bc9f488eb26e639cc45a88f3236a34a4b5c96a12b7639a45cc967f247a419c9f3838120e6533476588e918461d64390942d21fa33dcb1d973f16165e8c9629498a0cf46d447788df27d25b92734ca81246254249bf97e52d965bd4b5c96a12b76517c7b7923b11be472c65b88c71aa623bc9f488eb26e639cc47991b51a52600491e971129ba39a49f3838120e6533476588e90eb258ec67b97a3296939a6b7288deae234dfcb508b992921517e47793e911d6605cbee88dea5b70f2c96d4e739ce623bca2f8835259223b4479971111de39a447591b511ca12a4c0b57a5af4a3202734d45f106a4b2447788ed11e639a447788ed27d2517c41c883720ce23bc4769373236a4fa473988eb28be20e441b918f2a0e4d8498e97dd2f014d869b9918f0df639cc47788ed06fa46d417893e923a64084a2f886d10ce4d84342883525925decb80901aa0cf23a483388ef11da4fa4bee88de9cd35c444725067a6e6154437d95070d0a23bc1be91b505e2474c810920f1e5657ccba29066a31f23bc47693e92fba237aa2fce7328bd5f2647983c92f9139ce47791b511da0bc41be93e92652032c727545fa36a5274a2f52f5a5ea5bac8ea545f91de46d447682f128be23a4739837d11e641948da88ef11da23cc247918e9ce7517c47288c711d223bc8da88ed05e223acc0b933b051a23cc1449830a8bf517c8da88ef118e23cc24788ed05e23feaa2fd45f161650c47b791cb11d659244478f692dea48ec58f9111187232dc4779373236a23b41788c791a1623cca84937f1a522394bf388c71aa639cc67b8e6911be2a5437d93c52d42600491e9247206a613447588e5302e3cbc8da584d984659d4c268c2d2f52515c68c8d1b27021234430911525595d0e4798151091e08c4ba195db1d6e38546df92a32532231c7d1584daf7e4bfa734c8ef11da0df48da82f111d62394c0b839f23a5605e477981726e539ce47688f3118e4f5ac0bc0c71e0e605cbc086e72be5517e47688f3118e4e34a2f88e9118e1b9447791b511da0bc447988e50d0a5bc499d8289051a60c2a2fc8c711da23cc9c6862b10fa17e437288ef26e646d447682f106fa239434296f123a64084a2f84eb0caa39cc734839f2b21517ea2f887d0bf223bc8da88ed05e20df4c26945f11de23b41be9373239646d417886e511ca1a14b7891d3204223ac3158743216a2314461887d1162451c47791b511da0bc41be86e511ca1a14b78839f23a5451e46f86fb0aa250d4ae395f3228e4e7c74d584db09a4142ac8c8df0aa2564274dcfb12e4a3a6cbe0952aa8bf23b446393d711e554268da949d236a23bc46382fb236a23cca84848f28be22d48dc88e10bf223bc82f9329070223a49c8901aaa13517c47288ef2a1246e4479843726e646d417d88e10dca21f42fc862b1cde22d434296f111e646d4994838111d24e447228721265641dcbfc885308024422a2fc8ed236a5274a84d50911ca23bc8da82f123725bcc93c905e9f1b0bc446396f320bf23cc06692e92f923a7aa84c8ef236a46e447086e50d0a5bc4b7951b991c223ac8dc92c911de4fa443e86e50bf218ac7379373236a23cc97483c907960ef44be9509116a5ca49c894ab11d214fc77d838111ca4c740a8906530324594229905f1dae55847c6945f1d1554268da91b911de23cc97488e125924fa44768f1105e20df41de83c9118e18aca84957b27164f7aabdc8ed11c221f42fc984d20a14e2ec1881db051a4e2c47451b991e6231c47793e92bf546ee475882310725c9476a871f0e56214c75e91bb137246e2b00c8e918465802745c8df0a7e151c3538e8b2b21456638f886122b146ee475882323754c7684195f2a2bf23ac47487451f623ea48af533f8ff614fcb1a962f0f76513273ace75267e4c72a46c5f71d3645628e5d26d11dd374e6e9961b0b16472ab1dd11b18ee23a43908c231a1630b4bd48fa12fb64c0cb1d4efb9cb23beaa27ce15289d5f3647992992f923b3aa3dc5010b8a51eac00c8e516da4474c0053198ade4c62782cf0511e9462602d92f6a5b7))) (q (q (ReplayFast.packedGroup 6 0x231c47888f3077a23ccafd88eead9748f4a1697e8a1a34344b654e73a36a52749b991b51ce65424b218f8d261a23ccaf9920f0ad6509447594972d6150969b997290ea25092a84cf8d292e23cc986815126e646d4a8488ef2be6237c96d80c7279223aca8b90ad11d24594183830520d13e367c688e9261a231c9fd54258a821b9c45a91b52ac23b44ae585f321ca5092832d06520025bac7d14f8da61a57cc9b991b511de5fec7c691cb261a4dcc8da95f321065464739932d26e6472caf988ef236a5fec178837d261a456447981512a125bec96488352e295beeb7d8fc12c92546cba1532d91be590c99690770be63cfcb244f8d9f1a23aa986d1b5293a4dcc47791b52be61b9c47286852de24c34a8b920f1ba5545ea4b95172ff54c3647291592be6483c6e9c8e911de0e048da96e511bd4566af986e711de1a14b788e7311e64dcc8da97fb22b246d4bfd82f110f61b9c34296f1118e374c99d828d051260c28acd6f311d557ce8da949d118e4dcc8da8e7311e657cc21b915911d24c34477950925b6590cb1f93412f924a8c2478f0528ea54249b991b511e64c3424788ef2be64d04be492a31e0a39cc96d964322b223a421b80cb25d24bb4b738faf220e3d0487889a71db650a4a0c96351f7e408ab1fc74b2ade41dc2f9963ea8eb4dcc8ac88e91ce623bc8da95092be64c34b79933f26825f24951872110f623cc21b88b528ea4f9c98292f32592441c87892e7220151d68ac88e926e639cc47791b52a1257cc98692db2c865f249a088f32de64cfc99487bb060e3e7494c96e71db651d4a148faf1f7e50647268f0f20454bce98793c2a5b75f249a088f311be4b6c979530da36a527498691b52d6257ca986c8ef2be646d4a4e930d0196393a986c8ef26e645649868e732be623cc9a588e9292e2394390887b27ce0df41b1836123824cfc929930511ca154437d868511d21c8443d88b5236a5bf48f495b9291a4f0c76a8f99106e20e49e790930d463caa9a5d5f311de46d49f482fb265156e61de95b907a24f2a986c8ef11be031caf98963292e39cc9b988e5118e1a148ac88e90e4221ec47991b527d2230c46296f3267e4c349f3838506c24c148e0940126965f94964953f1cfa041487291331de63e4cbf391f2aa7f23bc1c28361292e4564474887b1ce61c849f391c126e657cc46f80c7236a5bcc99f930528025f9496488f3086e4c2402e89630522239446386852a125f9c8f9953f09024cdc8518ef3243a43748a291332dfa036477f91a9231a4d8cb73826b23655f9eaf988ef236a54249a082912d655f9654092311ede239488e8b6d24724564611950926fe5f94b6596f52fce48fc9b991cb236a237c54b94a1285a23bcaf9934105222e6473988e9018e5bcc99f88f3086e4c249e88963292e231c6a9868510f6446c69496a90ee230ec8028e3320ae39f48729638a00b4014a4896b31ed644c4585847120dd401661690052de631dc65b8d0b1f425184721965320ba33da986d1b52dca237a96dc0c725b5456647795f3050e46d49f496b0a04722d443d87212ade408c8ac92e70aee4c32af9c8eb1ce622d44799373239646d447793e9134e231caf9981711ca123c0a892f52c86208c78088e910f61c843a18ec3111e1bf4aea91b72caa4d34a0c872b0aee3d44786875720f622d4b0e96e4a0f741ec73f87e90fb64b9cc198ffe9d8746d4a8488ef302e2394479848f27d2231c76180cd25d24b0cafa4ec391de4fa48e589a7118e605c97a8f011d8623a49b98e732c86239447588f32a1246d496181c72e66605c47288f3118e23bc87e9373236a071ca8482211ce63c04474872110f623ac97a88232c86054424793e92be65ca445a88671e7e4c3c2f986a50d425914a8396512b96457c871912f21ca17448ba81e5234d5cceb2a934d1dae5ccab0ec7eb2c393cfea8d88672c7f1c8443d88b511e658fc79f975e9d8723ac47491b52a1223bc47288f302a23b0c4728231018e23cc0a8951b1c76591c47988e5091e546c71d944f1d6d591e75b81cf279203d4b234ec3acaa5c52780d1b52a1223bcc0b88e511e6231c9f48f01019a4b0c0e38ec29e030e0447288f31f765bac78052f5a36a23bcc0b88e511e6054424793e9118e269c47588df018e4bd447496b9111e59541cf82fb26a2599c952819126cd5ae647592f511d22a04918981726e6472c8da950911de23945cc937f2fca5b2cbfa96f5284259fc611942d0e8621ec46f80c711e6123c65b88c71aa64fa47398d29163e5ae4c2496e506fa58ec67b839f1f22599cae88f03077a412297ad1b511de605c47288df11e6031c1c092f4b02f23bc9f495f3134e39cc9b988eb2e5222d4a8498171cd2590c37d855110464b2cb14901d2a0e44bc7bb974524fa4b8c8d391a311d24acc9f387212a6a5c7a965d37311d639a44118e732c8623bc9f495f32396269cb9488f3236a4b2c0a8917f11d21d0c9c891b511de4b2c9f488f3091e231c0e397a3014a3fe40f39046a7233d54a9185770be64e428bfd2cb26e623ac73488231ce6590c47793e9302e1a14af99729116a54248bf88ef236a4fa49b6517f9eaa15dc36c950720ee17cc8bf86a90d4e4accac9516587920f2c8b252cb950248c47b7950926fe2c7c59396cb2dea48ec9b988eb1cd2208c2a886fb1ce6590c34288ef27d2) (ReplayFast.packedGroup 6 0x5f1c91b94629dbf3d0447353659f524d92b0fd61f1da93d067568f409f83453c37c88e9102a4d5cb948ecb295a5e1446188c50c063f027a0c8eb1e823b7c9a09358aa3359d46118c392aee323447588e922225804616948f2502320468c8d1b2702531464a935b28c654629acc8e911c6223c31a887b26b223ccbb588eea6b34d6447792c92bf623ca76fcead1dbd4f86b4d93e130593b7e9a088e311ba3b7c47594751e8e23cc47788f52bf60f2c1e496ecadff18d44479357269951d675688e5268223cc46e88eb1dbe51d447788f5091e071c7a096c911de238c31a888f11ea123cb7f82fb2d4e4b7c46f850b0dfa208ca9d95ff1fda1fbca7656a791de23d417d8f8b1f0e0f2cb5356079b66396cb034edf9dbe4d04479976b11dd55469c08d20a0af237c54a940b2c213b7e756934111ea3d0447588e3111e18d447782fb196e34a4a3a8c3916b229fcc138b61246249649b8923b11ba5bfc96297ed184a48fc47995fb091a0f2c1e483bd2d4e33dc46f8a9528161bf4a61953b1dfe3b7cb018d0b20ae491caa888e3111e18d446f953b11ea5bfc37e960320ae530c68588ef05f64b14bf68c25196e34a464692e10d5631dcb609035201a5004b2d8b99286d55465b68b772c225544abb96811c1623ac46f88e3111e3d4cb6094110a96506483093209c175004a478b992cd53b7e58e8a7f152a237446f940b1ee24d0447a83bd19ee12349188b5924b2609c9b8923b184a48fc646947518722d8447188e516de600c7e581c725c22ddcb08925d2aee4af463b8f73206a30b472494b1296e3b7c5cc8e0a9dbf32049408c95298a342cacf963f2be640c48068edf1a41504647194112d8240849aa50bf987223acb3f95771eb25cc4aac97c7217d3d06477934111ea23c423882fb1d5a43344795811ae1a6044aa84faf991a320464a94b31d464df4b09927328923b4ab8acb59269248e46508ca326fa325440691172e2a3202996d32d19015c56ad692d2a683231c473560fac1e23a2ba1d74326814eee7cc93baa6832c749a088e29f9323a439088831f9151d6479947511ea23b4b8a8faf11ce23bc178847518f229fc9188b5924b2609c9b8923b163a23747a08379235a239c47694751e823ab471851ad91be2a54a058f71235a5d1ca248ffb11c618d4475888f11de237c2b586fd276e54ec47a82f1196e580c82b97071a163ab447a8d29187223ac5b093d7258a5ed467b9649173248f492e8c2530263df27fdd38d11c93df681a948ea76f23ac46f94c311ea0bc44718f47276e23947be84a91ff538c647788f51c625cba7a0c8f511d6238c447863508ea23a4b2a98349f5f23cca3a976b11dd51d646388e69e0b15ac37e8f04b05b29fc46e982d2d353c162a385c326d55e7ea0590ce9c1730e46128c2d188623947e58b6f11d62d649698e0b2f3e56b2951c8e51f962dbc5ac8a7f11ba56b4ace982da6be4884c168e5921894d06b3496ab2b393f565ac8ea528025a6cba1d7672b3957be37588ef05d20e7c930903723a6525ca0490112bdd45c68b897431faa4f849ff5083a10623ca769cc3911d63b4c86752d191c623ac96888deac7f342c92f50839a16420a6e9d0c524413cfe7f888f2a9071424a415743b08e45c2b4ad4b31d464df4b4a9272a32b604caac8f71232a56ca7e0cecd2df945c65b68b7711ca55648b89812ae2b23b447388f108f6548475688f511de0bc447890cd11e5609e9189826adf731dcb3a50adaa5242b28acc8e10dde41d2b29c8df073e594a996d2d32c015466acf95f3a49e52cca5b8cfd24be343c69195f2a84b34a4a125083a4be41328e5d7f12d2e596ab47d7f12d1d3b9e37b8ee6afd330e4abb88eb22225a0447988f11fe233e468597e9291d3d367a6957ca06340c491793fb9a524352870cd2121c1434e478883721a5554e870922eb07b5a6cc1e980aa04f4b1c8139552a0d32c7c7b851659a3a529667b9376a63f23a43a1931ea45f48bc9e44e09ada60484a3f4e1d870250341b8510791e6054424791071c3a3822a47d529185a52c462194b72d7a496c940948ea4834904a5295bea15b5a04c1594a5a2225292907d2632966483aa8bc35706b623fa907ce7b241d3d367a69698abe7498caf953c9a45a3bb296dcc952e6a5a32868cf651e9a4342b2dd24d269252dcb2d5425a4c6483e69095f3abe63bb2a47d263298a523c77655f3a1aa48b2986cf352001523ea47922ca8ef497ca3b8ff11a113e3667e8f8ca4bb30e447592472b0650b27e9cca91fa549ee93d8d1ea8ef51dc92e4f8da8ee344aa84cc9b195d494664c9250a47332646574f6f9ede48e291ad235247148ee7b7923aa4c7354c931522f9aa648ba916cd53245947ae9f393e923a557be1bc95eeac9f24c4b27533fa67e23b2717ce2f11c53aa62e385c91d5217142e197ab23d54ae695c88f0a183430447753198d1a4c6289bcda1226d5f16be288ee9bbb377447454cba99623a2984c4a52611433686688f4a883510446f539ba73623b297bd2f711c537d61808df4a90715c4a414f2d9e5a238a723ce4711b9481690288dea7bb4f744794e0f9c1e239a9ffcf6b27fd3bbe20e8eeeaa034fa4a804f5b9eb639227b5d57d1ed5428617390a0a0eb41d44704e739ce6231c47a547b8df615aca3d4e31851a38c2914d229150139ce73988ef27d2)) (q (ReplayFast.packedGroup 6 0x5cac4725481a9021e84a445775a4ea5dd28e8d0452e354726822924eb0274d6447488dd11ce23bc479981310f6123c8e488ed0e4220548e888eb0e863bd43c987910f2a4e5446e88e9239223b440a93590e42604c47988ef29be472447491d111d623749ac88e711de23cc3a188c705f651ca9cac2fb272a4b7c9628ea11d1214f4b0488a321264fccbb5880911be5aa42b58f15111a49128e8c8dd11d24724476881526b21c8463b88f33026123c43d88ef14fe48c45ac972124b24744611955d11ba23a48e488ed102a4d64390981311e623bca6f88f33026239c47788c711d24f5490282fb2d85481647388f311de23749ac91c9118e0beca39555d85f60e6c13a939525be4b14aae93cd23ee55a467b930f11be2a54902940b2b7648fcb0497071c664d0c61d9247206a32dc5cc967f2a223e2cbb592991a5254ec685948f11c62c74c079170ac13582447654dfa59250fca6f90f12b195b0e8878fa301a2034c94c53d591de0bec46e88e711be15ac9ea86fd27f223a4b61874b239223b44799813091e4d6446391f5102a1c8443d92df1ba64c3cb43960b1daa3e647c48ffd21263a442c895caa7ab472446e88df11c623b4c0988e911e6054421b88e70ad6123c9ac88ef118e47d440a872110f60bec96f8dd3261e5a1c9ea8e550dae47329ead3d52acd5b0e47391c911ba23cc9ac88ef118e0beca3951c991e623bc47388c725fd604e474935910f623cc47788e7184629fc9188b592e42496446e88e516da604c4768c77102a472446e88e9302623b440a93590e4221ec47988ef11ce231cb6188df0ad638acc0988dd26b223bc47388f3118e5b0c17d93ba9c570bec2468fbd07364b1413a91311bd24f3419b907f08da5a1c9878e2b260a586cba88ebd1e2a3b542c893d8a39323ac61c91110e863f249c78b0b2f5a55f491f8b61248e2ddc81a970d11d6472417d88e911da20543a1887b271e31dc5cc9559118e5dac7de8d2919ee342c65b9518a39323b4474887b0e4246643a18815229e5ca476897252cde47246e983090f6e60da715d49723ae37647158f39242e3d3c05653bb91da23948a7943f11be154437d856b11d22054390887b2d0a44c4a39907f0e921d2cab78dd32d0e5b8c9878e8f1caa3e649dd8ed52192424c7fe87e30b064542b61c8dd26b2239c47788f33026231c47488ed102a1c8443d96c32a3a0becbb592c52c915b0e46e935923a2239c47788f311ca604c46396c32a4a574cb6056c391ce23bc47988c72d86239c47288dd26b223bc4799813118e23b48a7943f2f7223749ac981311ce23bc47988c711ca23a43a58749295a23b48a7943f11c655bc30197250df250dc31a88150e4221ec46188c510d239e48f38e6b1d5643cc17d88e911da2054b429131221e41fc9308dd32126477c2c8902aaf730beca3956c3ad860becb918f8707965ee2ae9d2c311da23a443d914f287e574cb0d9473242a0c1c7ce93632dce4672ae9c8ed229e44f402e83a311d2205439094972ade574cac3972502ce46748e49215237d51ce47488ed0e4221ecb42913120fe4c3ca399686a37f4f8c8df581391e623bc47388c725fd5b06a9d96c09ba723b43fd8dd2adaf5b5cb375717984630b462188e916b229fcb8b88dca32b2a5c46f8b5914fe23748ca98132ce25562a47d48f2e6a31dc4768c8d291e4a1c8e5547391d223b440a872110f64c148e08f991d7a51cc849543f91d2205441b88391da255bca1f4e559caa39acaff520591ba237ca058a9514fe2d848689204ac672c2c7b58b5922e25e3a8e8d49d11ba4744783935911d22384b1988ed2012400ab19c8f32c6611d41769130a3a323ccb1988e126b2237447386eb23a223bc97f88eca3a3237447488e109da220c7da881523a258c446e88e9102a1c84470888309da4744bc485370be25be2a0cd0452cb53b8ea078ee29ba714f4849520fa98a493c77e925b241d58ce46388e69b6336a46d857d196b22c245b6922111ca2384be897129b6323946d892bd128a58ca772c56b2f6160f6ace983d1dca374aa08ca7f152a603cc0551fd91ba15ac37591fcb07b2d644728b6f1f9660f26e9cb0914fe2374c118dd2b07b60f4ace4e0b8ad6382ab15c5c52c55382e37d9602ace359c47b84db5a4622d6492c8b092afa4dc45b088e12dba5c349c194a927fd59c6be396709b5736a46d58db4a86f239476894ad0c065bf2b60d2c32d863b3aa9dc8eb086e016c1498f28b05b2d64584957d16c223849ff8f5f30595a9e646948f2cb66054aac582daab2503c5ac98132ab23b8ebb39382acd32a5461d88eb2cd23b8a7dac8e90e923ed284fcc3b2cd64e1484f53e9992a5fc4b46507591ba23a47d988e120ea190ca4e82f12dee47ac73b91d8adbb2d64b6e9810a6b34d649f488eeae43496491d5717ae2e5af4b90982d2e255c866118c2d18865c82a3ac3a3227a40da937d5ab038e51aa95ad1312bba4ebab90d7212d7a4ad490d4ee396b229fc46e9637219e396c771923724dd60b67718e5b21893fce7f988f4a19f2d64b1b8db32fe254c4ad990cea7e35cc49f88db32fe256ccaac505794fe415c46e579f94fe237446f8a952f3d433ea5490ceb01f29fcc0788dca6b323c4477952111ea11c417d90cd11e56056822934111d9584e5ac937d2c264d04c0a53efad0260ac88f93eea683) (q (ReplayFast.packedGroup 6 0x54ecba19274a4d323a446e88e11f6649a2ba1d7432ec14fbea88976b11dd5caeb20949d11e659044779813039a072ca88972b11d64d8c80a972b11d6237447395050c6a604cad59641038e239437c951111de0bc44a881cb039a4d8c95a86e3268a2314461935911d2237c2a8979327de22dc9e589012532222ca9d839b2e0a1f7c3f887f326de36f480c930120d63aa49f19198a7df5cac4758a7f24622d64b908c2317323db492c88dd11ce541431a98132b5659040e388e50df2544447782f112a2072c0e69363256a1bac585957d26e25ed4a1697bf185a5fcc9f78b6d16c22ddcabf88e1152a4f8484f95bf11be4d14a708d29196e4d64474926f1d32180c7aa865f0cae197458e8b332cd2320c9d38c79229e50fc8524f5591be23a443d93071eaa3ad42c2956f0fca4be28ccc71b23b95386a88976b11dd3ad698395ff0b1a161c75a572baa0a5904473951111de18d4474888f2caa57eaa82c8f311c6604cb20950511de239c0e689512a764a64c1a5505a6b25414c099641038e239447788e711ba5caca4e88dd302656ac9ac88e72c82071ca8294fb11d2342c3a1911110f634a453f923116b25c846118b991eda238c58f8f4d24b24dc4bda942d16da23940e681cb196e23bc1789581187255dcb4088c729c24664a7088dd302656ac9ac88e72c82071ca8294fb11d21d0c43d88e311ca073427686eb0c565024a6588e93026590446e95ab26b2239c0e388ef05e253ec9d2881b1bba3c1c1cf91d2a997532c97d9129218a15bc2b89011269a41dc7e897251fae546c44688c30db65b449cc8eff1d9a06a42a48f9328ba3854b7350c591ce230c6ee519991c22c2cbdf937f244a5804b4d924123324e948ca5199a71e56747cd8c8323a24e9c63c914f22361c84b948ecb287e466476887910f265924b9290c5111a230cb078ecd0a923d8483685db152e5f5c93b920ea6bf10dc47493a904e24bac9af572b91d21d0c43d88ed2e5620548a787212e523b2c98196491dea466476887950f2622343b5876f2e4a3ec44618dd30a923ba4b5b85db1ec14e9e8e894c51a1649d4bba8e7b208a4f5c67b95f2a32b23bcafd839f2f1a474a6eec8e328124dfc474911114fe48c45ac972118462e647b68b1f1e9a604cb20925926e25ed4a1688dd2b564d6447381c703960734a829581187255dcb408fc918f259d48e4887b0e8613b46ee86eb12a2239447782f1118e342c6948b6d16c22ddc65b95cb2f62231437991952fae580464091d1298a3bf492d92631dda48b486a8d212b3e433467b5409b02659040e3935911ce23bc474887b11ba5d6c3a18fb3281256ac17894fb274e3c1c1cf91d2a74f2374c0995ab26b2239cb2081c70396073431586eb29c223bc46394fb2bf60e7cbc69074a9c323749ac88e7302659040e388c72b56072ca7d901591de57ec1e496d8a9f7237c2b594faab0323bc17888e90e864d8c21b93452b0253ee474887b11ca237ca7d86fb0aa2208c70797b1117622dc91386ed0b0e3fac80a5505aa0a23caa04c8dd274a23a427686eb28124044a70550591de239c463976aab030e8ca3a9581275209c4a8293a6a9f723a43a1887b11ca237c70586fb0aa2208cbd88e991fd659bab20c8e7118e23d2b9fc8c711e9604ec0988f5118e239a8bec8c711e9473646388f49f6723842f88fb2a95f231c47a508f91ba237c2b58e0b211e52bca00962b239a20844149244a6bf5414ba84fd5ae0e39447ea55c790b6571a8aec8eb1a324b1c1ef839b22b946c671091b0adef3c1cb7b5761963a238c61188e9187659a4b1b976126be45f2b03d2312afa5bd47b595bb2cfe4a1cb9896072e7d54de5b78a7f152a3daca9b562bac56237a936c8f304ea10dc8c9581391de604c47988e7293a231cb915813b0260ef44795813b026239c93688e911de527417d88f1258a23c42fb949d118e590447692ff11e549b6477926d29f53f3646e86e711d247344708e4b1f9a4762a7dc8e729f64bf417888c7293a4b82ab1c39b09260bc413a83cb2ac655a49b191d6a5fb53ec47388c7293a56a446e88e911da2054c09854129f6239c4d388c70dce5274478887b2ff64bf445a87212c5e4dcc83897d31f16238c96497ed2c8244ec47585f30ad6398c1cd88df27862034a34503991d2237447084ed0dce2054a3390391f6953ee47394fb118e527447983bd2e4553ee479981311ca239c4d3949d29f6231c97f54fb91e2237437388e911da5fec97e8541102a22d4390937320e258bcbe988e32d1253ec2b795b1106e5bfca2c95af11d620349e688f2a27723c446e86e711da150440a9687227658bc7d28fb8a5e739c4979562d91d223c443d88b511d2205439094cd26065904b43975109c63af4b165285a50a4d5c9098fe126225e12b74c8dd0dce23a446f96e90ad65e2cbcd549b91ca152435e949aaf1723743c88fa920d65e2a78bcc8d208a3c5ab16c721116a17cc2fb962d1da93ed647488e109da392c43f8fb51da1607653f982711ba6074b508aad155652a42ef91169cdb23a439088b511ba20542a0887b1cda50fc828930f0be63e64ab787d7299a138c7c4553796ee54da736c8e911ba13a473693c09f9b55bc29a8fcca9bf533c86253959e7e33dac09d49d30253bd6474951daa3a5922b95c8e911da205439092c9287e23cc8a785370f72) (ReplayFast.packedGroup 6 0x237c471805d11ce23bc37398132b56572c872904322aa37ec87d88f2a0872374c09912911ce59f482188e50dce56acae590e52fc6237c46388f311de238c02e84371d6e37e41de95ed091a5b64bc390cca08759f4c09904311ba23a4473915911de44a447897fb1b4a519cbf1914f11be41dc73683a32dee58b2821c1c711c959f6b3e88e6a2b3456482191592252239c9b988e311ba604cad58635252e237c4778f8511ba604c89488e722b223bc17d937311c618d437388e52d12577414982912d653e160e881cf1f0a5cea8acd67d11cd36966d28ead11cd369647698131b4a45648da81d1039e53e4477893501a644f417893632c32475c479929927520c64aef51b5a2b2369447391b50c6a237489486e711da604cad588e50df223bc93083a3206e0a4c14896b2a2b3239c46388f49b4b239c8da863511ba44a437398132b564ec446f51b591ce23b4894981311d2237447791b505e2369475d88f122b207440e79363268a49e4b6f8da128ea237ca258fcca2b323746d288e92252239c470862b22b221fc276975b1c96238c9b988ef11da46d417886e7302656ac472945111be0e8c83a8f070ade5f7c88793231cee533c7638ed50a76230c46286db239e4c542ed85dd1fe941d646e912911d2239c6d28ebb302646d447688e111de2394a2888df074618ac47886e72b56572c872907511e64eb489e8dfb2f29514689497e311b93696c0991b5038e23cc6d288f1302646d447688dd11ce44a447793ad11ca5144bf18dad2b424d1414996b29b5b23c49d688e300ba0bc48728dad1bf6429a6d2c8e32252237447297e311ce4dcc477945111da46d4c098da521ca56849a2829305225aca6d2c8e3086e017447795ab1d6e37e48aa94751b4a5604a92545191ba44a48da981311be5f8c0e388e4a36b46d44734dad91c6237c02e90e521f636b4a2854df94fe23749128f7129be2c2ab20cc8d208a4d22a52ce7b24be529486a5129a25223ca917ca7f11ba237c54a940b2441435686a8ead245d6116c22937f305944a647388ef302644a44759641118e23d40e581cd26c6527480a5641ac82541489488eb04ea23bc1cd88e7302656ac46e88df0ad65c8447a8951038e072c0e682fb091a37a44729363279a0cdcbd88f390dd602bc86b949d306a4334b8291d707925e9c18a94d11c6d5c8646388e6ac8344a447588ef30265904b9088c711cd5c8647a81cb039a4d8ca4e9014ac835414476904518f244a461d96411a5229fc9188b592e42308c5cc8f6d11ce32dc6469259302656ac46e88df152a502c2b5909f118e239a84fc8f5038e23945b697b10dd643d458597bf26e25ed49ff9221185a4a1ca169577213e60ac9289349298a3bf4a4e90c6a25323a49ac964110f634a453f923116b25c846118b991eda239c65b88ef2a0a323492c981311ba44443a18d0b225220547e49269260a2c2cabe8b6126e259fca16957f1e8223a4390881510f63bd496488351d5a57ea7a0cc391e8255dc9bf94a72d025e8c8be938f29fe25440e397bf163e2db46169601244a2ddcb4d924125025674a628f9b19064d7464a8e7b118e3ab48668cf72d4e3e5caf9557f94fe48c45ac972118462e647b6925911ba4d648948fc9161655f49b8967f285a239cb20926911d220546858743222221ec6948cb711de5414646981311be2a54abf940b2c6630b4bf9982b29625cac61c8f412c024dfc94094c51dfa423c46388e6a11f23d40e382fb11ca2db4a7f938f211e2c7cbcf925b24464d7473d8ead209952966908d231e7f3cfca52572b91d21c8440a887b1dea4b2441a8ead2bf544a647393592c8223a43a1911110f634a453f923116b25c846118b991eda32dc4779505191a4964c0988dd11da31e4174904529fe238c58f91291e9a30e45b09371248e59fc81a9675249a4d24a628efd2e56529cbc788c711cd5e3e47a81c7039607345b68b771d5a23bc47682e9196e431c8ca9601274a4e3caac5195a32a576ab95d50511da411464688e926b2239cb2088ef05d253fc8948c79173229fc9188b5924b2238c58f8f4d26e259fcb3a934922225c846118f6d1872491c81a924d196e531477e8d0b1a52604cad588dd11be2a54a05856b2e565ec437588e116165e3c9bf971724363dd47cd8e7b2b323ab4841572bb0262394b9581c711e953fe463863511ea3ab496297eca25323b4a82912929fe2394477839b05d2556c474874326b221ec473981311ba238c02e84371f664f4c46388e6a7a723d40e581cd27a64d8c9af913d2dce412c8914fb390f623bcad588e12eb63ecc27688c70c563ab447a95fb2bde072c1e49086a253541413a88ed11d21d0c9ac887b11ce23bcc0995ab11ba237c2b5912911ce604c0e394aea253239437d97b122523bcc86f848d239944a6814858d0b0e44a43b9876d1fc55906477976b118e239ab95c8c711cd56666469598aa0b23cc46e95052e5623b4c099641038e239c47293591f8223bc0e581cd11d64d8ca88949d202a4fbc69488dd2a0a5cac47698132c82071c47388e526b23f0447588c5118656ac37c95110c6a446c63b88ef293a2db40e68a7f24622d64b908c2317323db465b925911be2a54a05856b0aa24ec470790f530125e4c6858b6126e25ed44708b0b2f7e5f5c5bb942d250e488481a909f190257ecb8d9299241e))))) (q (q (q (ReplayFast.packedGroup 6 0x48c4bae8a9511ba237ca0590d12dea2c7c7b8949f2b76238c6948c3911d6342c82188e717326114b3f97832a525374856907d2b56071c7728b6d0dd62384585937f2e2630bc9699281248253149288efd294a431c7d7935d18ee50aca0c4faf987229fc918975d152a237446f940b21a25bd458f8f71293e56ec5cc967f308a54a44738b5911c6342c82188e116164dfcb898c2f25a64a047d794c5294941f653f92312eba2a5446e88df28164344b7a8b1f1ee2527cadd8b992cfe2d64bc1984529ba42b461c952911d6239c705943311e6123447782fb2956406c1de8cf7191a4d6465b88e31a52342c8218ff720fa23b463b907f1c924944a5b903111ba5d7446f88e71c1633dc6948d0b240e21f48fe90d3280217d4806965aa0632384585937f2e2630bc96992811902531464a94a52b3e52cc92f937d2e1240c2a55d49d28654f7e89893df08de52aabaec8f328665d7482195f907920f2cb7655f991e65d74af3d5212bf623babaed49d286554b6479952d2eb9587eb0f88eca167123417d976b215d481e375856b240e52b4bd856ef877a5bbc80d825321660f94af3505391ba23b42a090531c8e57e2a19c8f5118e239ac1eca7f161248945b78b59307950ae68c8d1b1d4a4e04430840f285650ca9a0cf5b250e30ecbf68c24a6cb1d0c9b257579a32346c9c088612ead61165ac88e314fe48c458f8f4d16c22a54c079844a1535ca485454bb91c21bbca5d52d584ea0e6c3ba92d4a1a34344c13576d84ea0e6cbb64faf991a32047d78c95268252ca856c8eb187242b2a5dc62d29755986b3082c8a087410cc0981c711ea231c473504391d2410c46e91292cfa5fec47888e72e7e604c47983bd03be60d2b3ec8e71d5a5cfc46e9813225259f447588e72086239447482ed2b1e50fca608743264a498431a88e90dce5bfc2b797bca4c323c42378cb70dce1be431a95ab11de3d1c930888f118e34a488e8a7f24622db47b78c2311e60ef49e5949b22723b5482c94cf16165efcabe96f530763994b65543fa25223a447388dd287e3aecb1694fb11e158b646388e6a87f50fcb1693d711e558b646388e69f0323ac3a1879511123e02a1fc8e326fe23a4b3e88eb2222308c89488e5223a29fc9188b6d1ede2c7c7a696f5307648fcc09973f1cca50b461c95772d02563c3a18d292086237447386e72b5623c467b887b11e6342c463943f18f259d48e4962d07925ba435d93810bee32dca5b925b21aa3484acf94c523a23204b0097bf21ce5acc276862b301e059c02b865503523a5cbea900eadd323a447888e72b1e59f447588e32c5a4b24b24951b11e65cfc1e49813089a113c6ff912911ca23748218743287e231c43d88ef05da5ba49848fa91dc25bf40ec81cd2d664394b7380572196448c8078f1f068a0f847e19194adfb2374c0991292cfa23ac473904311ca5cfcac788f111d221ec3a196e911c658b496496492a3623cc1e4844d089e50fc17695ab1dc21af40ee81cd2d665bf4b7380571dfe466c949929d23613ea6474887b0e863ea4b379751274a4bac0ee91e2ac5b239c46388f32bf623baa1fc8f1229e50fcb16558facfa23ac47487432e7e563c87495212f9943a6b9f88f3078a239c47288dd11d259f447590432b1e43a437c912905da604cad588f1250a596447286f9298223a4ac7887b1f825b5cad056598d7a1524b2c558f894e23ba874d0e911e64f5cac754fba7ae23caac7c8e92252237447388f11d765cfcb3e88eb11e6237489488e721d2604c821958f11e65cfc46e912911ce604cb3e904321d253eaac7c8ef11d20bb4783856b11be563c2b8856f11c61b9c4788e830e8641dcb1688e308624c241e292dd20363bbc9d9848120b55b5e477856b11be23a41768fa92cde5b5cba893a525d61c548088edb251211d46eb54fb91c623ac47486e711e23a0c3a182ed11ca56ac47795a110de58b4a7d90e51ddf238c21890cb26120f140ef81db03b207740e581cd25ba406c77793b30902106ca6a950d22465d64ba6984306e660a2b9fd73f11cd410e89488e7208640e46fd9155118e239a81cd03911d937ee47388c711e9410ec099043038e23bcb3e98132086239c6fd88eb22524dcc4728f2d2f7e580446e88e9184629fc91898272f8e399488896f52476443491f942d187255dcb4094b1185a4a0494788f1118e527447983bd2bf54a3e472928f11da31e46408f171dfa4e044798d0b24b6239494788ed05da4e04ad5937311c61be49859701293a323465b8f751cf63484450901f22ca554a6fdc8ef3026410c0e3904311ba23a4894967d11d6239c6fd88c711da205453f923126e6609cb7a923b11c64d5c58e91111872308c472983b293a1be491f97b5248e2e64a6f976b11e5537e69487432fc618d444795a1152e32dc2b794df269a6074a4897e89bf7410ca90915591de23a4b3e88eb2252239c9b988f311c652749eb88f105da5daca7f504391ce231c47a57cda7ae23ca6d2d37d2965580e46f87030a8a580c803924aacfb59f46d291292072239a8c4c8e311e64624be6567dacfa5274b3e9043038e604a821c8ef2cfa604c821829305225aca821c8dd11ce23bcb3e91290dce410c472863530265f8c46f95ab0df24984b825043acfa604c477904305220a4cb595043a0863c1cb82967ca08744a446e88e52fc6) (ReplayFast.packedGroup 6 0x52ac47988e3086e239c925c8f3295609d4a19848d1c065d7446f904311ba1bec2b589a70dd623bcae593af050e0bec1cd95fb0d2a1a5cb8283372f4e418477990af0f021e0c7f15109a4be509279fd7f32e624d24a628efd2d265a3464a94b31e7d5a86bae8b1f301e29fc46e88df28162a5486892312dea238c9bf96a1247652ac82188ed221223bc14394331c062e64b3f923d05f60e6c8eb93e7249623cc13a848d196e446c2a8843718ee447c68595fb11ce4b141de83c90df6453c4d388c5118633dcbc997e3308a5374b15953b2f96521c7e296b3220a5a8c1539081260e53c43ec87e50b8a3c9c7ff97972c161c5cb9297ab1da23d44895886521b2425c2fa8b0aa25730ecbf9973128be52dcb49968d22565c6c93a94c524b6409cacf926321c24f22b15c8df0aa21becbc9914f11de5ca441190292c565e042e391492dc21dfc3b995232d525c94a0f95e51f321c7c42d91dca21344244774f3f9cf6497c9318f3f1dd9442647994ab04ea50cc24688e3086e380c821828705f60e6c88483370792376494c96e700b64cbcb305735ad1a58fab55cf5f27fe6044b55970ca1b3238c58f90d89e7f48b4c018f3f27f543669bf9712a93f2d64a4f982c9c075274a19515da45a600c68c83db22b944264798437073609d424691091c065e8621b8287279a47dcbd054ab91de23cca1994ab078a129cafd54ab91ba5d7446f97e311e650cc46e975d2956237c38190d908ea0bb4b9a88e728662374bae94ab21b20bb4479848d11be1c0c2b59243293a1bac9559040a4874d6446e975d11d652ac7a3943321b20bb4a7f8c2518722d6476f937f14fe237ca058a9516164ffc91890d12dea4dc47af98112aee48ec91f9243208618d44778379196e382c2b588f3258641142468c8d0e06342c5cc949f118a5274af388c3271a4e1480f92ab25fe4aa41e493bf16da5c0c67b96212d665034b73969b296e01148eb925b200e498c7798eed2efa48b494a98032b3a57c4acf573591c2188c473856b0dd64ebc7f49130abe357c4b2094c4a1b323bc46e975d11e652ac86c88dd2eba23aca5588df111e1c0c47988e70c6a15acb9a86eb1fd24ebc859874f240d5cd658588eb295650cc17d935929fe30944759359295632dc46e975d1c1629fc91888df28162a5486896f524762d649b88edf26fe4ffc7af98112d0631dc4768f47191a30e4a198d0b11e62e64a4f949d2bce4a1c9c283bd206a33dca5b963f2d1a5fc4b9a94012d2e486a86cc8e711c2188c47588df111e1c0c2b586eb1fd24ebc859874f240d486e92d93491b4b498ca628eed2b3e600c916563f992a5424a62959f2c7e498c776922d30064fecb838da526ed3d5e7ab921b185e43627a6d2311e9a609ac2cd7fd2fd661629fdcd2327f5600e69093faa4a333fc68757f3985e5fca812cd292049498e6949262a45734a49155681ad024942af5d5eb24a140d681a9250a49b5a049265703abd64932927d681249d56eeaf5924e9ed73dacadd56a1ad4256eaaf8d5f12e0545c6af88c82ad7b5af464150b3a16623d2a4fd49f22e1593e1c2964ea28323bc1c09140ac6758cc4705411a822415ac05d80b2c215726ae490429c17382c46f519fa33e23a289bcd9f226d4c2621a93089beb36846fa549fa1a2527ac1ec8ef11ce52ac47288f321fa33dcc1e8c8d14fe5d7454a88dd11be502c8688b1f1ee2527ca5592312dea56ecc01923b2d0623947e58b6f16ee238c5ac94111ee642b463b8e4924a223b461c95292866071c4798151091e4af49ac8d2926fe23bc87e88e719ee487c5859551173256b290fc8f321fa33dc9bf8fcb14fe5d7454a88dd11be502c8688f71293e2ddca088f731872342c821921f185e4b4c940925726fe3f2c473955f17323b4aaafcc8d18ee320464a88ed2abe49cca52959f1fa6497c6508ca321aa2034b84583d91c23f2c53f975d152a237446f940b21a22c7c7b8949f16de2ddc4718b5928223dcc91896f52b76600c63b8e4911da30e4a94923b2d0642b49ac9551173260f2aa8d75d11be47f464692511a5230e46859043185e4b4c9408c8124ae325465b94c5294a567ca59925f201a554486a54ab91ce231cbae88dd11be5f8c46e975d11be502ca558b99308952aebae94ab2dba29fc9188a9511ba237ca0590d12dea2c7c7b8949f2b7653dcbda90aca9ef50cca7b847511de0bc4bae88df29561544475882326b22d6465b8a7f24622a5446e940b21a25bd458f8f71293e56ec4718d291872342c479904328f65274a19547ba5fe56ac0e397b511ce2e645b6952928f615ac70586fb118a3b94a0894012f261bac37688e116164dfcade92d32482472488a8b59187223ac76997c7246e522486788892679445664191d1298a3bf492d90d51a42567c8668cf6a67b4cf461256dd96b229fc9188a9511ba237ca0590d12dea2c7c7b8949f2b76238c475923b2ec65a0c5cd947b1c165b72a7bc8dd28665d7446f88eb11de52ac47693592e5252742a8882311e6239ca3d856b0df65e048a788c529ee5e4c28390771da2171ca56972511863b9488a8f991fd6405c38f9055091a0becafd90930fda0ef445792df2192507c7548e8f22d95a0e91e925caec759fcbc1925cadbb5b74bb1937f2d0636d2a55d43311e6123447782fb2956406c1de8cf7191a4d645ac8cb714fe)) (q (ReplayFast.packedGroup 6 0x2dbc58f980f30aa52ec9bf984729ba504465b88ef1bce2c2c93597f3209e5484472943311e65044477848f2d91413e4768c7711ca23cc87e8cf7209d379e6f394332a4223cc4718f631de623940a8848f22ea5044c2288e711de5d7446f91f911b9379e47994332a42239424788e302a2379c8ba94bb11d610dc97b805b00aa441c7c79298a977504447388dd308a1b9cbae88df0ad623bca1988f311c252ec315971921ca572c7f4868b0d1a558483b96db104642a498088ed05e24f7ab6dd75d11be23742b588e10c561b9c4778fe90bf221f4a9088e511d65b6c47688b52b52434ab8cc8e12822611447388ef11e6548447288e302a250cc247975d11be23748ba8f631de65c64a4e91f8ae33238ca9088e5208623ac477828711e610dca19848f2e315b6ea19975d11be23742b588e10c561b9c4778fe920860e6cb6d51f98c56079c97f91f911da4b2498c94b92151504646388e6b08b50cca4e88e32a42239446e94332eba237c65b940b1732611453f8a9521a248c4bfa96f5284259fca6e8b6f163e2d64a088fcb2b3a5fcc91588ed18ee49ec8fe88f311de43f467b904f046643949bf911b091e054487681c711ce15ac68590431de2208c7ac960d2602517ca0094b724b6498c776922d3006567ca62971b05f64b1495e92df2aae5a34c178f57184a2c2c9b49364a09f23cc47192c3223623940e38151091e342c8ba8de7209e083ca98906d2e625c1ca2f94b724b6498c6d288e311ca23ccb8d968d21565a4c8c48c389b4b5314acf9803245a527477651fd918e239a93dd433293a49ec473922b11da5d7446f88e123fa2c2488d8c7714fe48c446e940b152a4344b7a952128422e64b3f984516de2c7c5ac941111ca3f2cace97f32fea5374471943311e6123c0a890ed038e15ac65b8d0b20863fcc67b8da521ca08cc77888231eb24c04a2f9401296e496c9318eed245a600cacf94c52e364af49c1955729553696a9088e511e649ec7f98cf71612238491588ed223631dc53f923111ba5d7446f940b152a4344b7a9421173259fcc228b6f163e2d64a088fcb2b3a5fccbfa94dd2866071c65b88e302a2123c68591751bce413c107953120da5cc4b83938328be3d5c6d24ef191de23ac21b828705f6598c1cd82751de2566a93dc8c711cd48aea19949d2455409682295baa45750cc479952111ce23940e3922a9be737cc19a90f6a45723bc46392fea4a3497c9285855a1a26152928d25127f648ac77690251a3a4e5493d531b91d64184475888f11be142c98d91b6aa43548470154ab9eae5a32701ce0311de5dac4794e039c06410ca5594fd26b2380cb50953329555a86477943305f62374bae88df2d421c0c79093f91f1223b482194ab11de0a1c70188f329ca602446e975d2d423c84a558e0311de410c1439433203223cac04c87d11da188c47398090dd656ac95a968520fe53b49c98ed50bea434c32a84e129595396821828729ca0e6cb054f899c0652aca9988ef28660bec46e975d11be5f8c53f923111ba5d7446f940b152a4344b7a8b0b1ed648ecb5088e116b252ac70187031e4223b44779043050e4fe47c48e592d5648f47a3963d28663d7c61d911b18ee23cc4738b992c663d6ca2f9793220a3ca2bc9d6a10c6a32dc46e975d11be1c0c79093f90aa25e4c7a38c3b208652ac47688ef050e446c63b8e03223e23cc78993a1260e4ef4a7891d7104e50049f39423229e4ebc2c287d920a93ca6143839b1e52475c7e382a12e1d39664768e571cb20e6cb0f960b9e6a475a8a7c8ed229e41dcb42913120fe582cb928ed128da1c5c3fc941f261d508ebae88df2866342c479904311ba3b5ca1196ef184a33dc9c28da5a96e5a3492d971b1b493e2646e88f328665d74a558e032d423c8482188ef050e406647687b51376237c47785510e0612341cd87e50fda475c80c93a127ce14144738f89295a180cb9297b128d641ac80b92df2cc93c86bae88df2d421c0c4768e03295650cc479904311ba123413a95331e4221f4477828705f60e6cafd9705258a475c1de83cb079237849f38ecf29ca239cc048ed723fa492cad594ad2a36420438b8eaf29163ffa8fbd54d1e7d54cea1990431e0e23bc14397049e4323bcbae88df11ba5f8ca1982fb1c064b147908b1d20862384a9988f32bf62d6424694ab04ea0e6c19b8ef323ee4f341438a7f24622374bae88df28162a5486896f516163dac7af8c8d2d4231dc476911f1a16239c5cc86352cfe527cbc194dd268240d46ec863511be1c0c7f6850b111e580c814876d10521dd4410877b29e257dc439871f100e477442d941e9bb330ec65b970523ae3764bd39299086636f46e095151f8e588ca24947d2e253c8670188f32bf650cca5596a120863c84b5088f3286623844738635295610dc70195fb0792123413a82fb07360cdc7799043050e5d7446e8fed111e37643ba88732dce4a64214805b008a47eca4982c89e4310dc1cd82fb050e09d479097cb2f4e3f140c396232a715a86b509358a90f55dcb98934924ae496c9318eed245a600cacf8cb729895c4eb898f3ead43239c47688dd2d42238470194332eba237ca4388ef05f64b14a55839b20860a1c2a8887d11c623cc37d856b134e231437591fd256a475cb15907f27ce5f2c88296a3260e1f643f297972026582aa43d6a111c2) (q (ReplayFast.packedGroup 6 0x42bca1688e1161654dc8b7960718ee0de498d844b2ac623ba98dd31b204243dc8eb978d014631e418b9180aedb23ac143839b279a5db4a7e970523ae3b5c6de88ed27ce55847e385411f4a1c5c16894072125581eaa69607296e4d24a62959f24be498c776922d30064fec752937724d652cc8fad82f30b6325289ad4c52b3e497c9318eed245a600c9fd92c72d1e4dda6e7d35911ba6114bae8dcf11bd4d6646e94332a422394c22975d11be071c7f98c8d11e6123c53f923128162a5486896f528422dbc91d8d0b20862d649ac8fcb264e5c3491e91352c2e47d47fb8cf711da31dcb1e850b111e23bc17d9723258a595c612942d11ce2e6437e856b2ab232dc9a09035296e3b7c9ac984511ba50cca9088e52eba237c0e391352c2e58f44478ff311e623bc4738cb7091e47d467b8ff718ee323453f923128162a5486896f5284248ec5b78b59264e3f2cb86923d05f6595c612942d258a2e64aac9341206a52dc2b586fd0a16342c821911f04ea0e6c96a833721663bcc58590291ebe170c951982f2e693b7e61c8edf270a36c4bd28e571ca2170c740900d2052408477994851fba3464bf89486af4b5e94b1f563d9fe623cca19952111ca123c7fb8c7711da47d467b8a7f24622374bae88df28162a5486896f5284248ec5b78b59264e3f2cb86923d26b23234c228d0b208623ac61d963d223e2e64aac8f5b206a23bc17d953b279a2c74b08980f2b3a5c54b4992572d1a32dc79f8ca3101a58fa89aca7f24622374bae88df28162a5486896f52a42508491d8b6f16b24c9c4728fcb2e1a48f49ac9433308a071c7f98c8d11e6123c685904311c22c2443e91351ebe48bc7b994dd11ce2e646dc86fd0ad642f43758fe72b5a47d47fb88ef19ee23b463b82fb201a4b1465b954d268252dc82b850b111e595c4398c25292e60bcc2d8f832c7d3fcec228ff30c6a239a7f9d433293a54844728ff311e223cc47795832866071c247969cab072374bae88df308a373cac14ff3b08a3fcc31a88e69fe73fcc96c88ed2e52560c45a88dd0a826114447975d11be208c28596c911ce4a5c37e856b1fda590c345956120c25784ad387e90fb6470ab64d75d11be2374c228ff30a16208c47994332a4223bcac192d92d923f8c2a68ef311ca23b4b94854111ce4a5c2b5868b2ac24184ad382fb26f61fbc82a56c98dfa239a96cd2d911de5484a1988f3293a23940e3848f2d914b6646388e69fe723bcac198452a42239453f923111ba5d7446f940b152a4344b7a94212476342c82188eb1876447c7f992d911da31dcbfd911b184a48fc9238cb711ce1bf42b586350dce613c7f493f917324a5cb3f95772e62493caff9043223e31dc46e97fb184a29fc918975d11be502c54a90d12dea5484a108b992cfe55dcb98856b0dfa23b445a854122360a1ca19971b2d1a0bec1cd938523ae54dc9f38b0b20a6391c3da95ceabff5314aff8efd24b6498c776922d1bce600aaffd04311d60a1cbae88f311ba346468d9381258e2184aff839b05a25d0296cd04311d6560cc2288dd2eba237c47386fd0ad618d43738fe929f93fce46388e6ab0750cca4e88dd2eba237c473856b308a1bf49fc86352b0629fc918940b152a4344b7a9521284248ec5b78b59264e23947e5970d247a50cc0e3935911e6123c6858ff319ee23bcb6488ed18ee446c96c850b1046223c7f68f0528825ca4a9397571de6153465b917b2dfe082c6129531285a2e64aac928728be52dc92d92631dda48b4c01959f298a5c6cb4682fb0fc21fbcc1792df2f2e5674a769651245e581458585fd24e14b66a19952111ca071cac188f3091e23bcb6488ed223631dc7f98cf711ba5d7446f88e70ad6611437e93f914fe48c4a058a9521a25bd4a10923b16de2d649938fcb2e1a48f49ac8d0b208623ac61d963d223e0a1c5cc95591eb6517c65b94b72bf64b64b08959d2d265a34b8d94c52b3e497c931915d1dd9415ea908b6f14fe2374bae88df28162a54868932724625bd4a10970d247648f4b1e8c3b2ab23d6ca2f94b7208623ac88f8d0b11e64d2479f94c52b3a567c82b925f1b565092ac1c8c711cd61169ac88e3308a560c9b988e6ab0750cca4e958311c650cc479952111ca123c0a890ed11de611417d9043307a231c473583db07a3fe423688ef05f623cc0a8848f050e4f34ae0839b04ea49b471c97a1080a57a2ac1d433293a23bca9088e5286623cc24781c72d92231c47356bdad7a560c8b8553b91e623aca9d97c928c25db2c22d52111ca50cc0e39844a2133bf4884584591ce2374c2286e72a425d7446f856b11c623cc47281512866123ca5d90e52b961a2c34698551046397ca19949d2821397e47697292ac259442838e5f21c61f843f79796a82323cca08943311de5484472848f2d916156a19949d2a42239453f975d152a237446f940b11c62dbc58f980f30aa2e64c23923121a25bd4a10967f187654a482188eb223e52ec87297f529ba504447398450dce15ac65b88ef1a1623cc733904329fa23aa733c8ed18ee5fec88d85412e62517c61293852d1a5c6ca628efd1bce497c9318eed245a600c68c8d1b270236ac4308e672bfd379e477959f2b5233da6d5d04311d60a1c963839b1b5552eea19949d2eba237ca19952111c6239453f88dd28162a54868923117325fd4b7a94212cfe) (ReplayFast.packedGroup 6 0x4972b8dcdb72e354d066db9340a8ef36dca3b51099b6e4422931cdb724c53e366db8f8caf4b36dcbd2563f9b6e58fac18cdb7306143366db90cc9f7b36dc7de538d9b6e4e329ebcdb727ad3e2e6db8f8aaed736dcbb551319b6e44c297fcdb725fd3fde6db8ff6ae4736dcb91556d9b6e55b2b2bcdb72cad43f66db90fcacc736dcb3155fb9b6e57eaae6cdb72b993d2646388f49ff336dc7fc501b9b6e406a8f8cdb723e1372e41a88f4a2a7454c6dbc8c711cd387e70f91aea96752cc88d8db69c0b38146e55275a4ea3d2291ccf4d24723da2926c8e911d6444461c8c23191a55dc9269681208a5beabaac8c711cd3dee4768f7b2ea9387e70f939aab6723b423a82ed235d59b67398b59152a6164993966d2cd64dfcc115221acd65564b459220a4bb31dcb3f8c3924ba56cc79f4dcba35e372c6f69412a5674acc2c990ee9d8321fc478872127ce47047609305201a30ec4758ec506fa31dca638cb720062a0467b8c232fd62d6492c923b1d125b8cb4392cd0fca191c6858ebd166632349338b092a263b544178f5f1ed64ffcbb38f4b2e1a48fc3d8942d05be553496394b724b6498c776922d3006567ca629287207e3dcc58e980b2a762db287bd02121ed41ce447907310e54c3698690949ecf20547b35763a6e25d8a739ce732af137fe066837d1bfe4bb47bf9772ac4f49649b897ad2c4e5a62744d3e706fa3a24476529191da0954948566d952a237c5ac94052ab23dc4b45d7c72d154d4ebe3976726a53a8e751966d2cbd5c365ac970d1dc66042744c8f111d21c84744511dad7a59b27b7cf6f247644745ac9258a7134e246114e1d879638726dbcc8d29663a8cb098db69d5b23b41be939a9ce739cc4735825963a609447152d791c6223cb9492d69ca7239c72988c711e9394e72982fb11dd394e4738e5311ce23a4756982e9ca7231c47a4ead91de0a1c75696b0ac835904729582fb05e23a447996f1229623bc14690d311d223bc1c08ebf2ae1434e86988e711d239cc47288df2fc623ac471888f1ea60e0475f88c711ea534c02492c11bc5534e47388c711ca2384a6992eea1a723c4a6988c711cd4bbe45a88e70df21a14977887d0bf2434ca83514bade223cc47488ed11de0a3414488e71d7e231cc1856f191e6239c73988e3305e239437c88e90c6a23bc1c096f111d223bc1c088eb11ce39cc471888f0c6a60bc47286f92c52452cbe288e8a297237c2858ebf2002475c783902122963c6cb4d56f191e25bc4470919f1d7e231c80088f5019603346e89476ade323bc47386850dca5bc4758582f91ce60bc46388f4b05f23cc4738e73305e23a44778381255e4e5475f88c72ffe2384b7590012bb6475c06692e92042423474f919f0736238c46f86fd0c6a23ac447850b2d3638bc432886d1d655ffe24788e71ce6238c31a97ff11ce1b9447783811ce6238c14395a52652237c974977f2f655ffe475888f2ffe3b743a79141039e42babffc8e70dca39cc471863511de0e0444797ff11be1bf4c2795cf0ea242ba9cac8f311d223bc1c08f07272a3afc83256ebadd660641e58fa2a72b231c473571ba8be5c6ca5b94c524b6567c9319803272960bec17942511ce39cc471863511e623bc474828b07024abc25383c5091e475c800970b2e72408406688df0dfa585c9778e9f10d621c44708edd233e4b4447894c927ba3bfcafe954b2c8960beb0b88f4a84b23bc474828b07023c1c75f9000a72b48b4776cebf1dd9394e9c28c8d1ca53ac675f9000a55f23b447488e711e63afc46392aeafff23bc47a97ff1d62576a72bd2c9106a5c8ab4dc8e311be1bf49685073a92e41cc7dd525d98ee59fc91e925d2a9a39249a494c51dfa5a6cace8e57265a4e54a125339a67223a291ccfc91501394e9438e53247160964708b093049395e63b967f1c9223b4996963f1cae3944806982f23ee3092c17cc7711da60bc8fa92db2c7d48e66468c7711da4d2491c93e92d2d4b6e72b900ca50f31dc943938518ee23b49a4923925b6403289ad3c5280947d69a494c52b3e497c9318eed245a600c9fd8ea526ee52ccb4d91f4a6834e149a09349226959b664690452cd96106b8d98412a11608e54a8b09278a608c54a88df2d363cf4c0551f5ab3a47d27f2cc771fca23b26d9cdb31cb656cc9984e2798ee4cb464a8e26af9f5564be794049fcb4d2491c96131fc95016a029847300a59aa9dcc8df0ad64ee2ad9cdb32fe256ca884d4c51cf64422713cc771c4d3f2e5b788e51f963dbaa12d4c5192a3bf4a59925b1cf650928fbc8eb18725a0c88891f6b05f60bcc2d55bbab76551caf54e279c4e395cb4a4ff1acda4cb661c932c9f1b23c467c8f8c9c4f31dc47694b31c4e5a5661c969511d551de94c97229f1b3e34a3b92631dda48b4c0193fb1fe234249bb5579aaf26112a64c8f3085e0a2c1e294c904ea0e6c77f94c32a596116c228f3b0c6a239a79dcf3b11de3fcc46e94332a422394c22975d11be071c4798dcf1f0e4d64247904305f656a4b91913111e20f2c83f88e7252e15ac373976d26b23fcc4739373163a2374c22975d11be4a5c346868b196e548453f940b152a43449188b992fea5bd4a10967f118a230c2b586fd286623cc6e788e5038e5c8c1e595a919ee23c417d9131191a123c5b78d0b2086142c44796572b8a41848488c2529b6)))) (q (q (ReplayFast.packedGroup 6 0x23c443e8da72af2541c76897b10a96478481490eead0750b496288f0a7134d1c47796b1052644cc470942d11e255e447482fb1d7e5a7c43e96a92a36368c9ce809929c54d1e75f88ef2af20becafd83cb25d20f24bdb81cd268d3876aa480c72bf60bec1cf8e1ca85b5e6475f88ef11e60ef4afd523da47a50b49c49682a2675e6489988f108e223bc17d88f3293a4332899d7992af244cc47480491ca60884477838105f6022c6f788ef1d7e503a6f7c0e71bde37947b394e30272503475f9000a81f23cc97495faaadb4ba4961956cad6355e475f96b09ecf07bc4a881f4a26723bcbcc88f322664b2475f95faa053041408e9028a2670bec43d95791d7e5a7cb54951b22665ac414882931b464e7497681cd268d44ceabc82fb1d7e5a7c4d388f3091a44cc7708da711d65fb4471808b044257ec9618db1077a4ba41e48f67020a379408e940f29c63e74411907f2f6e010cac897251bd6140498b540f91e63afc7a495fb077a33dc1e492e9134e23acbf688e31b624b0cabc82210116503c7848b1f16b221ec17d969f2d5222248888c39196e230c4628b99091a44cc6858da70e424df477081051bde379408e9201152a4494a718f9d07be5facc2c8951038e3994bdb80431a325d8ca1c8b6d184644646f58fbf1eb64c147658ec918ee4c5c3c98ecd1fb2402c74e92451dcd3d9e6d3872110f655e47b38daf2d5e56ac073908107023a826d1c8f31b460f2c6fc4f35aaf25ac4149839b05f623cc6d38f35289a4fac06592e91bf351dc6fc9078a0ff1bec6d397292a0e489a6d7cda70e4221ecabc8f6721de5abc77280e707025722899cda72af2237c04d8105073e031c89988e30c6a5e646d7907f116a022caa4945b2d4a5e8cba856a5afda23ac75f96a49b5f5e8cba888f32f321234bd188df073e55e40638105013644cc47186351b4e1c8443d8daf1b525fb4475929b04ea5dc4a0d8fad0ffa3afc8f5969f2126533411092b2aea33afc96250b98dd63b92767d7bb1eb537ae79a88151bd53e767ce94e31d9d56ee8e395baa233238c7398b59163e2a54c2c93271b4e55e4aac966d17062e1488c8a810da242e4ba88e7129013d6e9c2968d1eb65c6a6d8c8e5038e124c6d852e191e2239c9708471077a60d2970d79911cd43d6abe90f515013a8e64688eb1f365af464a8ea2ac6f30e49c28c8d2c6e23aa7a4cebf11d63d244738e7311c618d444788ef1ca623ccb2a95fa9e933d244734da79b4e23c447692e108de3afcabc88ef06fa0bc4ba491f1011e4a8494891af25da0cac8e952e1af32239a6d3cda72f32239a6d3cda711ca23b475f92e09b4f239c47788ed05e255e41be8ebf1b4e238497586f92a0256acb79904127ca11d475681cb235e4cec9768dff1c22406c19591d6a6774f9447782f106fa4cec8898e111b765acaa80c8ef1d7e23b497f88f2ade7239c47788ed05e255e41be8ebf25d6369c4708f072de65404475888f1b9220dc41c95072dca237a975d2eb1b4e55e447788ed05e23ab41be97552886023c47088e71d7e400470888f325fe60c4ad58dbb22265ec4b7288dea5d723b447782f11d5a4bacabc837d2886369c4708ebf2a02400470888f330620a349eb858129794f5e9eb94432af223b475f96f318722e644718e73163e369c584943116b25f845b688ef1c3e589cb3f88e12eaa2a04912957d264e5f3ca948c791c920bc4756837d200238449c3968311d6474ca8092eb011e11d48d78cb7304623cc68592ff3062072c1468dc51b765a44611933927ee469488893851be2089c10e81d3204a5a345c191d12b3a3e6cbba910924aa38247208dc6a7af55e475f88ed11de0df4b7257e191da5f84473575591da239c47297e1a71a23caa21c8e711de23b423a88f325d260d26d3c8ef1d7e369c47695792886237c1be96e4a887369c47682f12886238c7398ead25d611d4abc837d011e46bc11097e12eaa4f5c43d8e052d3e454c970929d2b56073447297b12dce55e46d08e111c265734195910aadcf5accb738043257e40f48c385970b2a0aa48b04e0591da0bc475684750442023c473837d1e0e15ac95f8e051e223844b5954439d7e369c47682f108ea510c6d388ed05e255e475f88e72eaa4f5caaa80cd1e224b14be155559b4e23b417884752af20df404791af1d5a3afcb598e111c2647c419591d6a88744c447953d79d7e23c447693d711e5369ebcc88e6aeab5d5475f8da6ad233afc4749579039a5a42871d0e3288655526d3ce5311d223b447782e92af2369cbf097b7039a454e47682ed08ea55e48a98ff72b660cac87c8e17221543e64768ff72af20cac47792ed21f156cead988ee9c3f23b4047847505e20df470f5637ac6e447471352a7838e4a9c9d754e3aaf2032ca7155b3aaf223b41be808f2b65381670291e29b4f36846d38f7aa4c7498c916530da61a23b2839d0732af13a261c08e88a67f4cfc729539da73a23ba903d20711cd38267049578a5734ae47294ee59dca239a9b4d36911e14b169628dca9d5b3ab4abc5819b03255e2970c2ed1b6e4b82950c3c31b6e4a82a13d4272af14ba697495789edf3dbc7e555c3ab8647ba92dd25b24c6600c916d22d1dd94956a62925522124b1c7c65387963e238c73993869e132c7c4718e7316b23c22729ce532af148b66db922caeab5d5447a525d9b6e) (ReplayFast.packedGroup 6 0x446c4068c8d2e0e584c81a932d2d26610464a94c5221252cc77e97a519ee5d24c134f6f97323da487e8f4916b248c492c983b2cfe23ac9708c7716da4c9c47297cf1c925d8c9e888e72ed632dc6d3957928be3dbc64682fb11863a94abc976b11d643f447288e70c564fec43e8c8d1e920bec9628db3278e41ca6d9cb1f16b22db47b4932717325f3c9189259268e36cc7ea94e3019a031cc11956d11e5538e17d8b991ed243f4c1d967f1e922d64bb1976b11d64b8463b8c39196e55e447995fb077a0f2c1e48cf71eb6538c6114ea5a65a6104a628efd1d4a43f4472855111d6208cbb588e7118a0bec37d93fb25c231dc65b95791e0e031c8a88f272e3633dc23890cd11e53a9647995fb077a0f2c1e48cf72b3e497c9bb94f529c63e6a7b7c8eb25c231dc7b48f4916b22e6491892592ec643f4c1d967f16da4c9c47297cf1c92517cbb58cb72692531477e8f6f24b6567c67b97492bf623ca6f9c8eb11e6238cbb593fb10fa239c31582fb2bf64b149749072a9c7538c6f98c8ca9c7538cbdb4f6f91d64b8463b8f691e922d645cc92592ec643f4c1d967f1c92517c5b68f6f27f6239cbb58cb7268e3a92c11cb6d16b2608cb454ea59d4a3f5492e53d19d7e4f4458f88e317323da487e8f4916b22a5cbf59259307659fcbb188df2ed62db499393fb11d64b8463b8c39196e369cabc96e52e960e049f388e918463f2498f967526a623cc68591112aee2a04aac95fb2a8e388c9c283bd2b3a5a3467b8f9b308252dca7a927526ee39ec92f5827abf623ca9e8c4a911e64f4496495faa7a35dac475957911be031c9fd887d11ce18ac8394f69a7f623ac473976b1b4e55e47b493d12ed64fec7b4887d11ce18acc1390fd11ca56ac87a89512b5643f447288eb11ce18aca4e90b915023d3458f888f11e63b9487e88e52b56368484c88e7293a42e4540957d16123afcb4081cb039a5034abc83811d7e3eea772c8e92caa60d287acb0b1eca55f454b8a8121ea3b92c13c8eb304e5dac9fd8f6910fa43f447288eb11ce369cabc8fc9240e0e0475f874f106e5aa4b72888f1e15609e5408f4d2afa609c58f8b091d7e5a044798e5720e54f4646f8a9727a2031cbfe98591eca434458f8b091502223c7e488f31d7e0e04aeb92c32c9a3e7ca4b8ed929065eba7b4d3fb21fa2394475976b1b4e239cabc8b0b1ed23d94abe8635111e1be454b8a95150223cc2b590f527623fa434a869720c23874a77568191e655e4066956ca93b5dac87e88e52b56368484c93fb11d6369cabc88df152e4f440638f6521a22c24540949d1f92575cb404da191ce48c46d097eaa7f723cc478847111ce0ef4c1a5085a10a3d6a92fd25f27f6498a87ed0fd038e3afc7c5574baaf2031cba5513591c62c7c9bf9134a1fb23ac9708c771e922d6461c88e72ed632dc9a38da7173255e496488f31a1643f41e588f119ee5b54c0c88e918464444b24951b111e238c58f8f09270e05447b6924724724dc4b3f947711c22c2c9bf9063253237f46df932f233651540d28a952da658549e294051eb551debb58da711d623cc1e596d530323d2487e88f11f922a0496488e71d7e4c7c5cc8b5911d259244478f0924724dc4b3f8c392222308c9c38f6d248e238c0a8951b19ee123c9748d0b038e4b8463b8cb72af20bec83194771ff2598c8408dfd226e36fc23693691e3e466ca2a900d046608b454a96bf276a540ca3f93ab305a3d6a91ccb1f24715b5647596d5259223cc87e92e9038e3afc17d976b11ce23c44749649111e238c43d8743091e4b846d395d11f7640cc9f390211d961dbc96f88df11e223a43908ea11d4e4c34849899f1d0e438ab6ac8f32af23afcb6a576baed623ca9e3cf07278d368654b90b915014b8647992e11b420f2475f98309b43239c479847530694b8647992e12af20df475f96e51b42239ca1695791b3e3afc8608f4916b230e4178847511e644c4ad5837d019a40046e28dbb1b7e474c4d38da72fa223a4390887b271a2db44728ed70e8644446118d0b011e4d1c5cc88df152a1becbf58f6f24b23db492395c915024afc8d293f711c22c248f08227043a074c7148f65275e2e0c88697b5264e15d4aac9577269a41dc9c2951b111e471cadd88e3163e608cb458f9b2d7a610475192830be23f5c8b48eff1e3e466c72081b103664794a8b98431c420ca2751c8e7196e4d1c751839d1c124422ae4cda72b923b929c6c8f3271a239abe8d57905e25f446ce8d9f1b423afcbdb57d19d7e23ccbe8983104a237d2be8c8f305120a3475f9830ad172a5446f959d2d165f42a16d76b11e55a060e581cd1f3f3e7c4775547a8be551cb405347af3223cc65b8ebf268e23bc5cc88e91a16308ca168cf711e244cc584943111c218ac9be8ee11b52369cabc82fb2d3e400c540957d2dea48ec7b69683271223ac61c8f49263e5fb48888b592802238c923808b2bf64dc46d892e92cfe594cabb94351da24d1c4778b9922662c24a188da711c250b4478957911d20bec75f969f20062a04abe96f52d064e247a48b5926e259fc31588eb2fda238c6d88c39184648ec7b69111248e3b8498f9401091a32dc685872110fa33dc9be8da92e4a17c4aa190512102607c7674ed19da25ca4646924d296e496cacf94c526925cc48e38c77270a5eec97f4ed1a95a1bec89988e1285a)) (q (ReplayFast.packedGroup 6 0x4964bd6967f246a48f41de848d05225acc840930f201a60c463b8cf72a3653fc61d82751a16308c65b93472a624e5c7ad959522e539ce473976b1ce6238c31a8f4907360bec474887b11e655e475f96b1258a57ecb5a829310e64ba494c951b23d6418c472976b1b4e55e44748f491d7e5ad498294cd11ce5ac414982911ce6238cb1486f90c6a22d4479848d04ea0bec390887b1b464e7497690c11db242944339723077a4bcc99f93db27995c8ebb58da7116a23cc2468f49073609d417d972323e246446ed83d125724cfca0d50a5a14a459c9648e5d2b8553febb588e905f6369c390887b11ce23cc7a494ff11c610dc75f92c51e6a54727a4c8e72ed632dc6d38b9911d630e47a492e116b231dc87e8b6d27f63da499393d1161650c492c983b2ec659fcbc08c8d05f644d44748c232cea4934888874310f653fc685966b11ce23cc23883bd306959ae67b94b72cd64e14b20968d298a3254acf8ebf24b6497cb1f938126ee394481d566baab259acbe39767245238f289ac2fb226a33dc23888f31d7e433289ad78105f632345cc8f6921fa3d245ac93d1161650c492c983b2cfe5d8c9fd88eb25c231dc61c88e72ed632dc9a38da7226a392481a94b72586342ca7f8c25270a5904a62959f24b6497c68c8d1b27025b4c9bb935b28c65a3a961c8e72ed632dc7b48f4916b22e649e88b0b28624964bb19781191a23ac9708c7721fa60ecb3f91351c9240d4a5b88e127f62db461c93471b4e238c58f88f31a164b0ca178a95278a5fc461291111fca5314acf925b24be346468d93811faa4ddc9ad94631fe15fc69e88b0b163e238c47088f3258650bc54a93c51a16239cbb58cb71ed23d245ac8b9928624964bb19781191a23ac9708c7721fa60ecb3f91351c9240d4a5b93fb16da30e49a39641298a567c92d925f2da63f549bb97f12c6d50beabc8381018e50ba89ad3d111c255e41c08b0b1ed23d245ac8b99226a239cbb58cb71ed23d245ac8b9927a22c2ca1892592ec623ac9708c772f02323487e8b6d264e5564c0a954d296e4fec9a397672e0e48dcbdf82fb307618d444788f31a16123492d959f298a4d2485f8c251d7e595a89ac8e3226a2a5406391d52a92503496188f2af0355e475f978111be4c241c096e4a6135e0454b88df1d7e5dac5cc8f691e922d649e88b0b11c2239c9a3957911e64c2447388e911e6269c75f88eb111e5954afd530991c644d4984911b1a32346cb69909b081a014cb72839f2c9d5e06473976b134e4fec475978111d25ca42b585770aea2a0483b97ed21b95ca6b94931311d65e0447487431046239c46190fd11ca23147a48b5916da3da499393fb173216b47938f8122365564be39767291217547d85729aed6369c9fd978111d21c8443d88eb0e8643f447285511046239c37d97290b82141ca5695c915024dac86ed3132ed6239cbc088e91d7e4f444708f4916b243f45b68f69264e4fec47593471b4e2e64abc88e31c7a59ac88d96d321ba5f6c8508ecaa2375dac4748d0b11e623ac9708c771ed23d245ac8b9927a22c2ca1892592ec6369c88d90fd307659fc8888c231d7e30e465b8f06a6275dac473978111d2342c47988eb25c231dc7b48f4916b22e649e88b0b28624964bb18da7223643f4c1d967f2222308c47286fb11863afc46288e127f630e465b8a9526264f4447088eb2ed6369c9fd90fd11ca239c96b937f152a5e044748d0b25c231dc7b48f4916b22e64585943124b25d8c88d983b2cfe59d4a2f887b0e864444611855110461bec46189a71d7e5ca44628b6d264e30e465b95790ad615dc2ba950715024d34b929221111e4e1458f968d3082531477e959111d6223c58f888911d244446118f4916b230e46d385a90ede2ab476590d9101e3e6ca4494f5246639ec9285591ab2239d47938fb122125da4bb38ed329e94c4e9899227226a3c9c783cf5b19ee0ef4afd578191d6239c75f976b1b4e4fecb94957927a223841c080492f023c1c2b5950725823b6ca068fbaaf0323ac87e88e511ce1becbb589a71d7e369c9fd97292af25e04abc83811d7e5b92bc0d2d711e65e049138507295a3dbc2c791429edf4f444709579070201249608f6ea85f50bc8ea53d19d7e4f44bb593fb10fa239c31590fd11ca23ac6d395792f9e2a044618fc90dd6481c2b588c5254e3b743a78717106e42d447982fb1c3a5c8c2468fbd07964ba484097b721ee4c3c8b1920d27723bccae357cfaf9e2e647b490fd1e922d649189259307659fcbb18d0b27a2239cbb5862b16da4c9c9fd88eb25c231dc61c8cb7268e369cabc82fb1be64b1446188c5244a4fecbb582fb258a21f4473862b11d6503c8395225963e489498f9579070259b49fd976b05f64b14be793d110fa43f447288eb11ce369cabc940b1f92481c1c0874f2dca5aa454a888f20d159b66f997cf244a2c2402492c11ede23ca98fcb0911d2308c98f91110e8623cc85a95fb077a33dcb3697db1d964d4c3cc955921ba5b4cb4b8f5aacdb2e647b490fd1e922d649189259307659fcbb193fb16da23ac9708c7718725dac65b8da72af22a54b368f712186509c8424f6f85f655e4afd92c307925edabe7cd0b1be62e647b490fd1e922d649189259307659fc47592e118ee2db499388e52f9e3924bb1976b27f6239c61c8cb7268e369c7b78ca11946) (q (ReplayFast.packedGroup 4 0x5dac14396b0aed723ccbb588f1077a3afcafd576baed6369c474872110f6239c68588f318463d2465b9347173255e417d827507361234a7f8c3b1ce62d6475f89a711862314b5892c52bf65ad4148829310e60ef41e592e930625acc7ce92992a3633dc8f58c77210237548319549260a4704b43930f11ca2db446f8a95201a3b1475e94810df65fac76a923524b25eb4b3f923d2aee446484a91192af25dac47388e911e63afcafd92e91732369c7a496b505f60e6c8f5930511862314b5882932532418c47289a710f64b14439872123823b14a408b6d1ce62d64aa48a952fd64964bd6967f246a48f41de848d05225acc840930f2d0e3af476a900d11be0f2c9f58e89306231dc67b94ff1876342c6118cb70fca4f346db8ec0a79b32349e68b0b2a9a58247b294b715024c9c9109340a12b4254882866322e65ff416f9397264e5b4caa0955927e25c6c8c6938530b63804ace91250442609288cd76b05f63afc96288e911ce23ccafd83bd1b4e12347a496b105260a44b5990812d0e269c43d95792d6a21cca8d827511c644640a3841123254466bb5957911ce23a44798ebf2bf63d24b588293253255244d3887b2d6a0bec96288731b4e1c841cd92e923d647047628b9920c623945b688c5118644644719305290239cc5ac8a952fd6) (ReplayFast.packedGroup 0 0x239cbcc88ef1e92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084004000000000000000000000000000000008000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084004000000000000000000000000000000008000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084004000000000000000000000000000000008000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 87, 218, 230, 235, 251] 0x800084004000000000000000000000000000000008000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
