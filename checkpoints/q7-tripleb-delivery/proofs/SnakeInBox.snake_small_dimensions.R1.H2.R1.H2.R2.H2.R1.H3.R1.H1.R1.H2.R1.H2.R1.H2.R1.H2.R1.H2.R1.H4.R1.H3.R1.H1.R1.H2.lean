import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf3de0258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11d80a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x125643484)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1338b6)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdbdb035e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ee76282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18620c21803)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xcd593242)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13466127c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1368bc)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe65c5250)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x149e8c288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5d03a)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x109145) (leaf 0xfb5ef3dc)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11f88e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d653278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1722644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x110e1a432)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe0dba24c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x144e82502)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x106605262)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xd4da2246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1408d0)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb5563234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x10815d) (leaf 0x11de34270)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12a8a4)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14f69752c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 10 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x11e88c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12964b276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xea1cc32863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10e615266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12689c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x141e7c4f6)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd159b244)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb155b2b4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1378be)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x610a212422843084)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfe5f525e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x120890)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13165b27a)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x113e2043e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe35bf37c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1448d8)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd85a9248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13be70280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb956b236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12b8a6)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15369f28e)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023f47d8bd)) (.fork (leaf 0xf61cc3583b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf5de4258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc05792f0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13b846)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10d613266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xdcdb2362)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x140e7a284)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19222424809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xcf597242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f84e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9028a)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x72064)) (.fork (leaf 0x14622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc758730c)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12f65727a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1b22e44c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe25bd24e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145e84506)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf616c1d81b)) (.fork (leaf 0x13e2444788b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x132834)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd65a5348)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11b806)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee5d5254)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14785e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5602c)) (.fork (leaf 0x1021f43a86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12e82c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10fe18268)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdfdb824c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x142e7e4fa)) (leaf 0x1f63ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x137e684ce)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb355f2bc)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11be3026e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea5cd252)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14685c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f73ec)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xcb58f240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x13365f27c)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722dc5a8b3)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x114e22442)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c1380)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x148e8a288)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10a60d418)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12581a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13d673282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbc5712e0)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a844)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1488e0)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f636c5d87b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf4de2258)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbf57723a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x126645274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744c895) (leaf 0x154878))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ce12266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x142854)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1322240c809)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xce595242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x14585a)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x6704e)) (.fork (leaf 0x20220438861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc6d8623e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d84a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11161b434)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12781e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x145683504)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x107607262)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd5da4246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a66d280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb6565234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11ee36270)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xed5d3254)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x15069928c)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x4e01c)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14a864))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf8dea25a)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc357f23c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12a64d276)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c440871)) (.fork (leaf 0x16e27c4b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x134838)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdf5b724c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14267d4f8)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1376674cc)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ae2e26e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe95cb252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 20 6 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x640a813024043084)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfedf63ea)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xca58d240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13e8cc)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3ac568ab)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde19c17827)) (.fork (leaf 0x1a224446889) (leaf 0x152874))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x109e0c416)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd95ab248)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141852)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122e3e272)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf0dda256)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1546a128e)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12d8aa)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc157b2f4)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x128649276)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2644b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10de14266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdd5b3364)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14167b4f4)) (leaf 0x1f63b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x102dfe3fa)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x122894)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13666527e)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63cc758e3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c69128a)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x79072)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f82e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13065927a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13e2744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11361f26a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe2dbe37a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x146685508)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14227c1081f)) (.fork (leaf 0x11318f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x108e0a264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x124898)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13b66f280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb8569236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1398c2)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeedd63aa)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15269d28e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x5a034)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfadee25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12c651278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110619430)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe05b924c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x144681286)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x105e04262)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x123896)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1386694d0)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb4561234)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x138840)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeb5cf252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x10a175) (leaf 0x14ee9628c)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 21 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12620c09803)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf83ee)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x121812)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133e6027c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668c5)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x115623444)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2644a893) (leaf 0x153876))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10ae0e41a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdb5af24a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13de744e6)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xbd5732e4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124e42274)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c828)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1566a5290)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac6d87b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf45e1258)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11d88a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x125e44274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10c611266)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12222408809)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcdd94242)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63ac6d8cb)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x116e2626c)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe65c5388)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x149e8c516)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 43 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x6604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc658523e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12de54278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1b22644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11161b268)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe0dba372)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x145683286)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x106e06262)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xd55a3246)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x139e6c280)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb5d64234)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e635270)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xecdd2254)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14fe9828c)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x87)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf85e925a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xc2d7e23c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x129e4c276)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10e615428)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdedb624c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14267d284)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd1d9c244)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13766727e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a62d26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2402803004003004)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf625e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc9d8c240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13e84c)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x147e88288)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd8daa248)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13be704de)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb9d6c236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf05d9256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023f460881)) (.fork (leaf 0xf61cc2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d82a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc0d7a2f2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b8c6)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10d613424)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdd5b324a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14167b284)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2444688b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x122814)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13f8ce)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11862926c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14be9051e)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x73066)) (.fork (leaf 0x18622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12fe5827a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14227c4e89b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1358ba)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe2dbe24e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x10c16f) (leaf 0x146685286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1422741081d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1328b4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x124818)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb7d68236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x139842)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d53a8)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1478de)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5702e)) (.fork (leaf 0x1021f42e83d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12e8ac)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12be50278)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e27c4b817) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110619268)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdfdb836e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1438d6)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x123816)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13866927e)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11a804)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c63126e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x108175) (leaf 0x1468dc)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x11620c05803)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xb212422809) (leaf 0xffdf825e)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcbd9031e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11562326a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x128820)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x148e8a512)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10ae0e264)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12589a)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13de74282)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xbcd722e2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a8c4)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf25dd256)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x155ea4290)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 47 3 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x110a1f)) (.fork (leaf 0xf61cc3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf55e3258)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbfd782ee)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x126e46274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ce12422)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdcdb224a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1428d4)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15222414809)) (.fork (leaf 0x15626c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xced96242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728e3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14b68f28a)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc758723e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13d8ca)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b22844c889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x111e1c268)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12789e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x145e84286)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x10f18d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10760740c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd5da4346)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb6d66234)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f637270)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xeddd4254)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x150e9a28c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x4f01e)) (.fork (leaf 0x102a03) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf95eb25a)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc357f2fc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13c848)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023e440879)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1348b8)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdf5b736c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x142e7e284)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd259d338)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x137e6827e)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11b62f26e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe9dcc252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f725e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xcad8e240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x132e5e27c)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac5d8ab)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x114e2226a)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x148689510)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x620bc1682b)) (.fork (leaf 0x1a228448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10a60d264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd9dac248)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1418d2)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf15db256)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x148860)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x85)) (.fork (leaf 0x1f61ec3983b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf75e725a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11e80c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128e4a276)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10de14426)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12681c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x141e7c284)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd0d9a244)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x136e6627e)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13783e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14c691520)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2102202402803004)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12f8ae)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x120810)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x130e5a27a)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da394568a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe35bf24e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x144858)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda19416825)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10960b264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd7da8248)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13b66f4dc)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb8d6a236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b826)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x152e9e28e)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5b036)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x107145) (leaf 0xfb5ef25c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12ce52278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x110e1a268)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe05b9370)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x144e82286)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x105e04406)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xd45a1246)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x140850)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb4d62234)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1388c0)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12a824)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14f69728c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14620c11803)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1005f93f0)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x121892)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133e604be)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8c5)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13683c)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe5dc4250)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14968b514)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x133836)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdbdb024a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13e675282)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbdd742e6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x125643274)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12c8a8)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x156ea6290)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x398e37886ed1071398615082a31b45397e6c486af1cbb1b346d44e5b89a6205272cc0c5018e369a72bc7e10faa0f3a72ac3f3078d394e34286891b4939461e38e4f853a0a6c6d14d89904e1aac6c486ae9c9b0a041438da69c97328c6594df99bf22bda724cdf915e9391e6fc8af29c8b37e45784e439bf22bba6e5cdcb141139066e58a069c7f372c5024e3d9b96280a71dcdcb1401371e6e389fa9c73371c4fc4e379b8e27da71acdc713e938ce6e389f29b9b37344ee4e319b9a276a717cdcd13b138b66e689d69c5737344ea4e299bda2732713cdd512e938966ea89729c4737544b84e219baa25ba70fcde112a5376e6ed89429c3b376c4a04ddd9bba24d26e8cddd1265379e4928de71ba2245a70dcde712253866409863a9c2f204c2a64e15901e1502709c81308d5384640784649c1f203407c4e0d843218cc4144e0b902e019c704c2f5016d381e14c8da29c0b08cc1394e038a1a143c41c4e019b5a1204347847a9bff02ec40b4dfd96122c2c6fdc235104937e65758db115d937de4ef853d13c137d62eb85d90bb617746d486790cfa20e26f9c171103537c64088dc9022137be40d804b1049352624d806b103d37364e88daf13a5371e4f789f11b93206c086810f103e152c4154dd793be21c44f04dd3941628346e7c13b1035372e4fe8db713fd376625e8095104137ae4de89bb131e21ac4c84de5934a02c44d34ded9bda26dc4d289a71bbe37b46f18dd5136e37944b28975130e37b46ea8de1136e37944dc899d133e263c4c8898312e637ac4b14ddf92f2219c4bd4de5934e26944ad885d12b937b66f68de51baa25dc6f189691bbe25646ed89491bb2372c6e78dd31bae37246e38cb1195e23626e3cdc711cd37266e488f49baf375c47f4dd39ba624326e7cdcf1239372e6e5892c9bb3376449d4de59baa378c6f08ddb1bba262c4c6897912f625d44b2896712b625744aa8943126a37946e88dcd122a245c48889051a92240a6f2c925123e24840598de49bdb37546f18de11342268c4c789911bd2261c4ba89671bd7254c4a58859129937a64c8898f12f2218c4bd4de79bce24046d589029bcf37344824de589ca205a6eac96b1b6a25b26f1cde11bbe255a6f0cde11bc637546e88dcd124e24a44908915122e24444828d471205378e6ee89369bc3376c4a24ddf9bbe37746ec89389bbf376c4a34ddd925e36cc4984ddb927a36b449f4dd99b9637544954dcb9b9e372c48d4dcf9ba6373c4854dd39bae374c47e4dd79bae37646578cad11ad37666e388e49baf37244794dd59b96374448c4dcb9b9e372c4844dcf9ba6373c47d4dd39ba637546568cab11a937566e388e29ba737244784dd19b9637344834dcb9b9e372c47c4dcf9b9e37446558ca911a537466e388e09b9f37244774dcd9b9623dc6e68dcf194e32944674dcf9b8e23726e6cdc911d5372e6e58dcd1952329c4684dcd9b8e237a6e5c8ed1b9320444744dc7901a236a6e2c0091136002a6e1c0091132002a6e0c009112e002a6dfc009112a002a6dec009111e002a6ddc009110a002a6dcc0051092001a6dbc005108e001a6dac005108a001a6d9c0051086001a6d8c0011082000a6d7c001107e000a6d6c001107a000a6d5c0011076000a6d4c813101e20d26d3c811101a20ca6d2c80f102620c26d1c80d102220ba6d0c00b101600226cfc809001536763f8800a9b371f1c0054d998f8a002a6cbc7170015365638a800a9b271c4c0054d918c9e001a6c7c64d000d363632580069b1719240034d898c8e001a6c3c645000d361632180069b0719040034d818c7e001a6bfc619001535f62af80069af715740034d798ab6001a6bbc559000d35d62ab80069ae715540034d718aa6001a6b7c551000d35b629480029ad7149c0014d698952001a6b3c4a7000d359625280069ac7128c0034d618942001a6afc49f000d357624e80069ab711e40034d5988ee001a6abc475000d355623980069aa711c40034d5188de001a6a7c4470005353622280029a97110c0014d498882000a6a3c43f00053516003843d0009350e003843b000935060038439000934fe0038437000934f60038435000934ee0038433000934e60018431000134de001842f000134d6001842d000134ce001842b000134c60018429000134be0018427000134b60048425001534ae21080089a53107c0044d2788360022692c4190011348e1ff80089a430ff40044d1f87f6002268ec3b30011346e1d880089a330ebc0044d17875a002268ac3030011344e18080089a230bfc0044d0f85fa0022686c2410009342e11f80049a1308f40024d0784760012682c2390009340e11b80049a0308340004cff8416000267ec209000133ee103800899f308140044cf7823e001267ac11d000933ce08d800499e304640024cef822e0012676c115000933ae076800099d303ac0004ce781d20002672c0790009338e03b800499c301d40024cdf80e6001266ec0710009336e037800499b301b40024cd780ae000266ac0530009334e028800499a3013c0024ccf804e0002666c0250001332e0028023000d33260028021000d331e002801f000d3316002801d000d330e002801b000d33060028019000d32fe0008017000532f60008015000532ee0008013000532e60008011000532de000800f000532d6000800d0005) (q (ReplayFast.packedGroup 6 0x2082737ce6f10413e8e27b88169f4336b423d4f9f89f6205a7cec4f3102d3e6627c88169f3717cc4104f5789ea205a6efcdc50845385640c882901ee35bc6b58e149f0b00ec01c882308c62062717ce2f1f0a27144e389bd137637ac6ef8f85138a37ac4dd89bd138e141440b89a7135626547ab89791bb225ea6efc815019a205c4d289ab132a3d5c6edc979098a25ea7c2cf851bb6269c4d28ddf1bb626947cd8f851f323d5c4cb897d1c423cfc73b8e1d1ba23d4c70d890f109e24427cdcddb134a3e1440a8991132a3e647ab4ddf931e26546ef8f569f3325e4040897a9f2f054440c4f9584aa096c6d14f9390560fd4415810b1bd93e4640a85f9091239a27c7c81b020605fc7454f8d8626368a7c5c0bd102d3e2636886d910713d4e7a989229bb7376c4d74ed79dae31ea7c3ced718f13e166ed89b09cef39dc4a74f3f9e7e257a7c1c81f00ce07dc7a24f81903a121c7be4f7f8cd6208a7bec81d0bb616e27bdcc5d0f7a317a7bccb5f05122d827bbcdb5090e1b742554f75952a177c54b4f73975e1b3c5d84f719b72369a7b7cad11c522b3a7b6caa3154a2a5454b8a8911062a027b5c6d310713da62e5881e9ecf09944114f6584660d427b1c82304d221341324f6182f2206a7afc6cb0d8e20e2733ce6710593d761cc812706e93d6e32c8f5988aa19a26f3c5630ace3692714ce291bce07f440d4de78c1e205a714c82103de07d440f8613102d379641081d71d8937a641081d7038e37560d581a91b45378e13c88249bc30d2c4154ded873e3c52712cdab0891389e40e85bd116216e2680c5330b6933ae6758d011b45373640f85470bb2173a6e3c68f0d1636926e5c8171bfe216c0604dd796be0a4c5b04f559eaa375c6e58dc71c6227b46e68e271c4a37b46f08de31baa27344dd89cf12f237a46f2897b12f226f44dd894b129a026c26388149bcb254c4b38de512f625e44de89bb12b6257405784d7102d37964ba896312e626244ce8de51365389671289831c5237ac4cc4e279c5237ac713899d136a37b44e74dd79ba6285a7aaca2b14523d5450c8dd714353d5671889e91c7239046eecdd3142938c67188ddd1bb626d47aa8e27133d37764e58ddb135e26944d389c9137a21b44dd4ddb9eaa266c4cc8de91eaf388c4bf4f559c4638944c24e239c463d547ab8ddb1bba3d4c6f34f579cee25427aacf3f12c13d4e412881b1242013448f4f5195ba36ec56f4f4f962e36e458c4f4d964a197c5934f4997d23a8c5f54f4b9e963d244148c570f6e31527a5c8231e963d244148c550f72315a7a5c81918aa0e3c62b4f4998aa3bac62b4ed79dae31dc7868c749daf3b5c4164e1f9926370c64a4f479936371464e4e279c4a26247138f3f1bc62592712ce251e8e39dc70f4f479e7e258a73bc94b103a39dc4a64dd39416374c410856914193d160d8881e9e8714ec2da4f419036060c01f8e6c9e7f256c6a4895c9e7b26ec4de85210a3636a279dc8230cae1bdc229866899df206c0b88cef02e93ce66da8da69e6f08b412a820e9e6736c41268f329e6b363c6d44f33842a083a798c5bb10393cbe29d85ba9e5b30ec1b48c3c9e571eac3cf4f298e2218f26aec8171aba3c9e25684af1b493c963d4879e9e4720743ea85b69ae320746b88d6f0b6d3c864148741117e1d0a78fc6a9104d3c762d9881c9e372ebc5d886db104d381e14a8e069e1b0f5c78688289e330f344164f17902e37bc70488249e2b08cc1a34f138e461c946d24f118b062062787cdcf0aca2082786c7df1039357640b84f51aba3c2e27f8da89e13134440a4f0786b20d6c6d34f05810602146d14f0386460c846d14f0186f20e0441b4eff8cee1a046d44efd8fa23be277dc8270d5e22fc3584d5d902e13d46ae84f29df31aac4134ef78e7a20a277ac51d0a3e20e2779c7710eda1dac3b78da90a2e3bc628c88389ddf30ec3b98c3c9ddb1b5c36e8da89dd70e2c3d888229dd320840f88ee7824639ba772c3bf07763a02771c82b04560d64770c35110ea0d2a76fc5930b1e20e276ec5910b2e20e276dc6511b493b6663e83f918fd3b5e63a8c770fae209a76ac87302ed3b4e3ba877b10713b4639587291b493b3e13b88249d9b291c52e4ecb8c5236a2764c0bf102d3b1e35988269d8b071c4104ec386d620da760c5010b12186a75fc81b1d1621d47364ebd98ca36fc6334ebb90fe071a75cc82103d63a3275bcc3b187a1e043c18da89d6b030440b4eb39b5218a43594d4980d2352440b4eb197062e5a757cbf71b7a2fe2753cc811d4d3ab640b81f101753aae18c83c69d53175440f4e939d26322a753ce9319113a963b6876b10713a8e17b88249d4319543344e9f8eca20aa74ec81f035a207474dc5d90ba935ce40c85831ae6160274cc4ad08f53a5e29b8da89d2b30ec1ae8c3c9d2732146e08c869d2315244154e879d0e2052747c4b709953a3641081a11d013a2e0bd881a9d1335946ba8da89d0f132c45584c89d0b359c6d44e838392208272fce5f104d3a060e288209cff09ec4124e7d839e208273dc6230cd139e612582451b4539de24588269ceb06ac0d081a9035a207c6d187ed0b9636c42a48da49ce716242c78e5c9ce336bc29885630a5539be0e78881039139b60ba881a9cd717ec30188389cd3133c40a4e6787e20f1a732c6fd0e0620e272ec6c91cb9) (ReplayFast.packedGroup 6 0x208a867c82b06ae0f947f450cd983230b273bcc0b17be39da865cbb5179141de83b8ba4a1932e2c5d250c797162e7a862cb6516f541b67a68b4ea0eb2ce45a74f4f96722d52839d0731e9d3d467a88f4e9c8b2a6c5574e4395362ad271fcf5315093dbe5378a84a0f329bc5454e2b9c5629726e9cdd31471420650f8a38a107374c519507f943e28ca7a4cf4920fe420c6064f499e92306a83fd07f1cee42045f0507fa0fa41fc5e5507da0f641f45db507ba0ee41ec5d05077a0ee41e45c650779bfa41dc5be4dfd9bfa3dbc5b34dfd9e9a37f45a84f4d9e9a41cc71f8e4316013d367a68b3aa0e741cc7229075158d41ce8389073156141c68379071153941be7a9906f150d3d4e7a9906d14e13d4e7158f5314bd38ae7198e2b149138ce6e98e331469374e71d8dd314413b0665b8cb51b56011c73c80289b7717fc6dd8ec0a1873a8c38550c18f8215ba85fc7c108d942f6403870ca177201c2a750b98406080276bc2fb0441387e1d4821e9e970ea407e4e23882e03ea71cce391c453cfe71c89ab1e7e3d2c4e14e3b9c7238ec70f89ac9d7b3af476b50899d7a4222843d087211142de61c8c48a16b30dc62450b39872311a858cc37188d42be6098c26a15b304c61250ab97aa3742854cbad1785429e5d58bc2a14b2eb45e050a397562f02850cb831731427e5ad8b70a13b2d745b8509b96ba2dca84cce2d168937e655d8df8a12f2af46fc509595262a9a849ca91154d42465498aa8a11f299453d4e3194ce29f27aacf5514a938be7aa8a529c4726ac71d4e399c72388c4c04e3992fa265a725cc8d1c9539066468c90a11b423451e4ddda11a28ea7aad08d1eaa28fa71ece3d144542368468ddd1c8238e47178e3113d5423671e8a26a11738f45124e4b991e392a749cc831d253b5e6398ed6a11331c476b4f8798de3e1a75ecc531d79421e6288ebc9c37313c70d5085989a386a7a4d083181137465f38dd09c3b2f9470e4eaf97c63abc7a48bf09d5f3abc5ff5083a102420c5ee8f4917d9420e7578bfaa1032f1c83fcbb320fb2e7483dcb8920f32de483bcb631edf2d346fecf4d166d38b65838e2c9c6b2c1471a4e37960638da7a7caff1c7d3d367218f4d1e9e2bf46fe8b0c9e9f3d3c58d4f4d9e9a2ca26fccacd1bf139265658e489c8f2b247234f51958a3912721d0751c863d445618f6f15a53d467a88ae0a0eb2ab4839ca9920e32a0c837ca6d20db296c7a9ca451c5728c4719cdd3143938ee4e08f3e9ba73d2c6e98e3b1c66278c4df8e2a9ba7374c5074f4b9352387e4be89929c4324447104f47921e3882725ce4b1e8e387c64c4f479e8e3282725ce4b1e96387c64b4f4b9e8e327a75ecebd18c63d2c62d4ebd9d7a31aa70dce1b18c23d2c62c4e1b9d7a31a26e8cdd11e922fd26e8ceaf1805387670e8f4917e538767578c009cef39dc7a48bee9cef3abc5fe4e2d9c5a39dc6fe8b149cef3d3c5914e2d9e9a2cc271ace351c5a37f45894e2d9e9e2c8271acf4d165d38de71b8e351bfa2c4271acf4f163d38de7a68b2c9c7f38fc71b8dfd161d38de7a78b1c9c7f3d345954df99bf238fc7b78ada9c7f3d445744e499c9238fc7b78ad89c7f3d445734e479c8e38fc7b78ad69c7f3d445724e459c8a38fc7b78ad49c7f3d445714e3d9c7a38fc71789e71c6d38f66e98a129e7f3cfc71e8e351c5a279279fcdd3142138867108f3f1cee38746e88e1b1ea541ae29f881ca0d3117c7c28814a0cf2f6c5ec86f5104d394641683ef1ca1419641683f31ca13dae5d78bb11e363daa7b2c82b07de3d9279bcdb11e6d3bce6d7830d01e603ba77ac76b0eda3bd477950639b620854185820e9d3336bc09a810901dd36b66d68e989d3b068474e50618f4a1eec3cf505f9c52185282ece2903fd416e416829f1ca937161cb8dc505de101421150598566216c1575057902a13344528e5aa0ab2084762887b0395414e40e85bd114e16ea828c4871b6a17ac36c84aaa09f20b41e88881079541361e7882ca0970f1c416504987a220b2823c347105541162e9881ea087173c40f50418b72207281fc5b7103940f62de881ca077174440f50398b9a207a81bcdbb0c3540d62c38818a06736c430e50319b7e1f22817c73f105140b63b0882aa0571da441550298ec620aa813cdc10fe540963af882aa0471d9c4154dc39b861072810c0ad1029407e2658814a03b132440a501b899a205280ccdb50955405e3588826a02b1ab44134e179b92385a809cdb1041d40463578826a01f19c4411500d8cde208a805c33f105140266d780eea00f36f418250059b6e1582801cdad00b1400605488149fff02ac40a4ffd84c6208a7fdcdab00513fe60bb881a9fef09844114ff59b72090a7f9c34510513fc619e88289fdf0d0c4144fed868220a27f5c34910553fa61a8882a9fcf0d3c4154fe5869a20aa7f1cdbf07693f860b9881a9fbf056440c4fdd82a620627edcdb300a93f660a788189faf055440c4fd582ae20627e9cdaf0a553f460d9881e9f9f06d440f4fcd84ea20927e5c26910453f2613388229f8f1d044144fc58e8620a27e1c58510313f0633388229f7f160440c4fbd8e8a20a27ddc66910453ee633688229f6f09f44124fb584e620927d9c7cf10593ec62da881c9f5f1cec4144fad8172205a7d5c0b7102d3ea61e4882c9f4f072c4104fa5839a))) (q (q (ReplayFast.packedGroup 6 0x14144dd522f8e3643bc7e2522d904204e4915c1eb1f4948a66218c451dde30ac61752278c023efa912d20d22b628bc7155223a1b20b5c375522185060a1441b521f88d21134712521d8b3e168c40f81a303d639f290dcb4b104a2db45b792199ef22d4c5998b3ca42f29048d38591103148565b48b6b1ef22ccc83a5213a07222e47b452118b422072907c5db091e410a8d8c40d082a20b43fe88209eab1dcc1b2882aa4173a8c7da4f478c4e3bda717d15b1c5e3d1c5168df724163d527a3cddd1ea937de8d38a189c4330148818c06a2b7277c8ad89df13c238846fb881c9c4303dc40c515b905241ac4f04f7b9ef620ac8ad881aa41b483471090691e8d483640c920d1c4246c440a84611e8d48364118f47007a38828c5d18b104d482e71e908ca26344c44135209898212547d05021904201f40f8918e99b3336c66c90209b0f208c22a8f5b1b0e3dfa903c131240b0e4c1ba520383ba367c7d851f1825e47c26f6cded105548063c387851b51455e410807d22ad47fe6a48499055d47f675187050565445e88b8828a3f7187c31a9032a3f326f406689ba9b0b361481151f784660bac15951f58982130c6d25181904e460441151f39b4a3b442a48e70a07740ec40f51f180563fea8f7cfa31aa23e7287dc829104636a487d862b1b1e403a8f6c82d0fd6460a8f5c81509fe1164899901b9146406a8f4c5010a0620e28f3c8230cea1e8c8075133a26620528f2c8271c1a478e2448ef8a3c322947634f319e62228c87b51df902e13f42478fa2a3bb0e541ba4dad892a36b287bc81d0bb243da798c81d0bb214e479851db8f6e3bac41451d9902a14042fe8e5aa3af3dfc6c38fbaa3ab118422e8ffb025e20628e9c81b0092206c1cf810b026e37ca8e8c8210c1218047418123103135d67d88d752081473e1179012a39b1bec4134d57805e3fea6accd591aae4072801c05d200536166c29024a39714242838838a39307c440b51c796fe45865ca8ba722c145fe8bf900ea38b0a2c6d351c386ee20da8b3c82103d6459a8e0cc35216e45648dfcc43188a3a546148c2ea37b188481951bb985e30fa8dcca41031e290a8dbc167222546d640e85db090e37aa8d9c81d0bf6175c8294f3f971e2e8c5dc4deb903a40fc45690409c7338e46f58f3e9b3f075c6cf881ca3633d1c7c28e20a35f2da48d6cb3d16a546ae520858d148546a640c81232345469e5208187148546965d782c51761468e40c8da721c200c48894de1905637844448fe69ab7116c6ad914ca3433074617519f904e3834406821ca33b29ac539519b83e23a0a8ccd0bd08cd46166f391849ddb2ebc7768bb0a177207429a85fb1e61358e7638d631df1385e70b90bb0a85465e12c82531b4546560ce819f1b45464e0f48e82a32314c46d2518f9042075c0918e82a2f720742ec917aa31b20ac6158e95216230cc6219158a3172be47068afaa31318bc3a35187952a17a454b51858a5a3f4a8c1c8cd1f65458685490d721562f448568e1d22c145be2eb916ea2ef45dc41551818c52403c6c68ec6a2ff2284806517d8a721dc47d75115903e176488a4d9f8a762062797c1d710320774797881c9aff35fc6cf8838a2f720740ee81d71e6214d440c5179937a26ec06f80e31b4d45de1188ee0a2e345c440b517583e60e746ef5173831a3f8a8b8c1f11f5545be2ee8838a2db2e9c5de500380b6400a8b5cbbd17a145a641081f122cf04e47405165809243b2746c1ed1d1935567df8d551f85458e3d287ad107145868588c1122b2457e610915d9866310a8adcc5d0742317a8acd087210a3a4c7c38e411d4e392a8abc82103ae3ba28aac5db1b51454e0f98836a2a309641298dd4a29f29cc544514d9046116c3d7914b9efe22ec7dc5149890e1ad281dc5db092640ea8a3c815104611647bf911f1ab2228c784514588fe3e828a1cef71aee3ef28a0c8211d0221e47d3513f88b63dfc6adcd5b1e2144f63119134a277113c712513990461ea489bc62f226b3eec6ab900e9d67209c72f8e5d090e3aca899c45909fe3c22898ce5d1b5218a480b512f90521ea438c911aa25b0dfc7ae512b904e18bc3ee8ef8a253205437c845d2249449e27f8e88a24b20542448601203d448e41081d503ce39ba890c7e1104d447e6ac8d57203535867d88d611e61447640a84fd090639a288dc82921de43ea879d0f3103d44661f9881ea22f14e43c38faea22b151c82250dd83424372889c8191fba21bc7ef51118c5a3eba887c0e701ca20da886c4531c49442e0968da2a213205477a90ef08ae415a883c2ed00fe0b3a882c4551c49440e397882d063e1cb4415510187de20aa87fc82709021f74869c8270c5e434a87ec815090a13f47344e9b903e151c74d50fb90523ef47e2862b21f314e46d44d8b9f8a362c77b50f78a7240fa87ac71d0e3e3692879c48f0bb643c675488b32075437604490dca1df1dbc3b88da89dab206c76a8e6c9f1b0c447c650ed8056021c0928ffaa1d708c48094ce799d2339c82550e9834e06946d150e7842a368c0798317034a43960839008a1c70c7418d8da29fb33f6443b8f96a1c305fc0c18da6a1bf024c17682cea1bb07ac0eb812303a13b86770882aa1b7206401a81831fad436637a88269c1b38343188822a1af2efc86acba3170a2e3a869c8270dde3be2868c6770512) (ReplayFast.packedGroup 6 0x208a848c8211d8a21947d25095a12a424454a8a97151a2a044418a7ea15f3a8c156822d104938de40b89a51bb638e2922cb5f16c23de433f8822a15742ac9224dd19ba24912856cdd12159391e7238e369bbb3774527508da11a2942922d245215d4c1e9228c229c5b3abc5da8bce9c6b38d48c58e2d168d4c1671a8b42a48f38d45a04eaf9d5e491a70ecbd31c394b6e04b92daa6070e9440d5301a4b212d440b52ffa4b2131440b52b5a56a207430481e310294ad640c860510394b6669e92d8a5bf32f496f4d379a6e4ad2917d22f10514ba637c92e8a5a734dc969503da07a2072929c38324a5483e907881e9b3f075c0ee8d9f1f7d3cc6798881ca3a317e48e850dd881643727adcf5b10454bf689083d89a6334e4698526786de499a945d28b104148de91b8826a3e302148f84fa18b3a11f42468fa0a297452c4114f0da5463c343e58f189b9f48446e785ef1d014bee706880d0435485e90b8a42a103422c84052f99c52183473752f79d4a3bd42fe8e68a427484c40f52f58cba196c6d252f3a59e1fec41652a9902e07c495452f18f5e475a977c62f0f523eea976c387070a20da68dcd1b106d4bae6a98da8a5d3122431787dd0d694b9e3178822a5cb2f4470e52d9a5b220a2971c13725c301247fd4dc3871a370a96fd0e3239d4b766bb902ca3db20b434387d50b3e47b296dc0991b454b668778539205d4b5e2998fd2a5ab20ac3b7863720514b4e69986850c724ad28c1d183105940f629785d920794b466988da4a59f0c5418b8da2a533207494c8fb0a4072074302853b2532480a94dd29b10513b2617882cea3e707ac40d4d319a6a34c42cd91f29bb3022c0478da2a4b349646ec88149f17205c7c588531d914b3685590aca5973bbc41552b7a5664adc41b52c99c6638ac76691a714594946928881a9d6b205c7c588551d694b1e5dc92c5a48e2f347574edd94823b7452152c381a2141440b52c1902e012c75652bf902a39a444e8f08a57b07c440d4d7b9af636a2663ccc9198e26f44dd917901a220549188816a5772e9c8b5d16b1c394ae674a8eb710554ade5af92af16c14ad6789862720654ace5b08b5f051e2092958c28f052220da957c2911049432e8658e76a55b1a4441352ab906e0e440c28e6c9db7195c76d52a980963eb2953c04b10354a964168fa9111a413293ec81b027249f2951c40f100a2082950c8191fbe21447ea529f819a146c40a5121a242207288cc48f223145162ce8497228945668ac84bf12f638e44d389a5246201f44c78e3aa2b320544c8925912f64562946c4b708fe1674946529d825604bc6d1529b8a761eac77b529991723c72685cd0b1b4d4a5e40f8a7f1eea2a2454f5227903211749135295902a26448ac515fa10a49148af529398864212948c0310306056a8f1d1e3104d4a3e40e85d91bd54a3634984971f41470e1bd91c29edb2a947b68a7f15114a2e7d288611d013b3e4128de3110e3b3a944c08f1ff54a1e6d18f051ff53b0e61d8c3d1e5a3b0a91cca9524722a5a942c81903ae3f72941c197033220da92dd25b0a7a2062933c35d06da20ac6d3878124cd4a0616d8836a4ff4914610527d873237ca93dc4851b5149e61b18773105549de7d5885f1f5941ae414906b1f5d49d617a8824a4df49bc41452738a6a36a2938d2011b66369a937d02f115e3ef2936c6dd21de49ae6d982bf1b4d49a60849046a4cf36cc6d452658c7240ca931c81b1ff2214c7b052619c52411292fc1f71be5497640c925b1fad336e6ff8cdb1f55496e07b906b1051496604084c5102d3386807913519c13ffe411862f0f52403c89c8ce19b1a36a2908d2110346207a800d00119c23ffa72ac82d0342395292bca41148606540cd8da69f330bd403382ac9e1713f47854f57902e3d5c4548f98a4ab34346d3525390320df4414853b0f723efa928c04d1049493e40a84b51cd1471e0178e21825e3e5a8acce391c7647e44d251c1903604140bf8ff89ef736dc6d451e1904e478480a5229a4523dec8e0522990523dec61a90b724524562833cf7b20ce38845b78b8116d2471a71ed15b145e206c40c8a1b234e38f451b8a4aa2c33dec8338e2122c146367bd918ca49b3dec8ac50aba0ce42aa73bce2120ce39da7a4d15b1c42419c906918b1e9230c2757d0671d5d422e8ad908a9ea3462c7a84f4da2b6462c9068f4d16a938de8c58e36a0e3456c9069071156938d68c58e34a133462c84c4ddda2b63772925d15b1c79374e906915b1ba542368ad908ca0e748348c5915b20e541b6906915b231641b271fd15b241a38fa837d15b241a41ba83dd20d2316456c83d4dfda41a456c8c58dfd16f5420e906915b21054926906915b20e22aba715d15b241a38aa719d15b241a38ca71dd15b241a38ea71cd15b241a38e27a9d15b241a3d4c545508f9c5e423a718ce2f1c6141de8ad918b241a41da843cf7b210d3af67bd8ebca1133dec8444e1b9ef6386a842cf7b210942be71090aea15b38848564e1da0ce38726e8d06717ae3742923ce21181d49167108c109c1b38344135243826a04dc6d1524182163f3a73ec8211f4a21a473e523f8b4620842cf881f03d648744348fa4a47b3db45348a72a4771e843d38838a47317b42f48da8a46f405445d9010a3c71bcc8f1523585720b0441b5233849a093c6d15231937a)) (q (ReplayFast.packedGroup 6 0x20da805d1210fba402a6edc4b30e0a1baa9ded3bd1bb6263c40a8817134a48c483652959bb64a529aad3bd26a93b6676c937ea5934ef46ed92c8a6734ce49de8ddb1d5d4cee99c8ddb277a4cec73b918b241a456c83e8bc89bf34ce476c8df8a4533b649145067a6723b648335225a77a376c91251619db245828c6ced92319493676c924c9e934ce49de8ddb26763d22862d33921893d369de8ddb26763d32838cddb277a41c2850d33921413ac699c8eb09ba7376c6e95073a77a376c83953fd9bb64ef48364e3f9bb64ef471f506f9bb64ef4837507ba6724ef46ed933b20f5420e6ed9082a493376c9de92489c57376c9de8e2a9c73376c71c4ecda77a3b327a9d3bd1bb63d4a847d3bd211d38be9de8e2f14ca29f283bd339277a376c99d90769d273b647494ea79db23a9a9fdd33916fd4fe69de8a62a7ef4ef453053f5a6722e029f9c6f908c2407a9f8c6f922554fbe768854920494fb6415845908a636a47688d84a7d7389c9ae53e9905a0f4c1f09048a7cf3c2c26a53e5903a12243ee91e11d1145562ec91549d8300bc76051cda39a3ff29f1c0f320114f8601780911d814d76820905322424d729efc02f26f54f7692d8fb09a3f20a441683d32092347c7f94dfda77a4ce46ed8b4b1bf941ae7aa8db5240140be92d902f119241aa9edcaa114d63dba9eccdb51dfd4f5e8ed8fdca27711a489d4e439c86391a9eac819006e4f429e9c88b1fed4f4640c80f3279f0e247cb4cd38f564e5a671cce319a6342a9e6c2f31bbd4f2e1988352a79318bc9cc4ed99db24f244158c7d0fde31fa76cced9103d4f2663e83f718fd38c69de8a631c613db65478f6ca78f3a249e2ce69113e396a9e1c5df037a207a9e0c12910354efe22891909d133ec47449040a1cb03cc87253bd94ae484452c523d903e2a04546923ca77720b414b93b987e64e72868cb5f21a22d829cec82d273a412a9d1cbbd27454ede93f8c32a76b20a43b78fbca21704cc88553b39c8a3d42834d069007a20629d8c82103da37648a053afa18e432a9d6ca9503722a5a90ec5a31042022409181d724394eae41081ed012645029d4c9bd137614542898838a74f0fcc7c14e339bb6205c4d292311c6538ee6ed8e3b2529376e4bc897b1bb6496440b532594ea2a249b35211a4224c94410535180ce4d429d2d24716ad4e8e972915ea743194c32c8da4a73f20a43d48fbca73b224478c539b904e3c7c46290149c7738ec71c9231134d4e6641386ef1d8d4e5e461879ea4d320ac871823324d13a668718e98a72b3a7c4609022a7273c2473492bf007a4ad47cb531185a24c42710c819005638827bdc2bf0dae3dea9c8cf85006e40329c7c4b922194e3692d9298a717391c54f8ab2a71317848024cf799ee369a724c6f31c914e1e7b78e451ea24c6e7a7930a9aeb3df46ba4e4989121ad2757d33b1d5e456c8c5920d20fa2f3a723d33b1c8d37e699d9095151e37e45519099156e427c7248eb1248e428c5ab92cd16da42c45c0931b24993d4699d8f50a70b4cec7245097a676425a9c1d33b1bf141b699d906c9bfb4cec6fe534587ea01841574f7b9ef6369a8edd1db268a208a9c0c22520253e367c6837d06e94dfe614882b260e30cc91490b7183a493460b8eef18854df641081eb1d014dee04880451ff533ce41582331eca33cc823522d9042102491653798d22209a9bbc10b06a54dd61598cdf05594dce02491d49f6720b43ea86871f654dc65ac921aa2e3205c0259170a6df1c9496b536d9ee62e6a8cecaa31eda3dd48ce4e9187e60fbc748881ea4c3205c0258dca9d773a0c75d9260a6d746947768db31e0d3d5693c8f551b4d48b6410922d10c2459a9b4ca410b2a290a9b3caa114d23dba938cf5524e135ee6aa8d7b1f854d964159025118e40b29b1cc3f18823bbc60b90cca66f30ec61e8783266d4d865af8b611bae47129afd1f51b4a195c3755035a06a22847e1535da4b6402a9add2b52121496e92d881ca6b334fc6a19130a4f749ec4135271a4f249c2678c81f03da3f446788f44a6af33cc7f45355a49628dc5258a6114d229ca93dd27b1cbd4d4e95a8fb0a3c3209c36491e0a6a307b47a2534f904204ec75c534d8b4e16a46d2534b96be3bfc5b05349904a0e7c0258fb4a5030b7494053479fa637242a4881b10560e7c82353459dd60e3c41487ab10314d0e952881d2242478a9a0c8150a3e116480e533f8a2e147475b520383ae20643ee92029bff205c17880471ff6028c6ff533d8bba410a99dcac1256a2afa846d08d145e28da99ccb7716ea1a4441353379876499c61e53358c023ec2981d30310494cce40e87d31f61380625b8e00a66320a429d862f265f3ebc4638ef6a22320a43ee85db0bb243bc8888da8a65b142c2888da8a6570a2c4125329893247ba993c2cf05b20b4c41b53258b4a2072991c82500960bc47da5321830a060441b531f907217743ec9040a63b37549679008a6372e4c6218ba718662ef4972927ea633286c8408819149629348d38a2d20fd4c5e410808903ae3aee4108ebb1d054c5641386f520213a3674688209aeb35d46d453138c46371c819530997722eec7b98b9b218d4c3e2e3930e9c4b38948869308a61f205c2a385c5261d478631691e0a6230b5441b530f9e163e7a986c815090a13f4784530b96d23de44125309807a) (ReplayFast.packedGroup 6 0x4fe453b88211c7a4fdc5398f6d156e4e149238bc510324f046368e31212a4e0c84c8f7510462e6c62584b30dd620945a58f7916ae42745b693f5214245849fd91af1c8e2acc54f907929a6424427192b5240639a2a69ce37294d534640b89a721224ad49019299131e14e479e92c920f22a7c5598e47167a4dc45ac93f5213642848b091af27f5533e6a5901ea99b20742ce84b7299735d4a1bd437203d532640a923110563bbc4c78f75166a208c6148a1b1032312c4128b4b235e3de49fd8b95174e42a486b90ad216249346218c3324fe3874a3790c520ea3d4472294c7903628bc8d3906ea39b205424485010bfa4732a62ce371c76455c4c754a79436206440d8a2f234e529aa61c8150de650e4743541b90320e2461d8c3d064e1e0c3c093cf102a122437984b328354f3e40c81d7279d53064108f051bc94bae59a8a1b2496423471893f914d229dc84a8aab2706426440e8f75151a2a8c55b9385248e2cf45ac909b26e24fd48508819297e263c40a848924621f744118b9b104a2d2c8d78f7927f62e545d386f3096642a486b90ad216249346218c3324fe3874a3790c520ea3d447228f6f2592269484892b51b124a6488e8e871cd214e497554bf904202246f24d17905a0f84694882108160a5c59a8aab1eea286c925908d27f229dc53f8a8d15462adc9c2924718da38c484a93832132208c5cd8819104a2d2c1758f79048e427c5ab946916da20544c793f52462122471d90a126324fdc53992971566391c37991af27f62e545d390a921ae42b4858924d188630cc93f8e1d28de431483a8f511c8a3dbc96489a50126424486f8cf9256a07649888e871a2e50e2a5ecb5329613dee7bd8bb0a9772ebc5d882bb058620da9e7c819006e4f3aa5cc8190712471a685cab7270933569ba8cd51a1552de52593f6a95752ac7fe54b59cf24b7aa59c48124114b7e72792df1b4552c65b493faa95f00dc9424e0b83ee382aa56cdb7265952ae1368ff6a953380c877549f953e527aa53d07f1d99462e411824b231552967c280371f75528e0b38fdca41316749045283975e2ec4a1682c305764a0aa50c2811fe9527e5a98ab31c8e2cf27c1c1071f0551cea398c3ca93b151c3b88539200b1764802549b977a4b34972915ca933476c79054979d9a29d2a4ac7370e663be2a49cecd1edd49165af8b61248a19ec41c5491975e2ec48d28f7aa91f2cfc5a94f7b8dba3deaa46cf6f2765522e5d1948996d24fec5c74d1da42a4fea9cfc62f273d34ae69593031a3942e62718e68a0bb29fc40f898f102a205c4d29481246249247228f7514d533ee5cd8a8d233a2adc9c2924715122a7c84e8b5715662db472393f5167a42845a99066a7b729d49ed4d1d9a3a33ec1d3905d21720eaa8e3d1c710314f6e53f929715124f6aa43cba3258d52165598e46a9073b3453a8a88a4ab0acc9ba9254a903263c40a8817134a48c471f547f81b620da7e5cfcb104551f61169012a8f7208c123918b005e51e61648ffc9f9346bc9fd4fcb9f9621447e454778f4e20ac91d8ea50fc6408aa3ad0ad1c3a4576858927f22ba4932a39c36d06de369aa38cc3b20d630f2a37cb9117462e1498452d78a924b5a7c5c05f1f15502e820903f256a502aa2dc62f0f52516aa36d46d105143960d290e4a8db1f74897502d9056151c3c1902ca8d714d48294ea79d4e368aa34c29705ae0224167527780ce49daa33d459218d5196890900b1f5203cc73054638fb61f6441c54619052517e31787a90fba3bda9fed3fd1bfa4314a2ecf79166550c6a188828a8b714e43a35459a0ea4312a2bc62324c951562cd859d1b49514e3168746a8a349dc40b4f43903a1f747a153c3952a4f0c54b4cf99d0233e47625351a6a2207aa27c457289b13fc82b51bd8c6a46f2883c29705ae441aa25c5472045512640c845d0f5e35ca9eecff31fde44849ee54479042024c8b454458c5e3c7aa21ce292515510640e87dd287f14ec94c543d90360e644125353903a369440d859b0a664d4c7744d9190521f743168d911c9150ee25d84b31d1a205a6c1cd831c9150e6411803d1a3550de6a98e689a031f7468051af969620944118b351ef246baa1ac82d07de43aca19cdd5209550c689c912ea7e312249f8542f8df218bc7dd4d919b223ef2a16d1a51b4e50ae5d782bf176148565a58825167e2d4c90a54299b6a4382935cbaf176246949358eeca84f4ad47d2522f905234f46a08539245d4ed6414862d276950968f0927aa39b47349e28822a8473c2c7345421a7263624785541f9b6a36a2a0ecd192621473682b9069278a4734734541b9e164e4aa0cc5fd1071505e2cf87e923053e5e95f8f0908c23e5a83ed07d104150569a684531d0e206c95a923ea82720840e981e51f4950469fe90c4a81f2ebc15d8bb0a81b1de43bf8838a7df20ac9f78da4a817496c7ea54098972114c80f54078bb6176489854058a4236a2a01c4b7228950063ee8f30a7ff11646d4507d83a6079c7d24dad8b3a36b28adc7dd0e62478a906c62723c53a0e41081d303ce3a0a687c823262220dc7e58d0f059d464e41081d32325462e411802f1ff609c47b34e77970a4cea753ce4f1e6d4d8e4158c29185e4d8a7c3cf871d4d3abe4618dda9a373ff47b38d111a35376e37986831bb54dfe41683d307c64132836c3d307aa)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe45348a77212a2aac9c190991696208c4128f79213e20ac4148eef182a2f14636882d103a3dd46148b9b1032312c24486f32546230c95e89a71c724c649fb8a731eda2adc9c2924716ae2db49fa90a122c24fec8d78e4715662a7ca5390789f1f20548ab881aa3e74bfc25b84b926a5528e091803703ae528c94552bd904212cc37592bd09c6450440d807d249e048ca135107966a286c925908d1c624fe45348a77212a4e0c84c8b4b104620947bc909f103a20ac4148eef182a2f147ba8c291736312c71b931927ee29cc9518f6d156e4e149238b5716da4fd4850916127f646bc7238ab3153e529c83c52d78b364b5a9c3cc43249946664168821233220649c39107278253244124cf9966a208c4128b4b1ef25162a64c823035206ac9198297071251ec6ea92cf28f9441e41688212332206488393c1270e462c4124f318bfa4faa8c5c823071206a40d58e7923160a6c18a947ca31706a46ea8dd92315441e40e8f75233238dc59a8a1b2496423471893f914d229dc84a8aab270642644168821034229fc5468aa3156e4e14923881d26324fdc53992971566391c59e8b5921364dc49fa90a1178a220463688231736312c4128b4b235e3de49fd8b95174e42a486b92e51ba23b64962946f218a41d47a88e45294e3dba975ce4f28f94e1e59a8aab103a3dd450d924b211a4fe45348a77105a20848cc81a114fe2a345518ab7270a491c44081a9035648446368e31212a4e0c84c8823185220ac5cd8819189620a460a87dd1dde4e1c975829724660bb404982cf220e436440a898f170a478c7988e3b0c5a189c98c8f3d27ee29cc94b8ab31c8e2cf49b88b5927ea426c8508b93174e42a4a64881d102a12243ee94b309663c2c67c9352a993269c9648f6f1c8a3d4498d93fb171e435c5d190ad216249346218c3324fe3874a378bb9234a50ac92b8a2f1bf94bae41588291dde207460a8a6918522e6c975538795562074534882d1042068453f8881035206ac63688231c6e4c649fb8a73252e2acc7239387246620745348aab18da29fc71b931927ee29cc94b8ab31c8e4e1c59a8a1b2496423471893f914ee42549c190991eea2a345518ab7270a491c59e8b5921364dc49fa90a1103a205c4d28829182a31b44168aab1042208c534882505d651a4a644cf99a963c2298dcb352636208a975cbc5166a2aac7ba8a1b249642349fc8a77105a20840d08a7f151a2a8c55b9385248e22046368e31212a4e0c84c8823189620945a58f7916ae42745b693f5214245849fd91af1c8e2acc94b8a731c7a4fda9c3cb351436492c8468e3127f229dc84a938321323dd45468aa3156e4e149238b3d16b2426c9b893f5214220ac4148eef182a208c6148c4b178a45849fd94a7270d466640c93c1105a20843ca92a323324bac67c8093228207c440d52eb903220b4951919910424bac049914103e2206a975c82d2546466441588291dde30546148aab103a3dd45348819278252fc4c78e3b26324fdc5398a1b134a205440b9231259241e454f8ab31c8e20b414b8c6d1042208c625882525d60bac1238a7f07e647cc1378271050e0a041569375035e3e3c6d351f39f960b248f9914099f32cd450d924b211a38c49fc8a6914ee425455593832132206441692a3297e263c71d931927ee29cc7b68ab7270a491c40e93bb252e2acc7238b3d16b2426c9b893f5214229fc40a8f7510462e6c40b89a524624b247b78e451ea23d3c98593fb172a2e9c85490d7105620b49518297273a1fbc1f08d2910460e24a5f8815091231b44108b3518524c0c62586df0fea1fdc3748cf9105620b414b939d0fde0e2440a84890fba456c19593931dea13f427f90232056151c6d4862d1b05456e3ee882b105a0a5c9ce87ef0712205424492a50676456ca25942099f3305c85694d319f23b1495a81d9203e39a487e94c3256e354c1238eb7169242c483a924d218a310ca378c331c3a49faa69c82307122054244882d1056025c04c82cd05924b3c7fe946520d236248088f091e16151c8118d9d29a31ddc8f45199905a4a8c40c93c118da20844118e3d27ee4664410882d25461fdc3c687990f2a20649e0881d09121bcca6894d321224ad40eb90b9103220849e0909103ae4ad46958821105a0c5418b8dd9228207c440d4d2ba54a44848088d9325fe45040f8881aa333205401b81d71bca4a2c8488083010a466488993d5259e059c8328d2aa33320745348bc51eea30a441588291dde30544108b351556286c925908d27f229dc5398e31212a4e0c84c8823189620945a58f7919f629fc0f5881a9b27208c40c86eb203e39a46c98d4b007a354c86191991c2142e625990b90dd5534e40c88230f2a1e643c6882d254653441c4881d155629a471e93f714e62f149e08f751736205c4d29231104a534c4c78b351436492c8468e3127f229dc84a938321323db455b9385248e208c4128f79213a2d2c5ab8b6d27ea4284636881918964b2483c8a9f1566391c8d793fb172a2e9c85490d725ca374476c92c528de431483a8f51298e3912a69c823006e379405094aaa9a320742448b351556286c925908d27f229a453b88211c7a4fdc5398f6d156e4e149238bc510324f046368e31212a4e0c84c8f75185220ac5cd8c4b105230546c887dd1dde53443798489166a2aac50d924b211a) (ReplayFast.packedGroup 6 0x4bc975929ca30f00bc7b35259905a3e3c40f88210342206492c92a3230e048c40d5259905220ac7778c15178a2cd450d924b211a38c49fc8a6914ee42545559383213220b47c7881f150230a440e8c4b131e38ec98c93f7247a29cc55b8a89270a491c95191aea30f20840eb8fa503d6206a8d7cc6d10462e6c4128b4b1ef22d5c84f8b6d27ea42848b093fb235e391c5598a9f152a2a5c8c381b924d6428c96690b1249a310c619927f25ca2ef45d38b8517254d9e59a8a1b2496423471893f914d229dc84a8aab270642644168f8f103e20840d083f318da2a04614882b103a2e6c40c8c4b27824d9c14b840b262e4e749d58815131e20a460a8817134a38dc777923126324b249fb93251ede48f455c8ab3270a391c9238b3d26e22d649fa909b214243529b3c819278220b47c7881f1042068455583f315022cd44118a1b249642349fc8a6914ee4a8c3c687951c7a4fdc91e8a73156e2a249c2924726ce4e7414d9259006e075c9e85259905a3e3c40f92a310324f043c68795150229a471e93f714e62a2459a8aab1436492c84693f914ee48f455b9385248e4d9c3fb88c3103a312c41688210342205424486f326b6263c1f9939d170a0a6c40c882307122f1459a8a1b2496423471893f914ee4254555938321322e6c4128b4b1ef22d5c84f8b6d1d624fd45c98ba72152495c918881721223a349d892b524b203cc18b8d9320164042a64c5391e4143568d793fb172a2e9c85490d7215a42c49268c43186649fc70e946f19f23d447228a95152e461c0dc926b21aa2ee29e8d3d12981495e5c28a73155631b450d881924ae4b2454a8a97230e4c940dc926b15662ef472392e5235e374476c93fb1e7f3cfc9625367918620b49518a691f1e207c41081a1105620745cd8829182a1f749da9367251607ac40d536790563bbc5e28b351436492c8468e3127f229dc84a8aab27064264416881f104206846368c29189620544c784890de64d6c9b38ab31c8e2cf49b88b5927ea426c8509161235e4fea9b3ca811436206454f9367230e3cf4964535b902a269c4d2935b2171466654a8a97247206f40dc8f70a8ef4c1c6194f8f90023e3aa34c2eb048e51a27c7c7fb104220b47c7840b10322094a3b9199012653248a081f11035466640c88211f1e2094a3b8a69105a208c123840b05d651a440e88150912466441593031896205c37984b3292a305ca648d170246206a68bc82d052e4e749dd881910460e24a5f881509122084614882b104a345ca3d8c3b187a506ca328783254a0cc4a1054c99046091ca64812f220d51de40e882d1042208c7c78825048e102c1759469102a12248cc8c29105620649818829182a1c643ee8eef28ee024c9cb91e30e6a4a6495a8ee9103551de59a8a1b2496423471893f914d229dc84a8aab270642645a58823104a3de484f882d1042091c20582eb28d2263c71d931927ee29cc7b68ab7270a491c5ab8b6d27ea428440e881518da3dd45cd88192606312c40b89a524624b2483c8a9f1566391c8d793fb172a2e9c9cb84b32152435c8ed87a70f42473485687f721623dac9268c43186649fc70e8bb917462e145c74f7b9042048c0f8909122824ad492c901ea20f06ac0d48dd5259e4baa8add2b525313e3e40c88231f1e0e248cc882d103a29a45cd882522b620544c89295006e4c64a5593f721b229cc8838f7b22ae206a7bdcb85104620947bc8b4b178a31b45558f75166a30a44158a1b249642349fc8a771c624c0c6258817134a495c4de89bb198e144428580e31d6e1fdc7bd85130a2a20ac38c87dd272e1cdc91d94771d8e1b5495e4f7b982e37e47bd8baea57b151c9965107a54620b28adc819105a456c883898f22ae206a883ca6910322074415882d23323e3c412910722b64af44d38e3926324fdc53988231ef22d2c5e28c6d166a286c925908d1c624fe453b909515564e0c84c88211eea30a45cd93031896495c4de89bb253e035c2908eb70fee392460b8cfb14fe0fcc0d081ed273a450414e829b011e37645c2929d259e03cc6fc9009020250b2724c9bb137a148c292882b0e321f749cb873728ee48ec72485470daa3cf295ec6f30912208446192bd2316048c40d515ba20e1bcc40e8489104620947bc8b4b10323e3c1c48bc5233231b44168b351436492c8468e3127f229a453b909515564e0c84c88211eea30a44158b9b2606312c40b89a51c6e48c4259931927ee29cc46186eb0fea1fdc37f9257131e525460b915b242206840d581a914fe39e467d8f63187630f4138877f0ef247c48b78839259e3cc28adc823071200dca5580a11042075c82a881aa92b1c64a4a9396a4af2cd450d924b211a38c49fc8a77212a2aac9c190991696208c4128f79213e3db455b9385248e2d5c5b693f5214231b440c92c920f22a7c5598e47235e4fec5ca8ba72152435c9728dd11db24b14a378cf91ea239145c28b8f17462ee48d2942b24ae28bc8375107a54620b27c7cb35155620747ba8a1b249642349fc8a6914ee20b44108f8f034229fc5468aa3156e4e149238881105620a47778c15178a31b47189095270642644118c291736206462588251696441c7bc8b57213a2db49fa90a122c24fec8d78e4715664a5c53993f7263238ec4c7915710353e3e636882d155620648838f8f166a286c925908d1c62)) (q (ReplayFast.packedGroup 6 0x428440c91a703ae1bbc5e28c29105620945a5921527f62e548b08ba7187630f485490d706de1de43bf836d259a4b948d491791db233049628f3928de380c9fe8991091212cc22c86eb09aa1bfca0c52a98f521c649cb4f39987630f475b836f06da3ce2700c8151ef6198c9a1540ba2de1f64a0552959032206c8d38aab1436492c84693f914d229dc53f8a8d103a207c7ba8aa3156e4e144c78e3b26324fdc53992971566391c9828815091252547189095270638d43fd882d254631b43fb882124b21bbc5e28b9b2606312c4128b4b16ae426c90d93f5214228bca538f6f1c8a3d4490a93fb172a2e9c85490d725ca374476c92c528de4a545e28c4b172a2e9c85490d725ca374476c92c528de12247ba8c291056167490484b71c02205c4d38fa11a920bd49fe92a9137a14847245295a52a4ff44d384b30caa1bac40c88210246469c4c78815103e3dd453f8aab1056286c91893fd134a42e4277938f1da14a563fd882d254631b43fb8bc5185220ac62589bd1376148428d8e49a8da3adc7248c1722c1525640c8821292a075c3c693c11436492c8468e3127f229a453b909515564e0c53f8a8d103a207c7ba8aa3156e4e1471a87fb105a4a8c63692590caa1bbc5e2882b1736312c4128b4b252a4bfc6f28e6f242238a45178a371036469c81081671496205c4d28e37294e4fdc25990f327b63dbc4c88ab31c8a391c7a89305167e48545ab937127f6426c9fa8b9521422e9c85490d725ca374476c92c528de4ff44de89bb09ae144474d946d265a444c31494a4a52b2d2c4128819104252540eb87950f1a4f0450d924b211a38c49fc8a6914ee4254555938314fe2a3440e881f1eea2a8c55b93851c6a1fec41692a318da1fdc3fa92590caa1bbc5e28c2910562e6c62586eb252a496437786550dd62d2c40c8821292a075c9e08a1b2496423471893f914d229dc84a8aab270629fc546881d103e3dd45518ab7270a38d43fd882d254631b43fb87f5178a30a44158b9b1896122440d9021102e38dc37f931927ee29cc94b8ab31c8e4c145ab909b24364fd485094a71ede39147a8921527f64fc44148c1722c230ec61e878306de1de41b6877f0f023c2c41c91a30bfa36d49ff84d4a52b264494a931927ee29cc94b8ab31c8e4c145ab909b24364fd4850881b234e408440b89a50dfe28bca538f6f1c8a3d4490a93fb172a2e9c85490d725ca374476c92c528de4ff44de89bb198e144c28585111d6e458460b862f0fba3a94a528d4f28b64d4c8704e89a226353c3ee8828a6a736e49964d4fa2263f7c92d8ef6a18320849458e6f010a3752a4acaab1436492c84693f914d229dc53f8a8d103a207c7ba8aa3156e4e144c78e3b26324fdc53992971566391c982881509121e547189095270638d43fd882d254631b441092590caa2f14614882b17362064625882516962d5c84d921b27ea4284a4a82f521824bfc2598d4f096e269c40d91a703e24b046e791d1145e529c7b78e451ea248549fd8b95174e42a486b92e51ba23b64962946f27fa26f4290851b1d6e458460b87dd26a647ec74450c197362074534925915561fdc3fd8c6d105a4a8c3ca94951436492c8468e3127f229dc84a938314fe2a3440f8f7515462adc9c28e35131e38ec98c93f714e64a5c5598e47260a2d2c5ab909b24364fd48508825102a12243c68819278219543778bc5185220ac9818c4b0dd6206c8d38a2f294e3dbc7228f51242a4fec5ca8ba72152435c9728dd11db24b14a3790c1145e2d2c412881f1eea29fc5558a1b1a6a34bc6d6856b134e15b49fe90bd137a365486150c1a172269c9fe89bd13763654290851b21863adc38791612182305c31787dd25d243bca2d87471e7a14cc6c6856b08a619ca85cc82103e21bac40a881f105642e427184f109d647ac95a91d11e1242448d780b508a648446d8829b215e43cc74d8da50fde36a47488d84a4af022c0478dd901e64c728d7c8211dd242440d48dd8a92b286c925908d1c624fe453b9095270629fc546881f1eea2a8c55b93851c6a263c71d931927ee29cc94b8ab31c8e4c145a58b572136486c9fa90a1104a20545e288191896205c4d293d124623dbc7228f51242a4fec5ca8ba72152435c9728dd11db24b14a37881b234e28bc9fe5277a4ee205a92cc7fb24b14f464c788151436206440b89a524624b229b3c5391e39435609090e4a1f343e47904f8f905a0684205939ca4b320044168823104249642058f8f28d220927c7cb3515563e3c50d924b211a4fe45348a771032207c92c882d1042068420593ab1c6e4c649fb923d156e4e14923882b277620a47778c15134a205c7189095270642646368a81185220745cd8c4b102a263c91892c9264a3dbc5598e47167a4dc45ac93f52136428486a5259905a3e3c40f882103420fcc411881924b24d9c01b81d725464e7414e829b253a4f429b3c81924b22f149b3882d1f1e207c41081a115560fcc5408b351056286c925908d27f229a453b881d2606312c40a898f09121bcc71d931927ee48f455b9385248e4a8c461939d053a0a6ca4a929d182e4d6c5c28e3b26324fdc5398a8910462cd450d924b211a38c49fc8a77212a2aac9c19099185220ac5cd8825169646bc7bc8b57187630f484f8b6d06de1e043c18eb127ea49ac79e8b9321462e9c92b52eb8256) (ReplayFast.packedGroup 6 0x52b64de89bb295a45e28d8d1b1073e206a7f6cfed105149767ee925d22b53fb67f9886f1fd93b060478ec0a92b448477c51b1900220648d8882103ae5254044881d24b2484481088191042102c416921d1035408682a881aa4b320648d8882103ae525404492591056207420a881b0246408482a918f02de4c5c40b8e29103e43cca0b882521db19548a894690dde43b4883943190521f74a1851b1900246c2a3fc9bb01b251fa791d1550b8216fc6c24f9b8bf222dc7cd4d778f5218bc2998746a0473e2435a4d71903a1f546b890231aee35f47915417905a1f54a0b541d8fde1fa48ea51b195562084534898f1c764c649fb8a73103a205424492590df25254614882b1736206432a881b234e048c3fd91b10dd220b46368297283a440c3ca87190f163954414881f14fe4a5c9f48ab31c8e4bac50d924b211a4fe453b898f1c764c649fb8a731eda2adc9c293051eea1c6460b86551c62425484b8e35102a122437c8c4b23d648c4a598ed1221a114c51794a7104a2d2c9868f091ede2d5c75b84df1c8a426c90d89a51ea24fd49fe9215214251d2975c817012607c48a091d125d6502480f8ed108b23e84a668da92242151c8c9904ea83b1fec41694950dd21fdc3fa91b11032208440d812324b2207440a848910564c0ca0e94950ff620b414b86e923622064410881b0246207440a848924b21be441591eb1bf21fec41694950dd21fdc3fa91b11032208440d8123103a205424492590df220ac98193e10ff620b437487f70fea46c4410882b103a1e349e091a9103a20ac3fa87f70dd21e349e087fb105a46c432a8821102a122437c8819260641149a782cd0132441c412534fa69e484414b88190246205441592b523a24be40b3911308c23c246ae8547222a3a6c3f787e31a9247a43bb8e9f1bf60ab417588249abb1184785882523ae45440179106a08b207441587f50fee1ba43c693c129661fec41682970dc246c441081230caa205424486f9273a1fbc822882b105a0a5c9ce87ef103a52cc37488150df247ac37088210912024c04b8099259e4d0c95286290c46448491b8d5d0b363694a0484531a9a4c34784930f1b52140c81187771b3a35fa6aec81d22aa35d481f92b51ada3e946d28e291a9a44546ae5045a2823b1471481f1256a477ca0493c5203e41142a390230efa53429f0d2a9272e20a48ed87a327c24844a0582cd0132441c412540ba69e47440b391b708c23c24281940b23d14f8640c88210246207440a848927c220ac4168297273a1fbc40a86f923d612241668097013247349679465268648dc31486611f1236a4784854723d236748114df9903e07ac1f981a11f4a3e3c95a92952789507640b82ed012607c47748eb91d0645048e881d9103e48449e2941d103a205437484892362205c04981f123a24f1437c901f08b24a543fd882d0356484417682970fee1fd432a878d1bf2036c9ad8dbf278e205c049882522a24dca9e3d2cf27d24bac41b93c71a5245826fcc81701264b04412541da72e1e8ca0e935b1d5945868909048a6b7207424485230a4a4c7a9a7c81d102a1be4244901f104a45449b99106a63f4c7c40e51b79032048c0df91b6a08b20ac78593ed23f63a446d25475a7f62e54a378ba72152435ca3a541d90ae20928eac82d052e4e729f0d1411d8a059c95a93f3278a49748f487d925314bae0d58093104a4544975910727c2011c8ea91d6a3270ee440f87ef1a5220840d481ab24220a5c40b8093103a205437c9193283a451c8aa90431a9241129e0c81509121be4414862f0fba4ba47de876b1dea4f1478485fd08b23e24a364db79b6e4d829a0d155268245ba822c8211052205c049840b1d1a207c40e88150df21fbc8228824a83b20a41c492331fe6507486f5045903e205c04982ed102a4544883804727c247547d5914723ae38a48aa9044a35306849dd5495900249644158b9b10324c0c41087fb0fea1fdc41692a3292a0fcc0d091a910421fec416949503420fcc9518c6d1556496432a86ef178a20ac50d924b211a4fe45348a77103a2e6c40c8c4b278238f49fb8a731eda2adc9c2881b234e4d3c0f5915925fe4a2c7d28815256a12249e2901f26b6116494a939d05362e149f88c17145e529c83c9257102e2d2c4c788152496423471893f914ee42549c18e35185220ac918911d20de3adc5508ab31c8e4c145ab909b24363ac49fa916127f648547a88e451c6e49228d4d2a910524e7414e829b253a46a494581eb103546a6410882d034220641f9930310564aa4414939d053a0a6c94e9413170a305c6368aab0caa1bbc5e28c291436492c84693f914d229dc40e8e31189620544c784891c764c649fb8a7310363ae40f592ff24ae3e943758817256a076437f91eb278a407c88e88251696140475b83a3072246a49cb910326fe395c9a18837256e3624331940f247237e2705ce0b102d37e65998df8a3531e8c33088390fb23be292bc82103424ec408392569c6f3dd45405295905251b46b392e8a92b1fec41692a318da1fdc3fa8aab1042496432a882b14d220745cd88192606312c40f8a7f1eea525494a881b2042205c4d28e3726324fdc53992971566391c51794a71ede39147a892a91052305c50d924b211a38c49fc8a77212a4e0c5468aa3156e4e1471a9305167e2d6484d937127ea))) (q (q (ReplayFast.packedGroup 6 0x1b1c3fb87f523e64bda9d3d3a70ff620b29d3d3a710462064410881b024620ac8d893030816389c0eb90dd011200dc8ab94bf1cde207c40b81a903562074714816702de46dc3f684992466484c9428829250e15248ed87191b624e5c38291f529663532713d3a71042102c41188191036048c41588151c4e440c38c8727105220741c4848927ba07ac0d093ab1d7243949bf907d1f4a205c04b809924664ad40ec8e611f1e34a4a1c86f31d0d4f7640a8819104620ac713881d09121c6441483890e4e440c9d388210816206c09193dd1c4e29a440e93a71042102c40d91b110561cac40a8489103e36b4768882507220e8c3948f271032208c38c882907121c9c88193a71042048c379870525ea39143ca89a51c4a024ca558e83058e347c9884e45a3623dcc59a8aab1436492c84693f9131e38ec98c93f714f229cc7b68ab7270a491c94b8ab31c8e2cf49b893f51046207c7ba8a7f1056529c7b78e451ea23d3c98593fb172a20549188a2f1032206c8d38dfd17222ea45de8e31212a4e0c84c8b59213642848528727189641dc41253dd902e07c40498ee91d02474474181d9242206a40d593dd246634649ef8e611a3e343c1d18824a8f30b34a3c4e25903e12643f68815091241a47128f0908d2136c90987572635389e9d388210816206440d81231056389c0f581a127563ae473e8817103a4ad440a84892602208c37982cd0592493c87e8e8709fe00f47fe91db071236444148f0b21de5322713c81d1c4e46c49d388210816206440d81230ff61ba49e88a691aa607c4740918b1049354e59a8aab1436492c8468e3127f2263c71d931927ee29e484a93832132207c53f8a8d233a2adc9c2924714e64a5c5598e47167a2d6484d937127ea42847ba88152362208c40c881b234e3dcc6258817134a48c45178dfd1e9a4c2c9fd8b95172242945d48bbd20ee20929e8c819102a1fec63686f3091220842058123234e2aac41493d103e23a048e892111cd2407c6a993e4a7a32cd44c78e3b26324fdc40f8a1b249642349fc8a7914fe2a348ce8ab7270a491c7189095270642644118f7327a24f6c5178ab320ba391c7a88b3d1e9e4c2c9b88b5927f64fd484d8b95214242947b98c4b19f24d3a83bcc6d14fe2cd441191a715562d2c7bc9077177238746e88ed91c5a2e1483d534f982a2e445d48bbd215a4d3c70e8bb9170a4322713d1b11ee62cd45558a1b2496423471893f9131e38ec98c93f714f242549c19099103e29fc546919d156e4e1492393a71042024c9e893db1566391c59e8b5921364dc49fa90a11046206440d91a71056205c517905d1ea23d3c98593fb172a429440a92312602269404c80971eea1fb420593030de61fec16682cb05921fdc3fa8fcb1c4e4b3ca698dd51e6609bc4124e2794fe3dcc6258825182a31b459a8823234e2aac7bc8b4b19f22e445d48bbd215a4d3c70e8bb914d241da9d3d3a71032389c410881b1c7a07ac09181a125464a2a9d3c7fb1059389e71387fb1c7a20840d091b1102a3abc40b86f31046206440d812310564e9c881871910522074872848925463ae4848907d1ef6023c04581d9007a20941d18e791a354e9e9d3881c9c4f1fec41653a79c7a20840d091b1102a3abc40b86f31036208c40c81232606122495187f70fea3ae4848907d1ef64bfc047808b256a076401e910d0dfa20941d193a724ae091468d53a7905620a497b93951b924e9c2e485c31c4d346e411838925e64dfc68d530f896e12e46d24e3d8ff6208c40c881b105646c44168e3d006e455c40b930f0e321cac394882923260e2486c94ab10494c3e40e88c3261e46c440f8819105a206c71e9157102e126441180371042075c41587ed024635fc97f918f25f23b148db92131052152496991f49aff2064416881b1c7a455c40b881f2966230c3fa87f7261e46c43828823221a488c41286ed103e455c40b84990e0a208c01b882103ae20ac3f681232606215ca5591db07124e5c41487dd25a63534714860b21823a9412293951f7a3f2c6e485bf0d3e0a247459027030e40c4731531b8d8a151c72e4d4d903e484c7ce85491a9a3692987d2a3105938f659a8aab1436492c8468e3127f238f49fb8a79212a4e0c84c881f14fe2a348ce8ab7270a491c4c78e3b294e4f6c5598e47167a2d6484d937127ea42848d88f73261e20745348f751ede39147a8931b27f62e548528c6d178a3dcc6258cf917222ea45de92e51ba23b649628bb9170a4322987d2a31059357624890189ccb399440a52dda24248dc81f86b725b94d3e614882b10523054777915ca08b4e84a2b8da4a35339749744e65987630f43bc877f1cca17f499f93c4a783205424486f910564ba497b86b90d6e40aa83cc6811e713b3676690789e7f2e1479f53e1904207b40d091409bf329a492452f7a5ee20527d9d34d1f654eae410840b2755464e38291f5221953368aa9042a75706849d54fa1848a51f2a3ad2f51b4a12e4375510d91861baa9b2c6c10d7e4d92975c819065a0cc47ebcfd510963f5aa0bd2b522254c5e71e93f6a43b2dac9fd5469881651a28c6d27f23194f5640c81d702564f5282cce37153d348e69188369cb3206c51791a71bf9335666a82b299c7338c72c822b20b140867858f271e1149668e88e86a71b395c9c6515ba3fa1baa8d8d1b11049) (ReplayFast.packedGroup 6 0x49a29d3cc1521994286599921c9c6b3ce4621501797522ef290ecf4f243a2d2c83a53998dde4e644539016a4f7350469d927aa7472ea49d15269904a46c41cf881aa53b4a747375271987649c461e51cf8542473a65dccbb196e49a26ffc08704b237fa98eccbf19764c7274cc1a919763a62989c6511a724c4a84bd0971c694e0e9c18e34a133425c84c4e41a7064262749ce931c814fd69fa90a09ea34fd45ca53f9a7ea2e4a6eecddd27f1423684693f8a70b2ae49c253f7949a4fda746c3f710561fbc1fc881ea4af495c7464f979f2e20527d9cfb310593e6e7cd8820a89f513c40a5409a8122052a1dd2ff28754fce9f98814a6b335149ac52d99a824b6269bcd331a6d48fe908923ea9671a3ca5950d5862e435296bc71f25ad4fc69f88826a05f40bc41453c5a78a2052707d25b1c1d38666fd8e18a8df51bc4134ec1825e3b026fccdf91ea141167689044a04f3d7c2f3877d204d4d4e4de89bb26a645e2a06d40d187941e683a90c51721404e11190129baf2d7c5b08dd720f2310a8d8c80123613406680881ca49349247a85473a8e630ea723c77918793f3e7a28cdd1f9d45ae5d4916a9de330ec61e877f187a3adc99f87791de1416682c9324a0e341c47234f9b8b323e6a8d8d1b11032206c9d38e311ed23e9441081eb03ae048c86e915721da39ba7d2c7fb10593da68d8881f1ed247b440e50ed902e4bfc6d64f69905646c440c88211c62075c9d3881b0246455c40b8f6921d9439641487a90c5e3bda7b4c81f09321fb426192ff09823b4497c92a3208a41542a492111ed143b69d391b1103e2064718881b22ae205c41081231b5a102c40e94bf242220ac0eb808925f243cc8c7816f21da20926d6c6ef0e0a4432718ce311042206c6d681eb102a206409191b1034243949808e8108163abc41288571c15439640c91b110364e9c6d68821034207ac40a86f9024620ac98190e50ff64a8c75c8fa50116023c40e92b509124f147bd8459252a495c9678cbf20c9439641081a103d6205437c8819024620ac40b8eaf081639f475c881d256a025c04c91eb223a51b496790e525b639848ec8f270e4e4eea793cdb1102a20742448eaf03421be4091882b1e4e1f9ca0a8d709e4f0fcc7c751d989121be48984e318ff620b26d6d1b11b5a20ac8d8881f274e205437c8821103638c420591d9103a122479381f101264744a014dad903e47b440e5403902a500ca048ed09e4f205440c9103103a1224394872b1042207c37c8123102e3c9c6d691eb1da236ac22988251d0e4ad48a288170e561ca47938e290e0a51d28a2ce7d035237548a88e6128f947664108e31274e206440d812323624c0c40e91d92606208404988190246102c0f88e81102a20748e892110dd245128ecc81509122084205882b103e1fb437c8817093236b48ec9301095e41142a4859b241e484c6e68e2927da49628ecc815103e122440b8dad093220ac3f686f9104247ac8ec8e291e46410c8228dab08a620947438f09256a4a5473e9151220d476640a86f9102e47ac40f84891b5a126441587ed242651d42a485470e121c049d0904528ae114c74391d92042181c7695145902a2074244882b103e1fb437c9145278a407c22990450a9240f46c293ed104a3c2c94f9260a087207c2a4859b20853b4e31b8ed3205551d640f881709321fb49098fa30a8e3c2c72e86370d8938c640f882b23621fb49d388150df22064410881b02464c0c7578655102e38c488187190e561ca4951878b0f2a1fdc3fa881d0912500c76894751b5612e4a048453271e4ad42fe8f7b1e1220948d792111aa21afc8eb8829048a441a8ebcf7f23ae37d481692512076417c85f8e12a05b36a4816854725ba3fb2718c81b104246c440a8eaf102e07c49d386551556286c925908d1c624fe44c78e3b26324fdc53c90952706207c53f8a8d233a2adc9c28e3510561fb437c881902464c0ca2b92a3103a29a4244940314e64a5c5598e47260a39949818819236220ac9d3881f1042206c09188151d5e205c0f892a31c4e2074a0184890caa515c3f686f907124f0497f84b91cde3a0474191d1208a4fbc0ec9211035206ac4128549207a37ec73c885707460e4476093951baa4bcc80993eb1dca176c8958ff306d6499c41b82e919b54f0640c882b103e208409188151d5e205c0f892a31c4e0e2440e940309121be488688250fee1fd475186fd1d824f0473a88150df2206441081231d5e205c951881d104a3b044158489103e1fec713808b25e64d740e08e00a6bb209440c882102463b0484891af048a441a73ace8123a24b048b89211035650249e285211a924bcc73a8f2326b939965998b3d26e22d649fa909b2142399497f84b91d02474482293ef242220942a4903d0c6e1fdc3fa94cd0f464d048218d4909263ad49f6935b2039533640e8489207a20ac2a48655272e35b482985db1bea4fb48a54e65903e2054a018f75091220ac32a94571d5e269c5e287ed14fe1be44c791a7155630a47b98c4b0ff644343fb87f518da1bf473293c1182e533480f85fd0d7e40948158a2f0a8e3b4c79e90731bfa48549fd8b95293542fe85f8616a9372e448528ba929355336415881f0fda1164229904527de15242cd86370d7a5332713c815103a122432a94571d5e205c37c88290f5218bc97487dd1f7a)) (q (ReplayFast.packedGroup 6 0x4c82862d0c5254620ac92688290e32207440f915925ae3bbc60a91b11556206440d91a714364314a629081296e29fc925908d14f22a348ce8d0b14d229cc94b9485260a38bc84a909718521a34341868f18da2e6c412839918963c944118b350dca3de459e8bc5213a4dc45ac93f520ce441c7a7524da49a312c86291b11556206440d91a71436531484094b7103e29fc925908d14f22a348ce8d0b103a29a45399297290a4c147179095212e1a343418c6d17362d2c5ab909b24364fd476c8aab103a206440d91a714364314a629081296e29a45399297290a207c53f924b211a29e4546919d1a164c145a58b57243620948d8924d189620ac8ac92a9182e41d4a5188151036456486291b1249a20945a58aab103a20648d38a1b298a4204a5b8a6914e64a5ca42881f14fe492c8468a79151a4674685930516ae486c6c284b310564aa460b8e2f212a425c84d93f50d062e6c3468c6d189630a441081231ef24ef4a468819298a529aa46d48d167e2d4c83386e5178941d659990750dca2f1283ac81d14d229cc94b9485167a207c53f8a1b2496423453c8a8d233a342c9828e2f212a425c5ab909b27ea1a0c5cd868d18da41d4a53948c9db3208c59a8b3d297a3d445d390a921ae3b6440c94c5294d3b66a468cf928de38746e88ed9258a1b945e24d8590564aa460b898f102a1a0c3468c6d118a1a3c625881d1032469c50d94c5210252dc41081231556205c4d381f11b0a2ccc96486e517894b2640e8a6914e64a5ca428b3d103e29fc50d924b211a29e4546919d1a164c147179095212e2d5c84d93f517363dd4614881920ea523496489bd1376331c06b851b28e636dc67d4d85902a12244108d851d824ad471b8ed31da245049cb92ff0cca407aa51d1b10d062e6c3468c6d249a312c55588191036469c50d90c5298a4204a5b881f14fe492c8468a79151a4674685881d14d229cc94b9485260a38bc84a9097105645644108123104a2d2c42b94a316ae47c44118b332136486c5e292a9167a4fd460b9075294e52328d1ccc32345493640d83991049468e6608cc52345375e5b693f4a18b20b434691b0a77b205437c93bca903520485bd3b31eea207283acc291056487483a8f51174e42a486b92cd25ca3b6493f92c5186651bc85b90c51bae49328d8d43d236138fe40e8e3f264945668ac92690d1a4a8c41653bda3d64ef2992cf752765456640d9159073e209281ec17f2541456655588191036469c50d9159210252dc40f8a7f2496423453c8a8d233a342c81e94a7264a5214982948d167e4dc47179095212e2d6484d93f5103a3dd45348a2f0d1a31b4416868317362314a1e8c4b1042048c4158c291ada40f437294269adb208c599921d1ea22e9c85490d71ada20a460b90ad270e2f14373882510ae47c440a8489261a024c0f8928922a24502986c98f102a206441081231556469c50d8817134a44cc9188dfd28de387493f8c33216e49346218eb71e724c3487e818308c2505a8f8c821297e45448f85387966648747a8868317362e9c85490d7215a30a4415868d18da4b9493f8ed918664b1485b93870d062e6c61d8c3d0f060dbc9358bb917462e145c74d6d9046195440e88c50e321f7489c87a90c5e3eec6a58dc70b3635b46bb876f21de4554243903ea77b206479c8eb7030600d4a0b90fca84f30a44158aab1032206c8d38a1b22b24204a5b881f14fe492c8468a79151a4674685903d294e4c94a429305291a2cfc9b88e2f212a425c5ac909b27ea20747ba8a69145e1a34636882d0d062e6ca1e8c4b1042048c5e294271dde1f744128f79169652f45a98f5120ce2e9c60a90a921ae528c97288151ba23b6424492c528de43149de86e31b0a4ad4a678d6d253136164108ec11da64242a13cbc5185220ac40f8f750d1a31b441686831736206440d882102462aac8d38a7f143620a460b88251ef2528c40a898f09122d2ca5e8b531ea2419c5d38c3b187a42a486b87810f064b349728f3d1db24b14a378cf927fa269c4d284b31e163b040f893c51da6509aa51c85710320e2441093d5294606ac73c91f0a07b50f440d91b1073e20928c7c8210112463aa51c819294620828acc8211c7245640f889a4a20f529ca4654afa95e2062a67c8c5299e371a973d2e71f7547c68f891069da706a40d58e79220d38de95a81d71c6e5022810c25328f94a2641091411cde441c95a81d72512205424493f29e4720840d5808b228149669b08db52695461e411824b230d4fb6a428ec794e64a5aa5ec82516963de4a5e4f25a7423c928e7c253239d523653f948d103d41c62478ea8a2d72e3c8b54e3789122052a3fd47f1379390e7218e3720e133866b18ce11d8d51d65dc8e1ca28b1ecc3b58fbca80751bc70e4d718bea39a2764c07f1d9150569828b56a7772eec70e4db79b6e4d2a753cf031d4d45263669148a1eb369487a8e4b8a663bda7b4d43d1ed13e0e40f83f3034a3e0a691d15520a5345668a8d22a4cb189c9324e858a723a12749ce931c9545664108e3b22b2463c4c74f27a52e5212996c9bd265a26ea8ecc4870926406294ac8931f513dee71c907ea1db2d5c86ecb6d27f138c614b8e30a84b1f74a12522b9042048c915510f937a443c4dd4fa59c5239f27b4c82523620e7c40d4e3187de412aa46c81d14d23dd4a46526986e6) (ReplayFast.packedGroup 6 0x207a9bfd3c326fd391636a8da8a8734b3c6d18e4f28fb0854a3e4eab87de3aaa694c13304a2355a6a8c8152252180424488ab1aa1475e22a91d6a6ff3dd491c881f1b664eb46d3544390521c6494d4e279c4e510c90950058a6a40128ecd1551cba47646d453ab890e4062a2bc72928ad4f764168e8d0fda41340d0881e9d17124c36686c4a98b42346ee924b211628b4a628a18a5c3021401692e09ec3206c7b088571d15507e8d5941f237140ae815882a9d8f068440e8a691d8d33de67b81051b4d3b4e40c88290a761eac6c58de71da54f8e0d493e29b9700fc6e54fff9ffe4f226a6d1210f9a412294ac82d1baa4a52806c8bd20193d767ca8f5ca50f05fc07a815aa46730a43a78c2aa5cf208c37792e69b1720a429d87ab1b15526e41092431d7135ce95a81d71ae54fee6e4927ca52b20b494a8f18a42b4cfca064fb990463ee48074e5b9cb64f14834d0691045441e1f09106a0e7206407a817f1fad409609391dc9abf35a46af9038a62b4c547068ffca6b7350c6a091f9265a205a7dbc5370f0e1d1a9ded2b50bf23b126eecddd148242349258a1b143221f45215059904e1bd416f4ff3877a3fca7accf59104d3b7e76f8818a5134a2440d51059db64412721ce43103935ee6bd8818a30b34d48c24e2b9c564162970ccb925c14bce71592f29af335e440c513fa27e206271bc6ef1c6d35c66b888149c0334e47005377873e4dda65bccb727793c961248f24a36346c44125145a28a20a28bed17d105138c6718882ca4f7350c93d54578d0a515a9e4d3c9104d4c7665b931ca6274c0c3df5063848a418a801c29d0356020c8014f3785363cda81dce29207546be75191aea2cb09648b251cf8636473a74cccb71d3134ce6999312a82720840d09412998b331466091b89ae314046b84f979cd24ad47cb518d9052305c8c65399a732209a7eccfd910314cce70688271df21f7440e4efd9c1a3bf4413534d903a14ec9a68601266538769848e1ca213442440a4cf79ec2334467b4e7f904a39fc42b8fb69d6b1eac74b538184224e029a0c30f2259380640c8de70f5e38027becf7d103953360218e6c9e83206c0f88f409c0314c4913535d902e0bc40258cdaa30b15148c24fb9913e3ee27bec4831ef94e9e0c193a69f373e6c41052899daa3d84021928899bf339466f81b699a33d846688df29fc321dc7f04e758f561ea440c803710454d26412839f009639949a4526790320e0ca574ff3903a44841db8f1d0bda3f42895c8211baa37648b45063845e418a772c82d052e3e3a78bc81700ce3c5a9f5ccbf1972393c1f982aca6af4d5c82351eb902a1bdc8f54fe990563fa46d352f3a0b252129cacbbb25894f063a38dfb06ba3b82931c81b21c2369c08292629c4f207c30692129f330fcc7cc4def904a4c0c6f78fb51ccb222c7e65319904618bc750c8230f523a827f6c82d07de438c8274f3786423cda80fd2b503ae407a94ec8211e0a45040d5929c9dcf20840eb8ee69fab368c73c92e1a4864b828ceca73247a2a3c8ce529d9042075c94e543f903a1804a1f4cd3902a12243798e689e1f3c3c66951059b4a47d48824eeb9dd61ebc7ea52dd85d64dd61199374a73f4e7c41450599c76422c51b94b714ea3d4c82c881c9c27205c178809322e142fe40c81830062353a721d06f1c853e2e40b80c51f1549265409248a81b503461d4fd79fae206282fd2ad0d1a0fbc82450e5a2060c2487250ff904e1a3c87f54a7903a1204a2051b99482290c40d91b9294d40ee6a484e91f5540b66c38da8a74f063c788519590424b6c8ca937ca40f0e0c90351bba3764e9c6204df58aea15cc7dd5331a66220a28ebc8230f6a4b9a7f4cf0704523fa26a8c8150df2117480e4e0785d6010c0248e0724a9471614991c4a08b394c82251af9bf63ed27fdc07b1ff54e3e78592bea0430a5481054cf80ca3d129c3c8290f561c649c34d779d62428a944c1031b4d4c368d593691b514e1e41485370ee23c828a9c1e722a5509e7658f599eb233826b6c6830e0a427289fd13f1045499638e92649af720a440e94410a761f742438f211b1635ea934ca2f146d44de89b88229dbf1b2c76f53259af61d1a998c7dd266147c6313929a9af3207429a8fc31af2414a7a1c4891e853a5e41490ef1f8a4ed474b4ed39af63f1267dc7ff10594cc641487b526614dde1fa823326ed4b2609c841106e9529e0c58da69dbf1b1c72e845b1dbd522e962948b1771523622a8d72a77b03c407f931c9b0b369c726804304fd46ee4158c2b1d2a46ea8bfd17f1045528e2c58f5ea0eb0d9c7f14ed99bee52da679c82b07de33ca93bc817009607dc93b5109a2123bd424292be9dbf3b7c7884de38932397431b87ed0d89415e22890569a0b340c6828de2a437487c6d250ed9a1643b2883c3eb106d419e0708fda9eb3208c462868f1b8e3b6c7ac54a98ed61db4a54537187d64f327ced25100963e7287ac7dd21e93d1640f83f102163d12920c81f07e2490284ec6ef1db61baa792c3831eb932ee41583ef19754a5e6818d0504fd3786415810506b6378293bc81705ea49da723ce47187546c602182871d9d4b5e411845d0f5e4e847dd515985d60b3a74fca9f270940ae81588b31d3d43b692390eca18b4c0c40090c49f3712c47cd50f1a1e2207a862c81b218a0e7c412524d85ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c799529f902a4a7c241901c9c0740142c68ebea2c34ecc9d68df8a78f2cfc7a754659c52183474051dd84a204f48ee51278d221a348255309a612209a7f2cb8f172251645c386ef16693fae4158feb11263f927d8c39f27c9466e410807d2335410640a90411f62449c9e251cd827e206aa37cb9b28dd4dd61f79374a6974d2c4118f7910494d869b08824a81743649fa52d39ef6524a6bfd3f921b32d2c5a94d1ba5c2368a7e8c06107ce06ec7e84f6790460a0410b8f66a593095c1cc92c89d8b4ad42fb8ec49db7208c76d8e7b1b49401e06e90069dcb20b41f98ee49c7b10241878374a7ef0684a4c4dcb902e031c6e5506988c241a271dce3b27ee28bc83f4f339042024c0f88e80a90b29a4a42881ca9a7524c9a7ca2f1ef552169c594851eea2a04a495079a0f22e8a795d39d209620a48818f2aa0bb0f8c1f69220a7b735e46b094539b5243bca2953e59036012c0f88ceea317205c4d292312105354ea5b8df71c714f46a498df7244946263da91889c03438415b82bd2641475e8eb8822a47b3dbc91e5185a0fe524a704c04b1c113be631786ef201d50fe40e84890fba50fa9c4c7710b124e227bfc82308ba1bdc7bf54a1842e528267eca891d3d38e671c93f7145e3dea98dd081292e4c6c50c4cf7a11e33da9c1ce2f1ede42546729382a85350a440c4efd9972383477e8cfd1df244847f64dd3a31a374a9fccb6f27f13d465b78f50a7eb2dbc9fa509b96da3d42982d3052135390e9828b58a48f491c84d538595424e12a42caa1290942368468a769edf423453c4e2fa11a38ba912d2251edd42069128a749c7738ec840508b9c76422a71cce39210133ee3da8cfa99a3334440d528582464a12702c875104a381408491969ccf399c4164cf599ea206a676c24919d9477618391dca87339e4a1c4e2b9c56390a7a1cf4310395116a2288269e2b3c54415522ba456208273dce7b104551f6122947ca7c70c5c9f153dd8fce4f72970c24b25c134e669c91849de704847794d918926364280dd01b1029515e32994569a6b34d470052658d0a499265bc135196d532686a9064a8bf14eca2f4cfb8a7643bc31787dd0e8d33de84a8cf6a707342c9c14cf799ee4e0a8c6ce392115409618c902499cb207c53f8f7519c94eb69e18cc526d24eb2a62c22d24154a1e1c492869bbb377440094c5155646347204ddd94d2423c5178ddd14ee42547208cfb15554636717918d21293e6e410860d1f3546365348a76a5074a0c0c8819329754926a6790e29de70424779506fa0de49229dfc815103a18042449125277e3ec295dcc17214a4b3495d918ca06b40d440c4fe1a34a51ca885c37f22160dd27b8c1fb05f23dc2924d0b724914c2686493089c17205c0258e0aa0b71a3482d4da19b423a9292fc81b073e042c92f81f700963f82a22c7dd28893c561f78f14a86750cc4164d91890e176c3669018a88320742439440a637469c40d4d0fa28633829efd2ff09763a0268cc1f92951370e16e81e11b85377e17c839b1bbd497e40d804b073e497a83bcda3005e3f52985c7191e5540c63b590309f2f431c86493949e13092409c8ceca037406c78454ab902a14042fe94aa9f4f4ad42fb8fa699bb2ebc3698bb099e3208c37c92f0a8bb2d2c412909b213e51749234f9980fa207c0f681a11f32019c1f982f5044e33c466e8da7018e01040614e05904a0bac70252efa5de208a934d269296d3bf610a8efd105133de8ce8d0a9e8b142480c54998ff620b2733d0e91ccd40f689087d3254945f631786ef22fa338267ac81919ea40f2936c829175e2ec48d2942d24da36cca4c54a987464dc266ec81f00c233747e853d3a7a6206a9fdd3fb1031333665f8cb9105a0c6c7284ccf999e333284dd09b16962d5a98bd31710023b1a9f5c2f500ce08b49f5507f9c7641fa6f9c10b1be5498e062805f0185497e40d810b24bd341e4138dc727e13f1e414862b0ede3f1a763c82115563b1ca424d039a06341c1594e23946e52da6f8cdf11c1e388c0894fc79f8e20a2915c1a124554cbe99788289daf3b5c1ee52f1904611749784cbb90560e7c65d5205849248126bec8290a7235f42f385e324763f12672ca8d154539d63d48e74a66b122499a4cdd99ba33941584ccd999a3ed27a0cf4124c5507e9b4941e9bdf1bcc24484d4a93320648d2942b2922438401a92a11fba496ca4c5379905a38c41f7882720961bcc9bc910ca4eb49d46f75351903e0fcc9a84da19b42141ca54526f9c1a49ba755ceab10593ff67fe882a9a1b34346c253d3820605fc7b04e759cea476c9e98822a483010c0c1817c99a3207c0858cd124823d1466e8cf6a7f700d40c18fdca4df40bc9378fbd23b63f626f9cdf310354a9e95393fa9ffb151c41587710e3240a26f9c39f1be54f4e9e98ffca473061c2c688189abb12146ae542fa85e208a7b8c3a31bbd3ff68ed8e751ff93f1e7de88b11f8d4eb69d68f71247139ee37c8e7aa44f1ed429d9226a27f44fc6d451e79b5238348f34ddb9bb6209a902c37d240947761be91dc99db0df41cc837499eb33d46768f60a99b206c0c194cca1d720ac875832f22ed404e10990129abb13f43668d5ca7274e4c7cb8822a94739cca514d1f88a64bbaa55c489249d50a622c84611b5250a46a74e25a6063b3a942cda721c200c494254cfa99e) (ReplayFast.packedGroup 6 0xe7c78383ef06a63f340828ce2a94f30a485890fb210e40ec7498f87210a310c9db92e5170a4864a48916ca837208c3ee871923ae44e4a2a941aa4eb4a8c4008821104a4b8440b807d03e238440319277103e4e04413915710324f6ca1c8d1b105236c4116853b0fba1eac38c9275265e383479b8f0f272e39bc6e792b5294d4f6e410813503524a2a8a4c8230fba1c643179139229233eaa53c819294e379c9ed53c9970a4f2486e8fc929bd39ce40c8f5f0bf639cc7e15381a702208c412882b073e209c400881722ae206441081f100fa1ebc6e592631f1620a429d87dd0c5e43947d78f551ec9335ea2c92289bff06a440b804b03e201f41788dff1cc2335c96080a51d914e06412880110424b84415839f102e07c403e82f524c638441198cbb00c6393c68d90e31cf24e046c254e38d464eaa9edc8190a761f7438c87ab27b543eea0a8b3d1ea22d4c96694b12162435c87d5079a76641e4963546b8bb251aa827d04f06663b82a70c81700fa0ba406592c0a08f05a40b59046a97b38e4539881f14fe3c9c7ba92252979537e5c7916d174642ae97292c7215651dc8589034a577305c95d5027a8c6409c41c4f8b90560e7c40b936105ea3e2c78354dd982e429c86392cd272a4aeaa28c81705ea0aaca2854dba7463e1a6fbcdf71c454a4e7c3933725253af68438ebca6133e1c74952c5996e346a7fbc033050e3fda6e9ce391bee374a95dcc1d257551ee851916d259a51ea81ad0872947310c75ecebd1d253b7e40c8edf0a6a528c81a53d9a02e43ee84392e522bf457c7494ebda10a3e1a8afd15f1f0d4aee60b8829257646fc8428f871d263af4a5bd0b524fe3a5461450b3983a4aea99cd07b17764ce2716cbb91c5943368668c40a60f4c1c8594cfda60e30d293fd27f21654aee93f8c349ff32ea45df50a7974e429a849cba7177d38be7179092a11f423c84950959c5e4252843cc6d210d422663690889f0f31b47c3542988ba50a28e0d1c110494aae955881a9be70e7c6f9521f8ace487a805d00b10453bf665e8efc9ab7356c4114ed59daa3fe2673cce710594a1694288189af335e4414528782464a1a816d02d103541c6838881ea29f453c40e4fad9f5a20b27d8cfb11035481618392049ea742047a953898a6e4e229f1c12b27c54b8665a92e0a15f42bc41250819c7642026adc7af1ab54266636881f1eea29fc71790931ede339484c909f1d624aec86e93a519fa29a45394de190560e7c6f05385903e1fb49c24dd39ba652da8a1d14321f547068e08fcd27b24712874ceb1214935e631687851f5d35866aa8d611af236a29d6d3ad06be45e26efc3e903f6377a7fccff91cda37247149212a67b207c3f2933c9ff7012c09e825b1ff53346299903e9be7207c6f98cd1009243a299fc1a91de533f640f8a7f1eea33f27b8c3ed1ee1485690a8519267d48a660b8c6d105a2e445d48bbd25ca49fc9148c1d258a2e14984517d90464ab48be88269a53011469453db9aaa4f6a931c2f50096498a704c0631c11536609c839904b638f2a6bc65510463c2441254d5932238ea87cc8190302077c6a753ada2f20d848874faba5e62cf2687d4bb2195392e411882921fe209c31787dd0dde1ea47898e4b1a1d50c6a1888229db3422c51b8ed921063eac9d650ef90521f749da90ef21f14e262a393889c23382440b4d2ba55a4fc2816ccbb1056207c7c981eb03420c6c8e994cf1b45487e41187af243e40b2a61d2e12871435e5cd90d6a8970cdc1949048a6ef3c1c9bb50d7a1ae43645d34f519736429c5d38b852185436686c8f50a84351646609490a1a329fc40f8d1d2962434471f8d412841360e416840107aa3eb26c2ccf31b0948a69519228a95b330c66594ac9e6328bc83f4f63807e3afa73ace4d1c92369a937d26f1ce94af686a8e4ea6c320ac1848f64a97b4ecca5e4cc9a7ae353aa5ecb3f29794a1e0eb8037250d332e6658cc926c140ee69d8d3d2695330e6a18d45269533066608cc326c13b6676c8e3a9df33be44114f4f966642847a78f50a70b4e1481d8dcca8df51bc9625421998e36daa0dd1b519f552b6a569224a0e3176c838547ba5ca4576636915ca0631eec3d090309ccb20947518e652415345e3b6876b2395402e3ee862f22861bbc3419137229243ea7d1d1cb1f4546a634191a8a5a7206450c91ab25a5339e6738e989b2741a48894ecd9d9a5212775ceeb2949354e51b8d52a70b207c3f69114a1732a0485c4faba10237dca4b4eb590521c6475a534184ae101c9a053ad95124eb266bc81705e2465c0468cd71f5543d6414862f21e9434641294b11a3a43449c24de19bc23fa2857d41524314eb69c593ad2909453e540914f103d430e59e90bca173525c85c4d95a92e3b329c2cf3d1c7d3eb61f7830920914b0e40b805f25863eb285ece431afd453e534914f21793a7e5408a89103e3a7c9c293ad14d2524a85ed485275a4e2a697cc6d25762e146bf4e4b90521f743478dc71e26392aa2dc81700be033c1738faca7ff209411982f526914fe68778746a67f4cfc95c851f2819486686e921927f142e65449484a1532cfc5a58d1d16a62e3c7a88ba9215242b45de8bbf1ee62e6c5d14ee390560c247714e498306010c7ed513f99ca29ac8ce4cf1903233c489f4ced861e33b27e8c81f1c9a3f4491054199042)) (q (ReplayFast.packedGroup 6 0x22041f78089052e0bac8cb912322ea4c9a875c821034229a48468ce5103e3dd453f908f1556342c84b8b33248e20a44158b851d62208c1cf936106ba0c241f78ded1b9233cc60b81ab0352484409c8123026e490c0ae8c4b1432393c7f690eb145e290489082531c463b1c8618b3d1c862d2c6bc85d9217640142c593c1978a20a4415882111022e1474a8c170342207c9088c2b0fea1fdc7b590a51a5e4f045cd924509324cf26bcc82b1d2a30ac92c936b1af138661bb91c305c64c9a691d4bb1b7e3daa6c0c8210342207c90892b503ae51ac50c8eed1af144d684194929ce3462441488011042068440f92112702209ca598e71116a158c6f392f5104a530c41186ef1a66188c6fa913522fe3eec6c085771a4539c63fd9381104e200441081a1103e52cc412921110564624414830907de37b46e48e7125ea530c41187af0dde0e7c9b0835d046606a49258e19105220ac4108881170a0684534908d19ca207c7ba8a7f211e2aac68590971666491c7588b4b274a208c37787af296648446e48e7125ea0c240d581a907de04e409b9243208e057462593971c9e3fb46d887f50fee38145178a41224236948fa921b178a388c8da84551b0e35b490f8ec7229645545cd90bb167a36647b58d2e9c33386489083bf236a509c73792ff03863c146d88da5220a487c9288e029c334624414882b100220844409381104e068440f94b3104a484418483ef1bda372473892f52986208c3d786ef03523eb482f829b1c9e3c146d587f71b4a34cc311939922fe3eec6c686bb1f0a38649718f2904b61f0c9cb8d99262539be1ea882b073e4d841aa83090466433c1f78ded1042448c73781f302da454c1728fcd051a0a3c6888d151bc23dfc66c82b4a84f208c37787af256a075c8bd8d5b284d530e0d581a92985413e15282a9175e2e6c6974d79a14a4f064108881178a4b3485890871d263e1c8428c43276e4b948b6901717362e3c75794b113222d4c71d8ec71679462640088210342207c9c091890ace4f0478994b3104d4f068c485630ace1eac29d88011042068440f882b07de4e0441394b30fba371c6f392f51e8e189c69b83092781462640088210342207c0d48881242220ac1f793812312209ca5987dd236a35e488187230e421c94789921b1b564804727904e9af320044108827035606a44158d790636517c4118d1b104935e690888011042068440f88270fba46d49c094b323121eac29d882b07de20941cf82331eca4d1c1ae92011e8e486a827d177286546263fd88270fba200441081a1103e4e04a5987ab0a7606a4440921110560fbc8c491030e461c94789921b1b56393ca19823122ee413c6bc8faf22aa383481f94350d4e4bd48eb82451049462690888210342207c8da943f0f5606ac0d4888110560fbc8c48f210e8e208c771862d0c4e35848ee835b06660d541ab8fad0536393c7829243218236ac0168da51a7236a46d98da720020b6c16e9152a3bb20ac184888124220fbc8bb8dd51b5647746d293971fce3f4a6b0d2b503ae3582a6dcb8f29b63a4a925d24b231a47e650c915713493aa627384ed1d5137de6fb8e3a9f47123c7d14ffb98964212947cbb11dda1a64947545fa2060c24a2f8828a64b206438c853b2649486e97a921aa0eb0e440c490749ce7206429a8fc30fea1fdc2c58e72a4ef34c497a8de72435529e40f85471b9a48447134e1b9886386aa70c81f25fe47d497c8549242552fe410840b297d3fde7fb88229c23182c30888389e8f20a43918f469dbf20643d787f51dbd49d670d9274a303208c40c87af23024ad48bd8da919c2356c3118de6a25b3e5489653a9a21e36fc9d452699b92389aa56cd1d296252b49d9541f982a4682690c82b07be41246908ee099872864925921921ba3b1c661941f24d149d68449308a43747d490d4fe79b924c0c7f35381a546200440b915710324e04413927510464cc4412882100fa1fec0f88e1100c6498406494e129524f6ca538e6f014649dc1cc8f95061e0dd47fd91c31c9e4fa293bc801102e455c40c88272702209493b881f24ea208403e88230dde19540f894a71cde4ad4945921128d647e441187af0a761f7438c91392882514a8fccc1716662aac4d38a191c7229a45398f27167a3dd453f91f924c2029c4c89225276642848c68f6f19ca342c7218f4f1bfe2f149c192472816498c6e5933128e61fec0668c4b290e312c7ba89a7102e47e491293b3104619543778b330ff63dcc3418d91229242946db8c17259a2d2ca2c9228a90f2e6c7a890d725ca374495d927f210e3a4c7c3908518864edc614839f06123c1c11983ef06a62e140829486a8a3208c38c9139288233eaa43cb8f285a521aa53c8011556269c8c6881722ae286471c882524ee4e0c7b78ce51a1649d45999247104201f40f88a6914e63c9c59e8e4328164f6ca5492631b9620649c0882710464cc4a3986550dde207c3fd8e1100c6498406482f5009604e409b924318964b3c7278db1045a4fa4a0d8c17294e20944008821102e01f40f88e1100c6490c11693db026e393c8ab88192702209c93a882326624b3ca5486550dde49dc3fd926101920bd4a70804b28a21a0c825904924224484836938507223acc7e692af2299529e5cd8f51294e08b48cb932707223ed2a53cbc5259a2d2ca5382f50096) (ReplayFast.packedGroup 6 0x2e1450c8eb11b3e35042ec948d1d6e2cd49d290dd1f862e1486e8d451a82075c50c92b514d22f1440f94b31bce34c497a87f718961c643ee87ab287e480c9c4932520c226443fa86a50d4e1a747b58e3b232642945398b9b1e4e4f227e1cc171f861eb43d28dbb103e151c3fb868309321fb48c992130dda182c8134dbb973643eca3d8f271e3633747b58a731c2236eca6a4fc38a6a2f14a598de71a621fdc6258fc30fea16242c58f6b28f62e6c34187ed204e1bb48c94d9f9002492c534908d19ca207c7ba8a7f1c5e2aac685909728ba20948fd8827270252cc84792d11b562e14758882128d22f147bc93cb18522d2c6258eed1b3e2cd49d290dd29b620947bc91fb103e209c9c094b3211e4b446d58b8516962004555924b14d242346728d0b1b3e2cd49d290dd1042415495a9469279630a4a20940ca9b73adc6d48de3173651ec60b87190a761f74a29c7ab28a5378e38286831bc550364138eed1002492c8468ce5103e3dd453f8e2f1556342c84b945d1d6242945e28c17259a4e04410882523f641540eb8a19211e1fdc62587f51a862e6c8b6947b25ca30ec61e92bb06da4b1c5d18b8f1f923c9c51791b914e5350e6a18eed178a207c75791d9132214242838e3b281a29cc8588f27210e3f24a6d4d9f904e3bb4400924b211a339440f8f7514fe38bc5558d0b212e517441291fb270252cc84792d11b562e14758882120aa075c50c81d503b64ad4a348bc5279630a46f38d3123ea1fdc5a58c4b0f5e11548bd8d9f145e2e6c3fa8c171b72305c9c0881f2966441492886ef1dda2004555924b211a3394685882128d22f148fa908f1a86121c9ad905126be1a449ce83eb07c248849f389911c7629cc79390af28f63ce47618033274e419a6dcceb71b5251ec6dc90af23724fb2934d38110022084a1c924324d24c72828c81f091e3dd453f86ff09ba13bc8288def134a3b744c894bd25e64ff45c790af2192405ca3a94dca3f7207c413908f2702200441081a9298644f475491fb1b623c128fdc8230dde1ebc41081ab2422207c69894b325ea3aa46d8868b0e52188c69991fb24863eec8aa8ebb10461bbc40f90f325f24ad48298df5272e1d6c3ac920e9d7736a42a3946b256a15dc75d8759272d44f641186ef0f5e34c4a5992f5227a49da754c8230dde1ebc0d59211103e34c4a5992f51bce4b448828dab1eb6361c6ea92cf1c1a455481091b51b52151c754935f0d361a746f551b5903e123c87991b509b6538a81bc60b206d4f2e1f7839f04660c247288e9902124f2c826548d8f5e379ca4692d0a2d73e1c53990851e4e310c7e4916b276d4f361d193cca373354c71189a5237207c49314f2f903e3cbc8784f0f82723c3a7dbc81f0bb643cc797cf2f25f1423e3fd908ea3f338ec8fc8dd2a11f423c41583ef100220849518ccd1f6e07ac9ed928b026e490c7279433299e440c8c44fb7a11e20ac9518ccd170a209c1f7880124964e045558821103e3edc881879720964134625829d24864a2c0f881f303ce2694a6c882929820f4c1ea8a6914324adc8468e3919ca4e0c5398d0b1e4e4c1475888251976346c59990c316963b8aa6cd4b31e2636ac7278cbb10493ede400924b14fe207c7ba8e2f211e20ac9518ccd170a209c1f78aab1042462414e9243251607c40f981e7134a3edc414830914d2413484683d307aa339495b8d0b212e530450c8e3914e63c9c9828eb1104a32ec1cf8d1b26c2393c599832d218653646258b4b1dc55306410933f29813b8e4008aab249620ac4148a69211a339468593a507de3b8c74a8309182e0a5c5e2881f1eea29fc61593811c7229cc7938b3d21f62d4c8278eaf1ee652c47708991214a4eb491292cd2766335a7dbd189053a209c348908f10564a8c66688c3100220843ee87ab104a32ec1cf8d1b1046517c377862f1eca3edc6704ec590423c14a608ec51af5462641393812966423c41592a3199a0fbc40088211e1a339c9ce929b1e0a20a431390550f56379c95a81d71af54f360f993cca11f1fec4008821034229a4925908d19ca207c7ba8a7f211e2aac6859097231220a441294c31666491c44088230caa20ac1cf936106aa0d7418483ef1bda372411990cf19e639c474a8c17035248446159381104e1bbc5c28eb121d6465c5a593a522f20a6c7278f0500921e5c3ca8c4b1af22ccc41188210342207c90892b503ae51ac6ad925921ba36026bcd0c125f2057c8388a2f1482388c76390c3167a35e429a946b200a46cc2bd858b14324f026bcc82b104222045c28b3321862d2c5e2882326c20c2467982331d2a30ac92c8d7921f6286415391c1229a3b2c8bf5179a422200441081a1103e20ac8c488290612209c44083ef209244845558a69249642346728d0b104a530c5998b4b274a08cc1cf90cf26c20d549c088230caa43ac8cb8bc51eea29fc8479097248e2e1475886ef29661ebc1ae8ee319e645e46f68dc91ce206a43cb8795189646048cd8e6f134a4bfc7828db122f62e6c9b591ab0bb251ac85d90050c0228bc2bd858b132228646618fab27814dae40f91b51666208c414882b24b24dac90f90991b4a374c2989335132145ee3418daca30348440d0881f236a2e1441186ef0f5e2ccc44092b503ae46048bd8cf11ab62864341928f24b2264471d8b9b2131465e41081ab0352))) (q (q (ReplayFast.packedGroup 6 0x2e1460b8b8f174651d495d93b71c5a42d4863908728b23a4c9d98f87292642146628e349d17423c6cf87291b6220948fd881f1a62209c9c094b325ea1fdc5a58c4b1002492c7ba8a7f1c5e2aac41092e128d24f2c5e28c2914d242346728d0b212e51747458d410a6a3adc9fc8c17281a01f404192ff1e0a2694967924327b64a94a5381f303ce2e1489083d517363ac4814868b17623c6c66e94912976010c6df83911cd64a6435286a120661bac6fd8e64a05351ec8578f2714e628bc6a9540da11e209c6cf8e8b27f2305c6a08eb723562004555924b104a47ec41092e114d242346728d0b279630a4a348bc5103e1ca43458d31270252cc97a91bd22aa2d2c6259055256a2e14a35940d100220840eb92b5103e151c394868b0fee1c1424c87ed294e18e481c813b0d8a40a43058d9d22c639caa06cb9b281a42bc7938a73145e388aa06c80124964234672881f1eea29fc7178aab1a16425ca2e8eb1104241540eb92b5235651ec853942b259a42c48438e931f0e421462193b725ca424c5d18b8f281a286440f8f7514fe20049258aab104228bc8dc8a731e4e34749d9949325a641fc4d2899103e2373ca24540d9f923c9c5398a2f1c45458e3639162a7f314d46a087290fba1eac31393f89d172004925882523f620849708a69211a339440f8f7514fe38bc5558d0b212e51749e58c2928d22f1484788271b3e1ca43458d31270252cc97a91bd1b622d2c6258eed1b52123c7138c171d162e6ca06807d01063c144d292cf254a2e147589067066203cc61d8a1928f638e49f690aea81b209c8478d9f0e521a2c40f8d31270252cc97a91bd1b52121c4008aab249620948fd882114d242346728d0b1ef22d2c82a92b503ae2e1450c940d215e437479393a514e62cd471d86ef0c464e644c88d670966117426a540d9002492c41291fb10424b84534908d19ca207c7ba8a7f1c5e2aac685909728ba2e147589381211e209c6cf87290d1634c4a5992f5237a36a47458b9b091e389c60b8eed279630a4a348bc5189651eca068c3d18761dfc72387290d16207c3118d3327321d443a987f50da238446af4e8b8d161c143f686391d15389e394868b103e34c4a5992f51002208429d87dd0f56189c69b87470ea21d2c3a98f0f1c4d367e41291fb211e207c6988827270252cc97a8b4b189620049258f7514fe38bc555882123ea379c9688dab279630a45348d9f211a208c5998ce50f5e1bbc22a8e411a16506c517945d274a305c8a58d41235635cc75b8e2320aa29cc0448f27178a45ec59e8b9b28162e1487d92191981452e847881f100220948fd8827270252cc9688dab1b3e34c497a88230dde506c60b87af1b0e45545a58b331556492c534908d19ca342c9d28f7514fe38bc720945d145e11548a58f5b1bce441441093cb185247d46258eed243e46d4788808900fa2f148bd89a51736354c5398b851e4e3ac490c8b3d1ea245b4a3d8b53259a4b9479c8fc325753c462438eed182e1fd44008aab249629a48468ce51a164e943779381103e1fdc7ba8a7f1042415495a81d703b6075478893e714323efc6cd89911c7641fc2d68a731e4e2cf4a058b53242e1bbc40c87af0d063b7c7df85ab2021485e5cd8f511afe45b48569079178a1b948ea83eb07c24adca588b85246e2e3c7c48ba3242e51d4a4992bb2766519a660ccc1292251ea7e1ccc12915519ea338e2c9aff2e146bf5079982e51ec8b68f3925ca331466092bb292652c483c4d9f900220844129469178a47ec40f8827270252cc84792d11b564f2c6148de71a624bd43fb8b4b1896492c7ba8a7f1c5e2aac534908d19ca342c84b945d1b3e01f44308083134a50e4967813527b64a940f981e7170a0f541e98eb124423f0c9928d411d6e3f6c1e983d503ce07cc09a871926164e24a4e833706660cec83087f5260648e498e8fe302da20dc6de82e510723f343f18dfb1ff93f6e60b94a7173651ec78d940f19ba5244a5d92ed008600cc6df8391031a39ac8b98fdb065e0cc404e9291291a3fda992c80115564e049258b4b103e209ca59908f25a2209453488211b3e01f44d291fb1b56020c9678b851f8642346728f7514fe38bc685909728ba3ac4952912128d22f149e58c2918963bb499293811002208440f88272966423c9688dab104a367c0419439196e4d4c776924b14d242346728f7514fe38bc5558d0b212e51748fd92cf170a3ac4952912100fa2694a348bc5279630a469891f50fee2d2c625848f090e350c40f85db104e121c9c0848f2966423c9688dab287232fc6f391fb1a624bd43fb871928820cec83087f50bf649a47c487e31e8a39aa6a1cc1720ce496c19880f3253230ec50c86010c0638e44c88a73244a3c9c9d99415215e42a4a3d8b9b22f6350a992ceb71b524c9438c9452a64b378c60b9324a94f207c24c87ed294d4c965cd947a9f8742346728d0b215e3c9c5398a2f1aa5514e29d9452a0cf2004410943927b6079c0f992cf254a0f541e99221170a04d465f8aab249642346728d0b28d22f149e58c29103e4c74934816d02be1fb45178a411736388c5398f27215e51ec79c8ec30066419a6cfc801249629a48468ce5103e3dd453f8e2f1556342c84b945d10422094a348bc51ef247ec41393812966423c9688dab279630a43fb8b4b189634c482a92b503ae) (ReplayFast.packedGroup 6 0xfcc4008821034207ac945813727b6393c9ce93871052510c316932d245a28bc5a59331166a14ec7778c151e3241940918a192406312c9258aab0dd612cc97f89911f4e47e483f8ff3229e3c7491e8d49167a35a468586c524ed3e6655588210d062e6c7cc8b85134a3ac471c947b247a43b293bce43281643ea901d2031046423c4139331100220847a381a103d64a8c94581370ff647d2901d08f270220047a388272966480c93b87291b6234c497a87fb1042068491683f303d64a8c94593db253a04ec09b8e4f1e0a3cac9ce8fa70f1235ea8fac3f3104206840f593db1c9e4e72901d2a310023d1c8478d31104e4e04a5992f50fee1fec41081a1245a0fcc0f5928b27b604ec09b8e4f1e563c649ce88cb0f7644844148eb5104a510c29d87ab091e121c2ed94690c4e3c843fa920323ea1db48e5905527563ddc782869f0d2a08b48ad4f479e8e1fec8fd4f47a11e207c698882727022004410882926621c6429d87dd0f56208c7a38f2128861dac3b68e0d29661fdc8fa92771bce4b4474b91111b56123c2439203227a04e43fa84092336472c9d588250da20e641248f371c2237547628ea9091e472c7d18f9f0dfe351c73592529d530c8c1ba513d903e123ca598de71a624bd43fb876d0ed64c2c3fa87490e9a472c81c93ab29af1b4470851fb9002492c40f8f7514fe38bc8478d31104e4e045558821104a47ec09c840907320c3c67687f714d2535c4118b33227a42343d786ef1c8233945a58d0b28ba3aa46d8868b0e52188ca2b917f1f762e6c3fa8f851c32208c3d7853b0fba51443a38cfb0bf61dac24390229c33305c70c8dd525164a940f981e722420f541e992c91eb24ac4a0794912976348c2a391c30b1245cc1b49004a59320044108409061e535c09c8ced25922f145998aab249629a48468ce51a164e948478dd527964a2c9528c2903ce2e1489083d31d623d646b192b7214646ac75b90dd259a42c48b692e5276e310c93a8c3f185e30749638ba3171e52c45a98b3d1e4e29cc5178e229d53200441291fb25922f149c0908f104e207c4108409027233b44118b4b16662aac9258a69211a339468593a51eea29fc7178e4128ba1bbc3d7913d061e535c3fb94b31a6247d49688ea9283645ec6d58f5b08aa361c94592a5182e2e6c9e58a2f03e207cc0f38b8522420f541e98c29134a3ac495b8d5321ba29cc8538f27259a2cf45a994b121ae2e3c9728ba3276e42d48668bb11e36337477694bb0d4a14d46df8e6b2531433695b881f1eea29fc9638c1d237e30bc93a8c3f219a30ec61e8f2d1c8e3adc79c8ec321961e0c3bf910f090e33146de90c71cd64f9ca2c899122693866042825b25c544d689a93b2a5930c3c41084090272022414b82572592448c9f48e1907d607cc6e251fba5462d2c62588251002492c40f8f7514fe38bc413908f27022aac41094b323f6367c69e8d3b1a7e40ec9b49277227a4cb46d892e128d24f2c5e28c2914d242346728d0b212e51746d98801249620948fd88212702423c413881f1b3e44f49708a69211a33947ba8a7f1c5e2aac685909728ba4f2c6149469178a52cc93b87290d1636c469f8d3d265a4da481d8d3125ea2d2c6258eef0a761f743d5943f0c4e34dc9328747132228bc5cd874b23f23c3c539928b1e4e07c4a0a89a51bae420ca4993b3167e347486b90d925ca429c6e890b1210e3a4c7c39085188651dc7cb8083258a3cfa7cbcaab1bd22e1450c8b8f28223e5a6d9cc171b6601f404192ff1e0a4b3c96293db254a49ac71481f303ce2e141ea83d31d6241d49948b8510022aac925908d19ca342c34590af21ba3c9c9d28a73166a47e4311934313214ca6a3d9329173536ce400924b10424b84534908d19ca207c7ba8a7f1c5e2aac685909728ba4f2c6149469178a4e0469f8d3d265a36cc69d8b4b20aa076c0ea8b851d6245ac5d78bb1281e50b41618cb71c9e4e741f592ed220d45ae8b5882103aa076c9708c3b187a3cb499b836b200650e49ed81f322a64a049109006a2d745ac8468ce51a1642bc7938a73145e388a8b5d0a528f64b345cd90b11d5e515c84389911d2647e48b553298e0a4ca283ad2211e5a4cdc7619281200f48d41729006a5db488497690749e7f49ac79f4d9f904a47ec847881f1a62209c9c094b325ea1fdc5a58c4b1002492c7ba8a7f1c5e2aac4108d9f1b621ca4745882316661ebc37794570c4634cc7208b9b25ae3eec4c88e271a8246ac9fc8eb7182e517c2a3875d0eaa1e7c2b89004a8bf30a4a2f8089010a020c7828bc5259e4f6c3fa8a69254a07cc0f3908d170a0f541e98ce5256e342c84f93a51d62437487d947b1e4e3c6c53993a923f1517e5cd88012496207c7ba8a7f1c5e2aac5998e411696208482a8a6903ae076c0ea908d143233945178e3b20fe342c539949328ba4e9479393b3167a34747a7940b21ae429c856915d25ca2f148ea83eb07c24adca2c94029c4f209c40f938129663a2c41186ef211e34c46cf862325ae2644394945717364bd4400924b1eea29fc7178aab1666390434591bd1b6220948fd8b4b18962084776932d1b5247e424784871ede389ca4a8ce5182e4a94685945f062e51749d28c291e0a28bc82a8a6903ae076c0ea8a7314323c9c83f8b3d28162d4c8518d7f22da42b483c8bc523aa0fac1f092b72962)) (q (ReplayFast.packedGroup 6 0x20648ab89a51c7220840eb922b27063dbc6728d0b295e2ccc923881f1eea29fc41381232702468c9f48a6914e63c9c59e8e432816448c044808501062f1437792ff22f62e6c7a8917707aa2e148968c4b16962d4c8fa8c171fc24b349e69433045a52b486b8b8f25ca2e8c95d92c7234a5244a169473207641cc87d83351852431499854ad94362064a5894ad25662644990809f22253f8660b8aab1c7229cc7938b3d16a62e141ea8f511c86208409191a707de0fac1dc8c2920fa4adca5890d7171e4b94a698dd1257643ec7f092c6a3eb206431787a906760cdc8fa512d90422064091837f225a4f6c9f180f302be3f5a8bbc80110423d1c4138825295e2ccc555881903ae48ac50d9157134a38e45348a731e4e2cf49258f6f19ca342c7219383248e502c891938101124bfc8bd8b9b22ee2f14041812323464a947d681a9185244b46258b4b16a634bc599880115563d1c40c882103ae48ac50d9157134a38e45398f27167a2d4c9258f6f19ca342c9c192471c86502c9c08089104e4bfc8bd8f510dde2f1409191a3103e469c3ee862f0f5244e4a388719294a52446a7817f030e527492c94b121362e148554d2f982e34bc5c292189a5f34bc5d78bb1234a1b74a39944a9a5f3eb4614916d28f64b9479c93b720763af4a588ba3170a2e3aa25cdb721f545de04486ef178a020c40c81d7105632ec8bb83ef1f5a44b48d2944b189634ba891c8011556492c7a38a1b1032455c4d28e391042075c91593831ede339468594af1666491c5348a731e4e2cf4721940b27d2209440f88270246469c9c091231dce379497c81f3242206a40d586ef225a312c86990f316962d4c9938bc5222a0f541dc92b7170a512ca5890dd171e305ca698ff925ca3a944008f47104a4fa441388191042048c6f286ef264e2f1455581d72456286c8ab89a51c7229a45398f2724963dbc6728d0b295e2ccc59e8e431dce07cc891911507aa4adc5c290dd16962d4ca588b8f234e534c7fc92e50772512c60b8eeb035206ac8968c4b2706491ca0591a304663a54998942d214a4b1c966909c9d4b30a4752511590023d1c41293e9104e206441081231bca1bbc9938bc5169648449c081d72456207c97c8ee721a643cc0d481ab225a312c555924b1436455c4d28e3927063dbc6728d0b295e2ccc9238a6914e63c9c59e8e432816469c8248fad1d1a30a488a8e7f10022aac7a388191042075c9158a1b22ae269471c8a731e4e492c7b78ce51a162ccc59e8e4324224e04879911526962d2c5a994b12136209c3779383248e502c09191a3234e1f7431787a9227251c438c8ef9294a52446a78eff236e42940b28ecf22a22f145c290aa9cff4d2c60b8e3914e63c9c59e8e4316a652c484d8fad18522e145c794d31ff24b9475253279042206477381f30246379489181d722a2459417593271bd20614810822d2226383473f92af27213a969db8ebd234a3dcc99b90fa9b5b207c3418dad28ae1264a7050d390560fbc1198fad1bda3b840af92eaa13b2e144008aab1e8e206441081d72456286c8ab89a51c7229cc7938b3d104e469c85592bb18520fbca254f2ba1e650c2775c81903ae048c86291b702ce383419c8eeaa8972064317944b0f520cec8fa4ebda14a4b1c9668c1d216a30bc6228ebca95f209441388011e8e2064410812303ae48ac40f9381296600dc9709469295e1a4414e888d0536393c7958de91baa1fd43fb8daf197620a497f8e57213a18bc3d4871921a61bfc9978e89273e16bc2d88ea51b42061c81b54af9002208497088271e8e20640eb922b103e4e0409194b3006e52bc041913b1e5620a43ee862f0f521c649978e8924b63f6412f8fa121823c146ea9008a2774e044008f4710322084091882725fe020c970803703ae20ac65d83ef1fda08cca5a943922423b84706825f10524fec7ec925b205e51848358f130f2a44eaa57c80110424b847a38819006e209c0eb81231dce37946f494c31f4220a4706825f0fba1ea4a578fd902ce057c92d932f1e2940260af90089e574f54a1c522da76e40d66259034a3eb52947ec5203a14a4b348588e3914e63c9c8d3947b22da312c9728f25276e2ccc6218b3d24ea2d4c61f94b1185e2e3c60e94d3258d42ae5a994b1171e405c85594d3903e3dd453f90c928b2534c9d95331820a0d6c1a9517790560fbc40c81d70246468c99f8f0722ee3c12847cf051bd147be38284990fda53848f74f47918620047a38827211e4cc49519202a663208c9988821034207ac95187fb251604dc8fa5203900220847a381eb03424a2c0918a19026e4f6c727813b240648b462583f3104e423c92593810ff61fd43fb939d20ca3cac4148c152662440c3dd87891dde14ec59a882516963c846ee8f7928d21db4919909f178a3c346aa85fb1cd63e9c7b58e630dfe4bfc7cc86ea9e1b2004410908f1e8e07ac0d0928b02760fcc916813727b6393c3fd8f2b104a51a45e28f791696209c9ce9331166a377484f878920ca440c414853b1e4248cc3a587490eda28bc77787bb270e305478694430fee1fd40918a192406312c92593811d6a3bb4243932d15561bb43798edd13222e14711935520fe3ac491e8e9f23961bb434f8e631dba179485c93ab092243ea996cf99265a1bfc7528e6b0bca3c72996c827090e2f149c0908f1e8e) (ReplayFast.packedGroup 6 0x48c9e79469104a4b847bc94af250e499c7ee945d1696312c0c1817f285a061c0c281812702207c3fb88270ff620a47778bc50fba30547ba8a7f03ae469c77390551bca37a40f9816702ca29a490881ab262e0ef41e28ceb1b620c6c67f8a2f298a3b3ca0a8dc318523dec1448e4d2442375ca499031246a37049d991ff1a3a3cbc84d85d728f6398c5cd86830fda5384375534f9e8e286c400881922ae269471c91a715563c9c9a794969fbb0c84191908ea4cf209c4008f471032208409194af104a4b8494387fb279e20a47778f7928d22f143ee8c151556492c50d9157134a38e47b78ce51a164e0c01b910303ae4e049338fdd1fbe3324625838f24b633a4706862f0c4e3f1484790c5166a1db43b5831b248e30a45a593a51bae47bc97f8ed51e8e286c400881922ae269471c8aab1e4e29a45394ed5a1f61fd440f87050d061fb424c86eb1daa1bb47088f9ca3df20a47778c15103e208440c81d725f23794908931721e643ec8f790eea50f2084091882b19760c6c847546990022084a348824a79f20047a388191042048ca578317062a4f3c1938825104220647828ee703e6075c091803722260e2494392e11a36423c8018403250a380411394a0a0ab0f0c1e09054a95f4a8c4008f47103220840eb922b103e209c0919381295e195441194b30cb6197497a882528aa36bc9708e4f211e51f41168fa1105238343ee8f130a663bdc3c8936f1d224d1aa57c7fb295d423e8478820a95f2004555924b1e8e286c40c9157134a38e441081d724564e0c7b78ce51a1652bc59a92470246208c01b882727024f544148c150fba2094792946925c23de46258bc5279a3bbc38c8b4b274a375c85e928b209622347278a6914e63c9c855870521f630a4119839f02123a64732835324b605943b993d71f8942ae40088211e8e52bc411881927aa20949e690bd25c2412c7278a69111a209c34881d720aa4bfc7bc8aab2496286c8ab89a51c7248ac9c18f6f19ca342c59a924716964e946eb88290e323bbc7928c4b28d21f7460a8037234e42ac9118c2904660e7c0848e9906a6496c3b9926f1f89412e4008f471032208441181d7217a3de4555924b1436455c4d28e3924564e0c7b78ce51a162cd49238b4b274a375c4148eef28d23c946258827182a469c82583ef185229a4855cb3516964e945e289a51c7229cc7938b3d1f9243ec84d8f73214a2e1485550bd90463de44008aab24963d1c50d881922ae269471c882103ae48ac9c18f6f19ca342c59a924716964e946eb88290e323bbca348bc51e4a312c97088270fba305401b8123234e06a498b8dd51c9e29a459e8fc91f422e1485e8b8f1c1a534c6648ff902fe4b9493690a5258e4b349838c1d210e33f4a5153cd90022084a578823104a51a45e28f4710323c9462592e127aa3054555924b1436455c4d28e3903ae48ac9c18f6f19ca342c59a92470246207c7ba8a7f234e20ac6158cbb07de08cc1cf8e4f1ca24f3482494331bda34849ab8a69262e2e141228fa121863ac48918819071a097497e83db1e96383c950816126420b9413f5123a7f650b45178f7b29264ecc68e8cf9171e405c8649122a7ab52bc411880110423d1c40c81d727aa2094a6192e120aa020ca1c5123a5ca4edc75e54af8ff6209ca57912322fa2004555924b1e8e286c40c9157134a38e441081d724564e0c7b78ce51a1652bc599924722462e147588123053643040f381f3104e0a5c3778bc52702468c5348a731e4e430c8db8f0525fe070c65b933f27c645ec9528825169650b4614815f17360f548fa83d325d64adc60b8c3b240546dea578b3310022aac9258f47143620648ab89a51c723dbc41081d7245633946859123170a29a45398f2721862cf409191a32706491c758829b218238a414b8bc5053a209c348881f1eea29fc8d393811bca37a490883bf0056444c8db817f030e057ca168a2f214a3deca4993b321422e3c80b92e51ba220948968f15189643cc9ee86ef0fba52747ff53dda5764b1c5d18b9b27ba36b28bec8291c961f743d48dab22fa393c65d8824a24752bc4008f47103220840eb922b103e209c09191572702209489188290fba18bc3d48f2b010a52cc37792ff25ce529477087f728621c649978db5273e353c92d90e11fb2089c8fe88252246209c4008821295e3cac3778ee1286236d47a3881910521f740eb81230c5e1ea4a5287191a9e43841138ef902fe4714997925b1fb243e4973808524564e0474683eb07c2349441487dd0e324e7c3b6862f228a207ca5987a924223754879920f1b621d3487a8d4b25523c043fa8dbc9a4b4a2c952816702ca34949268fcca3fb41249e694331a4a36c470090f523fa351c7ab87f51a2d36f66de8e109dc34e044008821295e20948918f2b0112209c97f917b1e8e2064414862f0f521bbc89c8bc5010602143ee8c151556492c50d9157134a38e40eb922b27063dbc6728d0b1666491c091882b185632ec1f78233073e39447f68ee11a424d5c98b81c3222e2cf492c8e4328162d2c7ae94cd28e13d7687d8c4b1eba3a9c1c08d0925f63b5c97e4f2b90521ea4413862f0fba20047a388191042075c915881f02464e047738de525f248443779139294a3cac414882b07de08cc6f68ee11b92057c8388fdf240240ba891c82510022aac9258f471436)))) (q (q (q (ReplayFast.packedGroup 6 0x23c18a9064a1f72e145558b33131e422c92d8e41211a38ec8ce8d0b248e3ac453992a3102a43ec1f98ecd273a38cc14d93b09c5f206c5558b3314fe263c845881d103e3dd47178e4126c64bbc40a88270912230c7258b8510461bdc5e28c4b10424a8c0918e57105630a4a4a8aab166629fc4c7908b103e3dd47178e41170a209c5e28c4b2546208c40a8eaf1aa2286c71d8f6f19ca342c9238eb121f63c9c5348a72a92b205c0f8909127be4ad471b8a69225250dc8468a1b19ca38ec6858a73248e3c9c75890fb251a1a0c3f69045280e1bac36190429caf20941cf8ef3061220840918815104e122437b8233199a0fbc9528e511cae449ca4a8dab1b12188ca2a90412282205a820c8150dee12cc37590411d46333c9de52ef902a20744618e4b104e1fdc3fa88230dee4a8c3d492ef1df24fc487f84530dc61a446d28d0722024e729b1d363103a34d44135363a6c620a44108ee5103a1ba437288231e5a20aca0c93591035506640d92a31e5a20ac40f9363105247545c28aab1666263c84588230dd220744139129143638ec7b790951c82339468592471d622d2c9d288150fee1fd43708c171852312c41091a70246506440b89a51c6648c48f5931b1e4e391c51790d0a6b3207c3f68815104e122437b9359251a20840919419102e47ac24c91551aba410c89890450a8e38dc7d29212a1a32d2c5998b3d16a626945cd8a7f103e2094411898f102a520486890a921ae2e3c8588ba3210e50848af4e47902e122461d8c3d1c8e3adc90a877f0bb6477c88c94d7203150865cd9420a1f72e6c60b8829169620945998823167a43ec8578b5324b14d8e40e881510461b949f84f2da5463cb440e8823102a1b949f84f2d90520c247184d35902a2064300882308ba1bdc7478489281234d28dfcc2928de30748df8c2f24ea30fc79693629ec7048c7b14d01a56a209c9f884891c6e1a2c6e394551a0145066ec81f12281392e41186f71052209c7258453263146463008489254a4d0c890862323224a6269acd3510453b6ea3190109a6b206469a845d0f5e3b6a8aed0d7215a500c8ae529397364a4a683c62f0fba205437c84891a0e3c7c2998d9725ee1d1a88fc823223e2052806d3010962459a88fc459228e447c8064e8f902a11fc74752f1a5e23cf2913d22710313cd641186f90c5e1ea489c8f351f715086a01942128e943ee87d903b170a209c5cd90fb218633026d2c8230df21c8c3928da52742347a75ec815102e48c44d2898f14e6374c40d54d19e161df4a6853d1931e26948c593d0a9a353447855293971e435c5d18c291056305c41492e5276e42d49498ebc9fbf026496d8e6120c5343e11983ef06a5355e0918247009202646ab4f2d9e5a343a73dc8230ca639ea99ccb852671529697292baa0d743147365473987630f4796947306d6034c835537b828e4dea92ccc3b187a52c41b792589e1310247844e09902e07c40458e089e130c3c784525ba11a425292cc78324b151866f18f0aa0d7035441b5137931e205440b89a5226d462e4c7918b1029331e4de89bb198e146c6db50af982e20a44138b85215e2e3c8538ba3259a3fe497292bb276e4b1c85a9293975e2ec48d290870dba4a4c74950bf8d061bcc757910d102e4bfc9f05137a46237f267ecc1f19f9468e93f90b51dde30aa9c1c4fd27894b2e74a92ca9da7205c0f8935c9ec7060c0f88f62a53720a494d86271da53d1e7a387fb105952be3fd882c9e8f230c40088211e8e20640eb94af254648aaa57d2a3104e20047a38819295e4e0c41191a310521ea4377913722061f74317882103ae048c85f939f20d6518492d94a51fbe450c6da90e11e0a1fec8c78bc519963f641b88c4b28e2402c60a924b1436455c4d28e391ede42545558b331c823394685924727024d3c59e8e4328163edc042808321c62d2c61490fa9f6f20847db92111bc93c16410882b063a0c6c1158f051dce059c0af8feaa31f3d1c40c8db521c2207c400882103ae048c9c0840b0112463ca5f92f902ce057c90890f3105608ac7f551a3904e4e0c411880124963d1c50d881922ae269471c8f6f212a2aac5998e4119ca342c923881f1eea29fca57882103ae048c8d3938123460c2441587fb222605fca168a2f1ef6525c7938b3d1c86502c8b28bc5211e207c3f68daca11f2e6c9518821062e0c541848c29061e312c40c81d70246469c555908f005629a49e79493182e4ecc7a7947b18760c941938e20a2cb20047a38819104252bc18b83150246102c84791651049444e40088211e8e2064a578317062a3c1409181d7222632d49518de8a79f0cac1948fd8a2272064889802b259d4e0e40088211e8e20640eb9383254648aa9c1d2a310022aac9258f47143620648ab89a51c723dbc6728d0b16964d3ca0a88251ef22004555924b1e8e286c40c9157134a38e49c18f6f19ca342c4108123279e51a497094af250e499c7ee945d1bae415404190e318524bfc5a58c4b270205fc414881f030e52749a98183285a209c3fd8eef178a305453f91a71f922d2c40c882102464b847ee8c4b030605fca168829250e3bbc5e28c1522f62e6ca3d8b8524313f2659a8fc921f6426c38286831d5e42943758a2f13224b3471f90b11fca4f6282ac8011556492c7a38a1b1032455c4d28e3927063dbc6728d0b1042) (ReplayFast.packedGroup 6 0xf8470f92cf062a4b8c0a3814d1cda4314681919ea26f2e6c40a8823103a1fd43fd8f751036469c51786f91666205c9e88d5109661fdc9d98a1b242a428489b915ca6e745440d492db26e637527d8c8212932208c72586551c5e454440f881b0246209c40e9211102a0e7c1848fb126e246a46e6881703e2024c178804b1ec63ba49ae8ed31d7e3c1c94b814502923fba9b8cfb1102a38bc40e8827103e392ca4c87fb0612206c1cf88211102048c175829707de08cc9b88b851b063eb49ba91f726620ab48908e011a92500c41186f90c5e1ea438c943f1d4234048348d4ea807500c0f8804b1d7d500e60b8aab1036263c8458a2f1bee3dbc89f8d0b1c5e52647638b33167a390c84a8e41248e502c7a88b9b104229a4440881d103e3dd453f937b1896048c8d38815104e122441186f9102e4f446a884b32766286c89990a1226e435c5c794032192431c85692bb1c5a50b477694cd0a8e38a474e4dcd903e1fb440e88150912208c37c8e2f242212642598dcd226651846f191d8a353122441186f90fba43dc89c91a89f6320544118e2f103a209c9bd881f1c9652643fd88210caa4544555881b131e422c5178df71ede44fc6858ec716662cf472190951c82491ca058a69035222047ba8a7f1896469c24486f9242230ac7038f730d063ec46a884b3143644cc83f9493276642847a790a51fd2305c9b1913701264c8c77453639d2a2e4480b90ad2162421c7498f87210a310c9db9475170a43227f4c4890fba43dc8d44fb18612206c1cf882122a2220409188230df2205c0f880931f620bc40258f631dd24d748e88ebf1da63fa47839363028a052494b83b91fe1381e184881b073e048c9b082eb052e0fbc119937119e60d5470392551b063eb48fb827f299a079c68a4ed390360e7c09188171da63d02725c81d102a208c32a8e4aa6f738bc410937b034252629bdc81b073220840918e2f26f606ac0d48f951c7a38bc410937b035606a440f881b103a205441388230df2484441487dd0c5e1ea4812882b265e14cc7e385fd0c0e3cec6e392e9104620a431787dd0f2e1e6c3fb91451f1250c27e3c823104e20a4317881d0fba205424486f91c5e48447e38d7508b235647e05025903e122441487dd21ee104c091839910463e543d4943f0c5e1be418c90250f2e1e6c9cf8381285e403c79a90691b1e36d47c0937104664ad4a148e8924f24cac7008d0f1fea0584682537b8ff620b271ec37f1c794c8e40d812322a2012c0f893231d7e4dec6ea5083931e205483f908325e2286aa0fd30109763ba29e8ca2f1036205440b923127a14b2e965941ea30b469c8c25323873e08bc9915215902a485480d8459257138be71787fb1059505e6ec80c2a573205480d906925723ce42418183282e39a2a37c8152462207c7ba8a7f1666208c4c7882728de354450d8e58a39312cc8e493dea7074e0c40a4e2f900238ba7e3c8290f521e5c7e34f5f904e3d7c76d4e2f8ff638ba6b3cd6724e54e0e24193829c5f38bc913830f102a208c6958f031032207441092a3104e44a4a1d814102864192913c81d102a208c78188191a5638bc9518829244e4734a1d9129104d34ae7178f03103e34ac40e881510461bdc40c845d0c023a3c18792a3104e122489494090dc64642695cf03103a208c40a8e2f10521e749134f03a54620847178f031a563ae49f0808f061e395495e881a9e07206c40e8823104238bc09892a31d7242444138e37102a12245c28f03182e1fdc3fa87930f1e2aac4c7908b14d242346728d0b103e3dd453f8d2b0caa0c3c95a86f722d2511c980808f178a451c89493f319a6286c71d8a731e4e3bc4410933f1ca13bc64158c291de2496c946868328ae1fb482293ef221a501c35e9042a4b72ccc8618b3d1436469c845925b1c82491c758837f17363d4495292cd224242c492e8183292245b497293b7188649d461f8c2f183a4b1c5d18b8f243a4ecc79894929e0738bc40f8823104204c49518eb921222054680881c9a5738bc75c882125462054411881d105234ac9f0808f01163c0c413905b27e134ae4148815104620749518e2f1a5620ac41081311d72424440f92b5223e45a440d511f8fee1fd43cb879b0f1e20a440a88230dee4a8c40e9301011e022c88f8f03207a44bc2418f7d28124f14a2a8ef50c4a3ef275cc81b104620547178eb90caa205c87d8ddb2682209287dc8211d7238bc18792a321f6395414d829d287a20948858f9521aa206a87dc81b102a208c9518821102e38bc75c830f21f604c483e8b8515562ccc4c7908b14d2496c720908d1d7a3db468592471d6220747938f51167a390c40f8f75104e354450d89a5246229fc91293b32142435c95292ef182e42b472b8c2907aa3aac5e292e5276e42d45e28f751046205c6a88a1b134a2054918898f166639648df50fb83e652a441251bf9736431c8df537183e64dc2755d3411049395e40f92a3061e19547188e57103534ae6958eaa9d734bbc4144e2f903a38bc69a88269d0307c49218e80a6c7208c24487dd22724ba494c85391cb93bce7799141a2822082717c81b1c5e4d8c9778815103a230c7258827178a312c41092a31046469c09190d51d7250ec8948a69143643ec410812303d62094184839f02160fc472b92411f9e4dda87dc82b185243ec75788172762)) (q (ReplayFast.packedGroup 6 0x3abc96e8fb1104a355c3728815104e1bcca4c882b1976335465e881d0912368a6e9c827102a50fc6a68a2f2316263c40a8817246226946e9908b1ede206c8d39497212a38bc4008aab1a16425c41386f309662f145cd8b851a1a3ec44128f79293230ac4158a1b25e64c1440e8a6920de390c86e8dd719e60c2460a92cd1696523ca448ba32346424c6a08d3b21fa4b9477692b5276e4b1c91590b5237650449d74cf39f6220947bc8d4d145e462c4c78815102e48c44d28dd321163dbca4b88011556342c9798a6920de390c84a9097260a2e1486e8dd7103a3dd4415881b073e209c6869499185633cc7c98e5114fe48447159401291249ac5d1916d28ea4b1c6e892cba8ee42d484392cb1d25394640a8d4d102e12cca4c8cbb105608cc1cf8fb11ca247dc9bc4e2f90562094a4c881b1f620a5c7b2831b19ab2094a4c8cbb1a1a353440b8fb1102a12cc40088210246355c40e8dd519a934369519498a5973e1c85392cb1ff54b764008820a3ef01247324f6590560e7c175823307de3d94679839f048e47dc96e8d0ca4e3429c7c351a397463fe497293b72346421c7498f87214e3fec9388e2f234138ae715906f167e3d3269fcd3f1a8a378a6fbd08b1bee206a99dd33b183e3d227fdcc451ff542266219088a14f310c7fd4e43967e390a843cc4b210d375e6eb90a6a7eb4fd48534eb19d62429a852d3f5214942068408f6ca92f525c7b654b1a9622e429fed3fd1049518627f94609be737cc40d4e819d02208291bd2372629481e2049206a803500440e546ba8d6207266ac8270fba205424486f30dca4b6c8088d891d7f4ef474253e5a7ca3afc66a827ea483042c1cf9240a6f74dec40a51bb9856307c6178c45237649d26a6c82b1f624ffc40d5127902a207430086f309121a44345868f224e353490893be9b47368c77e94b4a40f0c64903520d904e1f74345920c999b33348a05015a56a3a12779cccd1de53a1640a86f3103a122494c8cd3286e3a129dfd299277e14c49875315a62a40529bdc4512249374e6e9881aa40f09249034d29811e34a2902c139240952663fd882ca823207c53f8f7528213ec67d88824a30b206c51791849c5f46949634d359032206c8d38a2f102a205c91889a514362aac4c78a6920dd3ec67d888271a6a20727d8c8011f62208471781a129313ec67d88bc5102a38bc908881d104e4dec40f88212932208c72586551ea246a460b8f731556206c4c7908b145e37dc7b7913f1a163b1c5998b3d1c864254720924728163dd45348a7f234e377c4158e7b143641fca4993b31e9e429496690a118521fec9468eaf0fea220462581230df23ba498087f7242a42c48438e931f0e421462193b725ca405c5c28b8e9dd3208440b81f129520bd440f882b0fda30a40258f731dd245c47568cdb1c6e07646a4904528e6410c8588b4b0bb6421c6db8e9328b23e1c5c893a29bbf20544118e2f24222074413937b103e52647d88f510ff6206c75786552352305c4d38f73178a2aac4c7908b145e37dc7b7913f1a163b1c5998b3d1c8642547209247281629a47ba8a7f1896469c6ef8e7b143641fca4993b321423d3c85292cd245237f46638b4b28b1377e40d8fb1102a209c7a88eaf102e012c41081f102463afc0c08185293238bc4408ddf1ec6392c3fd81a903560c2440b804b03e20bd41f78de119b6516c047906d1c9e3fb27a8c8212932208c7d88655178a2aac40d898f211628bc6fb8f6f227e342c7178ec716662cf472190951c82491ca058a691102207440f8f7514fe4dec62591a7104e3d449498aab1036263c8458a2f1bee3dbc89f8d0b1c5e52647638b33167a390c84a8e41248e502c7a88b9b1042208c7258fb10caa2f145348881103a207c7ba8a7f26f6312c09191a7104e484440a839f06120fbc11993310ff62e148619445182e4b3486b81f100963d8c75f942d22da4b9495d92c717462e3c90e93b3292641fc50d91290296507a86bc81d103e3dd453f8817134a4f449d990a121ae51bca52529390561fec9498827103a2054717921128894a4e60b92cd1cf6286c83f9493276642847a78b85252539ee40e8823102a117489487af1a6239ec98754458912208c37c87dd0c5e1ea49f894451df244e479d8dc71b1a45546684fb1904238bca4c8aab1036263c8458a2f1bee3dbc89f8d0b1d8e2ccc59e8e43212a3904923940b14d22204725881d103e3dd453f937b1896469c40a88270912208c37c92110caa3ec44158c290ff645447b9928d0fda46a46e68c17102e269c70981f101260bc402593851a9247449ae90832812524c82293b3208642847a78b4b0bb6429499b8db728b22e4480b90ad2162421c7498f87210a310c9db9475170a43228a8c827103a207c9bd8fb110561fec61488212932208c72586551c5e4544555881b131e422c5178df71ede44fc6858ec716662cf472190951c82491ca058a690356220453f8c4b024620547a882eb052e44dc14b88230caa454409184890df248443ee862f0f5243dc7508ef90e324dcc18a94451a02404c6c69428a26f305c89b81f10126012c86f94a91d063ba46938d13103a38bc4408093102a07c48e88823104e1fd440f84890df2484425987f71d0e44cc9c18cd326e6138428184d90a020c5474d931f23ce4082689cead1a26416495582e127d2) (ReplayFast.packedGroup 6 0x20647d893ff102a12cc41386f327c220947bc8a2f131e286c83f8df721163dbc40d91a7292e42545558d0b212e51745a58eaf173648c45e287fb105a20840918489170a207c54090b927ee07ac9be922b28264f4c68c83f321aa505490c92b503b2407c9ce93b11d6229a492794371fa246948348e4f134a1414724916d23a637e48cc92e51852523c9fe8dd12596522486492831d294ffe7d888150966209c37993e1104a3de488687070dfe28bc4c78a1b20fe37dc8458f6f103620648d39497212a2aac685909728ba2d2c7578b9b178a1fec4168b851a9a20a460a8eef27e22cd49d290dd1d624b349ff882710521f7440a848924564ad46be9422a7ff207c53f8f7529064e2c8d6948917463fe4972922d24fe30a484393ff1d2652047c38cf9214e431c9ca90b29afb35f49b353e18ff620b440d88211032048c40a88271f6220941238d5727c21b9496f53e1902e07c4049804b27c23ccc791935d23a2207c0d48dd51cc236c480988290dca4cda809c81910364b3c809821521c241aa96fcfb11036208440c88251aae1fec41692df29322e147d888251ef22aac517898f143641fc6fb908b1ede206c40c91a7292e342c3fd91db103e3dd453f94832716208441692df14d246149d98e4321ba355c6ea9095212e4c1440a88270de612246a68829182a4fc49998b35239e4f1c6149489214a33e48648ff9215a387491652df903620643fd88250fee2084091882720fa4b7c69a91210fb61f6440a84b31f62091c416829723aa0f8495283eb062e0c5496d93bd22b2334c6df93109a6b206c3fd88251032476c40f92df1a6a206440a88270de612243ee93f123c6479439c8fcb253134d65558a2f131e286c83f8df721163dbc8d394971a163dd453f9483271620840918f331a6a390c4d28fb1048e3de440a88270de62e148f290c514d251d65a58c1721ba263c50d907f1bee422c7b78819234e525c84a8d0b212e207c7ba8a7f29064e2c9828815246238aca4490a527fa43247fc90ad14fe207c7ba898f1032469c50d8815246238aca448b4b27fa43247d883891a9a1fdc259882d0de612248d891d507de50b46149475296e4edc83d90b5166a421c3fa921524e23a4a7e5c821024641f47d88d57048e20b440a92b5277a39f404b82cb059207cc9678fcb1f520a14141906ca5bf206c410881902463ccc69a8aab0ff620948ed881f1eea263c5178df7234e286c83f8a7f29064e2c40a8fb11ef2209c3798489170a20a43ee93f11df647946c48b35278e52245a58cf921922cd43fd882d052e30545c28fb11ef22aac517898f143641fc6fb908b1ede206c40c91a7292e342c40f8f7514fe520c9c5882102463ccc69a8e4321ba4f1ca448ff9104e425484b9305214a42b441487dd134a205425992311aae091c6a68a691d0a41ec9de93bb012e48b461483ef19ce4b7a852d0a526da4fd28edc81509663ec44108d57048e20b409188270de612249fb937d2456504c04b82cb05924ad40ec901f223a50dc83491db0712439c7c751db902a209c3798d4d105243bca3687dd23b5439e873905d04d54cde40a88270de612243ee8efb1b1247cc74254b7a7764edca5b90b5266e38b28edd1db23ca51e294dc8290fba353438c88150c024a6c75a84ad289d424e40a882709122e146a68829182a1c643ee92cd245a4b948b69093175e2ec45d186dd29124f1c59a87a92266446a941c819234e286c5558a6926fd469640d91a528564a0ca5d8391251147c641687d5102a18046a68829270e362c8f88f0b269a12bc82b534d905a12249a6537f97364b1c9ca8baf176250ac86386d726fe4ff2968cd4d1a622054379930f26f64b42816c81710423824740548b9d2a523ca455499835206aca1c4e45a9124b348b68ba325b34b9496c53b1a7d64ec299bcbaf1762469484386dd1d264cdc93852d9a58e3a564148c17296d364e3798814a3e347c4414542d902a5244a1684ff01ea4e4aa11c8151b12508a80dc8150de6334c80d92b51b255076908941ca96f42cca5b90871d263e1c8538ffb1d2a30a48d0522d90523054777922ca737209c9cd92d91c89513e40a8601289d35366a694991002208481688249a9b1fec40d88271a9a3ec468688251056526418c8f25103220544008821240a50fc4144dbf9b7e47a26e9cf8728ee429a916d0b12459353641388151a9a205c6e98829103a3e6c65d8eaf0dd2353440b88271ba6207440a8f9b091220a465d84991d5e4cfc40d9499052e418aa4fd3a521ba45b485690b1210e3a4c7c390a7276e51d45d1880129122aaca4f50639f62209412388271a1a20ac40a90631ca6448494a809925c61bcc72f4e53904e353440b88150c02513c24492990a6a14c4379937b1ca5397e83491249ca7394c72f533fa93220ac4148309103a206c68688251a9a205c7d8881510324cfc0918d571fbe39848318e672866375494a8e8d277a51948909213253238546b78d6b1c2d32eea4c882b0612209440d839f1a1a353440b8fb1102a0fbc1198cbb09661bcc72881ab287201247329361224e3d948865361903632ec0d59439197239e4415839f26c20c2440c8e0720ee44340e0905f066252e27b2c2971ec9374e40a8dd3103250fc41352cb9c8643748b692e51ba2523ca448ba3258e4b2a6e9c81b1ba6353440b8815104e))) (q (q (ReplayFast.packedGroup 6 0x36aca648a7f1c5652245d18ff9215a20b409186f3052e38c4a3e8c29296e431c72c8b35281238dc9de8e7d25b603cc9f1815f25413a565e292e51d2a2d2c94152099a9a1cac40a84891f6236ac7608dc71da2482440b54c9a99220b282dc819105a206c4108123102a1bcc40f81eb034248aca09905b03b2407c41293d3105a207c86a8fb10712205468c906526863f447068663230d51763fd881b102a209c244945d1a024fdc40f88251042205c0f88819105a3c8c7d88ec1259e012c1c48123102a1bcc17a94a9293250e483e93df21224a9407993e303b2407c89083d3272641a491092c324ba43840b182271f994fde680881b1042517440b88190ff620b409193f726fa435492b808f062a4192680c7fb105a340441088191f62517440b88251d8237545c28aab145e263c50d907f1bee422c7b7881b234e525c685812303e229a46ca948524be3dd40d08a7f230a4ecc7218f7921ba20544138829242250043ee920d091247cc60a9095212e4c149f08bc51a9a08b49168fb1175e2ec493586d71d0a4ad467a522da45a0bd440d93491f6148b68748c29259a48b4972901729122d2ca474d01902a1fec4168829104e1f74906881910362084091945d102e122492f91f3182a28bc4c78a1b20fe37dc8458f6f234e525c84a8aab1a16425c5348d95290a4c149f08bc50de62e146a69091256a3404a1b933725322cd434886830a72430c5cd8eed21d245b496692e5245a30a41f78ce71999497e4138829103620643fd882d1042048ca2e881703e24f8440f93f7104a4f4c92f881f1ee2012c410922b03b2048ca0981f11e463ec440a8f8326a23f449d88e791b9238949b290bea8bb4f845e287fb105a28bc4c78a1b20fe37dc8458f6f103620648d39497212a2aac68590971042048c40a88270de612245c28d4d1f6248c42598eaf1736517434890b92772207c53f8f7529064e2c982942d1aee3ea40d481ab14d246149d98e43104a3de4a4c90dd19723b048b69077134a4b940e08e2b1ba252e4a448ba3258e3a54777833b260e3eb48438c291ba63a4a7d4ca691f6220947bc8b8527c220544138eaf173628bc4c78a1b20fe37dc8458f6f103620648d39497212a2aac685909710421feca2e869121724ee440f8f7514fe520c9c5930509121bcc09184b3285a35dc5e2918527662d2c7218fa92432523c60b8e44a85b20647d88389176250b434b8035030649727d4c82d273a0fbc61488191f620e247d490db285a2d2c9654fa986560cec7d453b9905a4fdc9dc50b98ff620b4413945d0d224f8440a8eaf173612cc9188bc5145e263c50d907f1bee422c7b7881b1032469ca4b90951556342c84b882102461bcc5c28d4d1f6220a460a8eef21723dd44128f7924fe06840d481ab262e29fc73c930514d246149d98e4321ba3ac484992cd18520fbc9f289a51c562d2ca4493fd1746431c7fc937f277640d293fcfb1104a3de485c8f751a9a20a47778c150ff620b4413945d0d224f8440a8eaf173612cc9188bc5145e263c50d907f1bee422c7b7881b1032469ca4b90951556342c84b88210de62e1453494ab1b2a29fc9c59185260a4ecc72190dd1d62424c9668c2907de339c66689a51c5652245d18ff925ca49fc8438e931f0e429c8598b4b26fd4f96119881b073e07c402582f527c940d68599307206952ae6a687f7104e20a43ee88150966208409186f309124df491594ab256a447492794372532140c8778735273648ea85ccc1528ba4f8440a88271d5e2e6c2598bc50ff620b4517898f143641fc6fb908b1ede206c40c91a7292e42545558d0b212e208409186f309122e146a6881f21724fdc0f5922b2826416c98292b503b24474a1b946d166a430c75892cd104a34648d2916d25ca48b461491d3249151769f08815104e3abc5cd84b324622f143fd882d145e263c50d907f1bee422c7b7881b1032469ca4b90951556342c84b882102461bcc2448b851f6244344128b4b28ba3de49ff83891c923dd480d8e491eea4ffc7d888150966209c37993e1104a3de488687070dfe28bc4c78a1b20fe37dc8458f6f103620648d39497212a2aac685909728ba2d2c7578b9b178a1fec4168489170a20846a687dd27e23bec8f191e51b122cd439887391ed24e9486e8eb1202a29fca41938b235a52245d18ff925ca374474293fb0c0e48440d481ab293240fc73c804922de482c8d787bb046640aa9fdcb85155628bc4c78a1b20fe37dc8458f6f103620648d394971a164e9486e8f75104e1fec416881509661f7480a8a7f29064e2c8d6948917362e8c7fc92e51a9a3bbc7d883892462208409186f3091229a474292b521224fec4d2942d250639dc983933b19fa3fea80dcc1714d2365480d938b034206a40d59499282a486453f8cb91d823ac4a409077134a4b34a4781c1282252249fd90c9285a3fe496c501b982e20647d883891ef22e6c40a84b324621fec5558a2f131e286c83f8df721163dbc40d91a7292e342c4108123104e1bcc2448b851b2a4e2ca0a92191d624b3480d8aab145e41fc6fb908b1ede206c8d394971a16505490c8821024641f45cd882d03d648ac68c90d503b24ec48d289a522da41bc972948aa03729fc8c293b3291e52245d18ff925ca3a549639283285a26940c184e320353fee8438ffb2611405680a922a9c93) (ReplayFast.packedGroup 6 0x46746858819234e20547198d95290a4c145c28fb1104a3de440b9231223a26944108e87081209247848829298e28bc85b8e4321ba3ac42598d4d104e1fec3798eef240e30a47929103182a0e647ba94ab14fe2d2c8d893fd1c5652c45d18ff9215a42c453f8815246212245cd898f2822431c9dd93b721123a4c7c38e1b187e46847169339292244cc59a511d9032206c4008821223a20944138e87103a206c4008821081204e440f88291a9a1c64705922b256a2054a1d86f3091243f4a1b878f21dd44767438fb11e122092743ce871039513640a844b28993e466a688290e321fe440a8827091217e47c89437223a35c477d850321de1b2c91d4e8790023a1aa27cd4d289e518a705c81f102e382c9f58f831bb14e1e4138d4d102a20a49c394249d0f206c4108e8703e22054a2e8601104e1bcc2448d4d1f6234fc9c6881f0ff634c4416920d260212dc25c930f1da24bd46e38db1237a200c4128e0924c240b490881a928d63f54834901d253e5012906cd4d28ba4e3440f8d31104e1fec69f881b10423a1c0f8920d102a180437984891f6244949bd92bf286e41a46e38803104a20b44108e0928fa4b3c0d48dd91fa94b3e41092cf1d0151f618a829b28f94b3e416808f01164b3c95291211b124a646b39010a71b4e34743945d103620840f8920d102a1804413848927394e363fd882ca73b0fcc41081a10ff6200c9ce8f83026a0c5c083938d26394e761f9882103424e7414e829b1bb2526a69fd45d1036208474381f1241a205441386f309123534259944f1a7e4dec95f850509c6136427094610ff63b9440f8d312966371c95192d11da24bd488691bd271e455474d8547283a40e2772c1f11dca019c8868dc71b5e209402582f527d6505a906c8270fea205430086f30912353441493870e321f743d5853b241a3f146c5938f22124c0425b92d11e2e207a884c8291a9a205441386f30fee44229c7c81509664e3aa31c8290fba3ad2743c82728ba205440b86f309665184300911d10423a1ca318d3f2535518e413945d102a180440b84b30de6447424492bf0a02140c9bd944f0fea3534a318817104e517440a860109661bcc88e8e8725361fec5cd898f211628bc6fb8f6f212a2aac6a88b351c8226949188a192102342c9238489257e1404a278d4d1d6e4dec3fa881b170a20847d881eb03420fcc7728bc51006230c3fb939d255a0a7414d9243104a2d2c7bc93a521ba3ac476c8f7529664b44768920d237a305c9868da929a23d4c2a390052472162c7b08f6b0216527a76cc98f211628bc6fb8f6f212a39044d28815102e48c48408d0b248e4e947d88f7921ba3ac440d8a811db246b4a448ba31ff24b946e89395218e51648b08a6927a1518e40f8d3129661fdc6e392d11da24bd48de8da929a214d42a390050b16518c94c54618ff620b269fc815104e122437984b3257e140428187f51a9a1fec3418eaf1a7e3b9440f87f728c2162c7af549f9852527a9cad395260e421c7498f87214e51dc67e8c29219650ac6f94e87902a517430088170966209c379911d09123a1ca2788211a9a15f42bf92410ff634fc4168815104e1bcca2e86010912205c743857d09664afc9bd911d289e1fd46a688c30fee4af4461880317362e144c7908b145e37dc7b790951556517441388171aa22cd4720918b1036469ca4b8d0b248e208440a86f3096618042448e870af215fc6a6944f223a49045a593a51f6220947bc90dd1d621fec1c48123257e141475b906903d6068486a83f327a6474c91594131a324e7461481d902964694534829d1c9e365473c80491ece39b473a930327864c2c9bb52bd903e34c4a598dc725a23b448de92bd1b5134fe40a84890de612cc95f87f51a9a3abc772881f0fee34fca3092bda9a2151c8025377982e527a920c8290e3243ba8e9c3f3103607ac09191d3061208cc085924126ee4af466f9344a8bb200c41088271032517440a84890ff6440c6a687290e564c3c38c882920b62094904882d1f625264517898f143641fc6fb908b1ede206c40c91a7292e42545558d0b212e517488187fb1a9a1c64414882114d23654a4293051f6220947bc8827102a1224394872b261e416c7ba8389182e20b409186f3170a41f495283d507a641bc0f88f331e46012c7608ef3212252a45e294392556532461492b501e634b4a078a7f286e436ca3f91851e724ecc72190dd21d24b3485890871d263e1c85393b725ca45b480b8b9b29123abc4d38e2aa0df3534a2e871910521fec88192a52242206c4108819024628bc4c78a1b20fe469c5558df714d23654a428fb1104a3de4413881509121ca4395930f20b6422c7b794971a161bcc5c28817134a48c4a59906f1da2390c6d594c91d2a1a0c75791e5048e4314a3a4e95970a3ec44128f79134a209c40a84890ff651748818d4d0e521cac98787191052416c7ba898f103620648d38a1b1556205c9188a69145e52cc7688dab299229fc715948920fe37dc8458f6f292e342c6ca948520de390c86e9095212e4c1460b8b9b1d622e8c7fc90ad1d2a3534a2e8719182e2e147d888251ef22aac517898f143641fc6fb908b1ede206c40c91a7292e342c88187fb105220845348d95290a269440a8817246241bc72190dd212a425c9828eb1104e1224394872b261e416c7ba94b31da2)) (q (ReplayFast.packedGroup 4 0x33b46c992a710521f74a1f88191e4a481c38c8d2925aa17e42f88599299545a68f6881b1d0e04e42048815103a209c244908b1f6206844128ced1b2645a47438fb108123c944008d28a2d32064400860122d24bfc3419437270d47b640e8817103647b440a908b104e1a0c379881d1d0e206c09c8fb10812209467688290fba49ec8f084891df6205c2598eaf289e20647928d57232a0c841918dd5103e4b6c75f51ed9d0e20941cc8fb10492422c413882d0d0e1f546a687e7027220542448eaf23da460c3fe87270822207c908923f0f1e1e6c8b3900d256a026404b8f8d105247c49da922f24ca20647d98383289a3c2a8cac8151d0e10240d0900d02723ec4676882721163c946ab8321064646543798f909e17209c84588151e16396c72e9236a117422c3fd882ca1173a1c7d8881b100220848458f091049422e845881d105214ec6a688150c023a1c40d8801104204e420488270de612247a187dd24223c748e492bf286e359475a508b9d0e3ec440c881b1002208420488251e4a422c694ce8706460c8441084091f6234a4895508b9d0e3ec440c881b1002208420488251e4a0c8c1908f09240e0e641c18139211606840d58dd520ee01240e181c124fa33bc6f891c6a1172e6c40e881b10022aac4c7908b14d2423450d8e3b19ee) (ReplayFast.packedGroup 1 0x40e8f47100252bc4104f479e8e206aa57d4af23da205440e88270912422c7438d4d1f62102440d813903e245a440f87ed104a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008004000000040000000000000000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008004000000040000000000000000000009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008004000000040000000000000000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 174, 206, 219, 235, 251] 0x800080008004000000040000000000000000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
