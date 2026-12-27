import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x400708de1b034050060)) (.fork (leaf 0xe21bc36831) (leaf 0x10c611420))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb6d662ca)) (.fork (leaf 0x16e2a453827) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023fc7b87f)) (.fork (leaf 0x15a24446885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x2023c476871)) (.fork (leaf 0x104a07) (leaf 0x124641274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xcf597242)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1422741081d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf85e93d0)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e80c)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x64048)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12b8a6)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3105209411821441004) (leaf 0x12de54278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12589a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1c22844e899) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1035ff260)) (leaf 0x1fa3846e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 20 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x13583a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xbbd70238)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe8dca252)) (leaf 0x3943a86d0ce19832c6108a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1111f7)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd45a1340)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d638c35863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfcdf225c)) (leaf 0x1b23244c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11de34466))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc8589310)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x9a11406805)) (.fork (leaf 0x1722844c895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xf45e1258)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x2023f47687d)) (.fork (leaf 0x15226444885) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdedb636a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xb0559232)) (.fork (leaf 0x15a2a452885) (leaf 0x15587a))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1328b4)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 16 2 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 10 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 13 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e21c436869) (leaf 0x10e615428))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xb956b2d4)) (leaf 0x1722a452829))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x15a2744680d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe6dc6250)) (leaf 0x1d236464849)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd259d244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc21742884d)) (.fork (leaf 0x13a26c4681d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfadee25c)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d434859) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xc458123c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13225c43817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xf1ddc256)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x14e25c47887) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1c629451883) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x105e04406)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11d88a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x4e01c)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xec5d1254)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x10e21441803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x124818)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3345688d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xffdf825e)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fe3bc7586f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xcbd90240)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762744d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12d82a)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x108121) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13623c4688b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe0dba372)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11a884)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x10a60d264)) (leaf 0x1c237c6e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 17 2 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 7 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 25 6 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1e21c437869) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xb7d68236)) (.fork (leaf 0x1722a4538a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a27446885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe5dc4250)) (leaf 0x1d2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1fa1f43d875) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd0d9a244)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf95eb3d4)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x1f23a464869)) (.fork (leaf 0xf21dc3a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19216424809) (leaf 0xc2d7e23c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xf3)) (.fork (leaf 0x13225c49817) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xf0dda256)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023f47d8ed)) (.fork (leaf 0x11e22443883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1c22844c891) (leaf 0x152874))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x104e02262)) (leaf 0x1fa3746685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 84 [83, 82, 92] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 20 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xf21d432835) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xbcd722e2)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023f4788e1)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683286))) (.fork (.fork (leaf 0x10c15d) (leaf 0xeadce252)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23d45c879)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19a31446885)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfddf425e)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1e23bc7586f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xc9d8c240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xba1340e80d)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xf55e3258)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1fa3d47687d)) (.fork (leaf 0x19226448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x105159) (leaf 0xdfdb836e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2b452825) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x10960b264)) (leaf 0x1fe37c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 22 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1e21c434831) (leaf 0x110619268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11c888)) (leaf 0x1d22e454829))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x340580a012223044010) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xe7dc8250)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1fe3e47b877)) (.fork (leaf 0xfe1ec3783f) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x123816)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b634c2d853)) (.fork (leaf 0x17a2744a81d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfbdf025c)) (leaf 0x1f23846c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc6585308)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1422644b895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x12c828)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x13222443885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12681c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1c62cc51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x106e0640a)) (leaf 0x1c237c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 24 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c23807) (leaf 0xbfd7823a)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xeddd4254)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x12a23444885) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd8daa248)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1c236450899)) (.fork (leaf 0x14227c4e899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1015fb260)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x2f41f83e07b0e41a82d03a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcd593242)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf75e73cc)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15626c4788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb4d622c2)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x158900))) (.fork (.fork (leaf 0x10716f) (leaf 0x133836)) (leaf 0x1c2374688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(inc h 4 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 20 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x400708de1b836050060)) (.fork (leaf 0xe21bc34851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10613f) (leaf 0x11b886)) (.fork (leaf 0x15229c43827) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1288a0)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1e23a468871)) (.fork (leaf 0x10a17b) (leaf 0x124e42482))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x122894)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x15229c14827)) (.fork (leaf 0x1422744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf8dea3d2)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x105177) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19216424845) (leaf 0xc1d7c23c)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x70060)) (.fork (leaf 0x13225c49887) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf05d9256)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1141fb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdb5af24a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1c23045089d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x131832)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 20 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(inc h 5 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xbc571238)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1a626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xe9dcc252)) (leaf 0x1131cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23dc74879)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xd4da2342)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x13a25446885)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12f82e)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x120890)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x11e21c07807)) (.fork (leaf 0x1b22e44c895) (leaf 0x148860))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf4de2258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023f45e87d)) (.fork (leaf 0x1922a444885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xdf5b736c)) (leaf 0x1aa32462845))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb155b2b4)) (.fork (leaf 0x15a2a452825) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x108e0a264)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1d638c51863)) (.fork (leaf 0xe21a428831) (leaf 0x10f617268))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xba56d2d8)) (leaf 0x1722c454829))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1a22444788d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe75c7250)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1111f5)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd2d9e244)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xfb5ef25c)) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xc4d82302)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e2644b817) (leaf 0x1478de))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xf25dd256)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x18e29c47887) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdd5b324a)) (leaf 0x2023045c841))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x2023fc708df)) (.fork (leaf 0x1c62cc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x106605408)) (leaf 0x1c237c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 24 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1e43b857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xbed7623a)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5a034)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xecdd23a2)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x14621441803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722d44c895)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x130830)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121892)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1a624c29813)) (.fork (leaf 0x1762744d81b) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf6de625a)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12789e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xb4561234)) (.fork (leaf 0x15229c51827) (leaf 0x18c711620))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x10ae0e264)) (leaf 0x2023846f861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 4 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 17 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩,(up h 112 [111, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1d639471863)) (.fork (leaf 0x1e21c437831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xb85692d0)) (leaf 0x1d22e4548a7))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x15a2344280d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250)) (leaf 0x1d2344648c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x126645488))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf21a42c849)) (.fork (leaf 0x1ba2744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12e8ac)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1f21e43b875) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc3d8023c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x7f07e)) (.fork (leaf 0x13e2644b817) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xf15db256)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x12e23c43883) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822844c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x105603404)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ea1e43a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x102145) (leaf 0xbdd742e6)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x42004)) (.fork (leaf 0x13225449885) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12a824)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1f23a45c879)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd65a5246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xfedf625e)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1762744d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xf5de4258)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1fa3b46e8bd)) (.fork (leaf 0x15226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe05b9370)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (.fork (leaf 0x15a29442825) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x109e0c264)) (leaf 0x1c237c6e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 22 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 126 [118, 110, 94] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 25 5 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1ea394718c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xbb56f238)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1a62cc4a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129822)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd3da0246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ba2744681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xfc5f125c)) (leaf 0x1c23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11d633270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc758730c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x9211404805)) (.fork (leaf 0x1722644b895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xf3de0258)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19226444887) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xde5b524c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x119802)) (.fork (leaf 0x15a29451885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x10760740c)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 3 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 13 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1d239c648a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0xc0d7a2f2)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x43)) (.fork (leaf 0x13225442815) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xeedd63aa)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x12a23442805) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd9dac248)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1622b4548a5)) (.fork (leaf 0x1422744c891) (leaf 0x1736df5bc))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1025fd260)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x114a27)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xce595242)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17626c4581b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf7de83ce)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5d642c6)) (.fork (leaf 0x16e2a453887) (leaf 0x2b3))) (.fork (.fork (leaf 0x10a16f) (leaf 0x10be10266)) (leaf 0x20238468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 20 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1e21c43786d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10413f) (leaf 0x11b806)) (.fork (leaf 0x1ce2a453887) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2744888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x128820)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b468871)) (.fork (leaf 0x10817b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x122814)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c628c31823)) (.fork (leaf 0x11519b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1d2394648a9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424845) (leaf 0x11e88c)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x6604c)) (.fork (leaf 0x13e2644b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xefdd8256)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x3105209411021441004) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdadae24a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1422744c821) (leaf 0x151872))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x103e00260)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbbd702de)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1a62cc4b893) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xe95cb252)) (leaf 0x1121cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x112a23)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x12964b494))) (.fork (.fork (leaf 0xe218428849) (leaf 0xd4da2246)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x19231444885)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xfcdf23e2)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x120810)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x6a0940a805)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xc216428821) (leaf 0xf45e13c0)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023f46e87d)) (.fork (leaf 0x19226444885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xdf5b724c)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x108609264)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 21 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 19 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ce38c51863)) (.fork (leaf 0x1e21c436831) (leaf 0x134838))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xb9d6c2d6)) (leaf 0x1d22e4588a9))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x10e1f5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13b846))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd259d338)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe21b42884d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xfadee3da)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1f21e43a859) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf1ddc3b6)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x18e25c47887) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdcdb2362)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f4708dd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x106605262)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 18 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1e43b867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xbe57523a)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x5602c)) (.fork (leaf 0x13a2644a885) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xecdd2254)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x12621441803) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd75a7248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1422744c895)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1005f925e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x121812)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3a06c0a813)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12d8aa)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15623c4688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12781e)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xb3d60234)) (.fork (leaf 0x15229c51887) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x10a60d418)) (leaf 0x1c237c68861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 4 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 11 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ce39471863)) (.fork (leaf 0xe21bc28831) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0xb8569236)) (.fork (leaf 0x1722c4548a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x2023fc6f87f)) (.fork (leaf 0x19a2b446885) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe5dc4386)) (leaf 0x19231c62849)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd159b244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x19231c24847)) (.fork (leaf 0x13a26c4a88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002403004) (leaf 0x1da3ac718ab)) (.fork (leaf 0xf21dc3a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7c078)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf0dda3b2)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023f47d8dd)) (.fork (leaf 0x12e23c44887) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a2334648c5)) (.fork (leaf 0x1c230450899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x105603262)) (leaf 0x1fa3744e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 84 [83, 88, 92] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 3 (by decide))⟩,(up h 100 [99, 98, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 20, 68] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 18 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1de39c718c7)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbd5732e4)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023f4708c1)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xeb5cf252)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023e45c879)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x107151) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722a44c889)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xfe5f525e)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1e23bc7386f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213425845) (leaf 0xca58d240)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12223c0880f)) (.fork (leaf 0x17627c4e89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf55e33c4)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1922a44c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x108159) (leaf 0xe05b924c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ca2b452885) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x10960b414)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 19 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 25 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1e21c428831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xbad6e238)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1a626c4a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc5b877)) (.fork (leaf 0xfe1dc3783f) (leaf 0x128649490))) (.fork (.fork (leaf 0xc214426811) (leaf 0x123896)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfbdf03de)) (leaf 0x1f23846c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xc6d8630a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10a20c02803)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf35df258)) (leaf 0x3a03c0700d119c33048050)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15226444887) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12689c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x107607262)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 3 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 6 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 19 2 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc33837) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc057923a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x60040)) (.fork (leaf 0x1aa2644a885) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xee5d5254)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x18a25446885) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd95ab248)) (leaf 0x1822f45683d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c22844f899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x101dfc260)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1121ef)) (.fork (leaf 0x10117b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcdd94242)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x16e25c1b817)) (.fork (leaf 0x17626c4981b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf7de825a)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a23445885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe2dbe24e)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb55632c4)) (.fork (leaf 0x15e2a453827) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x108a0f) (leaf 0x1338b6)) (leaf 0x1c237450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 4 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc34831) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb7567236)) (.fork (leaf 0x1ce2a453827) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023fc7787f)) (.fork (leaf 0x15a27446885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe55c3250)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x2023c468871)) (.fork (leaf 0x10c17b) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd0599244)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x820fc1e83b)) (.fork (leaf 0x1422744d88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf95eb25a)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x106a0b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc257d23c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x73)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf05d93b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161fb)) (.fork (leaf 0x3105209411822042882) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdb5af35c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1c22844e821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1318b2)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 9 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1e43a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca13422805) (leaf 0xbc5712e0)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1a62cc4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xea5cd252)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23d474879)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xd55a3344)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x15a29446885)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12f8ae)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3b45686d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xc958b240)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b22e450899) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xf4de23c2)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x15226448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xdfdb824c)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ca2a452885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x108e0a412)) (leaf 0x1fe37c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 19 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e21c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11c808)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1a22c44888f) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe75c738c)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1161f5)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd2d9e33a)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ba2744a88d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xfb5ef3dc)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc5d84306)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ae2644b817) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf25dd3b8)) (leaf 0x1e234464891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdd5b3364)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x2023fc788ef)) (.fork (leaf 0x1c62ac51883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x106e06262)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 2 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 18 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 12 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1e43b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xbf57723a)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xed5d3254)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x18a21441805) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd85a9248)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1722dc4c897)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1308b0)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xccd92242)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf75e725a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x19623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe1dbc24e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xb45612c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x158880))) (.fork (.fork (leaf 0x10416f) (leaf 0x10ae0e41a)) (leaf 0x1c237c50861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 66 [65, 98, 2] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 2 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 2 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ca38c51863)) (.fork (leaf 0xe21b434831) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f418821) (leaf 0xb8d6a2d2)) (leaf 0x1d22e4548a5))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xe65c5388)) (leaf 0x1d234464849)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c336)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfa5ed25c)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1f63ac718ab)) (.fork (leaf 0xf21dc34859) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ae2644b887) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xf15db3b4)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x14e23c43883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c2374688cd)) (.fork (leaf 0x1c62ac528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x105e04262)) (leaf 0x1c237c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 18 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x109145) (leaf 0x11d80a)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x4c018)) (.fork (leaf 0x13a25449885) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xff5f725e)) (leaf 0x1fa3846e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fe3c47786f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcb58f240)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a26c4981b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xf5de43c6)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x19226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe0dba24c)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11a804)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x109e0c416)) (leaf 0x1c237c6e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 19 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x1ea394718a5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422805) (leaf 0xbb56f2dc)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1a626c4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1298a2)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd45a1246)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ce38c33863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfc5f13e0)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11221404805)) (.fork (leaf 0x1722844c897) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xc217428821) (leaf 0xf3de03be)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1922a444887) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x119882)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x132834)) (leaf 0x1c237c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 3 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 76 [75, 80, 92] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 19 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ee1e43b837) (leaf 0x11662526c))) (.fork (.fork (leaf 0x107147) (leaf 0xc157b2f4)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xc3)) (.fork (leaf 0x1aa2744a885) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12b826)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3105209411822042804) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xba15429815) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1722dc548a7)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x102dfe260)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc68871)) (.fork (leaf 0x10317b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xced96242)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x820f41081d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf85e925a)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023fc7d87f)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe3dc024e)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xb65652c8)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x10c611266)) (leaf 0x400708dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 26 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b64541897915093f7e7ed8fdf15253f6e7ed8fd114f93f6e7ed8e1914d93f6e7eb8fdb14b93f867e98fe09faf3f4c7eb8a4a9fa73f4c7ea8a369fa73f4c76f8fcf1442288c50b8a19141227d44f7895f13e13f867f08fd71fb63f7c7e88e1915ae2ac455d8ad515822afc5258a5d14da29f45498aab151a2a3c5418a8514f629ac52d8a491482290c05d858b12613f7e7ef8fd114fd3f7e7ef8e1914dd3f7e7ed8fdf14bd3f6e7eb8fdb149d3f5e7eb8fd514713f5e7e98fd7144d3f4e76f8fd314153b7e5018fa314093f867f08ab115793f867f08fdb1fbe3f4470c8fd51fa62ab45578a9915363b7c51c8a4f14be29bc53f8a9115262a1453e8a6d14ba292c51b8e131416288450c855b125d384e5018e1314093b7e7eb8fd3144a289c50c8a0b1dbe28127f0cfe11fa238647ef8fdb1faa3f5c7e98fcf152a2a5c5418a7f14de297c5268a4f148228e45128a27142e283401289ef13e93f6e7ea8fdb14753f565178fa514613f867e88fe115013f465398faf14e93f8670c8fe114e138665318fa714c93f867ef8fe114c13f7e7ef8fdb14a2294c5208a3b145e38645184fe19fc23f7c52a4fe19fc23f4451f4fe19fc23f545164fe19fc23f6450a4fe19fc23f745004fe19c12381c4f64fdf9fa23f6c51e4fd19faa3f445154fd59fb23f545094fd99fba3f644ff4fdd9c0e38144f54fdb9fa23f5c5144fd19faa3f445084fd59fb23f544fe4fd99c0a380c4f44fd79fa23f4c5074fd19faa3f444fd4fd59c0638044f34fd39fa23f3c4fc4fd19c0237fc4f24fcf9bfe37f44f14fcb9f96371a7e6cdc51f97251c6e14fbf9f7e31ea7e4cfbf18f13f1e7df8c769f8b3efc63a4fc39f7e31ca7e0cc711f7f24f46374fbd801226840054fbb8012267c0054fb9801226740054fb7800a26640034fb5800a265c0034fb3800a26540034fb18012260c0054faf800a25d40034fad800225c40014fab800225bc0014fa9800225b40014fa7800225ac0014fa58002259c0014fa3800225940014fa1929224fc4ac4f9f928e24f44ab4f9d927e25244aa4f9b927a251c4a94f99909e002a7cbc84d00153e56425800a9f2720cc0054f919062002a7c7c82f00153e36416800a9f1720ac0054f899052002a7c3c82700153e16412800a9f07208c0054f81903e002a7bfc81d00153df640d800a9ef720640054f79902e002a7bbc00b102a00227bac00b102600227b9c00b102200227b8c00b101e00227b7c00b101a00227b6c00b101600227b5c7ab000d3da63d480069ecf1e9c0034f658f4a001a7b1c7a3000d3d863c480069ebf1e1c0034f5d8f0a001a7adc783000d3d663c080069eaf1dfc0034f558efa001a7a9c77b000d3d463bc80069e9f1dd40034f4d8ee6001a7a5c771000d3d263b780069e8f1db40034f458ed6001a7a1c0070ed200127a0c0070ece001279fc0070eca001279ec0070ec6001279dc0070ec2001279cc0070ebe001279bc73d00053cd639d80029e671ce40014f318e6e000a797c73500053cb639980029e571cc40014f298cb6000a793c65900053c9632b80029e4719540014f218bb2002a78fc5d700153c762ea800a9e37174c0054f198ba2002a78bc5cf00153c562da80029e2716cc0014f118b62000a787c5af00053c362d680029e1716ac0014f098a52001a783c527000d3c1629280069e07148c0034f018a42001a77fc51f000d3bf628e80069df7146c0034ef98a2e000a77bc51500053bd6001851300013bce27c80029de313dc0014eef89ea000a776c4f300053bae27880029dd313540014ee789a6000a772c4d100053b8e26780029dc313340014edf8996000a76ec4c900053b6e1e480089db30f1c0044ed7878a002276ac3c300113b4e1e080089da30efc0044ecf877a0022766c3bb00113b2e1dc80089d930edc0044ec787320022762c39700113b0e1ca80089d830e4c0044ebf8722002275ec38f00113aee1c680089d730e240044eb7870e002275ac38500113ace1c180089d630e040044eaf86fe0022756c37d00113aae1bd80089d5300241bc800a9d4f00241bb800a9d4b00241ba800a9d470bfc0024ea185fa001274fc2fb00093a7617c80049d370bdc0024e9985ea001274bc2f300093a5617880049d270bbc0024e9185da0012747c2d700093a3616a80049d170b4c0024e8985a20012743c2cf00093a1616680049d070b2c0024e818592001273fc2c7000939f616280049cf70b040024e79857e001273bc2bd000939d615d80049ce70ae40024e71856e0012737c005056a001a736c0050566001a735c0050562001a734c005055e001a733c005055a001a732c2870001398e14280009cc30a0c0004e5f8502000272ec27f0001396e0af80009cb305740004e5782b6000272ac1590001394e0ab80009ca305540004e4f820a0022726c1030011392e08080089c9303fc0044e4781fa0022722c0fb0011390e07c80089c8303dc0044e3f81ea002271ec0dd000138ee06d80009c7303640004e3781ae000271ac0d5000138ce06980009c6301fc0024e2f80fa0012716c07b000938ae03c80049c5301dc0024e2780ea0012712c0730009388e03880049c4301bc0004e1f80da000270ec00100d6000a70dc0570001386602a80009c2f014c0004e1580820002709c03f0001384601e80009c1f00ec0004e0d8072) (ReplayFast.packedGroup 6 0x44928bec78f0f2a3e728bdc7a10f3e115a8bcc93b01ca0774108517786020cac1b95175815243447cd5173925a13144d184c0a2c3458444e8936a2e324c403380c8a2df214c7d0516d84e6250a8b5c1351f3d45a62d48930a2cf22d4239894ca2cb0dc44a2516384ea250a8b0d08b087e252a8afc0cf126145763ac82971281456e7389146a2b338947cd515785b6252a8aac74f1285454e0d78936a2a3115c4a5514f8bbe24ca711c9371c4e388c0d7514d9266177c323514b839624e28a4c8631265451e4a1822504e545161928317064225143ff874b1285450e4a182932283086c139513f9c8a3e7a89ec94304ea264413c513b929a07bc21b9070a27324c42d289a50b4544de0638930a26b3dd47b683ed224e2532899c1ef03ca07c44a6893911662462898c93b02c6085a897c24b128144b649885a5135e16a2895c9450ffe20043dc87d31f3944a60d68936a24f21c44398fa09ddb24e449885710b463bb435351258ad615c44a8512383ce085a84ac5f12129448627e850312a1447e499850f223b218c323511b8ea21d5420e5119928a1ffc4ea8806a22f05a432f8210a22b1b7425f511383ce0852888c86b10d23e82887c295083944364a2873f0fa2201a885c1ab126d4426496800f220f24b44b08033125942c63e390b0a1ef43dc6945105a1ee349a87ad0f51b11440e87a8d8aa20343dc69550ffa1ee34b287ed0f51b1943ee49887b121f315cc2d150f79a463ed469250f59b0a3eec6c350f3926e07bc0d550a98c4e42a2873c93703de439a85ed0bd1a8143c685e8d3ea1df42f46a150eda17a3512875cd53067a3552874cdad07da36ba873c43703553ab620e84211d5a4382872c19112693d3e498859f0b463d3c77d8f9ca1bb24c486e8f9d0ada1682871cfb9071543861f183dd1f3d437e3558938a1bb14c42a08f9ca1b706cc49b50d99266191c3288f952151435e49a8427032143561288940a1a7253425290b707c63e7a868c575015624e2867c9310b821efc2d150cd928a0a641b750cb849e2502864c7450ffd431e49986470ca23e544308fa0a18b253473e8e810951430e300812b126d43063d787b71f3942fe49a816b202942f669d8fb71a7942ee21690b9911e24d285bc4a51da212a285ac3d504e542ce3dd90b190c623c2857c7d51f393cde3d987c31f393c9e4a68919122e3c9c79b8950a15b3d842a98f5b126e07bc855c917129942a630f8fa0a14f018402d894ea14b3b0c7cf50a38a121cb2850c86507b2250a84fc0e70b8624c284ec37113223f6284dc4231326107a84ccf5b1f39425e3e68f9ca12b17fc7d050938c4218ac7d050918426261c108508f928a1f343d88804a11b1d541538944a117226c44c893708822532844c32506421ffc843c7451285421618b83131262143c4a15083884e10b447c50819002251283fc5e30bb63e8283ec945062a0dba83dc465117e253283cc4ab129941de7dd8f9ea0eb0b7416c8f9aa0e7065449a507189522532837c0e5128941b61298940a0d724ec0b28216a0d337ec7054ff19fe233f2833cff119f541967f88cf8a0c73fc467b50619fe233d27f5cfeb1765417e7f58bb0a0bb3fac5d7505b9fd62eb282ccfeb1755415e7f58ba89fc33f8459e4fe39fc62ca282acfe3164d414e7f18b24a0a33f8c591504f9fc62c82709ce1315fd41367098afca097384c57d50499c262be2823ce1315ed3f7e7ef8aeca08b3f7c5754fdb9fb62b3a821cfdb15993f5e7eb8aa4a0833f5c5514fef9fde2a2281fcfef150d3f467e88a78a07b3f4453b4e199c3229a281dce1914cd3f4e7e98a589fd33fa452350399fd229127eacfd5146940de7ea8a329dbf3b7c50450359dbe281a7e7cfcf13ed40ce7e789f4a06337f44f0502f92922302816c949113d40ae4a48890a05324fc3905027927e1c7a812c9490ced408e4a38478a043251c23b501f928e11d280ec9470885406e49e823ca03324f41155017928a1ffc4008f4b13a23e7280ac1991269404e01b892ca02310dc49b500f836224da806c1e50361402e2f785f91f41402649d81dd0429401e1b58e7d06dd401649c857311721a9a801c93f125a250c11486f2a003217c1d78fff8c363ff62fa86071f413fee4a0821b0526092a7fcc7bf0d8223c27fbc6b71feb22cc47a4ff387c20f9c7cf4ff199e23eb46794feb974a3eac5d34fd986da25127efcfdb15a63f7c7ec4fdb9fae3f6c7f54fdf9fb63f7c5554fd79fde3f5c5454fdb9fae3f6c5474fef95062a147f6cfed126214e44974fed811224b429e892e9fd72a9c5588ab89faf3f5c7e88a7a9faf3f5c70c8a6a9faf3f4c7eb8a5a9fa73fa47e98a489fd329045218fe59fca24c428889329fcb01a4496850d12653f867f18fe116553f8e58e8fb1163d3f867f08fdf1fb62c645828ab11fc62aec5548aab15362a345428559125d3f8e7098fe11fa63f5c70c8fdb1fa22c645588b1b15fe3f9c5758ad11fc6292452d8fe514d629ec5474fe7960a2c0c56c898115b53f967e98fd71c323f445828b0315a22b4c55f8ac115722a9c7f18a4914b629ac53d8a8b15062a1405a858512613f8e5608abf160a2c0c5208a43016e161c4984fe19c263f845804e1395e63ea457a4fe19fc23f6c7ef8aef15e22b6456d8e13151a2aac7ec8ad11fbb2afc4be8ac09fb32ac455d4e1395b6)) (q (ReplayFast.packedGroup 6 0x250a995c45512954ca6489894ca64f16944985325806224b2991c6ad12714c862d08930a63f201c4a2531d9006251298dc80912894c664028944a03b422c80e53179f6e1eb298acfbd10a14c4e7dd8834a6233ed43c5530f8e2e2502986cfa309ad4c2e253894ca613071c49c5307895a2532982c71b12814c0e7dc8820a603064c49a52ff842624ea97ec21712754bee22d894aa5f3084449d52f7842a24ea97ac37312894bce3288932a5e3168c49852ef8b3e24c2976c5a712614bae262892ca00f401c4a252e9819624c2973c569125d4b960668930a5c709dc4a152e186d6251296fcfb305854b7613e8942a5b709ec4a1502da11640b296cc0c912614b5e3ff8944a5ab00d449652d3805e24b27d3cfa70a314b4638a8940a59f1c644a0523d8e2625027cbcf9724794b360b88675126d4b2e49c8f1b1e3a1ab2964c31309254b1e14c841ca58b1cb44a14ee38ea2222283dd16720f624e276ecedd1dc6186a961c94304ea09cc14f9218a583210c41e8fa0a57f3ecc3bb52bd83ca07bc95dc9391166253295cce911d32465295bc94b129a10dc83c840708b54ad643b887512a147a64a58437249548f67c6923ca117422c8f452b38d2624d2958cfbb07353eae7d58160a55f24a47fc52ad928a0c4c955c29906d54aa67f2850b04e53f867f08b549dbf3b7c50f52a79dbe287290bd21717714a9690b8bbaa547485c5de52a19826305a94fcc1318314a766098c14a30f461c620529ba30e310a94cd187187d485690a8c50a52f48546295295a42a313a909d2131a394a4e9098d1aa42348446a65291a422352a907d20f1afd4a3e9078d80a41b48346c9528da41a3652905d20b1b394a2e9058d9ea40b48146e651e1a3c23752903d2071bc94a2690b8bbea50f485c5e052859826306a941cc1318394a066098c1ea4ff461c622527da30e311a93dd187189149e690a8c54a4ef485462b5275a426347a939d2131a4149c69088d4ea4df48446a8526da41e360a935d20d1b2d49a69058da0a4cf485c5e15265a42a3162931d2071bcd3f8e7f18b3aa4c348146e7525fa3c2375a92ecfe116ad496e33386690839496631686231f41495e08481111f3d422e21c908b129549561f883f31f3d494e8c681caa4a324c418580a3019948ee4a289212475493e49a808b20e549364a68f511eaa245a925c4591295492607289450f2e24ba923c7a1125d46864988fe50a164682921cfed248549163da91aaa4871a0408b8190a4833e347d0500da01a24da91fc1e5042d48f678d8fa0a4771f3440152399f2e3e8291bc78d218145868b0849712353bf677e90dea46b3bfc78190dea46724cc2f08507206548c686b8e4320e548be0418f9aa45b12544a69161244a245a915c56d0ae63e72914c4c31259489e7f285070a1e450c496522583e21b4449b522392960ed422a52218bca177c872521f86de251290ec7bb124223d290dd1952433095c12f894ea08b039c2e389309fbf24c404e8083019140ce32389329f9f24cc30f864e9fab1a3c49751839262460c0668fe9814e3e6a709cab1156d3f867f08fe39fc6384c7eb8fef1fa238647e98fe91faa3b7c50e8a19142e13b44974e139c263f6c5588ab69c27384c58b904d162a3f9c5734edf9dbe3f3c81889df13ba40cc4f7895b13e1384e7098fdf20862b0455f904515b225f456d521792662edc3328bb4a30f461c49c8c3b0d7230f28c3cc3b236630f290ad2151272461c49d8c4d03d2312a90ad215129a31343678c4aa30f31348c38c4aa42b31348c28c4aa427345c7d98d18a42348444a19213128a1eec6a45211a42224c46a483231a8d484e90889311a920c646a352119a921f2c6a3520f9af63ee46be520d9b2247246c7520b9b323ef46cd52079bc2378c9039209917624e2903cde322ce3782902cdc9240a252c85d8dcaa40b37244458dcaa3c337446e991e123d345844a651e1a3c247a44a5520382d60652900c317063223d28ffc52d1f3947f687090789ddf3bbc7718950a3f724c406580c712e647e61b5836f200e39dc8fbce9d1f3547d663e86df18fd47ce6498c950e0e1bec4a851f1806a004c006894ea22f445c32f893aa3df3edc7ce51ed88b610dc8e151eb8cde05ec49b51e99ba210e46e951e79be237ca8f2c43708b5478e04f80a720e947866e8908b1ba5477e3e388f4a3bb073449c51db9c5e3e6a8aac29d22a947660b78f9aa3af2a642aa8a9aa3ab3ebc7ce51d388423aec20e51d1811a0b0a8e7c0b3069612128e6cb3f0c022d028e5c5fd12a147261d783b3129621244a051c7860a0c447cd51c5897e24b28e1c94d22c246f28e0c2e1129541b6126895d20d946fe7ea8fe8a37b24644a651bb85c20daa8dcc4e1097d46de63e86f118fd46d66498c95046208dc4a751b383ae24cc35d893aa3633a0c8a951af927205d404e81cea35b020c0459190a357151c2a98f9ca353019c0439136a34f246c4a651a58e5e250a8d1c9151299468689b919f810e24b28c1c9310106027c0665187a30e460a8cec421083a3b448cdcebb1f3d4666216842711ed465e3a887fea32b250c13b896104f9464e046808523230cac1988f9aa31f065c49a518d813a028c7cd518b824604847cf5189926a05ac0cb518783f61b1449c518583ee07fc49d91838d8e24da8c0c93b03de084a8bfc6f70dfe) (ReplayFast.packedGroup 6 0x49848275367a08e413a93cd27924ef49dc81dd03b220b4414878d0f125234a44908d21124e349c487ed0fd241b4834946d28d24d749ac905d20b24d349849344e259c4a2512930ce1324c148fe91f893a9dbf3b7c9b352a7a54e3f4a820d2a720813f5e9538fd6a40b4a9c9025399a54e4d9a93cd2a724f149de9539276a0774a9c81d5105a54e4412878d2a721e14a469539290a4234a9c9085271a54e49c287ed2a721f94836953920ca51b4a9c946526ba54e49aa905d2a7241549a69539268a4c34a9c93051bfa54e46fa709d2a71c254da69539368a72f1fac37a53958fd6160a9c9c87d0eb94e4643e8724a71f21f431a538d914622829c5c8a311294e261038486a70f081c1945385869608ba9c1c34b00a14e061fd82aaa6ff0fec11f537d87f6013a9bdc3fb07f14de61fd811ca6ef111c2225375888e0ba29b9c48108fd4dc624080b0a6df12040a9536d918619e29b5c47d08f53f6e23e81509faf3f5c7ed52059fae48129b3cfd715914da67eb9368a08341049b351bfa37e2b127e9cfd315894da68df8acaa6cf3f4c5654e139fa6384a931d2631bd9415e82b8dec9f9736dc7e553659b6a3f2a952cdb7254940f66da92a4a4db49b46d55289a51236aa939d27320794a1e943903ca6c749cc6b05361a50e35827f8ccd91fe1499e66c9266a6bf335c933535d995633029adcca919814d666558cc29f7f3efc648527b9f7e323a932d265191d4a06940927aa17b42f493d50f7a50243da9abd0bd21ed4d565ee8bf4a6a72f6c5fa535197ba2fda9a7cbdb17ed3fae5c38feaa0632e247f5526f971249ba92ed25d16dd3f867f08b6ca09b49745b64fdb9fb64132821d043209948167ed9204a06f410c90251bfa37e2ad27e9cfd3156940e66f78df2a06b27bc81a4e1993e240d292fc9ef24bd40fe4f8925ea51f4a3c6d4520fa41e369a93ad275207d40f693a8d62a52749d46ae5213a4264a4a7e8d2131ab140fe9098d5ea5274a4c6ad4fefa526355a7e9cfd3153d3f5e7e98fd6a37f3f4c8df52639bbe498a82bcddd24c5481e6ed92069f9737047e552a59b7e3f2a7e6cdbd1f994a8e6dd8fcca4db35cc93652899ae249b2939cd0d24e54a1e68592729fe333bc7f8526799da3fc2833cceb20cd4a666749066a0cb339c832521599ca4192831cce320c54a5e6709062a0c3337c8305279a4f232ca93bd277193549e693b8c96a07740ec6425277a07632027dfcc6d1f7d49966358fbe9f9331a47e44fc798ce3f1a7e2cc651f893f0e6318fc4a20b44147e14fc198be3f0a81dd03b1f81441681d8c60a4f730e493d50f7986e49ea93ecc3524f94406619927ca4ff30c493f50ff985e49fa94dcc2d2535461e615929aa1e343c48c35295984e461a81dd03b252943c681d8c28a503304494050bd981e4a02941cc0d250543be6059282a50b302494250ed980e4a1294fcc05253d4a86601929ea5234a44950529d97fe4a8281dd03b25394a46600903ba0762f8a908cbe7207740ec5e45271a0762f327f5cba11fd549be5d18feaa0bf2e7c82f50f5973a417a82ecb9b20b9440e5cc905ca0b72e5c82d5059972a416a87ed0fd20b1485e5c89058a07740ec90b50fd972640ee81d8b74a41b2de481dd03b16b54a365af903ba0762d0a935cb47207740ec598520ba0762cd282acb1320a94a2e5889054a0a72c3c8295051961a414a934d26920a1413e5849050a07740ec8275269a0762c2a826cae920994816573904ca0972b94825504995c6412a930d2612091411e56f9048a07740ec823526195c240ee81d8ac29c2740ec5634fd79fae384a820d0411c2540ee559903b153946fe81d8aa09dbf3b7c8df52a7a54e46fa834cdf720d147866fc9068a06b277481a525f93be40d27e5cfcb24bd3f367e691e09f973f2c9304fcd9f9a4812936d26d24d14a3e947928aa41f483c905526da4da49aa947d28f2519483e907920ca4db49b487e528fa51e440a907d20f21e949b66bc926ca51f35dc947520f9aea483a939d27324dd49d693a9270a427484c9085293a5264a42939d27321d949d693a90eea427484c85e5293a52643c2939d2731a7149d693a8d36a427484c69a5293a52634ca939d27321fd49d693a9100a427484c87b5293a5264412939cd1524e549d66899274a427344490952939a1e4a4a7e0cc5d1f8149ee93d9264a4fb49f493b527fa4fe49e294dd29b252d461e8c39214a52b4a546129298a53b2ff494e4feb9fd6499a82fd05f250d417682e9288a0b7416c9515059a0b24a9290bd217171e415a827cb07209d411e56e90469fa73f4c7f7503ba07640fa7e9cfd31fa140ee81d903c9fa73f4c70c503ba076295c81c8a1b206d40d681a903113e548268b39208a69b0b8c9a5d247128147e66fa8df720d146ce8d986b9127147b68f6894aa003215480051fba3f62512712ce2523f144ae847912aa1130c5c84452c987aa4b228e8cfb323a1468628791a0a47f074c91f514d82d245328bbd17712893bbe34a893a9e473c8c777534988aa252a8b0c8b522c1441e8839012a16f42dc4a653479f5e02027d6cfad05113e967d28058a68b073c49c5343839224e29a0cfb1020d4cfe252894ca67b193c499533b8c9a24ca99cc64912654cde3258932a66b1b5c49d4fa99f5216da999c6a512714cc63538938a65f1aa449c532d84f2))) (q (q (ReplayFast.packedGroup 6 0x53e681e8dd920ad4f4e1cf93d2a9ef0e7ca7ac43322a1443e1d5910ea9e740f4a78cdaf27f236b29b1cca7197a334c94c92671a124d8c9db9289190e35b47e19293230e341c950921517d2333c5e78cb920b232845bd8c9519261c14a0454d1a57a0794a6854cd928a3594a6654ef9a02423467f53f9a7f23fcaa3ec30d28f953563e394d5128553b665a8ccaa9d732544c58c92a9d331f41148c7ea9cf48ac99054e5a73e4a72a71c93b29c307bc97b54df83ca4bdaa6ecbc5259a2f1aa6dcac10aea2afaa10d18716f6508495054d9968251cc59f54d7978a05c45e35421a8422fa2a6ac7bf299e0a4c4a253d58c3622b49ea54d39aa635541a383411f35534692092cb22663e447d054cfa8f21efc97054cda8c24edaa65ccc7131e3312a64d1731e3e4ce292fd25f096640d2a63c935021e4392a1dc9430a1650eaa62cc7d0dd231faa61c6e7260553066638cc504ce096c4a754bf87423e7a7c4d1a31f1242aaa5ec7ef234d52ee21e9152a97320e441f8fa0a96f2d047fe8b3ea96b029c97454b3992a08cc649549d9fca51e4a4e54b1927605a497c54afa83224e2a56d095126d52ae9658fa0a95324cc36092329feb1ad47fa54a7993a32d2a52d25f096a40d2a51c3cd23294e2e9c587229d2f24cca2e9033223e457c74b91a0a9431794499549fa8ba40cca4ec59d226d526e4df861aa9331b649625497927240549848e410296525683b9258a92744dc4be80d0a923472430d542ba8561092a47d15f12d24b9274bce9723b552363df9436a9170c2418e8f9aa9134af40f89432a4834b2c92054879b5a40f2a3bc74728ed521666382651989520e2f986031f4151be2bb946ea9031a7c99b547f91e2272447d547d86023e6aa3dcbd317d950ee4a18745287551e63e587c10f9224c4a3bc945062a250aa3ad403207951ce7fe8fbd27f94ece7e28cbb19aa4a647e08cb719a24ecaa38c93b02ca4bf2a37d1750ade51b67da8f9ca8d70ec48875469925a141ca21932122e63c147ce94678dc64afaa32c05f00ca253aa31c6b5116623e2a30cd530fba3552a2fd259127205ac8ee4ecd9d9a4b6aa2ecfe52065516e95e81e511f2516635a8938a8af0f347cf54559d7245b2a29d2f10c7e4cc2a28d0972155513e8ba914aa89b0a644a1544b90aa217c7d05225a44a2532a24d1ef1f35511e663826119895116374923ca88714bc29f8f9ca8833a1c8a9543f994632e466a92991a124d8c9448d6d2526341c90a8ccf19a2331c6628cb504c232747cd8c950476324a84ccf69213150f66a98d55065a0cd47cd543b8dba4b12a1cc16f22a550de35b88b311ed50d60b8816b266150ce0b8816b21bd49566d792551b5950c63da87c5285f24c47ce922b0a5e45a2a16d2bd03ca23dc35b8938a8570f941ef8f9ea85348ac49c8f9d02d615bc8a554278aee15bc7ce54259e0a4baaa11cca7197a334aa10d059179d507e81e9056a83b31f410e8c7ea39717dc8e5541b8cd224caa0cc931231a4b92a0bc5351261505610c90e29c7340348a98e0f1c72253aa09c6310c5e3e82895c299054244aa836d06d1281504649885070a664bbaa07c945212e4c62a06c0451ff5502e4a69185267d50265b9925916e144be4a08295225d501e299852d0a7624c484b906ea3d72f148f58bc6a80b150c2a58f9ca80736bc7f98daca22336bc8888daca7df4fbc4a254019682049459f50978fa6425a9ffc09b01263e6a9fed0c322d54fee4a68f9f07ea4fe67d89126a7ef3b047cf53f5a5de490c81953c5a67a3f3c9e2509389fe424c99d53f39582029455f53f1992a08d46494ec5a2a63b1486d53efa632273c8405141a282250a9f6ce3f22d5426677f9098a78f4f1c80f53eb926e462c89453e9a316442a9f3c92d245226a497553559e024d529f2c93310ae189c99b53e39c8e42929f0c6dd27b14f7e1ce8f9ea7bb250427186dd24794f6e4a292e1243e3a6c83a53d99fda021c8e251ff8a7647fa9ebc39d07463e7a9ead1c926914f4e21d9150a7a3354c9e18d54a76b36bc8938daca4e3042c9a0511d8a16447288ac92d09c644529e1c7e527853a3e74790daa6ab1bb47ce50379b5e21bc6d64edfa4d63b7c8249051166e49a48298b611fa6416481b928b16722d345b38fe3209a2d4c5b49031170643d49aa927116fe440c5ec8bd521fa2fc45f68be921ee4a0c942929f24ca440487f918726b63f247e38fc3191632246438ca51942327465e8cb9196a499c66a8cd127694f3e4a28f9b20ea0cd48b253cd844e438a9e5d38507f94f269bd83f4a78f4dcc10153c58c4e3e829e1c7e11f394f0674d8f9aa77f39dc7cd53bd8a8a3e729ddc339067e253a9dbcca719464d7c9db53b98aa225429dbccbd1972334c66793b5a5324ece90a8d091a0e4d8c9498d6d25114ec614c91faa377251415191baa75f011449653ad887a492a9d5c945232241d48b25017a1023d6480b53a985ca1e6c4a5511ba2364e9e1528940a74b1a3c4975061a0c2340a93cd27919994e8e6588ccca74332c46644fc19906326281dd03b193d3f166418c9ea52b4a547e250f1a1e23f0294ed2951f814a7e5f2929ea423484494e539f97ca4a7290bd217179543f687e8bd0a51b4a345bb539d96ba2dda9cdd28d16f93f4e5ae8b7ca417482c5a2504f96662d12829cb331695411e8239052a4c3) (ReplayFast.packedGroup 6 0x4d8eabe949d26c550feabe949d287d3b7eabd957d298a527476f5275aafa49d2909d57d24253fbeabe8feea4ef55eca629276a20b55eca629104a52355eca629290a41b5314abd920ca4d755eca62926aa4d35314934504da09a3faa818d04d206149be826926ea54f53149535041a98a41028dfd4c5237d384ea628e12a6d353149b4539ba98a55ec9cd5053aaf6414a930d4c524c14816902928aa73353149cc5279aaf6531493c5287aafa4a1a81dd57b298a40ea87ed57b298a43f2939d57d24e549b6a4e926ca4175314905504faaf6413a944d49d25114a3ea4e928ea41f52749075361aafa4d82949d57d25253f46abe8fd0a51b5314abd928ca42355eca629210a1e35314abd90f0ab6755ec59b55b1aaf62ce27f1cfe316a556be7f18b50aa93552449a55ad8d2e24ba8cfd19f0bbe24d2a68d225212a534449b55ab86320c5c47855a99dfe3d8c7ce55a785ca4d2a864c9450f764322ad2c88b085a252a9fbced127ed55e62139221222e24c418b92e5226e06f47f2893920664bcc7ca861f25822384abc55a3925a0a34136826f23e1568634a892eab3f3fb404393270b8224baacec93708763b0c807559b908a13ac30d559982d24cf2acbc6cf0d864bfaacac93124564c9aa9bd2490f2e54daac9c9450e8a4c7a8aac165053241ba8a1d1431282250c422930f25a208a48aa916ca86324c435b9430a78f4f1c10055918c4a18744a8558fa3922214a97558da59a437aac5c461092551164a084e52889429676a90a4ab1324c497689bb25dd561e49c932f138e4cc2ac2d29720c6560ea6593a0ab0339047cf557f87aa0594837c3ad0839421e18b8321210e25128aed15d0ea241bc9ed50439fda3f942cb92d8a82f077c0f0941712693f763da925d917223d27f3c1d323114b360bb92cd12714156902905525163f9c824504d9fc641345ac925d167e26145a05205a98a481456d8ad91fba410aa65ccdb29963372abecd2f2afa2504698957f27522512abfcd2f269a34c2abecd2f248e34c2a4ecda52142368a7f1cfe32af72cb4a508b2ea98b24bc50c84ed142d49765a8925ca0874e64821541da83a53144a04f7983ba24bc7bc869525ed52c632f94b09ef34894ab381dd11a651e449989c5125e55e47bc868f1356184c307893703ca24e4abd944b21b242a47f2949d0b3a3c1c991932f25d23fb4045808701063c847b180a71f3648a47da8f471f3955ee7c28f8322653d2e7a58f4723893c6e42a89c5289641fc78d55799266218c4a1956711a651e44e2892f03ba55e40b281690d2a1a3c4d59009126e4894a5681e50c36178431e892d265e021c0339492aaf31a5497c5577a46a4b9aabac0a70af63e6c7da90c0a96b519471480d09fc3263497d4fd79fc62d445b48b8321ea2f5c5f890ef22023f24a9d90411fae4a2c59c8b4d16ca2dfc8818bd317da43b487f8fc7191a32246538cbd1c26412c8288b3716922d845bd9059179e2fa495091871f86321c6518cb919aa4a646848fe11fd64d449ab8fbf26ba499caaf94c1199e485468392732386341494b8ccb196a32747e28c93253a3a349cf8f9b242e38a49ce8abf24c2413a8e1d27524da35b46b78d6728c23f42a8cd13720e6524c35b9432aa772a649ff8a9aaacf24bcab3953aaae7522c8b65565852a5572a9dc1dd2a76059449995652ae6252c8cf892f02d21a5434789ab0d26402449b922503de079449c89c510be218ca8c89430c364f548e492fb1d02470c0cf8f8320e6493c85490d901064cbc7f28f9b29161644a5a55738d2e24baaaed55d128555c6086819aa33f17848cf9220aadf31f41108c7eaadb087cab5c11521c5559649789332aca252c213842d2ace5582ab4ced31f3d558e84a9562a25f250427684e1225e086c4965253a4a624e2ab3c6950d1e402495e8936aacb1a5c497545f92664364a2f92f2aac751cc807555b830a556aab0c9c511ed557e04880971f3555760339140a8570a3ca15514fa942453c80a555b8852061c0c19209217e405449c88b32a0555660a38938aaaf3b5c8ca55558896454aaa9ce831f353c6e78d92f2a3fb47f44a6555198460714610554fa5d647147808f4d212d553610e91c4aa974e7490b5549810e4392aa3c9431f36522c12e92e2a6d32ac49b45545916624e2aa1c92d04364b4aaa0c16b217e4034a508ffeaa7f0c7c7cd553d843a458aa9dc92f03ba1a5497c55399f62512aa9bc945269a54caa9ac9452a670c54955553185461072a97d11b083954b63ce879726560eac4a0552b958215ec55f4f09a1523c1e9978f0726453c167828f0921bd4f764a0874527b9549ea938938aa5321744995527a1524c8aa92c4671f3d548e42f90d90bba512aa90cfe525c5547e760900ea95b217c42a9519295954768ce8492aa3705c433e9072aa33489442a94d0a44b46149125517843a250288dc94522364b5aa8ac10d02da4c02a89c933267226f499b551192664cf499b85e51fca4b4aa87c9450e821f5c98d550d8c7242a4312861d0c36180c4a854bf875252faa2bc41f08420e74a2b550b928a4c744e69318aa1305cca825507929a10dc83c92b70852540c8709505821a4052a81c94d086e05b48fe550190be215480591210be6180ca2554ffa0f2101c8a854fda5de3bec9784f699262141c89c92ef1ed2510aa7dcec927ed)) (q (ReplayFast.packedGroup 6 0x48240ee84eb1f720e8c08a8eb9125a573497d908b086e10f4296853b129a522c84b892128aa4aa48d3861b1f1a43629b5d5b923393c4e84695f9128651dc4998db917f624dc66e94a120d24814ad88fe32c0637a4afe8be12bc2316c67f892f09d62ac46ec8f1328f20c54184831d12d2522c4a28d652a764ffc21e904125f6492c1ce83ad07560e8c73e8e7f1f3e2d64656919d2806354c6498ed91dae2da40b48b71198a4cb45c5904d17064d4c87a935717ae2fc487791011f923efc9ad935f270a24b4a748023191638646528e13197a412c6699051253256cc6848b4f26c22d945bf910317a62fb487690ff1f8e32246508cb9199e485468392931ada4a2481e90572072479c879892120023fd29c2c6e9005a406408c9385023d3c4e4a19477294242342758f1327be3b5c2ae915c9e27250ca3b908d1e2656e29efd3df22c145768ca92e325ba3f948e286e91259458621293f725f53c4e846894328ee24cc09f81690d6a52840ee8fb90746045475c945525f624b4954861b086e573486c903325e625343a987411f1a54344908f1322c151dea3b915ca047580cafc95e1125e13ac7f692e70d2e1a3c49b902302d2021c496808b0106077484684eb1266467cae6874526d6250c1d192fb087a522c7cd8e9f25c64b747f286e927b15736499894501ca4bdc9ed81e5062a24e44a186b522394dae0ee8937204624cc8cf81650116020c904908d09d61d149b592f729c648940f2894d1272248435a8f79215a48d486088f4a6d705a449b80bd017e08349718e9f1dae3e6c9ff843d25f6442c8e493fd0c35408e043892d01160774846917925f2578c91f8945017a02fc0f787510e8a4b8c8b6841d1d3e3b5c37483ab0746408c9b59018ac0757e4afe81dd2bc242344979087084e580c3a887452b9a250c24992091e4648b40b495e3083a1084adc83ab09323b448ce957f2462021c04580bd125a4b8c8b686e91d3e406480f936ba6d608b2abfc92f247e1a3c49b522d925e5784afc95fd1e46427c916842703ba4234b0187510e8a250c499919f210e5734249957f0e821d4c3cb84eb1c763c442358f15126e05ac92790731fda020c9738f9b27fe52ea78ac68f125d3c46213919f0926482449784eb12721ad4788885510be238447788e926323c547f68083010e022c05e92e7125a4b8c8b6868f0dd23a7c49b93d9257e3e6c9ff863f213210f4a1a91529e2b24e4213849321ae41cc9668e4328aa526c7758f15126d51568e48847107a109497d90d927ee3f94a2a4eeb9272186c805950d25e64cc4775948312a13c567878f1528653c46213919f092624bc275933d28ba3f3c31392e322da4b0474f8ed72936186c34b89371e22435c8398eb91c863e7c8e7c39d2bff10ec97d4f11926e3fb4041808b25ce3e6c77293ff087a56448a98f111e1650ca71dc92f213e4824912820d083a1084adc91c909324674a4d861b129a24dc49081e502da24e483986b51fda52b4973933d215a48d4772959121821f6c98c4f23884e077484696030ea21d144a18933233e421cae68493241255fc3a0875325ee445c9128f231c7641cc96681b92bfe24e271dc1dd211a13ac7f68083010e24b4a548e3b03ca06f449b92e929363f9438693d89e4723847bc4e3b92721ad44969209128613aca54903328ba4cf47e792a925c64ba431386e91c363a7c76b8e3b258248a4347861b1e4624dc2bc94e3015a473c80f522dabf2109c0ee892f2bc257f4b018933233e421cae68493241203943fe87f325ee445c7bc922d2af2020c043892d0d2e1a3ca54924b126e41d40f28ea312724ba435a945caaf348940ee80e5222e109c8cf920920e64b340dc89390d6a40ccabc859121bd580e213908703ba4234275894501ca45e497b8169244a580c24993db010641cc0b7868f126d580e4a2908d210e4b8416e921f200e109c1eb8933233e580c7f68083010e46b483a892d065a52a48fd8fe528ba4f6499d92eb11ca23643738f1f24733e2491c91a2ac0741cc96696031272580435a894d28ba38bab01d18d28320344360945cac0324e445995ff8d6a437ca2e9492ab9b1d14ae655fd8d2624baafdc1ef12422532afcc92f0d2624d2afbc3ad265557d66b695f3a54a35ac94755f19b7243a481e55ef992a1c0464955ed85c2488aaf5cf5f261d57a69fe8b3eabcf49d48e18d6d207a4a949478daf1ad6240c6aa8fd09df33bdc77c9032abcb4af4af1d2fd12fe4bfaaf0c695125d577e2a491eeabbb218c4a155db928a0b641988fd89c5f464471780d0abb3252c16c843522a1575e479863d2645575618a91faaba705e47cd55d18ada15cc8be55cfab4a109c47854778ea251daae6c3d51285572e9669300ab9307740e989311fba24e2ae3cfed29421a0487251ef8aae47bc9ff55c58602487aae1cfed0a6a41caae0d4c7125956fe2878932ab7b24dc4a5843725164becaddc42921c156e61e983a3083956de7f694a12b6b1a0480a528b926e05b480a8e3f201d3fae49b894d086e43cc8a98e471fae0e741d18f9f2a060f348ce4fd7883e10741e990e0ab534bbcad49168a93b428420e557d9e6e4bc2852ce45214950be87d8931288650bc3dc9588a98b0f54963557baaf65314abe949d1fad470eabe949d23854ecea4e957d27655336abe949d29994edea4e957d276d) (q (ReplayFast.packedGroup 6 0x4dba9e7c3ab12821a3c49b869310c6250c4a2829925c2487cad3845105ba0cb49e7816f1dba41caa99c85d2afe586c1d58941239224bc347893703ca24e40f789ab10c6250c49089450532219c8aa92252c321b5442f89c5119224c4aea81dd22f20c54a99953720fa3f9403394b108a20b74496919f27624bcc30d8f971f263e44a2a930f26523a6437187e50fc247549e7561b925e26ac42e8863128624844a282992afe219c20e82092c360c04ae2921f237624b474c8e9d128217848ae8fed0a664b92b0dc85d10c6250c4908945053255fc433841d0412059c0b4842511c237a44558dd920d224bc347893703de40e482b81e5127207b40f58bfb0d262f844d58ab122aa2d6491296190daa316c42a885f138a236c46488df296e33746dc961b20ea0b840b789411cca24c4aea831501063f94972914f20e64364714844b107a3ffc8944e6592422514abf82e1195a2504b0c868f126e41d40b782dd2a76569c42e8b8b02ce05a4581893928f63084a6b8bfb0d262f844d5886312860a6467f886722aa2d646b386d518b6215442f89c511b6232446f94b719ba36e4a6d8edd229e40548398eb708964fe46d7903d26de0c5483e8e6526e242a441e861b1ffa44a4aaf94b4a6e34bcc2c8932ea6df53a4ad78b6917064814ad88b4d16ca2dfc82f8bd717e243bc8808fc91916440c5e98bed21da43fc7e38c89194e32f482092a720964144ad98b4916c22dec82c8bcf17d24a848c38fc3190e328c65c8cd525323424937935326ae49949ac92671f5e2b649b3904f273a485c9cf929d1f8a32d466892151a0e57349398d531aaa579c3f287e11a0a3e74a3492970a6e4afc66593a30dc6530493b800d1c313b764d589c51fda0214041892d0bc2141ca08952325e64c84975855f0b7a16e441e85731dba564430d94690df23e443f19310ac3753a461094d72b5e2da449c947b17062c0c90295b1169a2d945bf905f17ae2fc487791011f92322c937935326ae49945c5910317a62fb487690ff1f8e32246539359128a0a6467f8d671fb254cc9709151265639944988ad9061a422c21d8e87034e06940cf842929b654ec7cd93f927324a9c7d793292092411c9b387e50fc256cc8278f9d16922d8c7e9939d0a6e416490b8bcf273e2fa494e92a1230e3f0c6438ca31f8a32fc65d926719aa4a64684961b19a2485468392732bce341494b8ccb198e3314a4294c104ce3e7c9fd801d07ee4dbc9b8961d268e063c9a086290299587649889390aea02bab0dccb5196e32bc6568fc122fa325438592beac3324d4349892eac2f11c489d907908164ae2b0ace951d2244eaaeac9451262077407295d4ac273f944a2909f0b0e24c40ee95d4aad7089cab550e3a94217848718227125958464a1821b1fda02149778f9b1fca4504749932cac1f0e8c21492faac1b05b44a684372a06582e74d90d2ac1318fcac35607a47a5114b02c229125938bea4294c12c03049c7cf5313a62641faa3dcb730c522dc2889c1d322255376880927d184643b4a6e947aab9b342493992932b993b467688c94abfb43fcafe4f1f92621704a08512f89d625041d582e1225d46b64a2893508964c048c78085041e571483a5579928a250c18092b925e9520e0b38163125a557c7cd80851c56023c8a79325041e01747ec8e65129d56ee4938921129a10dc80792fb02da56eaa5dcf9b257244ec74f8e9523293c5621b81ef21c2558c0b692b29e2314dc7ce4e3ba2322532884cfe500ba4bbc4a78fed00864422abfc94b0d2e24ba768c705192548b6769932c9e471e7c49753df926e0f749ef55c5928a250c95c95c49cff03947bc4fbf926a043caa453dfa1c2462ca73c16d201d510e498944329cd50764db92e6a9d353a4a0e892ca2c302147cd55cd9ada4a22789c1d3127148064a287bf2401478e4a688b328a141161908492ab974c8486f8fed2b95480696b9201208a4bfa9bad37501dd51c60f79470a40325143df85c525ad47ae5e28bc723d619c449c547796e62dc4811c629029624e2af0cb05208a2c0aafecfc719124d8a837c16520dd3bfe77f8efb25cd4ec68a489431266271442f820d03de07947bc894d1272248486c89451fca141c18a93b0abf3248491292bd03ca42b449c86b51fea48d486052b7929a07bc95b5603ac0657e4afe81dd2bc24234904902321ca41cca5092cd28ee1d144a280e522f24bdc8a48169126648940dc89390d6a447c819945d21be4684393915f0622480447991e31d2e27647ec8e87249551de497868f19ba250cafc95fd03ba408c83992cd178e439472194a1241241a458292052b623f8cb018de917c2578462d908d19fe24bc2758ab1126e2fec0b7816b12723084a3b8db912661ad49b58169027e2d645c58b6920624d4c9ab86971bb23c4c54d92e720825734a01916127be47241d58ed91dae186c6568b71198a2e0c87a8bd717e243bc8808fc91f7e5154a3c8315063a25a4a4589451aca4cb421e9385249624b47418e7d1cfe53a40118d531926322c70c935b194a384c9af8cbd2096334c82892992b6634245a7936116ca2dfc8818bd317da43b487f8fc71912328465c8ccf242a341c9498d6d251240f482b903923ce43cc490900111e9515635a92dd232a4b8c4968fe528ba1ba4a918f93261d57364a1893326d604fc0b486b52942) (ReplayFast.packedGroup 6 0x56bc5b4953b20824154ad88b4d16ca2e1487a8bd717e240c49a990ef250249947cd94691c26412c0b7892d010a359c4a2816702c633fca50863d229e520c5b981dd03a6083c5bf893115b224e46108b031fb2440ca2a9047220244145e9926b2b663f245f68b49191643b45b08ca521fe4e6c9ac8fc720b2322487e8ca117d232fc95092672a963f0c64393b31aaa24249dd932f002615d49a3545595822afca6d917512713e5e7cf839d08664bea9d8d40928ee41daaa5d1872536308c9cf947b2a954d4662d8b8b2b5e4814ad88b4d16d62d945c290f52082412482895b316922d845c0910317b24a9c9b3904f1fa641645ea8bf329ae2f3c5f7928317d24a1493e8fc919164e7490b929f24fe3f1c6448ca7197a334c94c903126a24a04932935d24ce05bca7793b72b9a321c6838fc3242a461c94d8ccf184630849488cb903a648fca348ca102d2453c2838ed121b1434656090d1157d52c65b8940928ee391483b55fda1da57f283ed2a31dbb35ac7b4d28f1b654136ad7939920aa56c45a68b6b170643d45eb8b6516fe440c5e98bf315b2412458290512b662d245b08b7b20b22f3c5f7928322023f2464592a726ce413c9ce921717d64a1487f8fc71912329c65e929f230e3f0c6438ca31972335494c8d09209a4d4487b926526ba499c9cf929d1f8a32d466892151a0e57349398d531aaa4a243ea8d6d1ed249d4a348d0524ee4f3e9d19296a8d324b470c8019207d4dbe82895b2a05310d47449391a2a2575e203933ea9eb0e74a7a5533874610a4ab5561bac3625340f789370d1e24baa76d4ed252d586eb0c957f1156376436a8c5b10ba218c42a885f138a219c83488e11bd2237ca5b95af128653a466e8db9124225146b3915505322d6467f8b69125e1a4c4d5868f17c224dc5fd94d703de079481c89391842415ca3d8b8324de4d4c9ab92652c3603ac10680e504162c14a08910f083a474c21095b912622b64902892d128232b49fc94db2b6236bc9cc8b4d207a41245b2905116fe56cc82f8b4917ae2d845f88b7b21de41748808bd31f922fb464590ed26ba43fc7e38c89259654cc7cf94851da646541a78d5317164d8a965c78f0f2a1594aca5533925e2714a08892d126e218c4a189450532219c0b6810d231e4054215845108923fb4abc92ef25ce191432093ff200244a2b0dc6d518b6218c4a194e9125e1a3c5fd893703ca3084b0c94d70d262f8442a885f296e56bc42e957f10ce24844a2915516b22da449c947b170649bc9a9935724ca23846f488ab1bb241a40f7903920ae0a6467f8d67244a232446f88db19ba36e44e28b03240a56c45a68b6516fe417c5eb8bf121de44047e48c8b2c360eac4a08cad26ba54cca6d9399259617842ed863d20fe575c49693b51e0e4cbc7688b8b259a40f42ba85730ae232948819025197a2f4c33d926717da4e4487690ff1f8e32246508cb919aa4a648148cb5193a321c7e1918725422fa45e7905916f62d845a495b320a2412456c81dd062a019c04380d0a053342466e8cd1242a341cae692731aa63554af387e71a0a40a494b8cc719954b2e497868f126e079449c953329b64e64431894329d21b5462d8c2117f61a4c5f0961929ae215442f94b72b5e2174abf8867124225148aa8b5916d251ec5c18b03240a56c45a68b6516fe417c5eb8bf121de44047e48c8b24de4d4c9ab92652c360eac656935d12820e741d188e11bd222ac6ec906903de40e482b81ed03d62ac414c8cff1ace271446d88df19ba36e4965917908422b649fc90491b5e2e2c828903d220656cc5e98b4917da2d848768b7b21fe41647e38bcf19122fa495091871f86321c920900725c2487cad382dd26de39bca23943d276d4dbe66e894329d256bc5b48b83240a56c45a68b6516fe417c5eb8bf121de44047e48c8b22062f4c5f690ed21fe3f1c6448ca7197a4e6456c904920a256cc5a48b6116f641645e78be92542461c7e18c87194632e466a929924de4d4c9ab926526ba499c67f953b1f364a9c7d7936f26ce413c9ce9217273e4a747e28cb519a2485468395cd1aaa1f943f094691f3a018c29b92bf0dca45b2920d4e92b5e2da45c192052b622d345b28b7f20be2f5c5f890ef22023f24645910317a62fb487690ff1f8e32246538cbd27322b6482490512b662d245b08b7b20b22f3c5f492a1230e3f0c6438ca31972335494c8d0924de4d4c9ab926526ba499c180830d2a764a9c9b3904f273a485c9cf929d1f8a32d466892151a0e57349398d531aaa50f4af387e50fc23ebc682917d1f3a4a5ca348537257e1b8c66593a3290a49dc7cf80171c314b2e497868f126e079449c953329b64e64431894329d21b5462d8c2117f61a4c5f0961929ae215442f94b72b5e2174abf8867124225148aa8b5916d251ec5c18b03240a56c45a68b6516fe417c5eb8bf121de44047e48c8b24de4d4c9ab92652c360eac656935d128247244708de91156376483481ef2072415c0f681eb13562ac414c8cff1ace48944e288db1192237c66e8db902d2059c20382090c362e2c6d692cb2482440c81e944b17a63b447c88bed194a4ca48768cbd21fe499c7e38c8919424f3c18a8301061a2b64a9d9049254e41449b395b3209e2d245b18fd3273a416490b8bcf273e2fa494e92a1230e3f0c64393b31aa650f43f08faf22fa))))) (q (q (q (ReplayFast.packedGroup 6 0x341c93991091a0a4a5c9d18fc124ee32546498ed1207e1c047d090a91e4248ac99851099ace25146dc9108ac2753bca7486d518b6074c6108b8b2b5e2da449c947b170643d45eb8bf121de44047e48c8b03ba24c4a6d939920aa56c45a68b6516fe440c5e98bed21da43fc7e38c89194e32f456c904920a256cc5a48b6116f641645e78be92542461c7e18c87194632e466a92991a1240c49a9935724ca4d7493389450532359c8348db90abe2a6c9539367209e4e7490b939f253a3f1465a8cd1242a341c939961327464a5c6829109a4ea35b49369109251e35ac7e890eb129a40e4af39056ac27074c6108b8b127251ec0ee8ad91262536c9539367209e4e7490b939f253a53a47e092771da240fc7d090d921523c84b099330a21336e4952905723f240e46f590e9240e36cc9514f1ba906250449789ab2c36586436a885d10c6217c4e288672afe237c4a185e11e3607740e9893128223c7c49c85070a66427c2b3855f0b7a16e44a2932125fe45540b490d925e620f430d950d1f263e44968930f1e5e1b8c988922a9e371784a418941125e1a3c49b89ab2c365864abf88ab0daa218c4e288df12864bf497b909f1e3650444a295371242253421b95d505421054205931f25f64cfc83c87d50f9e10ac74d834723fe3e6c973816f27fe454aaead57f10c6219c4559619125e1a3c49b894d086e583cb0d86d525fa1a4c4a195d50856022c18e91e925f64adc9458e73073a3e7c76b92dcabab24bc34789372afe253421b961b0daa2174431886725ee4bf48359483128226ac3499619115657548ec9151084a56f4884818523614766aea892f0d1e24dcabf894d086e05a44d5961b2c3222ac228840720024764a7f55d5925e1a3c49b957f129a10dc0b489ab2c36586445592fb256e101c80091d9a67e439c8078e9b1d124762884cfed010602fc7cd915d2b773a6474f913aa90724bc34789370d262ac4b0d96192afe22ac6ec86d510ba218c42a885f138a219c83488e11bd2237ca5b8943052a0eac887906f084a058c0b38b591716520c16f82db05c225146b289212b7625348f3843707d2415c97d95f108524384a5881291c92391471f96111e3e077480480df2516253ca328083016a3e9490c8f9aac2324dc0b691532bc233fc5f08c5b128653a466e892d1c32086cb0881dd03a6062c4988ad91842441c99294550b8209241209109195e324c04a808f1536534c76f5611a5ee4a2c84f80872c21520e42e886710c6250cabf910f17160a548378b590756109467f9619125e1a3c49b94d717f61a4c5f08ab11156376436a8c5b10aa217c83488e11bd252dca748cdd1b724544995843b086e10f4214842b129a40e449093f920ae25146d7903d290632bcaea892d043655e47fd8f9b2a760214a34816f2386405408680271f3e3b4c89e51c3ab5e2da482090552b622d345b28b8521ea2f5c5f8903126a643bc94092651c26412c0ee81d3041e24c456c893918422c0ca2a904728f6440490595b324ee2dfc7e48b492206322c5b08bd326ba2dec5f6905921da2f3c87f8be91f8e4a84644954b194e3f0c65e8c8724ce328c81d8cb9196e335466893a32532485494b8d091a0e341493991c2abab520c657885f10ba55fc43383ab10c6250c14a84252c3221544e288db11564cac214892f0d1e24dc8a88437129a4fe46d78db911c237a46ec90692072415c81e8921128a10ac21e908b221e2e2c8378b5902ce058c0b48cff29ae2fec3498be113562ac4b0d86d518b6232446f94b729d233742f095d528be3c6c9798b0320124bdc9708fd9126250440e9817f03160c0429985670abe16f42dc893918423e6c990947b0c3a15d434c869d26520cfc3f387e51dd64494915860d1f0e4c3495f84b7096240d4abd9346a90724bc34789372afe2174431885510be271443383ab1156454421b894d124225144a18295084a5864995842927f2422c887816920de26acb0d86d51192237ca4185e12baa4bcca2f883d0c36402c3018f1b20124bdc7ec941103a624e449885610b7a4c8489286990fce4ca278dc0eb01ca5042a2fc86312862174abf9619052a24bc347893710aa217c43383ab1156454421b894d124257549958429084a443c7d0945f1f624fdaaeacfe50a0e5752a2fc5e102d224bc34789372c3658644e2885f2a46517aa41c92f0d1e24dcabf885d10c6215442f89c510ce0eac4559151086e253449089452c324cac214843b1286443c0b48295084a586c496821b2906183c960883d1f624fdc7cf8ed3227a3f9486c945f9e26517aa41d57f125e1a3c49b885d10c6215442f89c510ce0eac4559151087a5864995842b12860a5421b894d124224b4abc8f9b084a10a49fc843b2116443c0b3816302d241bc4d586932c36520c78d922d8c124c4a78dc93702de24b4042821b0c363ff486d8e2b1c52557c0478f1b021a4d0480a932503a63f9449c862925e53c6e14a842528563e7c4a78ed31daa01747d2548390c6219c42e957f12860a54497868f126e215442f89c5075622ac8a88437129a2484496957904361094b0c932b08524fe46d78db911c237a46ec90692072415c81e842b087a10ec8378b59221e05a45fd869317c226ac55886d518b62324a5b8cdd1316324c12a80432906186c7c98fa11e363ec47f2922d1f3d520ea7494d71716) (ReplayFast.packedGroup 6 0x528642e885510be27144318cdd128653a446f88c911c237a4abf90690daa316cb0c892f0d1e24dca6b9483128232b478d8867128a45545ac961311b6586c5c592f7213e0394a508bfb0d262f84a5b95af16d22c1490295b1169a2d945c290f517ae2fc48778ad91262038497e816702d244c449691c3053254cca7789ab156222ac6ec816b292e3f9431f850309fa2dcc5bf910329ba3f246459109264e517c89e8cb52af254ec70690bf010a397c7cd557995b22c140b38943128a45545ac8299125a2fec49b8be1156222ac6ec86d518b641a466e94472af20c04a11915d2432026454c91531c1a46b289eccdd128653a4497869317c252dcad78b5916d22c1490295b1169a2d945c290f517ae2fc481893530d1e2fec877928124ca4d745bf910317a62fb48768ad9156224dc49894ed20924144ad98b4916c22dec82c8bcf17d24a8493f8fc71912329c65e9267128a0a6449694ef135622ac6ec9069227a511cabc8ccb2846569c94b8d051e1544f6a748bfb160a4814ad88b4d16ca2dfc8818bd317da43b456c8ab1126e24c4a76904920a256cc5a48b6116f641645e78be9254249fc7e38c8929de24bca9d92a726ce413caa58fc3190e328c65c8cd519a24a6490a8d092482341c611913d25963414973929727fe332c86d94c102523ccaa2fc937157e4344a2a80a91cbf41d421e900f20024542a76d39920824344a9d4f0ba64e3c2ca77927f1f8e32246538cbd19a64a64684913d1a0e48546678cb91942328c64a91f3190e3d7c8058fc30c36461c3848c23257e5652a11d4e92b5e2da458292052b622d345b28b8521ea2f5c5f8903126a643bc940926526ba4d7c9938b7f22062f4c5f690ed15b224c4a778ab1125e2a6c9738795259651bc6118abf21fe49047e392991912508a884c94329d22f8449b94d72b5e2da490295b1169a2d945c290f517ae2fc4818935317f643bc940926516fe440ca6e8fc919164d745e98bed21da3f940b58945053224b466e8fed0aba162ca84901515362b0482092a72092411c9b395b3209e2d249ce8b61242e2dec9cf9059179e2fa4950927f25363f1c7e18c89190e329c6518cbd1972499c66a92991a123ccc66792151a0e49cc8848e0d29da3412706c94329d24a9c9b3904f273a485c9cf90412092411cad98b4916c22dec82c8bcf17d24a8494d8fc3190e24b464e8fc5192643c470c903f1c1a0054011894f1cbe4cb2799c937288e5214a608f9f2abe3b12920cd0929d24814ad88b4d16ca2dfc8818bd317da43b48209049254e411cad98b4916c22dec82c8bcf17d24a8493f8fc719124d9c827939d242e4e7c94d8fc3190e328c65c892d253a3f1465a8cd1242a341c93991091a0a4a5c9d18ccb24ee530470c8011207d525e49892f325e24bbc3508fed0a6e5424a379345292e3b64a4a54a1925e1a3c5fd89370d262f844d588ab1bb252dca5086451e2a4bbc7f690beac27215442f94b72b5e2174abf886710c6250c4a2915516b22da478d9483128253bc6569619125e1a3c49b94d717f61a4c5f089ab156222ac6ec86d518b641a44708de91192237ca748cdd138a07740e9893115b224e46108b8b28f6536c8188b8327324d4c87a905520924d5c5eb95b124ca2fc45a690ef16ca44045bf8fc92206322c5e9935d17da43b487f8fc71912329c65e92672c26191483f8ed1194232e466a92991a123c5484f855f16062a6c82892a72b664d9c5a4904f16c24e745bd921720b24e7c5e7929d17d23f0495091871f86321c64e8cb519a24e8c90a92971a0e341489e4f1592722b64498892f160a4b2c977855d2bcd584eb0c81dd1262074c49c94db28f62e2c6108ad910c6250cabf8f1b125a25148e1885d10ce45545ac82991ace54cca41894129de32b4497868f126e535c5fd869317c226ac558961b1156376436a8c5b10aa217c4e288db20d223846f488c911be52dca748cdd1b72584c8e992ff083a108484f91c9160a4b2caf3855d25de4c9c7f286410a0613f42b5861b1e2a3b94a80894d20724ad482b8daf207a49048b682292c0e3cb4987561399ba1b5462d894329d224bc3478bfb03a6308449b94d70d262f84a5b95af16b22da45c5903126a64d5c932893928f62e0c87a8bd717e243bc8808fc919164d740ee893129b64e6482a95b1169a2d945bf910317a62fb487690ff1f8e32246538cbd24ce2b648248945053224b4a7789ab156241a40b4820f1606571482895b316922d845bd9059179e2fa495091871f86321c6518cb919aa4a6468496132596579c2ae953b254e3ccc9b39297209e34149ce9217273e4a747e28cb519a24854683913da4e644228e1c42b05ba0c348e8c22523a13cce49c8931264e15ac977850318422e2ca3d8b59296e2b64a6d939920924144ad98b4916c22dec82c8bcf17d24a848c38fc3190e4a9c9b3904f273a485c9cf929d1f8a32d466593a3198e3f0493b8c951da240fc7998f5f1f423c8477595950e124afaaf3d4ef184256bc5b4893928f62e0c87a8bd717e243bc8808fc91916536c9cc90552b622d345b28b7f22062f4c5f690ed21fe3f1c6448ca7197a412482895b316922d845bd9059179e2fa495091871f86321c6518cb919aa4a64684903126a64d5c932935d24ce2ac44978a9b25ce4a9c29b9367209e4e7490b939f253a3f1465a8cd1242a)) (q (ReplayFast.packedGroup 6 0x43ac7e8502988a225340c5808525fa101c20a9029267e584e95c8f9a9e3724dcb0c886710c6250ca99894d086e07bcabf91e925f6569c1ce8f1b02da54548a98087010a3a0c4988f9b2c2a56ec8ca82a1053210549004f1b926e25340f7957f10c6250c43391fd21a63e7c904845f1d3639f476b95611f3651e4711816f232a41cc1508299082a07749008930ac33219c43189432a66253421b81ef2afe10ac0468225238647a497d9515128a39c41ce91fd1f3e482422f8ed72ac2458c3df8067126155fe431894310ce55fc4559619125e1a4c34789371e3624b4a9996131242253421b90512c3610ac04691e925f64adca8a8e71073a520e20a95571f3d586e42e88672afe218c4e288db2c32586c497868f12863c6c49695332c2624844a6961716b2520c4a08797126e22ac36a88df2c1647bc8358f32a0a31b5462d8863128653a4497869317c25864347893729ae55fc42e885510be219cb0d9613171652dcad795e1240a56c45a68b6b1e3624b4a998921129a585c5ac8b65170a43d45eb8bf120624d4c5fd90ef250249944558ab1290632b44a094ef11c237a46ec906923ce415caf8920b1aca10dc3cb88c911be3374af192ff247e24c456c89391842536ca3d910127322dfc7e490492206322c8288bd326ba56cc5f68b4921da2d8487f8b7b1f8e41646448bcf194e2fa465e92a124ce461c7e18c87194632e466a92991a124dfc8708fb102da512c8078ed11c92327470c8cb5237e33449b39215209e341c9ce9273242e4a249cf8d6d253a49d47e093cf1a094dfe4a094ef1a1224bc84f8d65126e253421b8cad267e41e421084231c6e3a6c14682a1053e0e74076931f01e203cc1a3937f27124084a428ccf242a341c93992891ada49d46829297199632d464e8c932036385470890f2ac2f24dc21b8165075a4f7c211506b90ba218c433885510be52dcabf89c50daa22acb0c961b156224bc3498be10d1e24dc5fd9483195a2504a778f1b2c2624845c5894d11c237a46ec906923ce415caf8920b086e1e5c4a1892d2a6626ac6118c2103a6444c91f816b20d644c484f816902ce403c8a98e0f1c6a585c9ff92e71fda56dc94595072a82476486990e12aa2070c41e842522a23a2486c828d05ce3e6c7f2894f05d638ac9be8fa5009209ac96a5617929a10dcb0b51ef92862a6454d953b0a9247bc2ae855f2c2a56ec95f822922c63f9403392eeac1724dc4a68437125a51a470c903f0036005400891fd21a63a6c7cd8e7d1d120d0c1a2924b22a605fc97e913102ce253a799d483195a1b5462d8863128653a4497869317c25864347893729ae55fc42e885510be2714433961b2c262e2ca5b95af2bc24814ad88b4d16d62d945c290f517ae2fc4818935317f643bc940926522023f24645935d15624104455894129de3c6c490894d11c237a46ec906923ce415caf8920b1aca10dc496953311be3374709904b20a256cc5a48b611702440c5e98bed2baa0774af180871e664a2cb059506abab316ca74893729ae56bcaf092052b622d345b58b65170a43d45eb8bf120624d4c5fd90ef250249948808fc919164d748208e1320964144ad98b4916c22e048818bd317da43b487f8fc71912329c65e9267086e53bc4988ad90b824d9c8278fd320b22f3c5f492a1230e3f0c6438ca31972335494c95d52b9a57f4a6e8d07198e331449c921504b6099c0e9923f02d633448988167201e32d471c94b1157e40eaaeac931126e535c5fd8d531aaa534c1a3816f28aa403ca58904c9e672174431886710aa217ca5b957f0daa22acb0c961b156224bc3498be10d1e24dc5fd9483195a2504a778f1b2c2624845c5894d11c237a46ec906923ce415caf8920b1aca10dc3cb8943125a54cc4d58c5b19ba0774af1900901be021c835913102ce427c94590d31e663554a6987d50f9e0d1c7d7816f1f3a453c8a991d92baa4ffc714955f22a24b9c17382eb26fa012429b95a322e13ccea748bfb126e535c9d88b7b20b22f3c5f492a1230e3f0c64390ed21fe3f1c6448ca7197a499cafe94851e663e7c0b7943ea417253421b95e1128624b4a998c5b29d233748aa8299238643ac5ac94a12a764e440e9893918423c540ee94dda8f6535cad792052b622d345b58b65170a43d45eb8bf120624d4c877928124ca24c456c94ed20924144ad98b4916c22e048818bd329ba2fb47e490ed19164d74a6d90ff16f6482c93b8fc720b232245e78ca717d232f495092672a963f0c6438ca3207632e465a8cd519a24e8c94c9215252e34246838d0526c24a4c7e88d6f24d93c564a6892d28d2386481f91910036434a9c8d2fd25ee0d9c1ac9390a943250c18095bb2329584e78d892d10ba520c4a094ef195a5864497868f126e535c5fd869317c226ac558961b2afe22ac6ec86d518b6218c42a885f138a219c46d906911c237a446488df296e56bc4a194e919ba25148aa8b5916d2470cb0992fd22624bdc0b38b8b213e03940709031160a24c456c9353240a56c45a68b65170a43d45eb8bf121de4a0493294ed20924144ad98b4916c252845c0893918423c54881947b29b64b2c8808fe517a62decaf38fc917da41642ae8c8b21da2f3c993935d21fe2fa42b68fc7254232248c38ca71f8632f46439267194632e466a929924822a64a9d809923de0c0496186e5257d) (q (ReplayFast.packedGroup 6 0x3f5449b555da1760d9caae91ef29ae109caf0948d83a6077449c948d12615786497869525ed535e4978693126947beaae90bb08960d9c1aa90710912482447b88f90f7e24c47bc893512661a24b0c555d9dde24baa57c1dd23c23fe4a3194aea877250c3dd943aac23496499d50b592860c6c85a4edf978a4b345e353e9a7d224daad7c43720f156ee04395baabab32b4a758fc0a9df3344833948b29dd52ee1e68942a8330764a0c5537929a0cec0fe9070aa9b0cdc4a75351a61e272c96855bb925a138c9f04efd9fca40caa77d5f129de341cae653e1810e24b428593e09df73bec77e4fe9813e3fa2a58d0672b9a341ca45d21520ca532c665536ba31e25dc9805503866a0cb49e196179f5e3e6a900c93911664c8a8d4d1a9126151067449440a81b50344a055a79296569c99550a392861b7485155f7abee252a8bdce291f353e3e7c58f8f23793fae34b892ea8631efc47a560b9fca019c81985eb12593a069958e8125f54786abf8f78ac3324bcb0c86931269586649b894d03de2174431894310ce2714b0c892f09c2478488789412c16197c32092ff2bc648fc84f89311272504429987bf286225143c7829925ce155c7f5560ba3c224dc4a681ef125e582c49886952bc5582e42e886710c6250c8f0910f128224bc49b894d086e07bcabf960b083a45ec15082992401582e8f0885d10ce24dc4a681ef086e218c4a1957f2c32582cb079617125e13842f090010d2a403c97e816d2a0605fc9b5924b05420a64ad39200a3c321744338937129a07bc21b885510be2714431957f2c32582cb079617125e13842f091e123ce05a40b18167291624c456c85070a6652c41d5839d080e10548008941267e41e480790f31d123a6c0b7816d1f363e7c2158ed7249639c48ae54b1926e25340f784372c1e585c5ac8dd9156224bca5b894329d233748a892fb2b4e10ac213960d1bd2403c8a9956320ae383ca588e830c3657c4a2a86950d262f84add953b27fe3e6c9738e23011e427c2e094c1160625146b382e121d625046569350ab77253421b81ef12865854add96031f624b044a08295232a553496e548b90ba058c0b48867126e25340f7843710aa217c4e28863128655fcb0c960b2c1e585c49784e10bc207747bc909f01be1a4ca45861b239254dcb0a95bb2c063ec494592c1017a250414a92e2ac07434c74d91fcaa6f24dc4a6843722a2583c97d842b2c1a454c741900f1c1e569c49793ff1f364b9c7118e290a664a2cade91fd084a4824146919928ca51e496c560d929a10dc0b7816d2c1a3e6c73e90d2a917178449784e1126e25340f784372c1e05a47fe860d2ac643cc0b7816d02d65834a8190d321c224e474494a11f36522c4a0842b2a6e492c97d96031ce6105496892a91f264362b05c697125d5866b0c892e9e3725143df9318ac3324b449b894d086e07bcabf91e123ce217442a885f296e218c4a18867138a1a5c34a86931bb2586447488e7217637a48f492fb20ae569caf88f1b2c1605b4a8a91531cee021474194baac1724dc4a6843725f60eac6568941073a47a45f081ef128624b4a99961716b233748fe90d31f3e3a6c73e846f1dae308455891951ce20d345c5960b2a763e6c4a28d652baa388c0b781dd20e53c6e1508299082a4b5c84f92feac331a4c34a869710ce21744318943125a54cc49b894d086e07bcabf96191e36109cad791fd21a643849048e9b2ac251e476f839d1f3e3b5c8ca8299082a2514af187bf12613b7ea3c893722a2109473e82991f362514711816f0f7e454c4988e2903ba45c2a50c29507561092ad7c85d129a1a5c6ec957f23c2479c49686931e36109c6f490572be224dcb0c869510ce07bc43189432a66585c5ac843710aa217ca5b89c51f6205b4086944b201e454ca588e49024e56bc8a88e83156252844a28d651dbe250414a910f084a059c1f48b8b2c2251e43df955d12613b7e42e886310ce215442f94b72afe1a5c34a8693126e24b4b0c894d1bb247848f38f1b084e37a482b95f11f62512c4a19533086e07bc0b6900f2962585c5ac95af22a645447418ab1294235944a295a71c92558c086960b17c2316c4e294ef25823b4476f818b220e0924656893703ba24c43df91ef0b8251545c581d31842535c4a68bfb128653a466e95e1209a534a76fc9ab0d261a544e292fd25ee4a2c0b4909f1fda021c30d89310c8a1efc97755e1abc2250ca748cdd03ba074c4988ad918422e2ca2a87bf23de3b7aa50c937129a10dc8a881ef128624b4a99960b17c2316cb0b8b5917f653a466e829905c243ac73f94a119fe109420e8941195a24c456c953b1f363b44a2a8e23171656f490581d3041e359c6108b031dbd56be62d894329d22f8449b94d72b5e2da44a681ef125a54ccb05936920aa56c45a68b65170a2dfc82f8bd717e249bc9a98bfb21de4a04932843702da454c66e83ab128232b4a778ed126b640a494581dd03a624c456c893918422e2c558904929b6440488191bf1f922f4c8238c8b17da56cc65290ed169232f487f8b611f8e2dec644905919422f3c65c8be92542461c7e18c87193a32d49af926719aa3344a239299242a54ec6848d0724d249cc827939d242e4e7c94e8fc12746586a9afd35f19a64a646848ccf242a341c9398ccb2c374a5c682927524da35b4828cd6f1aca) (ReplayFast.packedGroup 6 0x3f8c5c15205a40a2d3ab35cfe3170959a68f58bd2accf47ac5eb5665a3ea3222b31d1f519155986a5a8d06acbf52d4684565da40a2d32b2dccb9193a594666a9650a94f57bca534fe19fc2492ab17cac127e658ba8d6c01720253a2e745906ca93f506ca4f52238f2e1e749118940a76f390472191dca1631b0485855cda96a329c6518cbf19a64a647f895cd276e341c80d91acacb310dc807522fa45e41ca8b7c85922dd3a3e747900eacaf25146b294612961595654c897b153557a6af48b40aca73274b28ccb5296352d4a5854ab9f2652aaac2d3a32b0952c666894b0ac9f24cc9e288b720fd593649886c10a1e4c827eec6b71fb9592e8eb953b126d592642e8929236f1b04a1854e9926643644d8933cab63266c2574edfa1521c0cac850319fc62e2c8184fe3a40a3f8c5a68edf126e56c4a008b589dbf48147f191cd169947ae8f58edf126947d68fa894129d246dc4a15647925a138c37391c4ac8b46449a692f4ac8724bc072869512755906145829b129d4816902956f960a427c58151b7a36e55bc496563fa14254baa77ccb9193a335465a8ff129dd58f6af89056a89b1f1ca2694cea41724e4364920aac772154b1cc8b711e9469684682991286143c8d25637927219b491586b121bd58d682b962cac5758ac8fc56339c32006c81f56319aa642bc6aa562f8afe24e2a75cca7197a32fc65694eb19413b769498fd11ada3b72b16d1f9254658ae9038deaac5325143cb90c8ac4f427c0729249219143f67f690fca3df577c8f756058dd25812b12c3cb07a23e7ab11d503243d588628385eb20654e9e49887c7274d587e7548ea72072415ca01903cac3b40cc78b9336a96b34048468cfea77f388c9df5371a4b2051c83b4fffa44a4af48554e658cc640ca8eaced727fa44a29ddc8632a254b7e11292dea8ff42e4213947ea1fb14d48725347821a3e7aabdd2c912853e167c28f910c354c3684591c9114a4bea766cecd22d93e0699b90331f0242a2a8dd51b126545ee49892ef22f644b27c3c4ef125d3c2ea0d866725f146b664e92151976333aa11d1c9114e4caaa6fd4df1275508649c8c2128f6508272fc9310f7a4e9aaa1d18d08d6452a9d7cfe50a0e4ebcaa14e0da15e4c7aabcc74b25ad38a6714914aa27b117c8fe517b8f8648aaadfd5bf1285404e809895d26493e568198f9525e53a2674e8e8922f5582e033892d1fca548cb0590a9266d517ea8d85df2029547e852951eac0304b4b005351a6a2250295dc43702d64aea884c16f2321525e49985e122394e9e28792eea11b42349d352c3a1c247f4743930aa45f493c9175241a69a1e744a255e785c22504275892ea597127471e901d04024dde9bb8204a077253485589d72651460e8c18936a7833a1c9e055fda46a3e72aa8c945125255427d2c555126d55464a287bf232f465c4a251d99e6e4bbaadbcfe52b6d5506aef91529e533ca44a855b78f9603149774e11a10a0c5c9774ed9a68a3b648a54e15a3ba3a8c9a2501b995e53ac65651aba35624dcaef918b21b557e68d595f9126d4e2649c8f73116e549a9e7d09f0da6489497b53ad92960b649d6537f9fb23a1c8e3518382d6452aa0cd4192306482c49c5161811a458284fd09f125d3cce0ef9272a0d73a7c971561ba1524ce2939c16525f13f2e49887cb2b29483e9078db0a6c747d49b15507aa0e252aae5d5cb1269527ea3c949eaa1b18f4a8653859d724e12ac7d58f25ad4a3e9478fcaa54b4a3c9524fe39fc62daaad8cfe316d1481690295b0aa3717b449681170bd224d284fc5cd213e24eaad1c29f2b45548ea918932a91b077ca46528ba51624d2a2bd5b928ad5796af2893aaaeb027caba552d8f3254b29e2d3c51265424e8498932ab5f56bc4a6560fac1e252a889d113127557260ef95c8ab4b5694a8d5515aa2a24d2a84d509126949a6275892ea9ef53dc4a5511da23a24ca856d225215954ce1e99532a8e351c449d536ba6d624d2af1d5e312755586ab088fa9fcf3f9c49a545da8365172a47d48f12615296a52892ca05324b42999028ab67119c2495047887a3e6a814c4e1125a14248e2526f9c7e3afc7cf520b9166437aaeaccb5196e575465755e1998e331464a8c930e3a1c047ce4f5390b6247c47a52cfa59e3d4c91e55af83f256ba85dcca1193a32e465a8cd529dd42be3e790aea3eb53a48fa8942aabb5574228894b0d2e24baaaec3672aba42ecaf089330cc6482c49d941b21720d9492d949d091a516c97f520baaba197c4995419a83224c292dc41d24b6482a82ad0b90912482447c55e1abc224baa0dd41b241705a449d504d9262170497750b9ab4a42e2af0c68f126d42ee1b383551242249c4e9892b129642ec9d28936a9af3f446b7555d86ce0d54aae8921124e274c495894b21764e9449b54afaafe24ca85dd0bb12762534a71913b091e4824499957f11e55576aae892ea30b50cc80a555daaba1a5c4a553358bb6512a859c86710ba1072aaec92f2aba42cc49d85cb266a1a348c28937129a07ec3678938a16742cc49a8693125d46a6349892ea16742cc49951ef9fda4b9a859d55d216625340f793a5126d42ce85d84272166250c49782e112820b6473a934d06ce0d74a4691ef126246a47bc94af125a516c84188f11fda138c49b88b10ff61edc8d592e6a3df109c85d87bf285a)))) (q (q (ReplayFast.packedGroup 6 0x48463c687931f395b866538cbd194632e466a96e12cbe4842a24cd532a0635527e1d267230e3f0cb378ca32d2e32e494e8cd529624e7c65a9217193a4834a59925f28913d867b0903aadff5bfcb255671997a53ac657505ba0b659c290acccf242a598466992992cbe43a46dc91f8ae174a5c9519206acc74a64b2f4fc99f92598ab84cca3193a329465f8cb92d2732d4b49525fa4be24b2a0ed41d125d5c1ea4295ccab0b56144964edd928a1e5c2e09550ab0b5a64a6554bd929a22cca5e8ff4a917522cac28edcae0b155c7ce5703971624cc8f5954b27e659fab80d18d1db15bfe7d98f4795322a6cb3e85491f395a6649984fb0c4a4ce2b6acb7b2daa5a62914d09f0b964bda792c7db0fae25447928f269dc313649de92e6ad2b5a54b375081ad7a4e728dfcab1237d532e496894529964b5c84087d712a213649738ee10a8a48a47a39096a7732a6454d854d2771532e4a287db0b764202b75d6eb2cc54e5e9cb8896a8cf1e44a334ff1a8c624e2933d2671fe2532c669566592863374b3256fd928a1f5c3a09080adf7233c85551c58f6e3d347fa864123895be67838f050c6e4baab7bc939014205249a254a7a7a2529ab7acfe522d9594eb29903cad4b522c93b96a4ade7573474c8cc4ade32decb4052979f8a47d465d8cd11996522c94b8eddacc259b476e56ef92664cdc4d3933c9e93564434d84d911ea4b9c7a493bd8a9e4ef2a33c7b728cd5bb649985dd1f9d3b8e7718940ad3324e46109413230e5a62b75d1011f915b56b6a92a0add322bc47a56c7a54e5b1ab73cdb920795a9ea459585240e5984b368edd25454846ae6903d1b5e40f46d693b510e25294a5b921121e24a6c7e1966f19463f1465c8cb52d4d5b9621790e4adc7522c7e096a5acc25614b5255f39fa257cab70d29920ce532c66755798f7655e2b17d52b2c5d5b7e4a2852d0a7647fcb6ec78d281d5b6e84692e2a08751e4821530592863374a6095cca0934124ab74ee38ea23b8c7c5930513464b42b32d4472b9941f67748950a9a7534c7d99630a3f352d466595f1252e415cb3691f923ce49d46f5946120f950ee4a1886328755b26b6496969f8f2504610965d16ca59ac49c947b16fe417cb338bf121de44047e4966320824124ab78b4916c22dec82e966917da43b487f8fc72cca53ac818935724ca32b49ae91eb1f8659bc651969719724a7466a939f1fe2485c9ce904f26ce4a9c5608abf0afa15e4b2956d9929a3beca28507d9fa241f4903567facfe413ab6bd18716c24a845bd96d5ad022fa2b69c4bb097248f2b64d6c92539529ea5894a71f3949763d7925cada3051c7cf550b928a425c860950aad9f328ca77531ba10e51e418b931aad9b253423895aea597396c76092caad97534c7d79630ad8f4d9cb6356c5ad8a4a72b64d217273d5b1e94e904f2d8b4dbc9cf56c3acde3f0c8f58b6116925b06ab7904920962b6ca6d92a6a9d353a449956bfa42a5982b5ed367209d5aee84f85cb25f15ae67508f9aad6f0f3421256b5916223dab4dd2fb1cea4542ab2d5651285495666e89431d52521492a969aad6749fcb4156b19532577c54d56af8c524d02b56c945211a0a548408797128141668189399209255bc9028b652cd643d4b338bf121ee49946539359254e4d9c8298b61209e3f4c82c967117d24a848c38fc32cde328cae68cbf198e3314b4b825b253a38649cf920d242d5a669ce8fc3242e59bc9cf8ca3253a5a62706d08d1c1953a685494e8ad5710f416d9150ad5337ac8fc4e8b92820b6c7459150a3c7253449091e2a48349043cc9150ad4f33446659215252e5984b52d66d2beb4a4c7e895f4ad474d0c725914aad3b5a744a256a19f8659bc6519696ad3f42bcac9568fad1e4cf2b4ec7972b2551b649c918d28d95a6eae6903cad3332fcb4b4e19925a40fc70c8011002a253ab4bcfc5197647d4b49ccd52d2558ceb19892cad2b47ac7e156939fe252c2b48d3b5207951b69298e4b268558be55f96512c5e51b283ecd6d20f95a3e4d892f2ad1b0d946b3568b8756252a723ce451c8e4772b44d2972cd958f6b1e91e6ad0f43fcb419362ad0b43fcb41cfc72cc9504e5b9941316e1594e4a08cad23e6594aa77c941195a57bca77565195823fa455f56539972594aaa6c33b2a994ece9d98fc5203632ecb2855b9853256e2b40d0592ce14d4e87f91871f8e3f0cb329352acff4a9c9b355aba8f256ac4ed88f2acfb2a642ab8a9aacf710dc8a856799f8659bab3bc4e91f4d59d64c49306ace70fa4148841ea6a759bcae6535fac5e2afa9b7d39d242d404e809892cabdb57b44a555d59f8a32ec8fa8ccf2916332cb309297252659b46b68fd11ad6508694790e91ed147ae8f59420a3eb47d4aea556faade4dbaa5ad4b526bd552e8f5954aa9bb55bc8fa94b529b94ece8fa94b527655336a5a94cca6c747aca5a9362a87f52d4a1f5277a3d655bc8fa9276a20b47acab79104a52347acab79290a41b55bc906526baade49aa9cdd56f27354186a5a9060a4c355bc9305367aade4d9a93dd1f524f549e68fa91eb2ade49e27e0d1f51f814a1ea5a92869f8b47d47e25361a96a4d82946d56f25194846ab791eb242143c68f5956f21e149968fa9264a42f47ac90b5031a06247ac9a9534fa3d640c49a75671a3d62f3ab37d1f5190d59b6a5a8d049fc7) (ReplayFast.packedGroup 6 0x23d47fa9239a4124adaac0d66112661ad4a0d8935127607748cf8fcf2b32497480494e3244a4af4a2d894d11ea56043db8fed2bf254b497387f90fe23ffc91c908b261a3dfc7f0923ca8ff598449993f30d6a26ac34b89351276077449b90b928fe420c82a945b28c61edc804909f1c9b24dc4a68437126a10ac214955b23fa53fc8a9928b275247ba9f9c68f125d459e347892eab0324cc35a949f11e945c649a808722e207048395661acc21a544974ed9998e09a46625661926a24e4b30893b1db224dc0b2923e9db31a3c49756fbadf64c62acdcfed2839599eabc8942acc324bcb30893512721a3c49b8695247d598649796610d2e252ab30c92f0d2a5984b33885d1265599e49a893903b2599c49b96612b3624ec0f294df213e02fc05e80e5125e021c7f5816b016a3b648a593452b02462421490b922ce35940608adb18b6020c045941b1bd223ec3d787bb0f6e3d1c6118bfb17c22d6449c93f32732412482989372bd22d245b08b812cd62fc487791011f9240c49ab926515624a9cb5e8fd320ba2fb487690ff2d06329c9ac8dd903ca24bc49684e1126a05ac0ec906912662e2c2f0968117d24a848c396791c9a40348a993fd2bbe463430d4e4d994e328c65f8cdd128610dc21d843d2782253481c8f9f1f36354c81b90571c9a051cb329447206a2dcc9b28cd321e247e2ac0c9350106022c49c893702d607640c78e412b023ac475a8eb91d024cac7cd93a91d3e55e48b15581926e56047cf90631d7e4beaacdd59b125e1a5c4a5559bab361a54497559bacc2566c42e8932acbf46c47cd559b926a24e40ec9667126e05ac839842b202a3adc49d81e520c624bc34b96612b36597c4a0559baa3624dca0d89392b3610649f691b12e01597eb338937127224ec0f2893502d6076480a907308563adcac0915320c6537c84f892f13561a5c85c951b28365984b2f916711f651e43dd87b71286577c8c6861b27da51cc7658ed71db24c0c05b953ca31b24cc49c91c9107220fc8d89241231a4b9c9a290432c21597e20c965eaccf1a3c4975661926a24e449796612cce24dc34a923eaccf1a3c4975661925e59840b28eeea36324dc4a5843d23624542831c9372b02403ab3ac94d21c259d48695661926a24e40ec93f318462d64b36893b18b659847f680870116020c496892f09c2418c49b816b03ca48fca6f9229016a02fc06080bd01ca3fac4998ed922964d1456d8d65129617848b396672ac242e4a968fe725ce4c6496b8e41211a4f5c97d84372b02253475a8eb92a9e142c8b6566797f62f845c593992092414cb378bf121de44047e4892f125a13847f58dd9129640c49ab9265126a24dc5588db91bd241a43d787bb0f6e3d1c4a192a726ce2d845c0910317da43b487f9683194e4d64b3395df25ce1e5c3c6952d0fda48dc4a08caf08523554b56925f07565aac65e95e9273648349208f9b2d02485c21b8e9f17d24a7c81c92e31f86415c2009486accf250c49b81e5126a05ac76290db22a6391421e8f9f1f3610a41e98e9f1fce3ae48b150638d1e24bab30d66112961a5c4975289a0ca4a246b692752b075a24ac19062acc359b449a89392cc2506c91f89370d1e24bab30c92f0d2e24bcb308933126a59b449d893903b2599c49b816b03ca42fc91f94df20e6517c898922902ce590c06f842908564b0ca3c87bf0f76250c4d59581201a454c9458e0f2dee4544741918d25b245c476c934500be5194b898f9f27da4294146811f02363eec763861b084a4e0c7ed82710096053c865884324b15bde4a18167127224dc0f28415081e4f5c76c96f7016e38e412c92e2ab0324e421e9580a58724d449c81d9126e05ac839842b085242e485f81e526324b5cab0908d24124b0c8ee914b276e494c3ee80a11d1e10f485291531c723a0c74691511f5a3b6c9eb56678d1e24ba961c935127207648399015085210ac9db92c324a5598649a966d127624e40ec93a9125e1e643cb952d128210a421583ab22a2598449b816b03ca42fcb5595818876463476c958126895986347892eacbf24d449c81d902d65aac92950f585b20b6c8648940a69742341b292d6a7534ea49a5505fa52e4a8aaf9d6892be6415aa55d4ab25a159b634a892ea4db42e48e488a725f5484e09a900ea6c34a4cb4494d7a9ae4d82830d06124253fbe8308feea50f4a1c9365361a6c249b2944d2872511418e831966cacd759ac82f4fe39fc643d2b37d66b21e948169028b66a0a748145b2565dacba2d92930d26120a54d9e9b39052a09f49848275295a52a59ba833d0672cbd41968329660a0bf417cb3350f5a1ea599a82ed05d2cd1440e8819668a097412cab74eeb9dd624ca74bd41b1d2d541ea838934a4ab3a9c92a55bdab7a24d2b27c9c92c9d4e169c28940aab705fcaad5511adde5442770cee1125d3a2e745894aa45f48bc49a4f819f0224ca961d2c31299582e35a960aad575aac4a552cb9d0e4b2ab3dd67b12955ab614c96acab570c5cad54fff83de3ffaad8d5b120f13a96752951ea91b2484a4653899ede4e22939d273127552b64e294acae2b42343ad5713aa360462b88d09f01d95c3ea3c8326ae1b42341544fe19fc2252aa11d0b928453cce799893aa9eb53d44a555c9a3665722815d0b9205547e6b319296a967250465794b32cb54a665f48b612de1)) (q (ReplayFast.packedGroup 6 0x40e421d925d127624ccb0c946110aa217ca5b885d1b7224d45c591491ef203946b28ab1125e316c5ac96611bd205b4b6190570d2e3762b6fc9351cde05bc91755f9927624d49f9925d1ef20834a0d9199125e039484f81dd2cc224cc35a885f10aa467cb0c88b32a5a55844d595f924da5b7aafcd3f3126e10dcafc56dfa6321f6c3eb92d7125e24dc30d86971ffa3f848078941259a05ac3a98eeaabf341a481c93f324ba24ec4999619126a24dc7bc909f01ca24bc8cc885d2a5a4c643ed87cd25ae4234b3088b32ac2058ca30885510be52dc0ee919f171645244a1820d01be038c8508c5b1bd210f421d95f91d4e0e8cab58425125a1384b6f8feb25ce4cacaa78fe51dee13ecab9808b010602fc7cd92a925c6086490c825705ce3e8c17592b5279155ce4a1893520e643940b78eb92ae557e649b843b087a36e449789ab213e4b5c8468d65156224bc5ac89350d2e376482b95f91f3e5b0c839924f010602f4aa356c397f62f84a3d8fe317e243bcb2e8b7f22062fb4876927d1f9240c4940926519ba250c49b893502d6068c6108a9921fe4104b418ca726b25b0c8c655f99286427c49b893502da41cc8c7922f1fda02f405f8e3f25ce4b8c86d8099243155de3db81ef244a3ffc8f196d90fda55daa3fd39920822b0455f80a72a75466649a842b085224ec9f9893724ba3de40728d65156224bc62d8bfb16b259846f4906917c240c44998b8b10ba1ad4a3d885f10aa58647f18db929e252dc459946117e259748cc90ef16fe1efc3d787b72502440c56d8f472c5e49945f69041254e43b482493672d7a49f45b08fd3273a3f24b40921717d24e7c950929b24fe59e4b418ca3194e32fc9ac947f247e578c61081ef253a40e4b4b903d20ae1a5c6ec547f98b64fcc5fd8be12cc224cca3d8b8b1fc62fc48778b5924ba215442f94b72cba2dfc8818bed21da49f47e490312502499449a86b51276586445991990f7e2b6c49b8f79156224bc3d787b71e8e4104824842b2c5e4a9c9b38b612d7a3f4cb408be9254249fcb418ca726b24e7490b939f253659e4a30842929e2218c42e8db901ca359406f80e3213e07746f4941b041a058ca3f84372bf257c44d595410d2e405c6ec9634aa8324bc49b8935010e0614aa0892d2ac649042f09490a02f24dc21b8bfb17c23f8c5f890ef16b2215442f94b72cba2dfc8818bed21da49f47e48ab120824124953936716c25af47e9968117d24a8493f9683194e4e7490b939f253659e46518cbf2c32518449a842929e2218c66e894310ba10ac49790a125164384a508941195a1e5c65c8cd52cc6405c0b5816f18424a7494b9447290a53047cd8f9f27ae08e409892b0a02f218c66e8bfb1fc62fc48778b5910aa217ca5b965d16fe440c5f690ed24fa3f24558904120924a9c9b38b612d7a3f4cb408be9254249fcb418ca7273a485c9cf929b2cf2328c65f885d12864284a508cad19723354b319619125e427c49b900f22a6517c70795df200253049738425252e0a34b5690f1280e3862a3fcdb9126a10ac6b2892f1bd241a481c947f2bf240f482b86971bb157e66538ca3197e24dc98296972cca557c94e915302d63082a3fccdd128610ac2148937089a10ec6ec9057207a4634982966502da04a4aaf90daa4bb4974497543f994e328c65f8cb919aa500c933918d207a50fc7d794a6aa8324dc7f681852a824b9a92ec697135624d449d81dd27e624dcb3089330d6a4974a3f923f2bca578c8bc908311ea48940f787bb0f6e25344a195f92d772534b5d89352a5a4b9c7f696d91df641cc872908b202e425c721960f211a468c7f9887f28ad51feb3089330d6a4fcc49b893512761a5ca3f923911f241543dd894328f226acac0820d213e07748cf945d2b32506ca96952b086e47a493692fb1fc2583c30d840f082a25048b696051ce6581c9878ef90e823ba4ac8902d25ce3fb48398f5d0d9a5832816cf5f0a8643027aec7bf28f224d483992d92aea50caa95c93527e624dca3f952d2cc224cc35a893b0d2e48e447c90550f76250c3db87bf28f226acac080e5213e07748cf95990c4e1874a2e941b17f62d644a6952b24da4bec7f0861b0832103c20a8407128245b4b7e96052c0e4c3c77c87ef1f263ba4ac886cd2156468c7ae8879205a4e3443d552b9bd23764834903920ae253449a952d19ba250cb30893312761ad4acc861d28363f3c819945d03ba422c21e843b2a5636e420d8419082645b4971932b1ce65ae47f68087297a24b42809584a97b21fca5e56b9926a41cc96c816f2d7154ae62d8be12cc224cca3d8b8b1fc62fc48778adb15621ad492e8f47208241248298b7f22062fb4876927d1f9240c49409265211654ac953936716c22decb408be9254249fcb418ca726b22534a308d65126a24ec0ee91f9125a021caa49515022a45c4b4a918caa572b04a95869923c547e6845894d28c2598449986b511f2316c5f0947b17163f8c5f890ef156249747a390412092414c5bf910317da43b493e8fc91aca187431290312502499449a893b03ba14048fc8fed010e3b84a658f25297a5bec79886cd1e9147e6280904120922f8449a907321ca390c0b581a118422cfc87f8b492d062d8465391eb26b259e48c68fb91d6a3ae49da92a9207a0a547e3518da8063e7cb83903ca47322cc91c50558d6a) (q (ReplayFast.packedGroup 6 0x109cad3892f0d2a24ec4998f332142217473f906f02ca23bc88d4f33a38a252c49a925d084e4bec799892f0d2a1a3c49b89330876020c740808b1f360c2c30a81e31f7e24b47bc95e3247e067c49c936b1f8a495cad989429ef324bc34a816512753cce49a925d238a252c21381e321ca04fc83992fb1e66578c0cf9167126d3cce34a892eaccf599cad9c3cf2b65523e850849327ee23bc9a58424a3b724d492e81e3213e24cc49785cb23b624eca0d948f010e24b479989431ef23f1449c8fe9a9be1a3c49b4f33925e24d4a478087125a13847f6925d238a252c21381e31266172c49d919f23b6506c2e089b9213e0c84799936b027e3de4ab083d51fd248bc740957523920e8c20a83ab24961a3c30d894127ba3a0c49b91d522b93fa62358ea31272542c9745575929610f434789369e674974190892f126a523c043892d09c2022c84f85cb238a252c49d9009084e078c499919f279e476ca0d85c1259a3de4799956120f606e449c95290d6a3f9486f938925d215fc2bd95751fd223f47da8e811f3a472444694d10c35523e84f892f0b9624d48e2894b1276402492e842703c624cc8cf91db283616ec2e485c1137243948399231027e523c4a18f7922be3a048e4840f27ae0eaca4989ab1f7a250498d908726a248f430d86db1e6a3e4c7749093201625428afc1e322be54a449c9251036e05d4a9f92e4a91f24d40f1907328360c84a479493226e06dc8508fe52a5224e28e2c697125d476e84f85cb25f1457e0f191a1063e143c7f281e32342457c18591daaa173f94a945203a40624d2a86c6b527893f162f0850b2a515b1682796c51f89559e49a88ef2acd5386a70893aab1f4a2c8705493926a078c83992cd244a124c83d81b91ef224e435a90df28ba524aa94d5291265558619083d50925420e76b9162abcb35acac18fd09e173c2ca94d03313864ceaafed0ad2bf941161ed9044ad77423414c9118a2e743244a14f058836104c8b656d9adb2478c78291731e0d598676f930eacdb3f148fa4edf9dbe1be48544ee3928220dc771525d925e1a5492e8697125d46660cf92faa4bb497449b894b1276466449780e5213e24d4b36966112661ad4b5d90a12a520594b0c886320de578caf2923f12860eb4b568295244a1f4c4a0879709d654bc86092351df64b9ab5dd66112661ad492e8937129624ec8cc909f126a59b40ee96bb2bc6579491f88f521063efc49683ad125e4bec84584e12aed5aeeb36816512755bf609094e6a4bb1a3c4975199926a59b449d81dd02ca4be2afcc4e328394fce49d81ef2bc559b6b36894b0d2e24bab1ed63d129959b6b36893312764fcc49b89352bf2578c0f792252bca48fc8cc925d1ef224bc072909f21420774b30885d0d6a218c8cf94ad1286443c4a084eb2dfa1edcabb930d0c3618e434b8f072d7642b486056fd92764fcc49b89352bf2578c0f7894d24ba3de4072909f125e466442e952d2142218c4a1910f12825bf427594ad03ba467c42f96610d6a4894af2923f2ac24b5c98c958f0ea61f6c3e9861b2a1a480478395a52a163fb404391c4abf32d64afc87bf15b624ec49a93f324ba3de4558892f0f5e1edc7a390412092414c106919901ca359484f8c5b17f659846f48be1206224cc5c5947b10be2154b378b7f296e2fc48818b4921de2fb45b0928121da2dec932927d2d023f245f492a124fe5c0cb419679194e4d64b6195650d2e583aab2c937126a07743db892f12662174a9690a1229251e4ab2924f02de05b46538ca3197e5864a30919f10be33744a1941b20d253c4a7c903921c252844a08cad1972582c34b91491286506c85092fb2496105480093d725c645b4873825d1ce6554ab05c93310ba582c7dd8ed10d2e3e7c64e8dd9290a32d490a524f925e24dc839924f23de454aa7cd0a1125e51e4499885d2aca24d449b8db9233e215442f94f902da1a5c66e89431bb24bec82b839d231953e649b91532ac653e474193d4ad874974850893b126a4fcc49b8f79125e4524afc947912662174ab28c5b17f62f845ac87bf15b62ac43d787b71e8e41048249053171659bc5f890ef2cc251ec5bf910317da43b493e8fc920624a04932885510be52dc5a48b6116f65a045f492a124fe5a0c65393592e0659e48cc952d2c3251846dc81dd233e234c4768cdd1286506c0728d651bd241a421b843d20725b7cb6183a32ad6553c966816b18425b24a03916d0446086434b962f1f3632b46ec94472dc2415aa03c92d125e427cb568295280e425c4a092e71dfe3c0499891738c7e45cab64cb59208241248298b8b2cde2fc4877893328f62dfc8818bed21da49f47e4885510be52dc5a48b6116f65a045f492a124fe5a0c65397032cf2328c65f9031250249949ac885d1b72582c05b8f75157e1a5c9da92a71bb25af482b939d2d9240f2aa7d073231e53e405e8eb91b5a102c8b656c3a0d24fcc49b8437207210f492e893b126a3de449791492bf224cc42e8c5b17f62f845ac87bf15b62ac43d787b71e8e41048249053171659bc5f890ef2cc251ec5bf910317da43b493e8fc920624a04932885510be52dc5a48b6116f65a045f492a124fe5a0c65393592e0659e48cc961928c236e40728d6503ba37a4a7896c329f1559627084eb125a55944a054f9a45e1a5cb3294f8ad8741a49f98937086e) (ReplayFast.packedGroup 6 0x476c49591c5127624a40b28939126a249c4a58921129a444c4e981dd085224bc0f380b92d4611c423780bf01be427c0b381630d1e45441ae9241129624d42158429129a24dcade928b02d64cfc2128f9f1d8a46c48468e5d2abe4ffc1738f9b263e4b9c17587d50f9e4df49c091ff0092568cb8656a3ad4647f28e2c93523b6249c499892b127655fc49786b52172274c479892103ba4824347925caba7043474895d3202949764a59151129a24dc0f7961520f243149df95bca6974ea49a551dba3b624d492e91c51296109c0f191451266467c799941b0cbe578c8bc892f073a0eaca96894109d65584acd893921120f54b129231928656ec918559b926a48fc0dc89372b3641ca844d1db238a252c8a289331e66198c1d58941126a49740f1865f283624bc213952d22f24224864956120f613ac1ce83a31276578c9129117233e06fc35a93e71fda021c04580bd283a4b9c49696f9126e42b486093f303d64c6496b894d212e4234a3386e322da4b8c210888d20323b5c73093cb27f54f9e1d58941125e24d4213952d2192250c83d83a320e648c496693d7233a437c22f908d2d5a3bfc4a692d70fa64302799c93524ba47144a5842703c624cc8cf914523923ccc9f38087011624b4497868f09c224dc30d869512764fbc755962902da04ac9b58fc5127207948314fc5926a4f9c4998087125a49749f790a11f8a0f544a153ef926a4f9c4979145239224cc7998087125a1a5449d925d238a252c21381e3233e138430d868f126e022c9f784931dde24e40b58fe703ca11a475893ed20c53bbe9f7893524ba078c8e2894b084e124c9f3892f228a47244998f33010e24b434a893b233e138430d868f126e020c04586b51dde05b409594971286559c1d5952d225255d47cd8e9f25c639fc8b15129a7ce3fb48ed8935125e021c49684e124ba47144a584272a5a4b9c0f18933233e1a3c49b808b249644a488e93fe9ddf4fbc49a925d03c647144a5842709264f9c4979145239224cc043892d0d2a24ec8cf868f126e1384041808b23b63bbc7cd843d1fc2492c4a093a921ea50ec9eb95671dae550cabb4eef88ce4f5a9f3d3ef228a24d492e91c51296109c0f192312c524f9c7778938ac530e74b124eef925e24d492e91c51296109c0f1923120e643949f78933233e45148e48f3323b6124c35a8eef1fc2492c4a093a909d6526c9eb89371dae119c0b790752c52250ca479607211a465473993851259523e9d4916325ba523c77e4eef926624bc9f7893524ba078c8e2894b084e3bbc35a8493228a4394758923120e6467c8ed8ebd1f3e117c76b8467129a1a541d5952d128226ac3478937033e411c97e90091f6610540729627232a4b8c8ae892d28ba14b4477940ea7cf124c23493d6a7df49748e2894b228a476c1d5894121121e5c497504782de411aabbd1631dae4f5aaa1d2e31cff4234b035145a3b624d492e91c51296109c0f192fb1d024cac84593a9228a24cc8cf8e7f1fda021c0458083125a3e6c49789ab0d2a3edc185868f25ce24ec49b8437129a550c88e941b25fa45e491f957707aa250c28593ef27ce4f643e99354aaef124ca97907b0d6a55daaa1c1e3127205ac0f29542a23b24d4043892d1266497488e90a107aa3f144a1511d926a24bc8ed93a90d2a24ec92e830b1356021c4968933238a252c21381e309263a7c35a911d1286559c9719163211a4d2c14a960711de2504421883d2a19559e05e95671df939fe73f89370d1e24baab0d56122e539fe49a925d03c647144a5842720e624cc97d819f1cfe506c32f92fc9cff24d492e81e3238a252c213907302d624e44998e7f2462451497d843b2c4a1ad42498437033e05bc96690e5233e4cac9d48e8123b624bc34a90092bc644c475384671d3e3e7c08a8eb9125a525c8b192dd28ba523e477934a9d4f0d9c49c8933084e589435a84932752422c7cd8fb305be39cc4a090c91d4e523c7cf945d21053a9e4a090c9128624bc27589331dde24e435a907b129a3a9ca99901f125a120c9bd96d92a525bbcb7696990a024aa430e862725824234b6994caadb343244a189390d6a253447796d9280e4c64488842525ba39841fa4e7f926a49748e2894b084e078c8398e8106160c7c7cd816f126e1a3c4975145926a49748e2894b084e4cac9d48e8125f6476c0f191451266467c331885d1cfe021c0458083125a24bc7cd868f0d2a24dc49d843b086e2534a0a958501ca0b848bc94df128224e43a888452b7654a4a228fe51e09561649a925d238a252c213936b23b624bc34a893b0d1e24dc0438fed03c62174331919f228a56140f294df014611ac0e880bd2af2124c7208ecf1d6a3e7aac2c92f125a24d40f189392a523f147f2850112861ad499e861d07aa5584ac28e9f2db53ad64a18eb91d6a411474f9162a82b198c0c0816d02d624e47e289432b663e7c7dc83db282a3b8ca864e7f925e39fc3478936a32f13ac422949a9cff24d492e91c51296109c99589331cfe24bc0f1923120e6439442e8663233e476c9d491451d024bec0b7843b02d6067c49c90092bc654a41b391971f364b6449681152cce3e7a96ccfe51f8a141c4a192d92b663a8c8228f9ea32f3f949d482df1ce625042758751108a465c91e872b1e0939fe34a892e9e6747144a583ad23b624d492e91c51296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24daa1dd5e323b6103c493894b12422534a1d93a922a210dc49b868f125d50eea1d868f125d5aae35a88b911e550eea1d95e323b624a4850941b29522b6c49985e1171610042078927129624d42158eb3217224ac49d81dd20d237a44908dd92c7a316c4a689d324822d645f09031126e2fec0f794e3086e5aac84f80e522a241e499f9651125e2ac46b2960d24123b2c74d939909c2403c8a988f32bd2592c9df8f9b20924ff49ff86b52cba4a9c9458faf1692186c9738c232cde5af47cf8b610a764d5c5f88fd327e22e04b1890af24ca43bc82e9681263e44045f68be90e1e3f2487692a1195e4d74b2dcca521fe461c65e96832cf2499c650965aa8774e94af191db12662504a1d83cd09ca1784200840f2836249c4a5893508563acc495893b03ba24844a69241214224dc0f794e3086e4cfc84f80e522a241e44978e9b1c9a39f4b068f9b277e0b9c80a900f22a646bc94582eb27fa4ffc7cf93790c364b9c7dd9713108612f4b085241a3b64904490894ca48324d48ed892b12760774a3889370d1e24baaf1d1db2bc624844a655e3abc624bc8ed892b27e61a3c49b55e3abc6252c92092491fc210dc49b868f125d578e49391daa483492449a924103c6578ca96893b1266467ca0d91c5129625048ed892111c22394acc892f09d64d0ca4d861b126e07bc21b922902da04ac8075343926a078c499919f1276210c41e950d24b224e40f3846322264d0c05c8492a453252c95b843708be4f5c97d552d9256476a8e2c92723b5578e92491db124e24ac494894b12760eb40b295e325f5492649a924123b6109c493894aa5134e8c9445241a482506c9245241a49249048ed8927129647141d58941075a472449a892b12760774490894d13a610542038933233e55fc497952d09d6526c49b81ef256e10dc8f4922927224cfc9048e7d1d365b7c9df8f9b2516480c7388e7327ae24e476b86b52a524b7499e88f30e8a1414b4e9351247a1f7c7bf8edea483476c4958921129a4904a0d93f3274a24da924d1db125624bc490894d27e61a3c49b5241a3b6249c8e2892b124225344e9924127e64e9449b5241929611242288935085642e41d58941075a472449d81dd129a101c499957f248224e488981e7213e4924a7f933f125e11c423784eb27ae05cca338fed01065074a208f9aa8cf453ca4d928aa48324cc4a686b511e64824a7f81ef126e1a3c49751c5a3b6249c4a58921129a471497d8437126e1a3c49751c5a3b624ac490894d238a506c9f9892f0d1e24da8e2d1db125624844a6892f238a4fcc3478936a38b24bc8ed8927129624844a691c5086e1a3c49b51c5a3b624ac49d8929238a24bc49a8927129610a4499957f085642e40ee8921129a274c8a8924128ce24e488981e7213e0394a36920908e211bc47986c12b7a0b6c7cd8faf010646bc0ba8fdf202a517c7f28e4126764384b3a8f9f0c4618b421294a11f763e848468943258a4c7c37590aeab7b519c49c91db1242253449a892b12760774493894b085210ac8a881e728da11c44979113213e49044a084eb2b7a3fb40418185283a597aadec92f128213ac49a91db124e252c2148933217224ac49d957f13a6248449481dd0856519c4a6893903ce444c06f909f2482059c0b191c50d1e56f2a36d1fd218a51b2adec93922a225344a58935126e56f4b0696cd267e41e421291b122a63e6caaf93ff241239748d7894f25ce23cc70b85991fbd519e8ed8927126a252c495893b22a2471449789332afe10ac85c81dd13a6248435a88f3241239344a082db28ce021c041892d1f361784919949728ba250c14a92e31d423a64974820d20e1519e8ed8927129624d4495893b085224cc49786b5217255fc4e988f3241207744909467041a47f48b3928aa8cf476c4958935127624844a681dd29c61a3c49b4e4da172476c495893b2afe274c35a88f3241224d4493894b08520774490894d09d61a3c49b81ef245247f4726928b1fda021ca33892cabc7578c24d8422a4bb2dcc5b894772da147168ed8927129624844a691c5086e24dc347892ea38b476c4958921129a47149f993a5126d47168ed8927126a252c495893b22a224bc215842903ba24a4490894d02c6059c8e284e109d624b44a0808705b6011c92e89392226079ca8480df0186580c870942b1f36109412191f0a4bb476c493894b126a10ac495893b22a224bc8e284eb12820b6cb2884e1125a011c0438caf09ce136c0b28b5902ce058c1ae8d65085224ccabf90b903ba24844a689d30d6a23cc904925d239a475cae981e7041a5b02ae9c93523fa574c83856c1a3b624ac62d8be1171651ec7f18bf1206259745bf910317da4a0c94092652732249c55896c116922d845bd968117d24a1493e8fc926ba308487f9683194e32f493386b5126a24b4043893b2afe07748348dd91bd224a4490963d129a4024a7181f517f247acb3c8ca319723354a88969729624a7465a939f193a485c64a8c93273a08c470c904eaa23354c6aa849f0fbe1f642129591048654428e2d1db125624ec4948927126a252c8a8835d125e4904214842b03ba24844a689d3238a24e488981e7213e030c05f80b92d4611c4237937d05b63e6c0ba91af202a390487096751f3e10948468243048e4c7c3ea87cf0d1e24dc76293ff1c564b9c8ff92d4a6fb) (ReplayFast.packedGroup 6 0x4584a8253e5a7ca24cc83f94e91ee2431aa82c1792a0952d6a5a963cad434a7494d96a0a51f4a949478db9206e3da2788c52b1e21408eaac9022aafb55f449856c7882a3f62a59d0412092414c5bf910317da43b487f968316922d845bd968117d24a848c3967919463f8c5f890ef22023f2481890f724ca329c9ac967124ce52ccb4b94552d8d56a69ca95a8aafb48acabe5397a72e40aa742d4790f7e4bd496d8e851d324582addc43725f5538ead59194a9af5afc9d192892d12359c93a946129ad51664b19072aa334fcc4985621ac4224ca82fd263253a417aa85c1db23113fa612e91949ea71f1c7a956778eae140cb3b5653aca6415a8fdc4dd0aa24b9aadad51b1fda56d277ac5e128be02144964eada7fa430c1e68eaca72b24c43e2853725dd4e3e9638942a1f324c43da90f8a05f24dc95e9658a93b4284963949d269625129b0d4790f7e1f1c9558942a89f513c49c51f7a88247dc8a54edb92860f3476d9194acaf333cb5f90672cae332ca1e93609e2f3e7c8c890b6a5574aac4a24f99a41224c43e393e11f324f8478b911ea9fb24c479e8f410a5656527cccf99126253f49788f6b0d3e3bcc49c902f22ea2314463938f272a18cc77a8580a48b1f149224ea5ac3224caa4ac5070a6645a2811d02329293b5676a8ea51f3d4f8649988630a1e4cda8cfc93924563e7445c932ea2cb15b42c6917d25cd59064c8964106764592aacc6292ab156864a28fd906765682b38cca72ce15966b2c8936ab4359044a783371fb1532649685dd299156ae8e995690841399642e8e64a12f4f0c84b91649eb73d447ad92e6a3c30eb48f251c789c2011c496557182f255c2b3fcab1125e4a8494f8bfb242e475cb3f939c9ff71384275892d1282011c7fd4e9796f65af45b1568fad1e24cab68d0232da15be677d96f8a477423491d537f8d0a2fe28dcd1b91259476e7af9350a1034a8494f8bfb242e473484054e587a64f3292acdd92c795b5eb3c8b492dad5b2e4a691e72d96495482b54eb9286511c66e968117de43b493e8fc926ba2fa495090ff2a965a0cb3c94eb2cca328c66993652cc6485ca7253c1a4964f048b253f3a7e6252c8ed894526fe0b844a089351d2e476c4a291c712664784043892d125e56acad0893b03ba039497c941b09c6467ca5493e112860a648fd8fe52a523fa449c537fa38e56ac9f989352b4224ec0ee91db128a039497c932b082a4b828e3c9351d2e020cad593f31296568449d81dd23b6251407292f9060a471c83a8e81249610549bf4e97925e3a5c34789369d2f24cc8f08e97126a568449d81dd2b564394a8d91db128a0394804922525f2506ca6f92bd1272542ca8c51e1926a568449d91db128a03948f04e97926a4fcc4a595a112760774ad590e520e6546c8ed894501ca402497c941b060a0c4418a89431d2e492c995819f239204f449b949b135624ba74bc93310c60b6483a8e9702ea5162ad5d3f31296568449d91db128a0394ad594e323762502a71c93529c624bc043892d09c224cc2f0818501063fb4ad593f31296568449d91db128a03948f0842903ba4be4a0d95bb128654d483a82992952389490f93db23f63a647f2915d2a52591c99d83cd12724dc49845535a9c624d44998087125a178449795bb1286476c4a295a112760394a9a54e3925e538c3478936a9c724d4ad0893b03ba4fcc4a591db128a039480492f9217210ac213893323c2538cad591a105b24894a6f92bd12721ad4479949f28be4b34a0c9432a34356ac49a93f32b4224ec8ed894501ca24cc8f0900903ba4be4a0d92e1125e54d420a894322a24684b28868f126d5946a6f819f1272517ca9455ab926a568449d81dd23b62514072893323c2538c85c95ab0d6a24e4a6f89370d1e24baa71c94d126a568449d81dd23b6251407294e3126e1a3c4975231923e518aaf1c9430532527275ed32b1d7a492aa1dd0a122b94dfe8ed894526fe4b82af4c19f126d5086a0f9038a833164ca0c5069a3224cfa784c9392bde3b447848f9cac7b58f4834561fac3e41a28f3d1e720d140e681c9068abcb4e8c83292931ada5794a1050a392861f1c85153f38d2e24baa72d4e5252d476e8ed93f3124225329f9d3f32bd2252c497943b12823f8421b868f126d50ee49793f3126a50ec0f189332bd2252c8cf95e307aa0f2c1e892311f2d57a634b892ea8ff2dfcb3553f196924812920c3cb1f2d4fcea1d848d2bc550ee8ed892b12422534a1d93f3126e1a3c4974f979f2e252aa1dd43b23b62484493894b129a578c20792fb086e24dc347892ea877476c4958921129a50ec9f989370d1e24baa1dc9352876578c8ed8929125624ec0b1892703ba41a46f489211bb258f462d89d324822d6449793f101ca083406f8d6515621a3c49a892d010e2e2c4998401081e252c2158eb3217225348508be1206224dc5fd843728fe541c8a8933f251648247658e7d2c1a3a6c47995e91f3e594480791532c963e6c35a86c12cba3b1c0988e2b254e51a46118adb2cde324c8259261209e48349ab8bf116c23f4c82d921724ca43bc5c0905d17d24e7c94f910117da4a1494e927f2e063f247e096832cf232946508c9d26b232fc65d91f52d2e499c66a8cd11aaa419c1a49289214e32bc6568249048a4b529f8c92f126a476c495893b03ba24844a694e30d1e)) (q (ReplayFast.packedGroup 6 0xd4c99f55198d5e1acca8c4e6b9fda4c02752c92f1d4a39aa712c68f125d39ae735894d1c4a07bc97b81df128a4604a0d9009126246cc21b94a9125a428c9f09209213a250c3e391df2a5a2764add924b080e0b74834509d9cd625144a692d3213a4334b0a9074a52b24cc2ed8fcea7c3253421b81ef227641e41959075080e1172851ce6b129a38940f792f703be25148c08437217210ac8c8913b267e4824a9694790816487a735c92f129a38940f792f71266077c8c0941b201224c488989391cd639b40b790a3128645243e3911f27c2143ca8d8629252a52a44968085260242e4714952d13663e6294ac931223e24cc4da86831c51428e4a684371c4a07bc8c0892f1d4a05bca0d9009126252a449680852146043c0a18139220e38ac0da50a3929a251471281ef25ee46044978ea503be506c8048931295251a47358e6f2c9605bc5589113127224cca3d94db171637a456c8c2118b643ac6b391e716b2428c3498be124d64a5482b86971bb149ae7f1939920924a9c9b3920516fe440c5f9926b16c62decb408bef250644047e4934f21ee49949ce921717d64a1487f9683194e4d64b3892991c3e5a8294acb59283652a4a34893929b639ac737964b254e4e64824893328f62e2c610869317c24a6470f9187253a4a54af24e1fa4d64e7490b939f2522394e8e68bfaabcb39ac737964b283652a4a348437128a427419d892d010a05bc0f795e50d1e454c8078e0f1c56394c70f9013031256b49254e1f9c3e0174b2055e5984224e4499947b17163f8ca6d939920924a9c9b3920516fe440c5f9926b16c62decb408bef250644047e48b59273a485c5f5928521fe5a0cb3891a119aa59b466890671946250465686932bca2f847e08ed11eee49dc3478bfa9eef57c4499941b128a43ac6b38b41167e04cc0978f772221428e6108939126651ec5c58fe329b64e648248ab1125e39ac737964b254e4d9c9028b7f22062fcca0d94a928d249ac5b18b7b2d022fbc94191011f924d3c87b926516b24e7490b8beb250a43fcb418ca726b259c44a6894521d6359c21b81ef23ce0b844a08cad21462fec8a9900f2542383c0478e53230e59e434b8693194646846ec8be119aa415c9cf929d2d2e59b4af88cd120ce3ddcaf28fc124ee3b445a09111a96e41fc7dc911f27fa3374a4295d4abcb25148758d672bc93dde499941b1eee3dbc313911127c24d9466e929702ce5302851c68f125d3a963478ea49c27384cb5e939d242e4e7c85152c58cda431aafcc5332bf14f8e88593e322a559d649c970311663fdc31f932e9c834af497b545fa2c2517aa35c16528d53f7e71292f69c2351e470854c7926a4584a634f299e623ca2aded4691f3551b646a9322a8cf2cfc8618b409ee33dc47bb94b6ad3b3db47b994b6a343328c8d04e7392721b2490051658b124592920c3d12481412e8258932acef19acb3b4e65ae0639929afcf3b26bd5b7e9049610a7231efcb895229a8f20c4cb895343929a24dc49c86c9040147164a08f870091409649a92cd204940869049020aa5b5c0c4795249ae0623e2b08d70311ed5c4eb8188f0ab435c0c47a4f99ae063e62ae5d3f32b955906b2095a0a2cb3d8c8b25641ac822512ad4d7032b515326a648932a33f5c0c8cf5505aa0a24d2a86d50d1265548eb819522a0975c0c82556778b7a59daaddd5bb129539967328932aa17542c49a56b5ae065ad2911c799244556ce18395b2a9135c0ca445379a7520b9a9cad7032729427684e8944a7c35c0c9f050f9ae0643e29d3d703274d482eb81920aa92f5c0ca4b5389ae064e22900d703240152b6abf94aca23f5c0c88f50cfae06433a802d703200946beb8188fcaabb5c0caae535f9e7e4d7a907d2250d864bf27e6cfcd1ad2483aaa8d09f0b7e46029f4d0b727d14b4e8e19190a1ab435449687c71d0a4b4a9afd35f284e24c29a6c9310f7e4132b81d70312654ea69d4934d12893a5e876928517f62fa48e68e972d01491e7f0924b1282491caa85299a6ce4a648404e4d97f62fe4b2a8e12a63f1a3c49750a79356186ab2bcccf1fc62fc4b2e8b7f22062fb494191011f9243b487f96832ce23354b31934f21ee4994653935924ce595ca6b8e6d28aa49da9e9d3d31295484e49b843b242540a649685e70dde40a2a0fd4f1283d47d66b39692ae071b0435f9518a09f24ec0f792fc9c5324c436087c711e6593434f93e0abeb4e8c83295832be938b67168e28a6ff4dfc5fd56f59f5e4642896d169225a5bd2930c3cd2aad412e42f9620add3512cb748fa0a1474a7487894db18455b5e656903126ae4994829947f17e243bc8808fc926ba2dfc8818bed21da43fcb41967124ce3e84a5b96d729d14766498850f23b1577684682992bba428a7fcd6191ff1472e43691caa8ef51dc499561b92661accb0d570792863374b8356d592725364a0996bd2da93b1e3df942ca84f2b04a138abeaca30f34ae256b58f6a5ad2b49cca5193a32f4b495419acda3344a6b549f92960eb4b3d51a1997632e480d8c9ca613419c94b5449a1d651244a655ff917a437aa5fc94b297e57fc7cf53718d2a24ba9edc3070925389634a892ea30b4fcc49889351fda16348c255bf87aa56faa9ac90d11fe437a8fdd1fb125d3da618d8f9aa3cb47944a550c7a59a463aa74c941195a3b4485d55059f36) (q (ReplayFast.packedGroup 6 0x52d6a5a894ca25b4c9ca3c912cadfb5bf449b5543a7ce251277dc93924563e7477d9320a1eb3b4c83c511da9b224daa10cdb92c7a4ed425094209cff3f4c82d4e4bacda5c2a9b7d39f237e4dba798d6bd27394a26b2e904120922d245b08b8122062fb4876927f2d0659bc5f8934f21de4a04932927d1f924d7466e8943290a5c1cb4396791846552ca6d92a72d793c666108b8b296e24e4a6d92a72d7a24cca3d939d242e4e7c94e92771f8240fc7688fa11e32436293ad27525114a1e7f2907b27f624b44a18299228d4146611926aa6df5af49b75289a5124144943531d929a1f5c98e8f31234d521e20394869f574a9cb5e939d242e4e7c933929d2cda5a5c6689289287a51a493b570b99965a2493a8d6d250e40f482b90392d5243acb85560187d658047d54e459c8a392cb2c55759266177c88f55bdab7a49aa894c1151f2d559e37c870322494206499885d2465515e14c94569c9b2d649508e4d21014fb64a084df0dfe4d42714c941224a45fc26f930eade32d84b788e28abff24e497495fea7ef566497e5571a5f63a042128f9b22c255c49fb4fe7a2d21a649794eef926a463c8398963246624b2831c935269a48cc4964fc5a0f624b29a6d0b90cfa59ae863965ba59a5162891c1d3224538a6714965aacaf595c714966a9c2738a47099656ac2b5854b2b544da89a595a9f9d3f3269949ae714926a9c3f38a470f53e1a7c2595aafcd5f92cad47669f991d8ad4b38a4b525675acea595aa4ad3f329294de69f99378a53338a494c50d5a1aa595a814d0292cad5546aa89656ab534fccad4512da7e644b2b0dd61b2cad412e82596569d2f38a474b55ddabba595ab6ace292da94e469c896569e233c44b2b55bfab7e595aa7ed3f329f94e569f99394acef59dcb2b5621ac42595a7a9cf532cad4d869b09656aafb4fccabe50f9a7e643e28b2d1652cad513ea279656a33f467cb2b4e859d0a595aa59d6571c5252caa13d4272cad5ad6b5a9656a10338a4840567f9c5259fab5ece292d794d9e7149366a09338a482456e19c525b8276ecedd2cad3f1e7148fc6a0b338a482c5649ac92595a8dbd1b72cad3f767ee9656a16342c4b2b53a7a7e64e9a8d2d1a52cad58deb1b9656ac9b4fccb2650fda1fa595a9d7d3af2cad397e9f98e5ea2f74fcc8bd55b7ab6e595a826d3f320993f2e9f98fcaa1a34344b2b54eda9da595a78dcf1b2cad3c7e9f98f1ea86350c4b2b55c3ab86595aa2ad4552cad53769f994dca8874fcca21542fa7e650baacad3f32b29567eacf9656ab134fccac45501aa02595aa6dd4db2cad514e9f99452a8df51bcb2b54a9a952595aa67d4cf2cad5356a6a9656a25744acb2b5437a86e595aa16d42d2cad50a6a149656a8234fcca0853f5a7e64fd293bce2924ed44167149104a52338a4948520d9c52483293cce2924f14a36714928ca1e338a487852afa55e595a919d2332cad489e9139656a45748acb2b517fa2fe595a8bad1752cad44e69f99138a24b4494b2b4eeda7e63bb2890d1212cad447e88f9656a1f74fcc87d50cfa7e6433a7a7d3f31e9d43769f990dca6d7140cb2b562989fa595a9f7c7c32cad4c9e9f99326a00b4014b2b4f379e6e595a990d3f326414fee2879656a11f423cb2b53cb8f8a595a730c7b12cad40663de9656a1831ed4b2b50ad8f8e595a9f3c7bf2cad41ee2839656a19316f4b2b50898b72595aacdc5972cad558629b9656a2f326b4b2b4ff79fee595a799c5c12cad45162ca9656ae1b16fcb2b55a39366595a9c0c52b2cad47fe2999656a6fb166cb2b54b18d7a595ab88d3f32e215c3e9f9970eaa2315c4b2b56c18ad6595aae9c5872cad47c62c59656a857163cb2b51678b1a595a974c5732cad385e2b696569cbb26ecb2b5169a7e645a2978d3f325e14bbe9f992eea5db4fcc97656cd8f7e595ab2fd6632be94fae74c92daa48b595c3da87c5248a5c149f553658c2a1844819503b8d1e24ba763c68f126d4e3e8508863271d57eeb2b95fb1d8d5b76b2b89450a6e14acb6e8f10a18f431c49a4e838d1e24baad3d5a7283938d69f98e351d064de27b0cd672e0d3d567aa8f5b1ec24b9a7aacf5b1eaa40ea888d3a91e46492aae8d5d12cad491e9239656ad434b34b504ff9acae077ca468ff8ac6343acb188944a0b75a0482d8b8d28f64e727bbc16f2601590666e872919b556b60b79072abcb54147cf54e7926e3914a734f6989264f6c7b456a18cda41ca7ccc921128938a69f98ad8acaf4fcc498565bacba59bc5bf910317e62fbc94191011f924d3c87b926526b62fa4942967f2cb55b9ea0196e69f4b40fc8df53ffa7fe3e928acce7722b13f7e0f28fdea5ab086c96a5271a31649c4a5f56f3a87a5bcc7cd566ba3425974820904916922d845c0966b17e240c4877928124ca4d74ae6943d28d2384cb369656ad4b43a4a0190392c665a9482b4fa78e9a14142e486611f4d57ceaf99038ac2b1d4c3a09124a7e724bc34993f2a19b2d040998b3ea8a325344909450ac47251416e9622a0d34b9cb82c5492e0957f691295fca3bf24d40e9918912c6480aa4ad495126158b6a45962ca6eb1a4449b505da20641745c6947b16f54de69bc93752e214276349892ea7c325143a287bd22313df6a948f7d21b1428ea0d865f25fd476649886bd23b157064da93f312623fb429995c0a013) (ReplayFast.packedGroup 6 0x44bc170960722a210a48c18937257610dc9e9894d116624e4ad491dd2b6a5b4497951838d1e24ba8fbce39204625048fb8e3912960eac9b8893b27524cac215892f041a083c90497031166159449c9169207651bc8c150239c724dc449d820d041e4824497970320461e3c8fb96b51e2245a47419429126d47de9d4894b26e224ec1069209125e2534a7f84370d1e24da811ce3912964dc449d892f09d60834107941b2162250cb818f1b204647dc97791692b52234ca4051f7925e48247f689b523fe24b4a8393a5126d408e71c894b26e224ec49784eb041a083c904941b2162250cb8188b3127256a48ff892d2aaa54cc49b816b2b6a48c48ee92f310be408aad4c939241224bcb8192ef22d24b9ca0e88d32b5224dc9198fb502d624b48e1944ea10352dcb5e4f479e8e24ba7fdc2e129a94abe42e924924125c4ca3c92af128a38e44a59371127642c44a1892f05323fec8ff959b125a470c84094cf25ea083c10691f70d1e24ba766cfed244240caa8bc94b2576556c9255231a83656d481951f790ba506cb8191f72065420642e97131ff6566c71c894b26e224eca0d924924124abc4a297032aaa24dc840820f06a644ec918893902d656d481955558d1e24ba7fdce3912962174b89924924124f2c8608ffb2aaa42047128936a1034dc449d885d255e516c75292f724623c4aaaac85d255e2514af393a9125e4dc449d941b2e06427c107820d06a650749738693126e5c1489d9231127205acaaa8eee9ff742c44a18e3912964dc449d885d255e251414c971328f2492490494cf1ff64bd4107820d0bc224b48e1903b23ef24dc8fb816f1de93feeb81941b1ff642044965605ac0a545a7fdce3926e224ec42e92af2e2651e497a90b128362514b81945d20760834107892f1ff64204a064ffb90ba5c4c9e590c11c72252c9b8893b24924824107820d28f242c44a1909f255e2514b81945d1ff640ec8e191f71f5e3e7449788451d9a3c14114917d2bd64b9a8fbc93710ba4abc4a29191129a48c449c816b23ed3c1642e971328f242c4b81945d1e093b3642e970328ba250c10d8f04a80b4b9c9ded3bd280a4482a06c9431296470c49b94791282503410d93d31d9a4b6c74c91c720da581c7458e8508523e6c8d68f9ea38f24dc8e483a7214e3e7c9fe869302da3a3ca824ffba8f2250c49795e709c213ac7fd892d1282105c1cf821b238e0e9c76693469c731a5c4974e1b9272074c49b816b2296386c71c55438d2e24baa06c941076a50329c7d193125952ce14a925aaafb54649fd957ca96352c48a653b9aa3253f29f2c93327f654649f24e7fa1fe49fc61192a11cfe2fa2a66c94505220cbc7ec4f7ba7fe454a828ce1920a145ae5a08b3f28ce45aa963d3fb20324bc2b29cdd92c0e594a8d9d1b3258e184c7bd530da39220ec41e960712814b1e96389c1129541be4a293e7209a433c79992e92db94b1e0ef893310c6250c42e92c7052a42848e4937118b6074c6108939171646cc837930d29422d64a6689c11bb24cac97d93a905be24bc3478937086e581c4a28f33125e218c4a190a1128a4f9c78f94fd125a55ac78d894527ce4b5c7978ab1125e359442e8db910be2154a5b947b1bd2253481c88b3286e5184a0794f127f2415c33f93951faa40f49948be12c524dac5fd86cb277252caa66d1c9108e1c3c3889607128a24bc9f38f3325ad4b1e4998863128621748e491b31282211c99592c7299a506c9c7954329394b1e4a08847239224cc4a592fb2656077c42a92c11f6220f483f885f03a624e48548dd9195a2e2ca3d8fe329b64e6482494b727e22dfc8818bf3169221746dc886319ba250c850937118b630846f491b3125e2ac479989451ace4554963829905ba2d64a0d842516c24bcc3478ec116f641ec349855f126e2fecb0c9681125a2f8454d843721de47ac5f7956b220259e48768f9f1f9243fca42961f2d06595aa66ccad26e2316c0e98c21171624cc49c94db273241240ef8f7b10be2154a5b8b49128220f483f861916b22d8443189432392428485492f320f624b4ab5884712964cac9d4936b2c523f9498692fb25823ec46ec885d1b72337430b8de9125e2ac4a66868f0d2615749c091f12b36558449b8bfb2c322f8454d912b2c6210ec21b88b322b63e7ca29961f1e4240fca6e54cd984224e4a3d8fe3269e536c9cc904910be2154a5b93f116fe440c5f990f724ca2decb408bef250644047e4935d275221746dc886319ba250c850892f283a1a4c49b8bfb2c322f8421d843721da47ac4598f9f21fe59e4a42961f2d064684a668299084a3fcc76991bd232a1b34365834d06ba47cc6a991f49ef7074c49c8f7b1282210c41e860f27893dee0ef8f7b28623fac4a54f7ba39221047bd960727222512a18c1d31272077ca18883b114e593c924543183a624e40ef91c92c0e2514a1888b3129a4bec7ea9010ac0f252c170932a9c2b42b470a90b0ab9f42e4ae751599f6a3c428d6c92d021a46b2ae7d7032b9e38564ed952ca65325348de89d526514d1649a893902d6079490193451c2a456288ed1cd223943560b181f325fd4d1e9a390d4a66b4cd486c548faa5a2764ad04fddad5627647ee5577a1824ba499056aba1825aaa891d123127549d6832958324e94f466aa8d53065a0d044a29461129958c6b1893d11299)))) (q (q (ReplayFast.packedGroup 6 0x422c8d391271f1a3e0c212861b0892546c8c75001a07624dc0b690a1125e252c8a9900f2e0a38fc973918f275210ac97a9151288240047cd85e1257224b28a7d37112760594860892f12864f9c4a2912f207624dc14c947902c6059ca0d81ef086e453c879816d2cb2454c71f9705231e4b9c2159644a1e724bc4a193e7128a44bc81d8937086e4dc449d81ef05324284a3c90e1084a52849eb894121e61784496919525a63b5c25750f3a18240ec49b843726e224ec0f793e7128a4284a3c892f12865c0c800915d21e63b5c12c97051c3612bc8b292d3292a24b28a7c937086e4dc449d81ef21420594a0d8e2302de4a2c8a7965921c240042124fd392964dc449d8b8b02ca2d6442a885f296e5974b378ab1208241245a48b611702440c5f9934f125e250c9f389450532359c85090c128f236e462d8dd9283633746f48fed136a47fc788959b22ce2f844968fb515822fb4a9991c3232a4a9c94194f12d7a4a047e992652d022fa4942927d1f9239fc95c8f9b28d2483490b929f24fe5a0cb388f192a0a4ec4948929b2cf246846518cd52cc64cd482b90392d4e128c1a992f6a66b2e2c42a885f296e41048248b4916c24a9cb5e8fd32d022fa49069217253e4ec4948929b2cf25974b378b8122062fcc5f69283250a49f47e4934f2502499493f9683194e4d64b81903d231a49ac7dd933518455a9e5588db91bb233744a190392d5253d49038f9f25465214aaa929717f6384a78cd37118b624ec5c5816516b252dcb2e966f156241048248b4916c22e048818bf317da4a0c95396bd1fa65a045f4928524fa3f249069217253e49fcb4196711ace506cb818de9041e074c8dd893918422504656947b230e5554948926b2cf22fec94e903d23423c64b36905719aa3344b5496632d4d39fe5f08b8b02ca2d647e9968117d2359c4a28db9243e4bd4107820d05c2250465695552bde4d7449b8bfb254239fcaa596832cf24684b49903d20ae40e421b928b21c210942578ed727ad408e497894326e224ec9f389450532428486094791b725c0c81189372c32563c7ad89b5270247fc78893c3125a3ed490f92f52a66470c8ca820f041a3a7c76b90752a0a05bc9eb8f9f2b3a10927adc92f1286251489782991eb63e747d794252a064bd49d490751dfe3a7ca909168a84b470c943892d22d21784a12558fa6e224ec497894327ce251489790c12046586449b829910aa217ca5b90a128f22ac4b818de92b1e3d6c896950305ba4a1c9559169041e0834a14512d9f3a3ebc49b8945214224bc9b8893b1286487c97a820f041a4ea483a942925ce45a4a4a912d2e0a3c0c7f2863f125a089c971943526623a8412e8ec521b644fc0e8558fa6e2316c49d8b8b02ca2d64b2e966f1e8e41048248b4916c22e048818bf3269e2fec877928124ca24dc4a282991ace51e47f689b5270247fc788916717c24f0c4968f5715822fb490f92f52a66325495390ed041e083417094f12d7a49f473f8941195a3f4c7e4968326b65a04b388ca124ce2fa465c92a119aa552cb3c94a7207a415c81c84372b1e56c2b56c92f1c72252c90496ad1ece4aec347894527224f9c9b8893b2e0624dcb0c8ff92bf61f4cb6e9429264d4aeeb5692091c72252c9b8893b204624dc95d913b067a253295dce3912964dc449d92af02ca5ab449790b1128644bc8118937257a0a64a0d9703116624e40e9816b25761a4cad48fed23fe570cada892d085247dcb89959b246156a69b8893b1272074c7b3892f128644bc8118937257a48240b591dd05325c0c97395a92e0a426483d8ec521b64c9c4968e4728f254cc76d8f9ea5774dc449d96ad1ece24bc8588943204624dc95e829924125c0c7a88f1128524aec8b450238d1e24bab56c92f26e224ecb5690231272074ca6f868f126d408eb5688b3125e38e44a593711276408c3479618a0474dc449d93911d4a1a3c49b56ad925e42c44a196ad24122ac471c894b26e224ecb81820f041a408c83d892d2a66581c8c192bb1e364b9ca0e91c3126e1a4cb5895df29da520446993f72a2e3b148a98437129a22cc49c96d123b9545ea8b894aa9db38e44a5937118b62f8449d92af171605945ac90b1128641ec49691c3126e53b482490532cde2fc48188bfb21de4a0493295331b72376466e85e30c8a18ec88e93912e2648a45b98b4928562dfc5b08ac122064a9c5f696bd253243b473f954b24fa5a0cb3c8fc9194e4d64a0f9517aa2e05acaa2960ca83f359c2f1893728365c0c6f48ef51dde454c225843d086e4bd44a690392de6507a95dd0b1128638e483d892d1fca482449793a925762514a06864524524bd481d89372a2e51048a791931e0a4582a06d0b1128638e44a5892d128a470c9d49209125e506ca40947921824bd481d8937281a545c8be94411f5e3e6c9698f059d3a2534459914aa903482471c894b26e224ecb819713264e3dac34789372c3250a44598fb5127205aca2752bba4125c0c9f3878d264e3daca14868f126d460e4d5892eac0f4abc85889431c72252c83d892d2a665ab49b8893b02ca506c7f6959b136a5c4c32291f7225e158c78d51f7a4124dc449d868f126e5864459893902d6542490191dd201b428476a84252002112480650239c72252c9b8893b041a083c904892f283642c44a19703204625041d591f71e36) (ReplayFast.packedGroup 6 0x4bc2801c94b1fc249b498753979efe4e5c80155cfa172573cabf96deabe74a4c6b68db92cda392c66590e92be541a68349152ac2324848db55d5923e550a72cd60525b540be46b942b265d48168e49590aa6f1a4c497545b96c22e02a31cf6322d149d69d19274abc34684b4995e12b99564691e930f1e5a3b9cac850b1aa2638e6ae9932ea4931a4c49753919c62389c88350f5a16e0d341a891951dae43d2716ce2d214b42940da501b9ed64c9a9aecfed136a40529acd35926ba406c65256ad8d2e24bab89d22b22d1550eaa189329ef705bc7bd56dd928a3cccb6e5543adbe4acc49756dfadbe550c4a556dfadbe5c4c86093cb1e8e5ab49c88945249248246b393711c7242c466e894328c6253489190eb125e1a3c49b945b1d4a44ec21b904f2a6e03a41a9832b066e2ac434b937118b630845fd8b8b127251ec7f194db273241249539367240a2dfc8818bf321de44047e4934f26ae49944a68937086e482483c91e72e0637a46ec924b22a2415c215818d02fe2f84817915317da3a5c09d8e592abe43fc5ac94c12d062d84b388ca723d6334c9ac96792cc6328cae695d52c7a4a743318e1f24663862a31d6df26e238e4a318939125e48fc3478936ab4f5704ad356dfa6e2316c5c596ad1c7242c466e89432142217442f8855296e5b7c4a58dd9221e25046569611128a359c14c91552b722d64b2e966f269e24bc558868f126e2fecb0c923f2d6a24e461094db28f650dc9ab939916fe4f2c932904922063d1c5a48bf3254e2d8487796bd16f644049ce905b1f92485c5f7935d17d643b495090ff230e5a0cb3c9671194646849338cd52cc65c2c94e939f0d262f82b85c85f29e2428442e84211b7237a4b368cd12d7e5c2c66295ab1f62512c7688fc129ae40f4a1090571aa658b2b08ce392d5a4dc49f396111e262534a4692fd125e4af434789369e274f9c71c96ad2dbe252c9b89123127250dc98f9618adbf1a5c49756ada6e224ea957cfc522d138e671c92b3125d38e671c894b283642c44a1970326e224ec95781652d5a3ecc9e596112dbe5c4c789909f041e08344979561272a50449938645125a54ccb878945053244bc349868f126e5864459893902d6477ca2791dd201a10f4a73570fad5a4f2cb898f13213e5b7c71c894b26e224ec107892f272a3f94ab0820d214258447d981672162250c3c992bf2c0a1a3c49b96192d7622cc996916d12720d84749816b2e1e452c9c38e3301e65c42789d6ad2796584471c894b26e224ec789892f0d1e24dc7fc8e409e275ab49e58e3912963c4c7f8892e9e274dc449d8f131d493fc63478936ad5b38e44a596ad213e24bc7998ff110aa592a7f8cff11c4a24da7f8d37112763a94a6f8ff0ac9724bc85889431c72252c9b8893b02ca5ab47998945225e0a6486490892b46427ca0d97032142217cb25868f126e5864b5a942d1e2651e48a293611ff6487c97993a92c4625042af915d29be24e486c8edf1f0a4c4474c8f9d1f5e0b747cd54df9276074ca6f4f1392765844a1b8f131c8150b649b894512964dc449d82d9275a4d847ec9611285a556ca20564b9c72252c9b8893b255e24bc858894302ca5ab4799894510be1a4c5f090a10532359c558909f16b22e2c0b181671b72316c6ec941b19ba37a42f086450c7a24b45b9953323865714a24964b2b7a53c4889903920ae40f499a8fb505b25334a1393611fb250dc1999050a66b40f44968be1171651547cd946924d64cd461081d32a09444e95790b1128638e44a5892d2a6653c4b56892f1e6625148e1964b28924dc43498be10532427c6dc8dd919ba444caed893928aa3e6ca1b946928f2487c78c84a325ed56f66b3894b26e2316c6ec894d2c7a444caed8c2128aa56f2b56ce3912964dc449d892f2d5a4924811868f2c31408e8588e391296376495796ad2c2249248118d5526e224ec5c5816516b2215442f94b72cba59bc55890c11e8e41048248b4916c22e048818bf3269e24bc4a193e7128a44bc14c8d6728f236e462d941b19ba37a47e9903b126e2fec877928124ca1a4c5f08bed21da49f47e4914f041e08240e991bb243e4d8449c8c2123d632b49d482dd29b651ec87f967926ba4b9c95396832342328cb8296bd2ce233549ce92672cc6485c9cf929d2cda4ecc66896bf1eea53c481e970b20ae511c81c93ab287310dca1c4f7590be42846f483a32a661094496942120f63dd4a91514f92964dc449d90c112864f9c4a28f471bb2408c6aa8fd3207624dc14c885f2142506cb81914f074654cc214960f084a438c4968e81265656ec845907b2156469c9798fe7226a49649a2514f90be53c44a5937112760594860892f12864f9c4a2912f1e8e37648118d551fa640ec49b8855296e359c85094791b72506c6f48be1229e40e482b903d27623ec40b68f8928963bd47c291a71f1a3e0c30d53b192964dc449d8165125e250c897903b17f635545ac8ab11e8e41048248b4916c20a645c58c5b27622decb408be92542449ca50840727f245448d193a905c24b9c4a08cad2e0a4a2491293e2a943250c21294a120024f5a893cbfb208241245a48b6127622decb408be9254224dc6aa8943211610ec8d38f9f1fe65284800c941195a4a227c4c92f1286252c4a2912f207624dc14c885f21424dc449d8fb102da512c7c492252002)) (q (ReplayFast.packedGroup 6 0x3f7c0b7942121825c0c97488b92dbe42e49c381d3184243dc932935f273241249809533125a043c5ac905328d246fc9b3957d170241745f6928322023f249ac8e9721fe5a0ca6b91872cf20454a8a951b22f237a48ec8f431e7658c48678d671d4a4254ae49529291e4a5448f936b1bb24e5c6dc91cf1f3e5c1cb0f843724da5b54a10891f128a24d49b8893b1266470c7ef816f21825c0c97488b92dbe42e49c381d322f247647a184372a6a47a44858fe10d0e40949d495e7262e19ec91e8f2b27265c5284ad1d919ba24d49b88c5b127624cc8e18fdf02de5084860970325d222e4b6f90b9270e074c6108be1171651ec7f18bf126be4e648248b5920a64d9cabe8b8120ba2fb494191011f923a5c87f96832ce2535c8c3967923423354b318ca3206243dc93293591bd245e44a18f431e7658c442e885f2afe21546dc94b729e246ccb5e96d5273a52b4a3990952426485c5fd96591f3e46349cf9039290a417a867cf33125d54ce49990c120f65c3c8ff892ea33f24d49b8893b1266470c7ef816f28424304b8192e911725b7c85c938703a63cec79f8f43214607bc912894d233e18e4b0851c3926a24cc9b8917921825c0c21591c3125a41ec90189392e1e47fc4975203927624d40e994df2406427c7f692eea38745e449a842b26e224ec8ec89432386477c4a2893925d254cc867892eadd3463482b5533a3b2250c8bc89351266470c4a2942126e224ec21591df127222e4a9992e9011a545411290c12e063cec7a18fe52cea5ba44a6843721a647f485793171ce23f74b0496189ce3250c7cb91e91d9609947389162add324d449993711276508486091790856477c8ec89432386251449c92e92cea41ec62d8c2117c240c45c5947b1fc62fc487b926511725924a998db9011a5c0c6f4935f27324124b08892110be215431f86450c8252dcac39435200a4fc45a48bfb20e64c045bf90ef2366043c881910117da3f24876935921fe5a0cb74959f1bb2415c81c84372ac6429c497559f926a4dc449d8933284243048bc842b23be24e445c88a92dbd59d60f79225129a2484b3a4fdf926a24cc9b8893b22f250848608fb71f363f7c496959f03de0794912894d1272573c97493d7225e59d49d68f989fbf24d4499937112765084860970320f64f5c49c81d31fbe427c89c92ef1ed63fb48a696deab3f45e421e9421218224d49b8893b1266567c49c81d302d6477c85c84292b9e5b7c90491dd229644ecad78e892149567e8bc843d28424304b81893526e224ec49991d912864ba445c96df217249b48ef959f10be55fc42a953327ae18fc32286412b0e50d48028e8f2ac63ff44978137214d4f5e97490c12e0624ccb8792f12b4624baacfc93526e224ec4999421218222e4b6f90b925d245e421e97031fba3a0492593ad1cfa2514acf96112a2a42dc9eb4f0b926654649c3885d1e15398649c951925d24304a295421926a24cc8bc8427284224e4974951926e224ec0ef91d912860f54860938702da4b3479d8f3f125e39841ce83a31f3e4624aca944f125a44f4aff920f082a159484783132aae4b22847cf3b1e862514490940ea27b0e8c1ce8f9f129a10dc0f7913c9cc324d48bc91d912860f542138e61129a10dc34b92fa9cc324d49b8893b03be45e42138e6120e64b348c48933284224e4a8c92e921824bc47f2944f125a05bc8ec89431f6e423c82391c3063648ec8a3508f9f6e117497d9075211d462649a8933284224e4a8c9371127645e40ef909f1e664f3caff8ea49cc324d44999421127254649749179084e3edc7f6957720f624b48b0843d08ba0b644a28e612b3d55dea8c9576a84345e449a842726e224ec0ef893328423f7c901892d213e3fb483d91891ec65c0c9775189926a24cc9b8893b03be45e4213918924063f7c84f9703255d45e6497869712955666a0d9371127624ccacc917926755026a048fb924b9423e4a287991e66423a976d32722f24bb2b6ad0a7125d5ba64968ca7218224d49b88c5b171624cc5f091d919ba250c7a18f3b2c624d7c4a28d652b3e4c04a8a8115021e53c45ac903d16c247acb3c918d1f765ba4b6a8f211f4944be49a8933129a44bc85c93711276247486088bd2a324ba4a19938703a659d4abb90f92b4624ba9c3c93520e6463c7f689631f8a4c82785c9332a3224d4839918f2a364abc84f91451e15539e78e9024a11f2514491908ea55f3fb44b192ae9ffb24ec42a90c12a3224d47db8f3b1e7e4c048638fed23665654abb909f0c8241ec32292ff125a05948b0892f1d1e3ff4853500d924a550aa27d519292944be48e9542a4ab37a4494892712424952b87d2e92a324c828ecd1d9125d453685c9202a3b3476449a89331e6e24e40b593711276074ca6f923f213e45248a65091a292523a79bd2e91e6d45369fd89352e0648c49d351d9a3b24ba479b8932a3b35c0c4da8f3f1e864dc449991d9213e4fec49d893910c645348484e53a542394cb3f4f139296109c9d6562d9d9a4bba7a9d7031ea5508649a842723bd535e5ac9298aafb2d845b18b5928025af279bd3fb1e7e3d0c79b8f3b2afa5464ad5d5a32641416e213894aae1b427cb8692f8a86f0d9c6b356b5a6e24bf2791d3a91e464caab30cbe10cfe2f7a7a2c9411e8a3d344469660adbf5b7cadcd57f2a594556b8193fb215a) (q (ReplayFast.packedGroup 6 0x506c32f892f126a554449d81ef2c1e49b49738fed23fe24b4a8a8f9721c2108476584aea4db197c49d84372c1e49b485c8941283624bcaa8923f127207bc84e91db1286515c0b689b70aba454c8fd97050a9a4e547a6912120063cb491e5673ac5a0b8416e941b0cbe24ec0f79249126a4bfc1b1835b1de64ea433195e72ce638947228e831d51391645595429d5310dc32f893b283607bc97f80e101d224bcaa8923f12724274b0792fb2392476c4a194571d5205b4722965922a65804707970527fe15749ca93cb24323f9472c92bea8af4384a2b4e25ace618545ac86630cba1984b1695e70cbe24ec77995432afe10dc170941b03de492449a92ff06ce359c5c5836306b624bcaa8923f17c22ac462d8de921d64ea454d8e2525ce1a5c3058bfb1fda47fc6ec960f16823f1c496963d2a2a38547cb94bb29c559ce32f8c5b24922f84818941b127624d491f8c21209e2e2c49c947b1fc62fc487b926529b64e64824861516b2414c5bf910317da4a0c8808fc926b2198c8748db90cba1984b1695e71de6550cabf82e1195a10dc0f792ff06ce359c07080e906c624bcaa88ab1213a37a487593a908a61144214817f1bb2107cb3983dd07c60fac8b58b4916c22decb408be9250a59fc87f91872d0659e4b3891a11946499c66a95cf153638949738bfb2cb2454c8ff8fc71c1e3864b1e8e1324ee3854b3693a31286337466890651c5e598c72555cf8cc624bc32f893b1bd226dc309965922a6476c7079705260a4f2cae7963cac5b252c34b892ea9c307549b8893a9de73bcc9248934ab170c0cac54ef3a6e23bcc49d81df29c2389449b4ef3a752427c4979249126a4dc449d81df1de65c0cb16845f08c25ab44a595e705c20b6416e9075128244a4496907b23fe50442f095f928c64b9c7a589372e0a07bca1c5129926a4584a82912921c958b6924893506b63bccb8193711276077c497909f2592124c4a193a7215a47fc496909f2b7e42849b8893b03be58b487e941b021a413c9ba92409de7492449a84272d5a252a8f0d1e112953c3e8558f0f1de63c9a99bd5c125dd45bea8c90a922de4cda8edd1db1e6d441e846829925a2250c7af8f36a2f722ccb244f379e6e5464788917aa85f546483d942ea2f74fec8bd5391a11a4652711ce232722441c7159152a2f31874365932ea8c7518c9774f879f0e011c4a051c3923e470a84ed09d22f1470e42e95a0a843044c9e655b9ab72550a70ed3992092414cb37934f17e243dc9328b7f22062fb494191011f924d6495393671d2e43fcb41926b260a387470c5179926a24cc9b8893b22f25084b8190c123863f7c0b78e6d1272074c0f29203217210a4ae791dd24125b7a8eec94d086e24e48ee8e2d2b5d480e49d91df1f8a480a736c93523863f7c0b78e6d12664dc449d917928424304b8192e911725b7c85c93872e1e4c04752909f041644e44969515022a54cc73095c926be592448f8945129a56ec21b91e906a642dc8cd933ea6bf3984a998dd9126a4dc462d8be1171624cca3d8fe317e240c449d91c31fbe05bca1090c12e064ba445c96df21724e1c0e98c2121ee49949af9399209239b4b8793011d4a427c89c892d021e2d648299469237e4d9cabe8b8120ba2fb494191011f924d6474b90ff2d06535c8c39679022a545410791791bd247644a18f431e7658c46dc91cf1f3e0f3488789411ec210dc870911128ae10844a28d652d765b2a7b0cde9129a587cb088f609cc354cc49a91c31fbe05bc9b8893b1266508486088b92dbe42e4736970f26025c0c9748ea5213e44e4496810f21f24e1ca8d81d31e763d0c42f957f0c8218fc730902b2366561c449936d29ce5b52a99c93526e224ec4999421218222e4b6f88a922f13a9649a9371127624cca1090c111725b7c8bc8ea5115254ca752c9351266470c7ef816f28424304b8192e926e224ec45c96df21724e1c8bc964910ba3a9448f95c8aa6724d48e18fdf02de4dc449d89332842430445c96df217239b4b8793012e064ba4a999139125a043c08a951521f2546c9c381d322f247644a18f3b1e86473c7cf83cd2a7635946b3919f2cea43d44a696111242217c31f8e61236640acac396d511263c749b69024a1eb3ef449a91c31fbe05bc9b8893b1266508486088b92dbe42e4736970f2602043c08a951b22f2476421b91e924da43d4b6a961110be558aa9dd1d9128624d48e18fdf02de4dc449d89332842430445c96df217239b4b8793012e064ba4a999139125a0454a8a9179239e3e7ca4294031b72376466e8c5b270e074c6108be1171651ec7f18bf126be4e64824810f16b2414ca3491bf26ce55f45c0905d17da4a0c8808fc91d2e43fcb41967129ae461cb3c91a119aa598c651903121ee49949ac8fb72a7637a47a18f3b2c62463482b96a9240e4a8c94b929d1562387ab87cfb71fda45847e2970eaa6724d49b88c5b17c22e2c499947b1fc62fc4818893b23863f7c0b7942121825c0c97488b92dbe42e49c381d3184243dc93291791bd2476466e894326be4e648248f431e7658c49809533125a51a4a8a8115021e46fc5ac94d726ce55f4829918717024174b3c8bed25063a5c88090ff1f925a0c9ac90cf0cc6428c8cf8db903de48946b39039225e37648e796e8a19f24d49b88c5b17c22e2c499947b1fc62fc4818893b2386) (ReplayFast.packedGroup 6 0x2344b8688eb282224b4a2c869312695166912867f269a4c8c0dd94589c97392c0df957aa93324e4a8c861d0d964c8a9f7c94327de5262adfd10524ed5706a0b95c0a83350643498934a8331234b4189330d1e24dca0c83d5128656fc87e95c31c86589434b91ceab7f5a0c88b909f274d5066a0c89332a32428434789372d061234adf95132066189c349951b20fe463c7dd816d2c495166a2c918eabe74f3c34c91689e1724cc91295191e164b340dd90dea833506449c545b9ebe4b9aa0cc3d51286392e72589370d1e24ba9f0c9450f2e3ccc9f04e13a0822d245b08b7b2d022fa495091872cf251547cd946924ee384ca0c4fa1a76a40f482b5003a0063e829a1d34328b54dde9bb945aa6674cccaf955fdabfa516a70ed0031c394dc69b89202ab7356e4a2d570ba6665c2aa6fd37129bd3d869998f60a36746cca2d5123a6e2448aa5ad33329693eae8018faaa5ff4dc497f50d5a8b64dc486a55fbabf6516a709d0031c253906a2d93711c8148fe9b8923ea4d7400c93556a5a666400cb52546ba8d6516a827d371209d477e8ef945a9e4f4dc491f56d7a0065b5a920d371209d53ae80194eaac7b4cccb1e5679a00659e2b70d0032dc15a1e8019686a0b3400c82c561fa666587a7ffcfff28b552bea57945aa91b5234a2d5273a6e249ca9e7d3cf28b555feabf945aa8e34dc4a3852b7a56e516aa0bd41728b552b6a56945aa44b4894a2d5363a0064d8aa44d48928b54af695e945aa4ef400c93b5057a666415a93cd00324f15b1680196c4a1e3400c878529da0064a72899d13328b546069b89180a6eb079ca2d543982ce516a7a5c16328b5518e074945aabf30384a2d5129841e516a83ac1d328b55ab60f2945aab9f0834a2d567f83ea516aa5dc20b28b53f1e104945a9cb307bca2d52fda6e24bf297cd37125f14bde9b892f6a4330594a2d565fa006328465c8c9d196a3344818935726b62d648e692172dd64e7cb389693253a33547e0965e9c974dc4a2d9537126a48fca0d8e4b20b6477ca4b892c9c971a5c49755cda666400c66e91a1199e5afc651967119a6598c9338fc92b9a5994725943d220a51a470953ff9de647a2a62d45b02ca52c4a6253bda732410486896fea35f3f6492556378856252a86bc4291295437621d894a9e7f10f44a54fd9886a252a8d2c2df12953d9616c894aa4d30e844a55423889e252aa47c3a912953fd621b894aad8f0e744a554b1875a252a848c44b129555d6228894aa09326344a5526585ba252a817c3a312955786b1895e0a46348c449a4eefa8363bba831d41b20c54f1e90493c6a6fb4df4817516fa2de24ca98ed31d12895b96b4196e4a39f473c4a55179aa3245e2837d70320dd45968b2892ea6d30c6c9b453979e9a4e5a7d3c4e71f4d58eea8c963aac571a4c49a53f3ae064fcab26d0ad2c9949be758926ea4c7498c999962aa503400c9409264a1ef400c87b9264a17b400c85e9264a6af400c9ab9264a08341048245399a732412293ed00324f95bae80196eaad67400cb595685a0065a12880c9292a85568685695a0ad07077ca2d50ffa00643fcb4191012c66461cb3c918c9ef724dc7bd8f9aa12f425caba8932a12f4dc4a2d90ad2e06425c97c89332836452484893fb2b7252c488f92332c2242e449a92212d8e24b284bd45b2e0642b484b893503a624cc49c886327f656e47fa948f2c2242e4484894b2656508c1d5894124d23d4477d8f650fc246947ec4f519eae3d449a850978d2624baabad45b27f642b4b81957503be1244a708935212e24e479f8f4121b955d69fd8863215a5c0c88b911f2aea48cca8d8935125a435cb1b91aea1af4dc449a92f90fea24744a590d7084e5b1e046932b2a065b1ab1bd3712e06445c919892d25f242e491093f5011a24bc3fb95031fb2105434b932a9e7724844a64f3f9e7e3cec84e9637126d3ce64a08f391ebe4ef43a092d0acb359645fd56018d2624bab2cc1a917f14d4e8019352adcb0454b724ea991064b5a9b7d16b1e614cce9998dd8a4ff400c66e8fc9273241248298b7f22062fb48768b4916c22decb408be9254249fcb41967123423354b318ca31fc62fc48189283250249949ac8fab2dfe59969e89664ae273c44b89536988624742af0c94319b657827e4d53717c144068018fe317e243bc8808fc92cba2dfc8818bed21da43fcb41967120624d5c932935926d241245a48b6116f65a045f492a1230e59e48d08ca32d265a5caf7929d284e4dbab1bc9390d9258daabed3672af93916349892e9c4b252c21b8fe0a0074dc462d545ba6e224ea882d09d2dfe24baa09d605261d5bc61d283d308393e869cc9049296e3e845a48ed12de15a36b468d64a6874f2cadc5377a7ce56e280ed01d26ee4d0aa52c8b32c2149ee81893572cba59bc5f890ef220249ec9ac94db193a5a4c65a903d19a236bc6d693b520ce57d443994a51f82504c882527da4fa3f228e6d0532cde2fc4877928317f62fb48e691031692516a8fdc641235d515e322864325dd41ae4a193db060e41aa7cbc6050bf625428dbc9332e064fec43192c72a261a7c8db53338d2e24ba72ece5d26655c4ea8c9712a4db546c7bb55e7ab464552b16cf9d257f4f2c44686e1257d59ceb39962d05c2506c32f893b03de492497f836306a624bc9d486632bce197434b90b9086e))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc9948fb7a7fe24da80cc9330c3e512aa5cc9330cc62174a9450fb92662514799957b283243ec7f2907b27f624b44a194b920325b349dc8fb725661a4ca108fe104365a2cab68295216a3a04212932d2a0a3b04ab45421a8422514abd90fb20325b3472286930c7618dc313861d0c3e3ccc9dc907b125a4daca8c89410f2e13ac960868f214e24dc84e91df22b24bb4b60869f0d323ce47ce92e72b223b943709615295556b68b095ad1f353ce684e89410f2e3ccc79c92e6a2b343ec4a293fb1286406472286270c6e1a3c49b909d0f2e187c8ac8f68a0335a0c95954b9a9725a0cb1554b9aaf643ec7f293fb128a3ccc4a196cd27723edca10866320f624b4722861f0c4e18eca5c962b0d2640649088f9b22c238c48395211a84239144a2957b21f65b34799921125da1a7c34c96c10cc618ec30f86272972429c9b59629248e422c7ec8f3f129a4ca48e58936a4235084722861f0c4e52e487d863b2af63f949fd89451e66250cb6693b91f6e198c83d892d1fda26d4ae18935203238c47cd8fb51e22427434789369f6f2514a0c96cd1e663edc90893da9c6324b40b78e31126e465ca4d89411f0e4b5280cd369234a3b744a050fb928a39a4a8c8f3321f64e0490894172af640644a196cd1fe6198c76688811d5140664a28e69282e3914313861d0c3e55eca8c8f3321f63c449c092112ac240649638fa7221a1a6489293e112823f848458fd5126e38948f153e1a5824f849f6894d1c4a4c7c49b4ff3928a39a4a0b89b5126a3914313861f23fe24b4abd90fd021a3fb4b7295191e6643ec9c092111e225064b6692f10d321a7c7f9894109d64b048fd8f512b2547eea0c957b128a39a44da893523fe24b47f696e5282e43f40868e451e665464b6692f10d321a7c7f989410c4e187430f90fb1e223ed49c0921123f63da27f9cfe12d160a54845842521c23fcc9944f69a84226d4abd9417126a2514a0c96cd23fe24b47f696e521fa0434ae395c32ac24e0479984eb2582526c49b816f239e3da47cf845f129a3ceca0751fba8361984a59894109d645fc96092d1261e42349cb842121c247ec4a654b3ad1652ca734cf332d9a5622a10d4212d064acaa10d57b2b82508473489451266546473396cd1e3e24b434994c6a8432514b6694212d064acaa10d62b283255ec4a28f33244624cca8c8e5f2b123f949ed8f1f125a250ca10868b298e52c474053db92864f6c8358461211a38eaa10c9332a323c7c496810f283255eca1094bf0d26463aa5fc93702de5a0c49b816d297e56cc7cd94b11d0155ee959869720b55c26b3c9708ab5756ac9785421a91e5082722c6932a323914abd9419126a416cb2d92f7213e3884a6f90c72a364df499e968f25e6235483d962926d624b4087810d022a258c83992cd26624ba4b608e1723e250ac42e9571128a4b5c9088e671d02502c8e49119214d55c683d892d1fca250c82d8e1125920a6494392e320d655c476b96c71f3d4b5e42e957f259a41ec4968fe520b650644a2921126324b5c8468f2f20d6540485391c9265610948ad90e11f3625340b78e73126d44664a2909f0d92446449b8f3f1fc2492c4a08e350e823e5c88550c7926a416c86394df1cf2482472e90e52cb64bdc84f95191c8a55ec71389371ce62534230940b22c224b4a0888ef2ddd502e4a68e811fb246bc73e84072815389e73c848b2cb64bdc84f893520b643f49d3951921ca463c7138e452af650640b68f131286473c73d932b1cee3e6cad98f9f21c64f347e292f29cf7250c81784151f3e56cc76b8f9b1cf64b72789c48b20b63ed47898e811e7e2514a17892d239e583ca414e79926a416c872918f1c4e596c97b90c721fa537c7228e21213e5464abd9419092651e473c8e11274e40149dc958925da25144a1962926d65b049088f691f6a3a047e591c9218a22cca4c9201124239cc98c89371222243c3eb816d1e7e25447f0924b128238d495f84dd221648648e7960f25ce51cc7cf8ee70c363ef498950c5929a43148d754df926a416ca6f950b263e24daa6fc93520b65464abd951b25e641ec49691df0d1e24dab2dc9351c8a573cb2d94df0d1e24dab2dd2252a3255eca0c965b1e662514b12951b267a4bcc46a8e38ac4b489449a905b21ca463c8638e2726464804904894d09263bccac58e79235e3e6ab2dce45244a24d482d951928324df487e90e5231e431c7139323274e48049048943129a3da47ec91af1d0239f42039306a6fb24d482d95191c8a55eca8d959926fa2354a088e5d2cb624b2722d57b25fa5c3491289332a32391449a905b2c4a546ca36937d2d42504449b892d1cb2258c4a6907311664b3472e546d926a5464a0c81bb037e41cc249896328f2504449656a1aa365464abd937d282224b44b1933d2d4251b2b12ce45126a416c499951925fa48948c790c703765894991527f9ace51fa9bed37d11de194aabdd57b1265397672e9322aaf755ec959547f98424e64829947f17e243bcb758b4916c247acb3c927eaaf755ec34b905aaaf75464a0d92fd2e1a4894abd92b32c4a448c72595372646431c966907312c624b483d941111de544a891c94527ce4acca0d970d2a3250444969123129a47ee4a2892123f641ba891d2fd244a448c9209323126e5a844b192c4ac4b4bf495e931f126d55eea8c941b25fa) (ReplayFast.packedGroup 6 0x45dca828f9f21c25adaa82c92d22c23e6ca9b9505235a44a4adb92e0a03724cc9d3894320365a2c8a889452a6e550c15194af283652a4496921916b22e2c7e490311ace36e46f4894d2072276c82b952d268651e4a6a8f4720764bd4ae79129156224dc5fd8e8720824f4ca2a9053239a4a9c85e957d1702440c5f690ed24fa4d647698dad084a40f41e6916b1f3e5af40b695051d363a74924914b28f6535a924d6b32a9659e4b324ed38802465495c8ed29d675a2c8a48f272172550c4a282a3295e3f24b818de9083a107c7598ec92492253481c89db20ae54b486094d5215a4f2c7a3894319ba2ac48208933171640ec959893717f658dca9b915127a648fc79f916b28923e7c49c8c2128aa05b4a3d92a72afa47acb3c928f16b2495c8c58145008a24b48dac61524654a3e5fd89451f9241049f8966f17e243bcb758b7f22062fb487696852ce2468466a966320624d5c9ac92671946515495396bd126e518cafc8d671b724e7490b939f253a5a5cb36903d19a236bcb5f83ef25264ccc6b68cc7198a511ca60928f04ce3e6caaf8129003a35ac8da90db1fa252ecb449505206a49e2924d68b22a23fd47418936a0375c0c860901b2b714bc6b8188cb0d3e4bc2793c6971e4e5a2c9954f279e4e492449a4f279266452434b91c1128a4f9c7998f2712723f843478937213a38944a6892111665844b6e94569fc31a5c7f08e250d1e24da7f0c6972382251479991492e064f9ca08892d1fc2422c82491a522ae3c9c49c93a9129a2484459906f22f65844aa1934b263a3c6c7f293fb2142190433f87db128651ac8a0956d084a540410d8ec1214e4cb48d98e931da73b4caf25437a86e3592793c6971e4e5c0c8e089451e664f9ca0889329e4f1a4c49691df0d1e24da82dd09f1e664b828a4c693229224e434b893520b63c9c49994e10d1e24daa70d703126a53840b5937111de3bba793c935229224e4793868f126d585e49b909d02d63e74a209616a2931a5c8a453398cc648cab41d1eb2cf145268a496830d2624d271cce392671452634991492e0624d4708970d2836427c97b93cf1e6643ecabd9419126648cc7228eef1c9624b431392cd210a124c90490df2ba640cc2f1907f24424c349e05085ae063844b86941b229248cc4968933126a43ecabd8303210a40cc9c89220a2934524708909f25ee5064abd90fb12860c4c24981bf2e1a39549e78f332b46505c14c92ad200e487c971906b12663bcc71e8ed71c8a4f1c31f916c9c23384449951af9eca46ba708ce1128f255eca9b89352d0642b44a188ef282e43ec3478937275a5464a27942b053245b64a189352d0650648b6906b2c0a451c49685e12371451e8a38934a89f55ec7089537126a5a0ca3c941921f61a3c49b93ad215a250ca0b944f125a0a648359147a28e56b2a8cd5192b36570c8b38ecd29125ad2708ce112c0224d2708d57b2d0643eca9b9519282224b4a0c8e110926490c740932b25f649949ff8fed21fa5b9408695252aaa24daa92d68321ba5494ad653ffaaf643ec921932b24ca4ea474093ff129a5064a9b9519282224b4a0b93a712865a0cb5d8e8320d656b449b5243a1f64ffc4a696831c2255eca9b94192a32504449694172486562499393a7244e250c4a095d10d1e24dc9d692872d7641acad65243a83255ecb41849321f654dc7f690fd2b86490cb72810d2d8e3b1ca9b9683275a4da4ad656c788ce5b1c7cf5369ad0649949b4924b1286067c88f96b5a8365ad2708d57b2d0654dca8c9411125a4214181830f1c2243e47888fb52b5a3b1a9ffd0fb2af64ffc3478936a82f505cabd95772b823f94af994792b12427c93955f3aaee57cc84f9272abe755eca0c97032aee57047f289331c8a57cc249920921f657b44a09169272a4e9cae8922b12865314275941d1f6e3d52abbc9331fca505c722951921f655eca0c95771fda26d4ad191ff21fa488449a892d021a52e4b7292c9222e42b49785117a83255ec87d8fe5282e3914abb8fed244247fc49689b5126a43f408694b92dca4b24ae195612a321a849158fb510c63b34a2e91172d6a396c75e836323a5396ea0c8e5b092646741b1924b033e3b1a72dd5f9126a0c0c187835f06b656b4210924b21c2396c80e52c9aa32250c18992c9053246748ca945d1dae41dc80c55779fca505c722951921f655eca0c95772be6563470b86a10d3e58ac72195892b6e124c9d388ef2796238c4a1922b1f6a52cc2f09221125a4584ac58e9f129a49348959194a96754647f2941929725174a9496b5296657f44a084eb22c9390e87d8fe5282e3914ac6957b213e445c97b8e430c7a406498694ad214d390e7f29417213e445cb8690fb1c8a58ac31395191c8655eca2e92330bc6488483f892d261a4f041819391a2c24eb43478936a7833914b15808d010a432484f96c121f655eca0c849327824ea48e08f65128245842758edf1d3e4d449c892d0ab1b505ca8c8e452be655eca0c91692642427cb86947911ae4bdc24992b311de06fca9b958d1ddd505eb4186931269390e72194171cd1390e79990fb2af6506449995191cd23fb44da91ff21fa570c9108935125a390cb7294b92a3a3e44b6692f0aa3b506c88b836906c254727c8d57b1266391434f86991cd23fb491090fb2a5240647c88f8da61a429a7c8cf911f1a)) (q (ReplayFast.packedGroup 6 0x4f7c9048353261549a649b894d23d256ec7fa835324d25bf485b53a5a13a4e9449b4f37a7523cdc4a6892f293e1a3c49b4f37925e4524b818933291e427c793894120ea24e4ae89495125a1e3c79b89430f2e25143ca93a9297644a445994b12bee0a648a890b92c6e435c0bf90b32baa56e4b55909b083a51e4741917d2e263b0476492f5126e46c47d78fe51f3e462c7cd81451d32184430a92db267a0084b57548fa91e062c8f093a92bed4786497893320ea24e4a47818b23c2253491192192962507442e95e390c6578aa0ec615283942c67a29342a83b41d449c8933291e47844a6892f2292507490c959711665c0c8588629031652c474092ff1e66488c0be9233125a458430894b125f624e490c95972e06447c8198943228a0a64a7283011fee571490f909b079a4b2c8c59271220f007c0a2541d925e24cc83a8939291e062c8f0894d24463fb4793894109d6507449b93ad22924e9c4a186150c321844973817d2e064864a58910725fe4bec85981a5294a48cc99e8145125a18a400f916129ca594493852239e4e25048a489451dba4f9c79992231242529490c94b12c7d47860c5892f23c21a3c49b548fa91e54dc980921929624bfc97d819f2aaa24daa47d48f275241d449c8933125e3c9c4a084eb22925c0c85c90d702fe55d484895432afe3abc4a695d5291a38544598945128654b490c829921361074764924526ca4514acd92e69d5f4c7c90c89371cb24bfa758c68f201d523e499892f229257dc85c948f2bbf55fcaa1548f925e452485c948f129a4c7ca4f8936a91f41d449c948d11662514a26952ca16f25347fa90b71f3e435ca47562d9e2245f4b16548fa91e479275dd00320793fde48f8ff6a41724e470b8673241546be9f38945129a46bca9b94791e4e2504275868f126e47a47fa95bb1cb24ea4932836306a642dc838933f1d76577c7588eaf1d564b7474f93bf1eee3e6aaefc94d126e39649f389452a6e4f2c9f18f9f2bbe05b4973900f1fda49bc980500da2924f9c4a295d5129a403442e93cb2e0658dc86b868f126e3fd49f195df267244229f1c94d126e39648a9816f232242dc9f1933ea21324b48a490c127ce251442e900d2baa58dc86b9101129a3c9c4a0868f126e39647fa84eb28c64f2ca3c894322120d4c1ab919122a23ebc0b7917d1f3a403c8a992e71c1e3afc715959b25163e7c93091fca51724b48c989371cb2250442284eb0cc654dc7d8810d2516430c0939075214e553449c85e300ba45bc99286fd28254426496914910ba4034aea93e7128a58dc86b9101129a3c9c4a0868f126e39647fa84eb28c654dca3c8943216e41c499f93e322124ea47b2836325ce3fb4b3d8e6f02de02448078ec31f3e04349458e2320ea47148109373009959ee7cd8e9f08064652884d1492baa253480689371fea396499f840922a144064a68f271282430434789371cb23fd427593e7128a4f2cb7e91012212577c97393a922fa59ec7d792691e2d44264a689371cb2454c88493e8a2035c0cacd9364a953459449c4f278d1e452479390b9295244044a28937201a57544a68ff523825a2c8a854a98d2e52a2b41d6832d2552a68a48f272172550cb8194a91cea42448e09157128a3ccc9f38921129a24cc959937721ae4824a849327209a41d49ba86a322ea5a8a826d1492e0652a48e0894527ce54248268fe512663ccc79390b9264e5a2c73a90912566435c8aa894317165044496821b052a33749bb92092a8655fc490894d24aa455ca2a8ab11aca24e461094fd28f61a7c3498be11fae404c0c5808522c2534ca238e4d21c24c1c74c8e9125b539367f1934f17e243dc9cc94672c664fc45a491bf16fe5af48818b6317da2dec9418e972d025bac5f4935926a64a84726947117f1404e7f28f27217245249bb92091e665c0c9f394112a8624844a69013263e24dc72c91fd1c9e39248074fd7aa360434acc8fd6aa133c9c85c968b295239d484891c112664acc86b915512862e2c14a89451e664524b8193e7282224b49bb92092a8655fc490894d22ae51549cc9255156235947f689b5270255845f096312a1224e4610947b2d563d1c95392f1275e043c0868b5929ae3f5c8fe91871e9650e4b3f96791c394ebe79390b922924ddc9048f332e064f9ca0895431242253492a8ab1275e4c7c5ac893724d63964b1991fca5e35c0c9785509929a41d49ba950923f945564a28f3322924ddc90495432afe4acc490894d274e4554ab0901b127241d49ba946f2d4552a6499968b22923c9c85c95432952251415194af1d6626d449a915121ae58dc9c095612c6247fc4968be12e0637a4a7b894d2072276c70a90572a5a250c66e947921825354acd916725ea3d1ca898ab115822e2c7439041254e1a3c49b8bfb27a655f4a9883cd22d63e7c0b6810d2ab24d745b8936520ea44a45ac8c2123d6426cb3c928eaa630a8ca98842522523b4aa7bd68b22a23fd43478936a037550cb8190ad27f654b4978d2f12a2552a679390b922925a2c8a89543124225347fa868f126d3ace8a48f272172550c7598921129a5a2c8a88ff5263e24da759d68b22923c9c85c9543295e4544759909f29aa54b44ed894d1fea1a3c49b4eb39e4e42e475989332566435cb1b968b2292550c4a282a3295e506ca549703274e250c80d94f72bb2) (q (ReplayFast.packedGroup 6 0x58c4b6756d79e463c9c656907512722e2c49991492e0637a49d28b59241222cc95e894d2c7a3fd4b0791fd28ce5b5c4a28d6527ce3c7cb199283984224e4a3d8fe3269e536c9cc905316fe440c5f990f716922d845bd968117de4a0cb759359237e5af49ce921717d64a14b42967124ce2ac48d4931f17c22fec8f5939f2cf24a748d08ca32cda5a5c66a8cd127a2419cadf9274adaf41d449c914911664af4904894d1fea583c8fe8fb120f241c47918de92c7a22dc7938cad128224cca3d94db18422e2cb8193a516b23f24875832b220a5b5c8519181080e4adca7f969b21725574aa18ab11ace55fc93590032c423c52b6bd149257a482483a8939116625347fa9071065644148758fc9116e3c9c4a0960f23fa3ec49608de923ce415c791963d29b64e64499947b18422e2c9d28b5906a60d64558868f23d2359c5fd90b92c6e49acb6b8f150bce217ca614f239e4e250483a89391dba1a3c49b8f23241222cc95e894d1fea41c483c8409081a45441a991809e4741d4793868f126e25048a48edd1266217449c8f231fee56e4815894d217239647fa95bb0832102480491809e473c8c7b790751e4e1a3c49b909d12662504b3b88452292217427589392e064f2cb2490b902fe550caea8887129a4b4472c95df1cca544c2f1907f1dbe1bf48449712ac933c9c4a091491dba42b44a1829920ea1a3c49b909d27963d1c79189332c92359c5fd970310ba198c919892d0d2613ac656893928f6536c6108b8b1bd2473c9d694cf24ca2ac4a24945b251a571484f9036a51b4e64953957d16f6473c4a193a516b23f248e68fe3269e414c5bf910317e643dc2088403079a0f4cadd8dad1f3e45ac81c9633251a5af4a759056a06f45248568cdd20ea30845c58933127251ec9d28b5929b64e648298b7f22063c9c4a08edd1f922fb43478bfb21da5a1449b909d27963d1c95394d7230e59e48d08943288e333cb5f91cd2dd659c466a9663194655f45bd91cf053251e46b3970310ba198c919892d195a3f8c9a78bf321ee37a4ae29195235e097481b91431f3e45acb1996c521e249dc94696bd196a4a5c9d193a129d6560c8308fef24c635ac7e65143a05e55aaa2dd0ad12864f2ca3c909d2e0624cc42e8663246624b48b08f9b2a2a3ebc0b78f9d2602546c08a8e651f3e3f948a2959b079a516c8a154cf9e4e25048a48edd275a42b44a18299279651e4496884509d6533c97a905b269247a492591af0822422caea891f25724e5c8b0923d10fe469c96f95029e4724cc8a4964920ea3c9c3478937213a5c0c42e8663246624b44a08edd12724ea43c795d122fa3c447d7964d12860a648159479299e4bd482d94011e4645a49d68411250e584a815c85d20553dbe83a8f270d1e24dc8a49703126621743319233125a24e494a8941108a1a4c2758f6f1ee6189c45b916f2a1a4f94b24951b2c7250d499792252c764ea498a902b9fee56e44a690b923d14c569d48f2712823b744a1829928f24514a6792f528023c8ca20930108224ae48b0563ba0ea24e48a488b72e0624cc3138f27128213ac349884510ba198c9198f73252a3dbc8b793e52c724cbc912868f126e50d44a1950d2a3658a484e892d1dba577c85c9397275a4c0491e9161110e21fc3a1963b262a4f2c130902b2716409aaefc937213a4524aea95b926862534acd91451fea41a2b1cd149116e217479389412e0650acae896392b72221c9cb923ca74b24cc9d2892f2bbe4864b8655dfa74a577c497914921824454adc90b90cfe463c9f894b1274a24bc793894109d64becad395e8a22b4e9488a921925f94fc69d2921925f9430690c90c0a80342e480650c1925e45249f389451f922ac486093bd1e4e2504347893728024fc49b28b8b2cde2fc48188bfb21de4a049e58f4728562b04953957d1702440c5f690ed24fa4d64a9b8d6727f633744a1907b125a4e94aef8cad2e0637a497c92fd248248fc91291152912253481c89391842437c8f5932f231e405482b9685269a59e431f86292c6e435c80694491b723d84a58943f2316441c9a05365a74a24bc90c970d26ca4524b81957f2a8642e44739336a6cb5c0c9b25115925e4af43478936abbf24bc8a49703021e04fc499892d2e1a41eca08936511ce577a9d2c92f1e4e250449993a52a3606240878111027e04240a092fb125a41ec8ff8e65222a4fcc4a189452bba426ca7d841ca74b4e94a588f37291e52ec894909f20ea24e4499892f22921a3c49b91012bc62514a97933d294a250c4a6909b23ca3fd486b93deaa5f25149f390a12afe54baaf1d1012962523c89489332bc644044978f271282523c84f868f126e52c479b94bb225241d449c893309d64524b81933d128657dc14c909b2de242e4b1b817f083a3b248c5900f1fea253445995b9268646ac973959b26c957dea9b94b12e0657dc8e78363083e107476496f124e246d4496533d92665c0c9fd9364a4e324ccb818f9f231605b4a8a8145003e184430a92712ab24cf2880c92f1e4e2504a47909f0d1e24dca588f37297641d449c893309d64524b81885d26723b744229537220249a497d95bb1166575448f8ff721163d4c9cb93cb261e48f4796887f23da469c3658f5726ca3c44a025101925e3c9c4a091491dba217449b909f217258dc86b95d522022534adc8ff5293e) (ReplayFast.packedGroup 6 0x4d0cabf8d67215a3d1c4a18cdd254e0a649b394d71d2e461cb5996792ce246846518cd52cc61a3c5fd900f22a65c148a891452c623d848b59696a28b42b466e94791ace3c9c4a084eb12665c0c7d7938125ce427c8a2905b2146487c80390332c3a4994b7985e32d21454683a8f2712824274b01893322925b5cadc868f17f642b466e8c211272536c9cc8b8b274a2d647e491cd2dd651ec55893431e8e4a9c9b3905316fe440c5f68e9729ae5accb3891872cf2468466a96631946250c9bb8d672a8655fcb078de921d240e482b8fe3269e2fcc87b93591e4636e465693a922fa492c8a88faf2c6e3afca1e94c3a31a5a96a339697a54e5af49ce92171fc64d3c9cc905316fe440c5f990f7239a5bac9ac939f253a5a5cb36903d19a253c4b5285e71086530a874cab120ea30845c58933127251ec7f1934f274a2d64a6d939920a62dfc8818bf321ee3f248e696eb26b22fb4b6b909d1e4636e4793894109d64524b818de921d239647fa90eb2c1e59cc8f494f5217258dc0bf93772b724d0c6b39479215a51347a3894319ba427c89494632bf24a9c14c91770d1e4d9ca6b8e9725ea2feca20900f22a6461cb5991911ef6383c75696792ce245947178b412342328c933949519a6333cae694692cc65afc8789332ace73fd4b0790eb1cb243a4558907518422e2c499893928f63f8c9a793a516b2536c9cc905316fe440c5f990f71f924734b75935917da580cb6b909d1e4636e4793894109d632b48a497031bd24ea4b3993e3217205fcaae95432b724d0c6b3957f121a42b47a38cdd254e4d9ca6b8e97230e5accb3c96712342499c66a96632aa2178ca6c8f092d7a42ec64e939d24c632d490b92a319a2522c7e0929d273e55545fd5551ae0640cc34791452b3641a29f1c9332ce649947fa960f1cb23c9c4a084eb2e064e948e795bb23924f8caa884af06760cdc8c88353069a0d440b7918121aa50e4207938f2936429c88f90c3201e454c4a18f9f1c1e51cc4a7885f04c65174971538faa6e546c2f0938f26015546add91c9126659cc7b28ff52c1e3964a9b8f27128213ac9d290e107d6101c1ff840502da4604aa890c328c657e41ad868f2a3617848079153260224b47078fed277e4e9c90d8942a7c741d449c96031fea583c7b291cf2b764f8c6b389332ce643ac8748ab118422e2ca3d8fe3269e4e945ac94db2732414c5bf910317e643dc7e491cd2dd64d645f68f231b723c9c4a08cad229237a49848e9f1d2a11b46628f9f22d62d245b08b7b2d022fa49428e532d0a461cb38967924ce334c8d08ca3199e419ca4b9633237e5af49ce92170d1e2fec9cf929d2d2e59b4af88ccb24c641949519333291633747e08ed127c9430ea4d90a72186403aa4bc4eb12665c0c2f091ff2bba48cca4b943aa61341d449c96031fea583c7b291cf2b764f8c6b391c9126659cc9328e5921d23c8ca3d94db18424524b8193a51f3605bc98485e120f6412c8538f952ac54c269cc8b8b274a2d647e491cd2dd64414953936720a62dfc8818bed1d2e535cb599671230e59e48d08cd519463d949328f9b02de24ccb3990eb2a6e36e46f4892d28d245849358e1f2a2a4c04af8929d1f3e546c931966d1dae447c9518cd1198a337498453e39cb254dc49991492e064f9c799835506ca0d741b389211e3e52948c091b7125a42842039195095e3b5c74f8f9f22c25452b01d6d7213a3c8c4999075127251eca6d8c21229237a49d28b59129a58f472c8ff52c1e580c55893e327524994b39955f217256ec78a8d67286e0d54aeb91809e2b47246108b8b126624e4a3d8fe3269e2d64a6d939920a62dfc8818bf321ee3f248e696eb26b22fb48a48de923ce415c4a68e5921d258f484e8db91e4e250427597031e2a2a6454d91d72cfa5bfc7a3854917f658b419593cb21da536499f90712d0a2d242038e9f16c2554466291eb2822476cb3c95cc9e2b2e2c499947b1fc64d3c5ac94db2732414c5bf910317e643dc7e491cd2dd64d645f6894d21d64a9c935936729ae3a5c78a91872d66178483d96792ce23df493394e8aabf25348758fc9171624ccb81954326ee4d0cabf8d671e8e48cc78a926aa7c7452449996d7129a3fd4b018ab120ea30845c5893928f63f8c9a793a516b2536c9cc905316fe440c5f990f71f924734b75935917da43acb078e591e4637a4b1e909d23d253d485c963702fe4ddcadc93431ace42b4a268f4712863374a3195f9254e0a64347936729ae3a5c8bb93e3201e4d4caaf8e2e9d37513485c95b8ac0725347fa960f229237a48f390571cb23c8cb1e96d71e4e2e2c49990752e064e945ac894527ce4ddc78f90b90cfe24b48e791e925f6580c97f8407256e4cfc74d8e7d22c254547cf8ed7198a4ee68828c21127251ec7f1934f16b2536c9cc905316fe440c5f990f72cc24734b75935917da251479993e727725c0c78f89410f2e3594558931f254e51a49b394d71d2e534c7cd93531f665a7c66e560392722514799914927ce4ee4b818f1f1e4e25043cb8d651bd2479c82b894d1cb258f4894931f2c6651a48698f9f23fa580c73e8ecb1f3646747d98e0ca63f308449c94db273259848e696eb28f6414c5bf910317da42747998941263e2fec87696852ce23f8c9a78bf321ee4d649f393b9195a46fc941957d223a47ac446962d2cf2)))) (q (q (ReplayFast.packedGroup 6 0x440c5f690ed2d0a59c48d08cd5254e5af49ce9217273e4a74b368cd120ce328c995902f1fc64d3c5f990f726b254dc6b392e126420c347d5903ca87b5b5c4999149287a4ddca5d90e91d36492a874d14912665b5ca1e93771f8e4894793894120ea24e4b8193a921d2250c8d182992392210c41e92fb216642a485c932f2a2650acadc50e9a4ca4ea48a48de912665b5c874903920ae50f49bb95fb244a583ca9b8fc92c0642747918db91e4e25042758cad20ea24e4a3d94db18422e2cb8193a516b242b443193fb2b72544c30f862725824d4471c892d1f1640f47a29003111a3bec7a095549e8b354c6aa94490fd24e548648f449f1724cc49c970310c64feca89861d217242b46d794f128063e2c446810d27ca3becae5866122fd468e93290e9287a4ddcafd8fc7244a583c8a48de92072415c558907518422e2c499893928f63f8c9a793a516b2536c9cc905316fe440c5f990f71f924734b75935917da580cb6b909d1e4636e4793894109d632b4b81894319ba0a648d18f6527961a3c7a3944917f64a9c876957d2d0a47acb3c8f611e6245ac9c08e171e0e48d4b5e91790c4a4b9c9ce90c9211247ccb2f4f65ac0624cc8a496d7274a41d45c58f23156243a4b07943d26ee3f1cafd926512860a648d196111eca52ec9128de92072415ca9b8fc9213a36e47938cad127251eca6d8c2116b256e485c91cf25f638e44969321207a44141e6916b1f3e51fcb19951517f64584b2a93d124d5441649692651eca54dc7e493a516b257148828f9b22c251a4a8a926b29c60d346a953219b5a500c1ff95152b8a458271cc933229256e47e4909d128213ac656893917165c0c2f0907b23fe48cca088e392642198432e90891c2e3d14a248f9d2aaa45fc81e930f1efe53c28d1d225229237a481c90571f9242746dc8f27128213ac656893928f6536cb818b59214255fc42f94ad0842550ca6c94f10d1e4fe4473903d17f6468c899947f1eb2178483d91ff214e510c31c8f4d26464c3c2638f211f1e512aafdcfc7244a583ca9b96032dae3c8c793894109d641d449c893322925c0c6b393e71e661e5cafd89211e3e529485c91b7236624b49cb90a124964c3cb46835d1f1e54e4a71543dac1e45246f490e92072415c7e496032dae3c8c6dc8f2720ea24e44999703274a05fc0b7816d239e4eb492592fb28063e7c9d49265239240f47de8f9b287a3b6479e8d672d1a4f9c799835d12423c7ca5291b7125a42847f489429e7b2ac4610893929b64e645c58b59239a5bac84e8941195a24cc8a48f3d2aaa4d0c5c5893328f63f8c9a78b5929b64e648298b7f22062fcc87b91cd2dd64d645f6894109d632b4b81888d1e9a53643479003247a2d245fd861f16c243b4b438cdd2c824eeaaaacab1184224e4a3d8fe3269e2d64a6d939920a62dfc8818bf321ee4734b75935917da42747a38f9d254e5554af793672afa535c5fd8e9723d65accb844f3d984224e4a3d8fe3269e2d64a6d939920a62dfc8818bf321ee4d645f68f3d2702482c70b8f4717f6593495390ed19ba535c9a95377ac1e45246f490e92072415c558907518422e2c499893928f63f8c9a793a516b2536c9cc905316fe440c5f990f71f924734b75935917da54dcb0196d7213a3c8c6dc8f27128213ac9bb90b9239e4eb492592fb275249948e48eb10d1e2fec8a990ed28e64ff479e8faf2702385c2a48f4728923e6cb2692e7254e250c66e909f29ae511c97f9353290d51ce8a48d67286e4f9c79994a52146217ca3990a72a3639aca2b53fd98422e2c499893928f63f8c9a78b5929b64e648298b7f22062fcc87b8fc9239a5bac9ac8bed1e4e250427593a91d621a3c5fd90ed2d0a59c49339153229237a481c905715624274656970327fa2d045a48b6123d659e48d08e3f19aa337443193fb2b424d44a89861d27da559eab0888d272a593485490c92acd4fb6499970310c64feca89861d0c4a3c9c4a084eb26a232b47ce9705294e4fb437e86f71eae40f485493e51b5e36b47bf86612146241495a8e29213e3ea29fecfc9213a24e4a6d9399229237a4a3993fd111a58b4b0f8f47289257bc9538ca12afa32e4b414e3fa75245246f4903920ae3c9c6108939126638fc4a1886327dd38fe79389411d622ac47e4909d195a24cc49c947b29b630845c5970316b23cc471f93cb111a218ca6c94f128e61a3c81e8bfb28fe1784a0890a7213e428a9f7d1491bd240e482b8ab1171624cca3d8fe3269e2d64a6d939920a62dfc8818bf321ee3f248e696eb26b242744a084eb195a5c0c4a193fb26a2544c9f78f4728923e74af092a72aaa57bcb0f8bfb26de597a9f7c61d12864fecab0888d27de593485487492acd38fe9cc8b8b16b23f248e696eb2ce2468466a96631fc64d3c8298b7f22062fcc87b935924ce42e4558909d1e4e250465689332e063cc444694d929e22d2481e868f16c22fec71f8d5327a20d4c8828e13214648ca71fcbfb231a4d8c71f9447277e4c02798cab11fc64d3c5ac939920a62dfc8818bf321ee3f248e696eb26b23d1ca248f9d254e50fcaaa95ef28ce2fec798965ea6ef583c8a48de921d240e482b8ab120ea30845c58933127251ec7f1934f274a2d64a6d939920a62dfc8818bf321ee3f248e696eb26b22fb4b0196d7213a3c8c6dc8f27195a2504aa193772b72) (ReplayFast.packedGroup 6 0x4734b75905316fe440c5f690ed2d0a59c48d08cd52cc62d245b08b7b2d022fa4950902f213a3d1c7f1934f17e643dc9ac918d21fe58cca8a91611562511c8789277199e59b4afa502fa05e55aaa86cf272a1a2502a5dd1491bd250f47fa903920ae3f24b0196d7213a3c8c6dc8f27195a25044999075127251eca6d8b8b2e064e945ac95b9217252ec932942315623c7cad5907b27f624b44a1956b237e1834421883d23662d04a7890a9124240f4998932f1ace4dfca3f51bfa87a52eca1189331e3e56ac9fd894305323c8c8df841d2252496c83d91492dae56e4a9b9397125a4dacb1490751272580c8bc9265275242e479f909d1e4e250427593a5247a4c3ca7e8f2d1e66422489095c51dd23e6c8b0926d214d46fe49991492dae56e485c943d2976508c78f95ab20f624b49fd89432ad633749b5962920ea24e4b0191791bd23fd481c90571e7e43746108b8b28f64e945ac94db2732414c5bf91031f922fb4a9b8f231b723c9c65689412e0642841e6961122d63e7c6b38b492c6654548df8fed22c2535c74b96bd264e4f448c396b3273a4224b3c91f32cbe1a3c5fd4f1fa87a52eca119265275224cc8a496d72b7242e46f48ff52072415c84595372c0642747918db91e4e25042759075184224e4b8193a516b25b0470b8f1f125a5434ae9935112864e5c14c923d261e55ac9fc90a12a263e0430e866122fe58b476f53f9956245246f4903920ae3f2484e8db91e4e32b4499893928f6536c6108b8b16b2496c2128f812afe217ca6c94f127f21a3c81e91a717f61fcc93f4f819f9225042758cad126651eca6d8b8b22925c0cb0895131f024a546b386271e8a3db49da8ebaaba74524793894112665b5cadc90b92976543478f892d287a508c7fa908b2a6e580c7918db9171641d49d28b5927f6250c9cb95d32ad70f4cab5550da0ea24e44998843107a46ccabf860f0c26543278fd43d2976508c93293a912664524b6b95b921723fd484596031e463c9c4a0907512724e942f0907b1e3e210c41e91b32afe586a78fd1492e0624cca0890c9213e3c7c6b38f271282577483d8de92072415c84e8db912724d444a192f32836496cacb90b307a638e2979c93320f61784b8192f32066548c85386992afe180c7875351928224e4ad595d112664524adc84eb2e06218c9a895130c3a1a64ab38efb0dfa45fc33093e4a97724cc8a496d72b7242e4995902f239250f479f8ff5211654dcb01909d1e4636e4793894109d641d449c8b8b274a2d64a5d921d12860a6497f907b2c524dac49693972ba645e4a7e909f2112416c851947d1f5e05bc042917d260248f4987951b1e5a41f485354fd92825c0ca7e932722fa3c4491e930f1ebe1bfc7ab8f2d12a23ea63668fa8aba741ec55891491bd240e482b8fc9213a25042758cad127251eca6d96c12ba2385cae991f1247a4c3c34792e71e5a2fec7738f5f224258b491586cb29b253c47d9903d28fe359c49087f321554bfe49991492dae56e485c932b243a250c14c94bb156240bc8e48de9287a3fd481c9057211641d46108b8b127251ec7f1934f274a2d64a6d939920a62dfc8818bf321ee3f248e696eb26b22fb4a9b9603213a3c8c6dc8f27128213ac65697032b565b04ae88e1725fe5444a89957f10be5364a78868f169240f45fd8b6121da47acb4296792ce246849338cd51e9e427c799905b2146359c18692f30bc251fa7a7d1492b7232b44a0970328223d3c9ca9397294e48f49878d670ea61bfc7ab94511e52469a97fd075127256ac70b902f12664524b6b95b9217237a4a1e8ff52072415c84595371f923c8c6dc8f27128232b45c59703274a1a6497f94112b124e544968fed28a258c4a8a8d672aaa51d297fc9391c2e5b048e48f27128213ac6569149213e3ccc86492ff1ace42c420396311b5a555481e55abae0656aa90ed075127224ccb81886327f6544c90e86992bce593290ec9332292218cb6b96032e0648746b393fb2a2640bc8e495b91bd250f47fa903920ae54dc7e4909d1e4636e4793894109d632b483a893917164e9497093512ace3bec7a086fd2c6242a4aaa90291f1640f2ab3c61d27f6559aa5dcab112664524b6b95b921724cac81791c91bd250f47fa903920ae41d46108b8b127251ec7f1934f274a2d64a6d939920a62dfc8818bf321ee3f248e696eb26b22fb4b01909d1e4636e47938cad12825c0c91294bb034a069cb2c8b3f153243b45a492a72d0a2d84b5e967123d64e749339679242e4684651939f19aa4a74b368cd120ce3f1c43193fb243a359c97090971f66223471c8fab29e5425eb368cd120ce5c0c77d90971e8257bc6aa94a72dc54b86b81878f0f2a3bea7e3d4bb287a3cfc84e8f271282250c14c8fc70f2e45f49708faf28f93f1e4a1829919ba41d4610893929b64e645c593a516b23f248e696eb126651ec8298b7f22062fb4a1e965921da5a14b3881a5167e2d245b091eb2cf2468466a8ab1034e2a6495396bd273a485c9cf929d2cda33448338ca31fc64d3c5f990f726b2499c7e394bb244a4524b6b95b921724cac81791c91bd23fd481c90571e7e422cb018f231b723c9c4a084eb195a5c0c9908f1f1ace4b84b85830d1c714c8685c932b239254dc6569397247a4c8449087f31ffd4c86496894305324e649d28b591f924734b75905316fe)) (q (ReplayFast.packedGroup 6 0x55547d0534da2923c9c4a090a12c064f2c27589330d1e24dc84e90752e062374467934d125a48cca0d92fd2e1a48fcafe94a929294d3646788dd217254dc9e58f27128213ac3478937213a41d4b81934d23be24e478592252bfa459486f4f0b8d1e24dc8a493e7128a54dc85c91df18422fec7e48b8b274a2d6484e9479215a250c14c8ab1277a414c499893928f62dfc8818bed21da5a149e58f4729b64a9cabe91eb2cf240c48e690bd2dd64d6481793ad27a23c2c6dc91cf119e580c83a970325ee4bf4777816d1f3e0f347b091951fea47a48708ed706a612ba785d14927ce2514a3c90ad12860a6485c868f126e473c9d688cf11ba54dcb018933213a41d4b819339125a477c8178f0b25fa104c7778419232a05b49958f9f24ca0974ad64f0b927254dc9e58f27128213acb8195fd22ca3c2a850c9330d1e24dc83a91492e063c9c85091c325ee4bf484f8e21274e4bbc99394111fca515c8a195432a5a48244ed894d256e3fd4b1b907129fe39f471b835326f1450e496894320ea4bf4a0d8f2709d62e2c499868f126e5c0c9d290b90cfe3bbc8e7914323be4e5c0b6816f12723e7cae892951f7a5214960923d211a52949d6947d25c609748a354a5a172473c7cf89391e4e45246f489451dba52944a691e72c7a4adc7fa91e920ae11b48698e7d2771515e8a49703126641d48e192f7213e504449692ef26d64e9c66e8943264e4bf4a0d90a11e4e32b42758b8b0d1e2fec49b8de9274a2d6442e957f10aa217ca2b863f1b72550ca5b8b732172598433f88cd269a59747f191cf2286477c818939726462dfc5f8893918424d5c786910321de536cae88bed2dd64e64876935916925a145b08eeb23924b04add92fb1f6225146b28ff51f3e2534b0f948528c24d8a775d23d261e3cb477555bb956224e4a6d8f27195a2e2c499868f126e42745fd91491bd24e945ac91c925824cacadd8fb124ca50dc7cf947f2c3d470e499868f126e41d48a493a52d5a4af449c95b92172470ca5696111e665c344a2941b2a4e24b42f0907b1f1a548aa93c9451266217ca56867f21721a3c49b96ad12724af491290752e064e94b3594592a4e18f498696d4ac234524adc90b92e064bbca08863f28b224b28e1d1490d1e24dc95e89331cb225348e18db92b7219fc85c96ad1272428479384eb20ea5c0cb08894520c65c349d392ef264e50444a1939726d65744b60892d05324b9ca2c92050839418e8a4868f126e24ccb088d67128a42e48e78de91cb240e482b867f2cc25ab449c947b29b6253461092bd244a3c9c6568b8b213a2fec83a9703274a2d64a0d8eef20c64a54919816d033e06749c4960f24962cfc9608f9f24ca2ac4b0f8f8127f651fa850c9330d1e24dc83a91492e06428480a960f07a63fd44a1894d274e385484f970d25ee067c7775015a14224cc347893720ea4524b819015128a3ccc72f8943079a43740b6961125fa100477795432a5a2484904894d1fea41e2777d0b90cfe3bbab08d2bd1cb258444a65015a14224cc347893720ea4524b819537202a427cb8692f71c82103cadc90b923323bba80ad537214224cc347893720ea4524b8193a72822250c49683cd21ba05b40869015231e42e4aa1952d2412276c95e894d25fa3fd48c98401095d43767cf91cf21ba42e4aa1952d2412276c95e91fcac07239c46f9542a0eb41d43478936a0eb3c9c4a09075127224cc8a493a52c063c8c4a293e71e661e5ca468921294a543c85c906f263246cc32286410fb654048534f23ac0642747918db91e4e32b44a0907518422e2c499893928f63f8c9a793a516b2536c9cc905316fe440c5f990f7229237a47e491cd17da5bac9ac943d1fea40e482b94bb27ce4f2c8568d671e8e250c66e8ab10d1e4a9c5fd93672afa535c74b91eb2d6659e4b3891a119463354b318f3f217258dc86b9543289250fcabf96a49e7f41d4610893929b64e645c593a516b23f248e696eb126651ec84e914929764f2c7a3947927ce42b44a18ab1254e4d9c8298b7f22062fb474b94d72d6659c479389412c061a3c5fd957d23d659e48d08cd51fc64d3c5f990f726b2499c66e8d671bd250f47fa903920ae3cfc86e8f231b7213ac656950d28ce5b5cae88e1722ca48aca5396312bde3d7c81e965f261e36bc6d6939d0dce21c484056d7971641d4610893929b624cca3d8f27128232b47918db9287a437479f91491bd23fd481c9057297651e49e593e71ace42b44a18cdd213a580c14c868f17f63f249cc8f4715624a9cabe91eb2cf2519c8ff907b0bc24e945ac91cd2dd64d9c8298b7f22062fb474b94d72d6659c48d08cd51fc64d3c5f990f726b2499c65196d709d65c0c8bc9495243e4324844905b2c8e4bac932942328925b846638ef123e6594c93d8f712769519ea9b8fc9125a4f44b40d3a516b24e648298b7f22062fb48769685205e3f8c9a78bf321ee4734b7593592d02519c8c6521fa87a3cfca5d947922924f2c856894327a240bc14c8cdd213a3d1c9f38d671bd23fd481c905721ba41d46108b8b126624e4a3d8fe3269e4e945ac94db2732414c5bf910317e643dc7e491cd2dd64d645f695371e4636e4b819495213e487c558868f254e2fec9b3957d29ae3a5c8f596b32cf24634a8a9161005200ac9f553d1a7a251248b0926525bd5a069cc93a516b2) (q (ReplayFast.packedGroup 6 0x26d47f684eb12665c0cadc90b92b4a571c9b892fb223e24e48e493970aba22cc967930f29323cb437e86ff1eae3df489091f11f5156e6aa189db2b714f9e85091ff125a26d47f689330d1e24dc83a914927ce489497e92f72172550cadc920913b6541a97bd07527ce489497b92fd283642844da8be120623c9c4a0868f126e427478895ef23fe24b4ab08f47270258c4ad184eb195a2e2c4998bfb2e064e945ac95c726e2447c49c8c2129b651ec9ab8ab127324d6c9539053239a55f45bf96eb23d6440c652967917da32f48769685194246849fa95991f9e47c4b14936b0c3a189c96094fd129a3fd48f492fb286e101ca77933f06a63b72a7ed149116653f49cb95b8a3433c9c65689410d1e24dc84e90a11e2257bc9f38933136a4524b81937118422f845c593a516b224e4a6d9399239a5bac6528cbd17f655847a384eb20ea489497e941b2b8e2ac4953957d23d659e4a3d905316fe440c5f690ed2d0a468466a8c9d196a40c49ab935b24ce447c66e894323fe24b487e81151fda5454b3592f71f6a4e04b18917d2b4637a442e957f10aa217c6dc954329b2500c8e79681119a40f47cf8d65286e3bb4a2994852b76492c8f491f12d8252d48458f4ea44b42848ff892d1e4e25043478937213a4e048be8f11136a3fb4275893320ea4524b8192252d5a4af472c89392b72253485c95a52932571ca2c938921be187c96091f126a24e5c967930f22fe1bf4a258ef8a7cf42848ff892d2ac24e04b1889b517c23fb47938941195a2e2c499868f126e41d48a49703274a4f9c8b38d67215a4894b5692bd1cb252248c290df129a570c75b810d2b4a5754aaa50ada2924f9c6b390a12b36580c8569561270258c44da8be12b463c9c4a08cad171624cc347893720ea5c0c9d292f725fa506c9188ecd02d605b486b94012aab5554b7350a19e4e25044999075229237a485090ad269a5a9497b909f2672415c9de8db9201a57548d75339a0ea5a9497e941b0d1e24dc8a48f271282428497b934d2a86232c81c91e71fea2404483890d2672444494a8938a2233c9c4a090a127ce2514856894305321a3c49b90391fea4274888963728f14a568a496032e064a5484f93cb09d624cc49b909d25ce5c1491a91531f3a4b34a198f5f271250ac960922d2a5151e69f3894528f23c9c4a093a922fa5bd497a53399e4e250485093e7128a42b44a182990d1e24dc81c8ff520ea5a9497b909f267254dc9e5947909d642740b591df22a658dcb8292e727521e3c97a91772c2d4ef63478937213a41d48a48f27128242849f389452d4a2ac49de93cb1e8e5c0cb01933925fa506c86892a72afa48cc97b95f928c654dc7e490ad128651e45c5893317f64e945ac90bd2cf247ac8ef90d705323d2ca248c2328f64a6494d954b1c3e5af470c916b04b2528aa24c68f126e4524793894121424f9c4a2953726722e2c4998bfb1f92427483a96a515624ef49e58f472e06580c97e941b21a24a9cabe90bd2cf247ac8ef90d728f242b44a192f728924e948c394d728ee45acaac50d192662b04a6d90d1284e50ac49c8fb5206605aca2f50bd9e4e2504850947927964f9c4a290ad12864ce483a96a525ee51243478bfb1f9240c45c593a516b224dc84e8ab1277a473485e9053213e4bf4a9b8f471ace13ac6568933254e59c4abe8c2318422e04a3d905d02d6477c94c8bed2c6e435c876927d2d660a649ac944125ea4ea48489068a883468449b816b28823b4c81e96652d2657bcb0b4ed39b5e36b41f38ed2a893354ca2483532c6e4742b38d1491e4e250485090ad19ba4f9c4a28fc917164e945ac868f126e427483a96a515624ef48e68bfb20a64f2c7a392a72afa2e048818bed21da49f4b42967123423354b319031217a4d649338ca32e06580c97e941b24664bdcafc94631ace32b4499969d2d7a55649ce92172cbe4e7c649929d2cda4ecc66895f5207a49dc6d68e571cc63862aacc68f17f64524793894121424f9c4a28fc917164e945ac8937213a41d4b528ab1277a414c9e58f47254e55f45c0910317da43b4b4291cd24fa5c0cb0192fd283648cc97b95f928c64ce4a9b90ad19ba250c6b3893316e62dc4a3d95591ca224e482c816b23be40f486b8ed51b595a7666e967123423354b31894316822cfcb4e90cd025e04d4a609305199e40f4b5f8dad252635b49528d6b1fa25a246658cb52cda327494e8c931cc6386470f947b281224e2b52d339269a4524793894121424f9c4a28fc9206242b466e89430d1e24dc84e93cb1e8e359cb019479195a2e2c4998bfb1bd24e945ac96ad1cb224e4610894d2072536ca3d93572baa415c9cc8db920a647345bf96eb22064d645588bed254e43b4abe968523d659c4b3c91a119463354b3196a5275a473c9e8902f29855a968a48f27128242848568cdd0d1e24dcb568c2127ce25147e48b8b274a2d6449c94db27324734b758bfb126651ec8298b7f22062fb487696852ce242749e58f4712864d3472c894d2baa2ac4953957d23d659e48d08cd52cc6328c818935726b236e46f4903920ae359cb018cad2c6e435ca2496a5287d4ce68a48f27128242849a6954311964f9c7e48d672c064f2c2758cad171624cc347893720ea5c0c6f493a5125a4ce491985e120f636e4a0d964729924bf491f904f244a5be44a690392c62) (ReplayFast.packedGroup 2 0x24bc349893522921a5c4975149925e45246f4970320ea1a3c49b8933214226d49f390572072479c920941b1fea580cacd916724623b34966816b217254d4aa14ff58d1e24dc83a91491bd24f9c82b90392482506c7fa91e71e4e250484e90a1270245f478891ff2b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000020002000000000100020000000000000100100001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000020002000000000100020000000000000100100001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000020002000000000100020000000000000100100001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 44, 56, 113, 128, 169, 185, 253] 0x2000000000000000020002000000000100020000000000000100100001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
