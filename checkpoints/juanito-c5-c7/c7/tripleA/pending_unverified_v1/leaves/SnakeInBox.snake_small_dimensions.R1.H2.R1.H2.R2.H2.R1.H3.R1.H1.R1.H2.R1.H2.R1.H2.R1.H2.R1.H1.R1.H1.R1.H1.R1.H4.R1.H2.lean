import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e418821) (leaf 0x11b806)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc788c1)) (.fork (leaf 0x13225c49817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x128820)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23dc6c879)) (.fork (leaf 0x112a23) (leaf 0x124e42482))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc216428849)) (.fork (leaf 0x1822844c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf8dea3d2)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x400788ee1d834058070)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11e88c)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x10a20c02803)) (.fork (leaf 0x17626c4988b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xf05d9256)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x19a2744688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdadae24a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 12 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca13422805) (leaf 0xbbd702de)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x43)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe9dcc252)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13222443885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd4da2246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x19231444885)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10716d) (leaf 0x12f8ae)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1021fc3c841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda14426845) (leaf 0x120810)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf4de2258)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xdf5b724c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xb0d5a2b2)) (.fork (leaf 0x15a2ac5182b) (leaf 0x2bb))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x108e0a412)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 25 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xb9d6c2d6)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x42004)) (.fork (leaf 0x1422644b895) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x2023e46c879)) (.fork (leaf 0x3105209411021441004) (leaf 0x13b846))) (.fork (.fork (leaf 0x104151) (leaf 0xd259d338)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c3085f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xfb5ef25c)) (leaf 0x1c237c6e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11e22c0780b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf25dd256)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdcdb2362)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1622a444829) (leaf 0x158880))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x106e06262)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [47, 48, 111, 112] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 21 4 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23bc768e9)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae12423807) (leaf 0xbe57523a)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x7e07c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xecdd23a2)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd75a7248)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1822f45089d)) (.fork (leaf 0x16a2b452885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1308b0)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x12621c42883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121812)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x720dc14827)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf6de625a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12781e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb3d60234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x10ae0e41a)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 4 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xb8569236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023e4788c1)) (.fork (leaf 0x13225c43817) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xe5dc4386)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23d4748d9)) (.fork (leaf 0x18a29444885) (leaf 0x126645274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd159b244)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1141a1) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12e8ac)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xc357f2fc)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x9a11406805)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xf15db256)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x15a27446885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdbdb035e)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x15229c52829) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x105e04262)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 15 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 18 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 24 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3c47786f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbd5732e4)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x78070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12a824)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19226444885) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd5da4346)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1422744c895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0xff5f725e)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021f430841) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xca58d240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1422741081d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf5de4258)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe05b924c)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x109e0c416)) (leaf 0x1f23c474869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(filled h 55 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 22 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 25 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xbad6e238)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x5a034)) (.fork (leaf 0x1b22844c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x129822)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x12e23c44887) (leaf 0x128649490))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x123896)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1c62ac51883) (leaf 0x151872))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xfc5f125c)) (leaf 0x1c237c50861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1021fc3e879) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xc6d8630a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x15e23c1780f)) (.fork (leaf 0x17a2744a81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf3de0258)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1a625c4a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12689c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x132834)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 3 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 21 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(prev h 6 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 19 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc057923a)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1b62744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xeedd63aa)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3f43f07d8f21d43685d07a)) (.fork (leaf 0x19626c4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd95ab248)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x15a29442825) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x102dfe260)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x14624c42883) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcdd94242)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf7de83ce)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1aa2644a885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe2dbe24e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xb55632c4)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x10c611266)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 4 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 20 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 1 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 26 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18220420821) (leaf 0xb7567236)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023f4788e1)) (.fork (leaf 0x13e2644b817) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe55c3250)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14a22442883) (leaf 0x125643484))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd0599244)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x19a32c2684b)) (.fork (leaf 0x10e1a1) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf95eb3d4)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc257d23c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11221404805)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xf0dda256)) (leaf 0x1111d9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15a24446885) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdb5af35c)) (leaf 0x1d232444849))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e29c51827) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x105603262)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 2 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 5 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 3 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1fa2043e87b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbc5712e0)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x64048)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xeadce252)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x13224444885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd55a3344)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b23244c889)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xfe5f525e)) (leaf 0x1c234450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1021f43c861) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc958b240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf55e3258)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdfdb824c)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x108177) (leaf 0x10960b414)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 22 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 7 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1e23b45686d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11c808)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x4e01c)) (.fork (leaf 0x1b22644b895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc8250)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd2d9e33a)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce38c33863)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfbdf025c)) (leaf 0x1c237c688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc5d84306)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12223c0880f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1a22844888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xdd5b3364)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc788ef)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x107607262)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 6 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xce12423807) (leaf 0xbf57723a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xeddd4254)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19623c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd85a9248)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b452825) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x101dfc260)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x10e21441803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xccd92242)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x820e418829)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf75e73cc)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x13a2644a815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xe1dbc24e)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb45612c0)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1338b6)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 23 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 20 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 14 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 1 2 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xb8d6a2d2)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023e4708c1)) (.fork (leaf 0x16e2644b817) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xe65c5388)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f23d46c879)) (.fork (leaf 0x3105209411822042804) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xd1d9c336)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c62cc528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xfadee25c)) (leaf 0x1fe37c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11e21c07807)) (.fork (leaf 0x1422744d88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xf1ddc256)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x15a2344280d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xdc5b1360)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4688c9)) (.fork (leaf 0x15229444829) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x106605262)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 2 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 21 3 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 24 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11d80a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xf3)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xec5d1254)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15226448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x1c236450899)) (.fork (leaf 0x16a2a452885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10716f) (leaf 0x1005f925e)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e430841) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcb58f240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c628c31823)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12d82a)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe0dba24c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11a804)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x10a60d418)) (leaf 0x1e23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 22 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca12422805) (leaf 0xbb56f2dc)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5d03a)) (.fork (leaf 0x1b22844c895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe8dca252)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x14e23c43883) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd45a1246)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10316d) (leaf 0xfcdf225c)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1021fc3e841) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x3a06c0a813)) (.fork (leaf 0x17a2744681d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf45e1258)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1a626c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdedb624c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x119882)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x108609264)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 3 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 16 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 21 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1fe2043f87b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424845) (leaf 0xc157b2f4)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762744d81b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x12b8a6)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x15a23445885) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12581a)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23b4588ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x103e00260)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23dc748d9)) (.fork (leaf 0x14621441803) (leaf 0x124641274))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xced96242)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xa213424845)) (.fork (leaf 0x1c22844c891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xf85e93d0)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe3dc024e)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xb65652c8)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10ce12266)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 23 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 20 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 1 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18210418821) (leaf 0x11b886)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1288a0)) (leaf 0x3a0380688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x2023e47a8e9)) (.fork (leaf 0x114a27) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122894)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xf21a42c849)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xf95eb25a)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc1d7c23c)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x9211404805)) (.fork (leaf 0x17626c4981b) (leaf 0x14785e))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf05d93b0)) (leaf 0x3b03806c8d61a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x16e2a453827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x104e02262)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(conC h 9 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 5 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 18 3 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 24 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1021f43d875) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xbc571238)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xea5cd252)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15226444887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba15429845) (leaf 0xd4da2342)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x19a31446885)) (.fork (leaf 0x15a29451885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10a16d) (leaf 0xfddf425e)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1021fc30841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x120890)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x16e25c1b817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf4de23c2)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xb155b2b4)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x106a0b) (leaf 0x10960b264)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 22 2 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 25 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba56d2d8)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x4c018)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe75c738c)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1f23a46c879)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd2d9e244)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c62cc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfb5ef3dc)) (leaf 0x1c237c6c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc4d82302)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf25dd3b8)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1622844888f) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xdd5b324a)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d22a444829) (leaf 0x158900))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x106e0640a)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 2 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 11 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 9 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 24 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1e23bc768d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xbed7623a)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x7f07e)) (.fork (leaf 0x13a26c4988b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xed5d3254)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15623c45883) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd7da8248)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1015fb260)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14621c42883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x121892)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15229c14827)) (.fork (leaf 0x1422744c891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf75e725a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12789e)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xb4561234)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x133836)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 4 2 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 23 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xb85692d0)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x2023e478881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe65c5250)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23d474879)) (.fork (leaf 0x18a2944a885) (leaf 0x126645488))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd1d9c244)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c629c528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfa5ed25c)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc3d8023c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x6a0940a805)) (.fork (leaf 0x1422744d895) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf15db3b4)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x19a2b446885) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a2334648c5)) (.fork (leaf 0x1d22a453829) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x105e04406)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 2 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 21 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 18 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 24 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1fa1f43d875) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbdd742e6)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x73)) (.fork (leaf 0x3605009912c25044018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12a8a4)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13222442809) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd65a5246)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2a452825) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xffdf825e)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2022043e841) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcad8e240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10218420821)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf5de43c6)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13225449885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xe05b9370)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb355f2bc)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x10a60d264)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 10 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 19 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 25 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbb56f238)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x5b036)) (.fork (leaf 0x1b22644b889) (leaf 0x143856))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1298a2)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x12e23c43883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd3da0246)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0xfc5f13e0)) (leaf 0x1c2374688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3e861) (leaf 0x11de34466))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc758730c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf3de03be)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xde5b524c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x119802)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1328b4)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 3 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 10 2 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(prev h 21 6 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 13 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1e23a4688b1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc0d7a2f2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x12b826)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1141fb)) (.fork (leaf 0x1962ac4788b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd9dac248)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1822f4588ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1035ff260)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23dc7a879)) (.fork (leaf 0x12621441803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844c891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd219424829) (leaf 0xf85e925a)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x13225442815) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe35bf24e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5d642c6)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x10c611420)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 1 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(prev h 26 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10de14426))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e4788e1)) (.fork (leaf 0x16e2644b887) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xe5dc4250)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2023e47a879)) (.fork (leaf 0x18a23444885) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1121a1) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12e82c)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3a05406805)) (.fork (leaf 0x17626c4581b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xf0dda3b2)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x15a2744888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xdbdb024a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x105603404)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 18 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 24 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3c4778af)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x105145) (leaf 0xbcd722e2)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x6604c)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xeb5cf252)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15226444885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd5da4246)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15a2a452885) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xfedf625e)) (leaf 0x20238450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1021f43c841) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xc21741081d)) (.fork (leaf 0x1be2844f88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf55e33c4)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb836e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb255d2b8)) (.fork (leaf 0x1762b45582b) (leaf 0x63e))) (.fork (.fork (leaf 0x10c177) (leaf 0x109e0c264)) (leaf 0x1f23c4748a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 22 4 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 25 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1da394668ad)) (.fork (leaf 0x1f61f43d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11c888)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5602c)) (.fork (leaf 0x1422644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe7dc838e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x11e22443883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x123816)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c35863)) (.fork (leaf 0x1c62cc558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf03de)) (leaf 0x1c237c68861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1f23d45a875)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x11d633270))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xc6585308)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf35df258)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x340580a012223044010) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12681c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023f47c8f5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x10760740c)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 19 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 24 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x11662526c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xbfd7823a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13a26c4981b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xee5d5254)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15626c4788b) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd8daa248)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1ca2b452885) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1025fd260)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x14622c42883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcd593242)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf21a41c829)) (.fork (leaf 0x1c22844e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xf7de825a)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2644a885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe25bd24e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0xb4d622c2)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x10be10266)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 4 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 23 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 1 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 26 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x10f617268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb956b2d4)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4708c1)) (.fork (leaf 0x1ae2644b817) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe6dc6250)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x2023e4748d9)) (.fork (leaf 0x3105209411821441004) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xd259d244)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1021fc3085f)) (.fork (leaf 0x1c629451883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xfadee3da)) (leaf 0x1c237c6e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xc458123c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd212414809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xf1ddc3b6)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d22a452829) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x106605408)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 2 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 9 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 3 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 24 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x114a27)) (.fork (leaf 0x1fa2043e875) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11d88a)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x7c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xecdd2254)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1922a44c889) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124818)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2a452885) (leaf 0x154878))) (.fork (.fork (leaf 0x108a0f) (leaf 0x130830)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f23dc5b877)) (.fork (leaf 0x20220430841) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xcbd90240)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x720d414825)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12d8aa)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13a2644a885) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe0dba372)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11a884)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x10ae0e264)) (leaf 0x1e23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1e23bc7586f)) (.fork (leaf 0x10317b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xbbd70238)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x60040)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xe95cb252)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x14e25c47887) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd45a1340)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x13225444885)) (.fork (leaf 0x16a2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x10616d) (leaf 0x12f82e)) (leaf 0x1c237450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1141f5)) (.fork (leaf 0x1021fc3c861) (leaf 0x11e635468))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1a624c29813)) (.fork (leaf 0x1ba2744681d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf45e13c0)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdedb636a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb0559232)) (.fork (leaf 0x15a2ac5188b) (leaf 0x2b9))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x108e0a264)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 3 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 10 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1fe2043f877) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e80c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1b62744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xefdd8256)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x15a2744688b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12589a)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x16e2a453887) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x131832)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc74879)) (.fork (leaf 0x10ea1b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcf597242)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x19231c24847)) (.fork (leaf 0x1c230450899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xf8dea25a)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xe45c124e)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xb6d662ca)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10ce12422)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24526f8cabf157a2c0c5808a3f148202dc2a689149f473dac7d18afe9ed72bc47b58af29f473e8c7ce8fa115da2bbc56b8ad91be22a2c5548f9b159e3e7e55e8965157d3e6e5578ab89be32b6456b8a8112c22a0a7d0cf9d1f422a427cecf9d1f2629ea7cecf9d1bf229aa7cecf991f3a296a7d1cf951f453e667ca8f9914913e567ca8f6714693e567ca8f971f22287c5108a15142e281c4f989ed128a27ba7d1cfa31f323e747d08f931bf22b545578ab915a62afc55e8a4914b629ac53d8a9115522a2c5468a81150629e45348a59148e28fc52080b90a9e24527d0cfa11f2629f27d0cfa11bf229b27d0cf9d1f4229727cecf991f3a29327cccf991ece28da7cccf951f3228927cacf971f2a28227cbca011eca280a7d1cfa3155e2aea7d1cfa31f3a3e847c98df91ece3e545558aad152e2a647cb8a37149a29745368a7d151e2a445418a7b14d6296c5248a351be2282450f8a170a26244a6f8ca011be2280a7cbcf991f2a288c5128a1714123aa45014fa39f463e4c6fc8fa11f3a3d9c7cc8f951f222a4c54a8a8114fa29b452e8a4b149a28fc51b8a23144a2854505801713da27ca7cecf671f3a28e27b3ca2d1ece28ba7d1cf931f4629fa7c9ca711ee229ca7d1cdf91f4629ba6fcca611ed2298a7d1cfa11f46297a7d0cfa11f3a293c5288a3f147228b46fc8a2e9f473e8c7d08a529f473e8c7c98a3c9f473e8c7cb8a2a9f473e8c7cd8a129f473e8c7cf89fe9f4737946f189ea9f433e4c7ce8a3a9f273e5c7c98a289f2f3e6c7cb8a109f373e7c7cd89fc9f3f378c6f089e89f3b3e4c7cc8a269f273e5c7c98a0e9f2f3e6c7cb89fa9f3737846ef89e69f333e4c7ca8a0c9f273e5c7c989f89f2f377c6ee89e49f2b3e4c7c889f69f2737746ed89e29f23376c6ec89e09f1b3e346ce4f8f9b363e364958d989f033e0463b4f8b9f0231d27c4cf8118e53e1e7c08c709f0b3e046374f8398da3e064908c6a9eff00244cb800a9efb00244ca800a9ef700244c9800a9ef300144c680069eef00144c580069eeb00144c480069ee700244b6800a9ee300144af80069edf00044ad80029edb00044ac80029ed700044ab80029ed300044aa80029ecf00044a880029ecb00044a680029ec724b4491893e9ec324ac490893c9ebf248c496893a9ebb248449589389eb720040054f598ffe002a7abc7fd00153d563fd800a9ea71fe40054f518fee002a7a7c7f500153d363f9800a9e971f4c0054f498fa2002a7a3c7cf00153d163e6800a9e871f2c0054f418f92002a79fc7c700153cf63e2800a9e771f040054f398f7e002a79bc7bd00153cd63dd800a9e671ee40054f318f6e002a797c00b0f6a0022796c00b0f660022795c00b0f620022794c00b0f5e0022793c00b0f5a0022792c00b0f560022791c759000d3c863ab80069e3f1d540034f1d8ea6001a78dc751000d3c663a780069e2f1d340034f158e96001a789c749000d3c463a380069e1f1c8c0034f0d8e42001a785c71f000d3c2638d80069e0f1c640034f058e2e001a781c715000d3c0638980069dff1c440034efd8e1e001a77dc0070e1a001277cc0070e16001277bc0070e12001277ac0070e0e0012779c6e900053bc637380029ddf1b940014eed8c0a000a775c60300053ba630080029dcf166c0054ee58b32002a771c59700153b862ca800a9dbf164c0054edd8b22002a76dc58f00153b662c6800a9daf162c0054ed58ad6000a769c56900053b462b380029d9f15940014ecd89ce001a765c4e5000d3b2627180069d8f13840034ec589be001a761c4dd000d3b0626d80069d7f13640034ebd89aa000a75dc4d300053ae625d80029d6f12e40014eb5896e000a759c4b500053ac625980029d5f127c0014ead893a000a755c49b00053aa624c80029d4f125c0014ea587260022751c39100113a861c780089d3f0e340044e9d8716002274dc38900113a661c380089d2f0e140044e9587060022749c38100113a461b780089d1f0db40044e8d86d60022745c36900113a261b380089d0f0d8c0044e8586c20022741c35f00113a061ae80089cff0d6c0044e7d86b2002273dc00906ae002a73cc00906aa002a73bc00906a6002a73ac00906a2002a739c2e5000939c617180049cdf0b840024e6d85be0012735c2dd000939a616d80049ccf0b640024e6585ae0012731c2c10009398615f80049cbf0af40024e5d8576001272dc2b90009396615b80049caf0ad40024e5585660012729c2b10009394615780049c9f0aac0024e4d85520012725c2a70009392615280049c8f0a8c0024e4585420012721c29f00093906002829d000d38fe002829b000d38f60028299000d38ee0028297000d38e60028295000d38de0028293000d38d613e80009c6709ec0004e3184f20002717c277000138b60a380009c5705140004e2981d20022713c0e70011389607280089c47038c0044e2181c2002270fc0df0011387606780009c3703340004e198196000270bc07b0009385603c80049c2701dc0024e1180ea0012707c0730009383603880049c1701bc0024e0980da0012703c06b0009381603480009c07019c0004e0180ca00026ffc063000137f602480009bf7011c0004df9808a00026fbc043000137d602080009be700cc0004df1806200026f7c02f000137b601680009bd700ac0004de98052) (ReplayFast.packedGroup 6 0x452e49788f910c6227a8a4c92f1206227a8a3c7270e5a3d7a8a2c73f0e760ffa8a1c91f01aa081a8a0c0ad21523d7289fc101020a24d289ec911092a26842475123a24621d448d513b908e26f441f5139925243f441f88410faa44de4048f62a26b21144e68840a267043c7b05131922612bc39d8522a25f44b420c8932a25b229c45b8931082e2472895c92f0fce416444e512984de249a893d1230796449644e892ea24741641ea892ea243031c48a4e678a5a244a724ce491cce447e7048f5ca23b24bc39e9102a23722544975119862640da88bd0fd21ca411288ac6f9124d444e0cb891aa2231fbc3f3910f87fe24ba886c6170c3a442e0e4891ca0fb41f44985109926623f4432867d11e1441e17e8430a04f0edc813892ea20b085c1365103925e1f9444a5101817e245287fc241124943f641088191ec543ee0ca891aa1f320ac4168f62a1ef0754106505f8b76417a87ac4bf098e24da879c931076a10da878c60b125143be352848ca1db24c422e840d21d710e44c38436a1d31174873c1d504154396411881f1ec5438e0c9891aa1c324bc47c8fc49f8724bc47d8fc2a1bf24444a490dd8046244286ad0d51a3d434e8698d6ca1b7435469050d9a1aa348a86bd0d31add435668d8f771a39434e6b48f7d1ad543464988415086d420e2f29082a193246c0ee90c8a11b423469950cfa11a34d2866d08d1a6d432e6a1831d1a8943261e58192a18f0bd415650c5909a213c861c177123143062058434a17f075410450bd88ba11ac7e28932a14f416443290a7126542ee498891902f2070421b50b9923e116c49489330c2619f434f50b79ef60d9285ac45b126542ce309883ca163066c48d50af8efa1dec4988307124d42b648c83b502ed42ae1248924a14f3ddc85350a98a7a02cc48e50a786260b0a852c84d10ae428e2188930a143103421a509f848e249284ec2451249426e3f387e90269426681588951e7e1f747b14e519266394472a8450a12f10dc4985095886624c2849c917136a17fa7eec91d123618947ee5091922e249c49488131d320e6a847c75d0ed23d7a846cd2f1ef234c2845c3bd2113216448c4e9b889a3a6c2284f4d913624ba7a2c83f107a3d147a68f62a10f1d8c3b98f5e9de7212c3b8871c9ddb24cc47888ef1dda3bcc49b508591de24ca841c5dd1ec5420644c89d9112941fe028804b126941f61d98430a0eb3dec4059074a0f724cc4758f1b11e141e67468f60a0ef185449450758d621f0a839c7dd125141c641f8928a0df035c2bc8914a0db3c3c7af506b8efe3d7a834c8191251419e48d86190b8a1942832c91b0e5e1ca4831cf5f0c3613fc32750618ce6245a82fc5c11ec5417645288eea0b7177c2f48f62a0b321bc433891b07b624ca82bc40d086d415649487ed0df620f2829c34320a30bf417c8915209f133c493504d8b6616847b1504b85f60d1a824c40f116e24ca823c91309fe13b4294504588a624ca821cf7d1ec1410616682c71eb940fe49488210faa211281ec17b123140ee4898039007e244481cc4f70a4540de2288932a06b246c2dd86190ca140ce0d6837f07fd40c640a8916a05f246c0d18107033140b648480d5123d40ae497889b13a62262814c24b1249409e42b83c3123140966eb8de6a04737546f34fab9f5633ea810cfab19f1407e7d58cf6a03b3eac67a4f9b9f362eb280dcf9b175540667cd8ba8a02f3e6c5d350159f362e92809cf9b17453e8e7d18b389be337c459250119be22c8a807cdf1164140366f88b1ea01737c458e4f6b9ed62bf2804cf6b15f5401e7b58af8a00b3dac57b50039ed62bd27d0cfa115d540067d08ae89f3b3e745664fff9f3a2b2a7cccf9915453ff67cc8aa09f5f3ebc5434ffb9f5e2a127c9cf9314ed3fe67c98a749bf337e45334ff79bf229927cacf9514ad3ea67d48a449feb3ea45214f679ece28ca7f9cf6714613e5e7cb8a069fe33e5c5024f919f2227d27f7cf9113e53fb66ec89de9fd724b445c4fe9925a21727f3c9230d6d3f96495841c9fc724ac1f04fe192560f7a7efc92104493f76495815c9fb724840094fd99e0a1d6c7af4fd782fe24627eac02712213f4e0cc891a9fa319c448c4fcf926624c421b832308a13f360e781989f971f8c44e4fc98dda20944234fc79f5a020c29184a912213f164978fc390ca225a7e0c20b123d3efe1a18e51068d3ef649382e904a209d27ddc925042e0a1c1204fb9924a1bd43808927042e09027dbc67512613ed649486f5102620f27d9cf7b072e0efc1b24fb1909a213c0bd4fab99e23dbc6794f9b973e3db45d04fa19f3a2b447d08f9a9f3b3e647ce8faa9f433e747d08aa89f333ebc7cc8a889f3b3e647ce8a8c9f5f2a045418fad9f5a245427a89129f5b021c48884fb12253eae5528aaf156d3e667cc8f9314f13e667cc8df914d13e667ca8f9914b13e567d48f95148d3ea651f8a411f4b3e9448a84d1122d3e9602b8911099a245a7d1cdf11f462c9a6f8cb191ee62c6a7d1cfa31f423e7458a8b03155e37c455c8aa715522a645458a830a22244a6f8cf6b1f463e547cc8df91f3a3e4c58a8aaf162e2bf47d38ae9159e37c45238a591f4a29a453c8a8c9f4f2c0c5808ad712d22b627d2cf951f3237e47c98b0316022b3c5688abd157e2adc5528df1148e29645348a7915122a0454180b50a96)) (q (ReplayFast.packedGroup 6 0x3e847ff8abf157a400456b896515b148e64948917176218445d75237a46e247491c891f188a075c6215237a46e24cc6228683188548e66229151188548de622914f188548d66888f751a2548ce91989151a760bfc69c52339a7642bc69c52319ac23dec6b1522f9ae624a48e28d70a45b35e47bf8d7aa3f347e448e922d126236e48248db6a45b36dc6dc91f9211722bc48e51f99b7244bc6db522b9b3e48ac49791f91262422c6d0522b9b3e36848fc884f126147ee6d38da923f6480e8918932a3f747ec901892ea45305ec4b78178a44f0684912c14d02f5488e2758f5e9d5b3ac47568936a41b409c9065221922a030c05f895d06860d1c7df8e451cda3d7290fd05910ca40da90ec10b020624d290dcc790d4e31ea90cc8651e9938ee7208e3f1c76467290bc91b1cba396c0c85215923e037410452138c9e246a908cf5d1cb6101a907c4a90a4d48364678430a417082448f520987a2101a903cf791ebd481630e815b1235480e6d383cd1b5148066e48dcca3ff06941e58404a3fb244c36286c30a4d47ee6d390591b5147e66cf90271b4147de2ba8912a3eb072c48e51f39c2e3d728f8c5271225479e48f846d23cd47be07e80f91269476e49784650356476a8f6c23512693d467a885e5122d47ae07f810d1ec144561459114a3d326dc42351e7835a081a8f2c91902ee3f5c1e081511eb9478e4988915123210dc7358f5d00fe031470b8178a36f11948db507f923621e428c864ea3bf3bbc49b51db876a0ff28e5c9290fce46f28e9c46d08c624bc8ead1d512653c9e54b850d1531474622389329ea33d442f98916a34b06b449751939676170c59e51a78b7e24da7a8cf511eae469c768c929238a46f275ec9270dbe272c36e519585da0bdc7ae5191862e468a8d3d1a701ba24748c88f511eae3d6c4949183226a46f48ca89251d7a3b448c991d7125e0b441a191a5122a19c448b51939eb63d5c8c8891d2326469c06e869b124a47444ba82089da3469c23489310ce6245a8e8d1d123ae082c48b84690ce624c275ec925123a464c7778ebd234e1a6c06e8ed123223d447ab8f5b1e563c9c48c81a7122e416c2ed85ed0bee17d449b8f6523a2474c8eb820b041e11a42318149029624c44998675122a160c2c285870b1211fc24084830d1a1d1438287032396238434591db029a056448a89311eca246449291df2056473478582d305fe1dc436a91ab232e0d2c3a1831b063e1474290907f23c3123448851df922a2464492884f111247740bb812301da24448ef90ff12261acc283864d1d5a128424951df922a463419780c4a3bb3eb404189131222141c2508526a3b724c448e81cd013a028c8c6893506360d2c17f80bb1f6247328e5c91508c624cc234891d23ae24648dc91cb224621948e6891b05fe05340cc91ab232e073408a91d981723f5a8ebc1d5039e075c499891b23ab21948dc51d388da21fc168834504160c740eb91b8a3a324bc23682d107fe0d14105831d03ae473e49991232371473646a8930a39711b4231892f239321dc8dc51a7923e469c48b51c78486250c81451c58fd20dfc49751c3845208c449a51c19ece3ea28dfc15702f146f64228928a37724cc43f88f0a37323c449951b785a20d0a779c6af1de546d6253848ca36731e43598c7aa3633244649822d047224d28d7d177235544d689a8928a34f26c448a80d90d1e1a5448e919323223d447ab8f5b0bda19bc334893112320bf48d3845b08ca24a48c1893311e224bc89a919510ca249448d814d034246ac8d68089078205ea8d6c915123a458c8ce8415038946ae18b82c50695469e48a80d9234e46548c151a9829a06847eb51a7922a24c417e8919068e3efc187919d01120f040628437217607044b7817aa33b24548b1919ca2ff2454165918d233b3d7403f80c4a327464c48e8f571eb6467448f80dd22fe082c4ba8208a34b0bf417f8931138623528d1c2c5068946861a38343059645aa8bbd195230546768c9891d23223d447ab8f5b13621a54347891522fa036448b85ed0cde19a4498891905fa103421b83c1076a467449791770691461e8c39180a33f05340e6519b923a458c8cd8f5ca33b2474189916b22c6466e0ab81c4a33301fc044916aa32f245488080c30112458a8cac28d125244d44925193a3223d447ab8f5b2326247c347917d08b624c433789169d7713fc2858f5ea327247406e869b08d245fc2318933231645f44e28ecf1dd61a2c346847f0b0a464c2c18ebb1d7a460a8c9c9310cea245a8c8c9170f4e3d443d28f570be6460a8c7c055010644028c6c2c50596458a8c5c8f3126546260aa80eb02f1461e49389a30dc5461649988ed138a23ca8c1c8411251460636f8926a2ff07540eb917d91da24ca8bdd10122f3020c4885177925245dc1a387a70f4a21028bbc929130224943f286fd108545d648a807f22e70284062514d8a4a244a8a8d151229945c633c867d123a053448d516f811602048b5516d8c221834106516b861a0c4c7ae51698ca2246a8b3c17d1231459681383f52101458e04f80a51eb94586497873520b2226a8afc8130dea21028aec91d038e385c0e5515b820e03ec7b05159902220548abc4351261455648c814d02f9454e36586cf126d45460f6867b123940ee291903b096224928a7c1e503de247c8a6c67f1235) (ReplayFast.packedGroup 6 0x4abe95792aaa46348c491652afa55e4ab2918d231245d4abe95790d6a46348c486952af9abe4aba918cd5d24614ad695a92b0a56f4adc9595235a46a48ca95ad2b521994ade95b90cea46b48d484652b5a56a34b295bd2b71a5548d691a8d28a56b4ad486c52b7a56e436a91ad23521a94ad668792b4a56f343495b52359a1648d27c1cc571f054af695e92a6a57f4afc95c52c1a5824aea969d2d3259d4b5696a9236a59b4b3460f92d0a5af2fdc96b4f9b9f364aa280dd01b2591406680c92caa02f405c96e5015a02a4b7a91cd2391716404a805cb052015400e56d90029f2b3e547d74ff79fee3fea7cacf951f253fde7fb8ff89f2b3e546fc4ff79fee29547fa8a191fe53fc67f88fed13e1422e897908aa6f70b4c9bcd27f12494dde4279375a04e24c2812cdcf204a372c6e48dc72046374c4ce8dd0a2ff0b148bf52938b6e4a4a93ed27d125140ee81d89129e8b3d1449450b988d242e284cd099125d45ee267917aa44f489c48c526183aa49829b9c811122d42ce8598928a6e312bc4895189a3122462883d1071261474e23791d2a2cb47148b24ef39eea3bca8afd15f12514dbe32e891ea18f3dd486350bd88ce42f27e4cfc9125140ce819892ea6db197c48c4fb98df63ee29b5cfad01194da67d2805a9fab3e9402e51239f4a0162756cee91d5944b68969122a45348a448c513ba27624a2874d0e9123d437e86f8fd49d373a6c49953679ef20b9a7b7cf6f04fd4d960e6891ca6c7071c48e53618322246a9afc44d12653db67b68606a6bb17fc48b535b908e24a29acc69f123d4d5e32c891ca6ab090c492535387fa24ba9a8c8eb12654d3e4748932a69b0094488534b804224429a4c64b12354d1e44b892ea68b227c49753438c7624629a0c65312354cfe328891aa67b193448d4fe1a0b23f8299dc6dd124d4ce67bf8802a66f3ddc1615335889e24ca999c1c512394cc622a89329fc741647f1532f8dc2249a996cf7b0f854cae2478910a65305e448c5327841e247a992c20d123d4c8e200892ea64310144975081a10224ba98fc899125d4c76103891ea637082c48f5319887224c298bc56312294c5624a8910a627124c488531181862452987c52312254c362958912a617031448a530984e2249a983cf7505594c1613a8926a60709cc49353018182245297fc52912254bf600f8910a5f7210c4944f699ed2135a97cc6c91249480e36389249eaf3d5c90152f792520a2c143883d0fbe249297ac1530c4a246a979c4ab12254bc6497885325df1f7489252ed8db6249a824d12f20922472975c9290c1623fc929913b101a43f2929c92911fe20f49298840a5d33dd438e52e7904a209c49b52e592521bec3f5883ca4073d2492f5059a0b2480a971cf7d06e13e8e7d18b509f2f3e5c50e52e19f2e286a91cd23917654b7e91c8bb4a5bb48e45db52db981a304296ccc0d18254b5e6068c0ea5ab30d461c52d3986a30ea968cc35186d48de91b8c48a59f48dc62552cda46e311a91ad2351a2948ce9198d3ca46348c46b2522fa45e35d2916d22d1af948ae9158da2a3f747ec6d551f9a3f236ea965d23917714b2691c8bbaa58f303460a52c5981a305a961cc0d18314b0661a8c3ca57f30d461f52bd986a310295dd23718994ae691b8c4ea56f48d468b52b5a46a3462959d2331a7d4ac69198d40a55f48c46b352ada45e35da955d22d1afd4aa691c8bbca54f48dc62852a5a3f236f26f8cdf1166d4a8e9158da4a54347ec6d6529f9f462d4a94ec9291212472a94dc5ed0bc23d8a94cc0eb01de3d8282cc3cd20b224ba94bc92f0e6a226a94ac3a5074e3d82949c6ab101a1f0a948c47708e624da947d16303914a3681383b511294a2e48a82f3014a0312944c91902ee42b48138894a50f24a493e8916a50b169448b52839232022481e4f0d92663c2c78688eea503100c49751c5a38a24a293fc73f122549f6408923b107942ce3f390b2a4f721948925273a4e6244a92cc83d125149ce48b9273122a4964212842b133610b439a874101aa24a41a489031cd649ec93e86730cde1994105891d088e06c49308e3b207a0c5c0448f5ca2f724547d284cb22f549f63398918a4f7069c3398918a4f343f48e5526d9f5a49b293bc7651d7549d62538910a4e719d448b5271895a128c49b526f90ca24ca936c63901ee05da935cee11ec53f367e6891aa4d30f3c2035267833e073c10652659cb23d72931c21904d949860e781d71266246c43288eea4bf3b747b1525d88263d8292dc80f124d4966212842b125e0b5491f52578b4a245a92ac6190c75494e3f090fca4a324cc206891ca247448c22188f2a49f11044999241239d493603f8f5ca49711044999123248223ba924c5350a763d7a923c5af20e9491606a8914a4871244488524183be1a2448d523f925e06b41be83fca47b069c0d68919109a24ba91dc611125140062d585a521853e8620584509fdf41544924f919226148c29687290e5e3b0c7af4fa781523d727b3d05f0ca13ea68b589329ed72abc55a4fa39f4637c66f88f6b1f323ebc7c98df91f2a3ea47b38f971436285c7d38911007628527d3cf6b1f323ebc7c98df91f2a3ea47b38f971436285c48984ab14293dae7b58f9d155e2ad27b5cf6b162640245888fa715c93e5e7cb8f911fda27744ed8fef13da25044f74f6b9ed6))) (q (q (ReplayFast.packedGroup 6 0x3cfc7a64eab9d564c529c3cf6321fa4e1aa00c669122d434e497873b220548ce48d8315227e485a9c3c861237143be25490eea7cf1e2c9f3537d9cc642c2955c37b06ee3d829fdd32b0d664fea7cbcd8b10523622956d2ad1f2e40148068b332556403c5ae922d202a4df48088b3516922d8c6f89009169e2d949bf8b7f25664e1c9198b7b2562434a9e9d2f309524272869cbd3179e434c5f58be717c64aec96292c725b24b4495c92a725aa4e2c9e953ff8fba41d29e9d2371f123e146448c871906328c64f8c9b197a32e465a8faf19ae334c9e953fd9dc211dc772847325224b9c7b653fba27a4c5497990fea7f3274483853f7a38a49629fad1b712494fce7ae9041062e0d229f8c2cb1eb94fbe1a48981068d4fb63978f5ea7d7240487e9182a43b3d5c8b45399a73207ca9dec9250e76249435287e509524ef28f7d1ef243a3d829b0ce171c1e4d829f4c86b263d4f9e3c48f5ea7bf26649ef53e59cd63d729f1c31b063e24d29f0ccc70d9a33129eacca519424e3c9ea53dfa2d60d229eec9270a0e3aec49b8f211e2e1bac8c053db8a1224da9ecc7d510c244929ebc7d510c222829eaccbd1972335466893d3a0264f4696f8d051a064e4c6fc8d551f254f3e2388f5ea4a319dc33e9250a79b429c84253cba22a45dc1438f55265d4f262048413278f24cc33c891ca78b39347ae53c3881a24cc9e0d0fd23714efe01c8910a77b1bcc90152f380764bcc4884eab9d5647c29ddc07d010a3d729dcc2d50e6e24ba964d2c9199d4ede6588ccea76b32c46644f8398fe325a7fbcff719393e1e63f8c9ca59b4b347c350d5a1aa3e0a96bd2cd1f054b665ef92d8a19b433496b53b397be4b5a91cd2391789434e8698bcaa45f48bc5b953b196b22dca7cad22f16f148b65ac8b78a0172cbc5a0500f965e2d1a801d003201d4a8e951900aa59f400c80552cba5964b2696492a9a5523fde7fb92cf21ab4354867d0cf219b4334919d23321a7434c86bd0d7245f48bc956d2ad245a4aae95192aaa5271f7c94952a39ed64a8a933d267123d4e5633789309f2f3e5c9ca52e1a5c23e527fed2e11ff93e669708f98a4574b8491553afa5c24e52965d2e125954b2697092c8a5534b849544ff7a5c23fda967d2e1259d435697090d4a19f4b8486750cda5c24332919d2e12465434e97090d2a1af4b8486b522fa5c248ba956d2e1255948b6970922ca5574b8495552a3a5c24a8a8e0d2e123813dae9708f6aa72f4b849cb53ad905e1c129d5c82f0d714ea60fa83e6a74f0c8403053a5875e044a9d1c3af00294e861d7805ea73f0ebc1d6539d875e0e829cdc3e3044d4e66210841e9f3b10841ce4f999f323e72915cf9924554e567cc8ac6a72f3e649cb4ffd9ffa4e528e0d1c115853e567ca8ac2a72f470456453959f2a2b227b5cf951ed54a969528dc49f1b36447c64ff59b1e3e32957d2af1b0d3e4e7c98d86a56b4ad47fa4ffb9ff63fd29c9d2b51a994e467fd8d4c9f57336c7d54faf99b63eba9c7ccd91f5d4e366548cc0a717329c66053899952330a7c0cf81191d4af67c08c8ca5a34b4464652c3a5864af295dd2c32575436e86d92baa70f2f5c5f7538597aa2fba9c1cbd717e14e065ea8bf09f372e0c7cd537f970a3e6a94fd29f16d53e8e7d18b68a0134a7c5b44f9d9f3a40227ffcfff201148ae7ce922aa6fb3ffc91551c1a3822aca7cacf9515653fb66e38dcc9fe327b47f84ff393de3fc2950c9ed25413fe64f792a0a46348c46c252b7a56e3fe27fad2b71a9d37e695b8d48a46b48d46a34ff9a46a352a7cacf9515393e667ca8f98a3833e548e052a59b6a4a928fccdb323f13e366cb8f8c9f1f36547c752af9ab64aba7c9cd59255d4ad668492b49ff7341c95a4fab99de3eaa7d7cced1f5540866759020a02733a4810501f99ce407a96fcce5203d4076671901ca5bb338480e52cba596332a964d2c919654b2e9648caea5534aa464c52c9a55232527fbcff719014aa67fb8c7c9f0331a47c052d198ce3e027c5cc651f1548de6318f8a9f1331847c44f8798be3e1a7c2cc5d1f0d4b3e9678f849f0731647c24ff79fee3e0a967cff718b54af661992bca57730c495e52bf985e4afa95ccc2d257d4b0661592c0a54f30a496052d3984e4b4a96acc2525a5435686a92d4a59b308496a4ff79fee4b3286acff718454b0e60592c2a1b7302496152c5980e4b1286ccc0525894b1e60192c6a11b300496352d997fe4b6296dcbfd25b1433e86792daa5af2fe496d4ff79fee4b5a867cbfb1fef3fdc5ee50cd97c23fde7fb8bc2a4673fdc5e34f9b973a3e6a80dcb9b20354ace5cc901aa0332e5c80c52b1972a406280bcb93202d40565c89016a1a7434c80a5239971a40527fbcff72471434e5c78ff79fee2dc286bcb751fef3fdc5ab522f96b63fde7fb8b3ea55b2d0c7fbcff7165948b67fb8b30a0232c3c808500f961a403a806cb0b201d4aae955900ca0172c1c8064ff79fee402a955cff7161140265739008a4572b94804500795c6401a802cae1200d4a8e9519004a0072b748024ff79fee400a951cadf1fef3fdc5604f6b9fee2b127cccf991ed53ff67fe8f6a9fef2ac47fb8a9aa3833fdc54f4f979f2e4702970d2e12381408e6e89022a3f7374c8114ff193b63fc2950c9dd1fe13e367c692a09f1f3e3c8fd4f8d9f1a4a8a7c7cf8f2455) (ReplayFast.packedGroup 6 0x2f8aa78cbbf02a62f02a33d46717c553be66389851989491e3f09246a3d324a4797881923d2494aa76c9331ec643f443891b8a9d7396c81954e9a54211ec7f854e7923203b486154a9924e132ca5454e59032473aa71cc790d5a31ea9adc9291ec643f43eb935aa9c34d544be909c9fbf249c48886b31fbd537e6638cc504ae093c49a54dd86ea3d82a6dc7d90fc23d8aa6ccc9304663242a65cfa5294e532aa6bc675122d535664d8cb4a60f0eec98354d3a54211f47f854d18cca19d448e94cfa2c65312a66c5ab122d532e2af9100a99324747eb93331c3e050ca63d043253553168908953261552c65f194b0a98743f48de54c182ae40f2a5fc2811edd52f617883011eb952ee45588a328e152e637994a4a96f331c12a8cc4a96b1a04a59c865267d52c696d92d4a95f3dcc94a54a18a7e5282a56c917102224a2a55c93113924732a54c9270de251d2a53d0af0ef22454a52c2fb124d528e4329124a7a33e1c65d8cd720263e0c65b8cd327a152868a08537293f3ddc7af52939ef64a4aa4ec7d510d64492a4dc6a925d1526602780531269525e3328930a92b350c3c38d44a9273d5c9ae5491850e249aa47c931039e5236332891ca917132448854899eae4cfaa43d141221552164309344a483490449954778b8e51daa41c667126152066638253198951fe72d9112a8fb228c7b1547b967a47ac59d506d9e3a41b2a3ccd431a8a0c3c18b8f5ca8ef17147b154758d4a4bb2a39cd8b252a3622786c933125e218c7868f4ca8e324cc0ea891ca8df18a49ab546d91ae4732a35c1cf12394926924891d1ebe053429b910aa8d314fc29b8f5ea8cf40545e45465a4824c9a763d3491d8e4cfaa31cff5254951564938cdf28be5152a30c5310a7224daa2fcc79043231eaa2ec7e71251516e49484631266228c40c91d2a8b34a1c98e4ec19d8251628d3c5bd234d516675f9212a8af246c4368f0f2691515664190131942341465c939319a23e4c96f8d551a0637e2a29c91522c64c2aa28c67922e224740f68fd2a89f3eb4987544d842a42da6f6cfcd222637b470d8934a89717c42f78f62a60f084c98351c7a38e2492a24c91509824c5c29985391ebd511e72f9354a88b427c72990fea887249426484cf1222249ca20c0391f7550fe5b7929b16d9386670c8099126950f627780d5122950ee48c891b034210540a691551fae0efc1e0915b1cc742c47e98e071cc63d72a1cd2f3094e04caa1bc9150ec63c7498b5435942a4bcc50b53eb977e48145e0541f9b1643946c4542f967a042459d50a786320a141a65071826225c409b51ed845647b29e2c92526aa43fc11793c4a0d71e04835517fa5fe42ee04d80951eb95036813940ca6c3445492c5217a42e4d847ae5245a6b219b492252118986416c9ae52759f5a020c93a930ea7ef2afc0538abca803324c11b8c90a20b441449351ab8d3215fc49485810aea46aca008917122a0bf42328919076a504ca0a91150c1a19bc32e90a3123a40c49fb9210a86724648618979265146ae8d58929125e2424a0089190afe15d448a82fd0b02412434a868f122e19bc32e85fb123a104c2068415126650cc85d9027077e0f04869919d124a3efc9f7828722fe445472d83171cb239744939071210a429ca1750bb923203c448a941b2176246c041808910ca2444a0f8ed90b6e44549f55433881a24cc48c891505fa412421180f1282e506c041891b122244247a2c5a30b6e43f293cc5a90b3a49e289dc82925c53f967a88f62a0e324cc484891b10ca442476c90fd20e23cd492c4ed99db23b5c99f53f9a7f246f2836cec320d94e669cc8fe4a86320441cc90a2a357245c494892f1212500448c857f0aea245417e858120921a3c32e891d0826103420a89332356409c21183bf0782434c8ce892527de397472d8317210a219448d942f83420534a1751ab922e197448e840d126624a4306892f1212500448c8575122a0bf42bd85810ade46ac88a94171f5a020c4889431124e0a1c492873b0fca4d1c92c913b0bfa20344138825227a4a447a25431922244548bd881326ba40fc92c91771ea21f7441388251ec6416c94892e70942508a8d5c9170cba24742068933082a104c3478929125e2424a0089190afe15d448a82fd0b02505c8d58fad010602244928911233a1cec3f284a9268e43848f890591236026c0d0941b029a43ec0839298a357105448c891505fa505c044919d081a24cc209904922fe0d2c8d58e5d1cb60c5c4b7816301de4214432891b285f456c87d542da22a0a1c92c87e5124950ae3f290e0a8533b7c9a45427a77a249aa12d15b21c5508e488924313464c52a10c41122b549961a593551cd649929e6c865242546ae48c891505fa412420a917f233a506c1a591ab1cb239749e6891aa83f0d1c7df91e2a83b3aec4369212a83724640d09154a17742ec98554198d4a5042908c91505fa24641da9413082a41041a49211282f4c2c0e09228a82b0d0c1a38e6b2081504e48c891500fe4c2c70b9228a8233eb404191e0a81f3b947b1522389f2488aa06c8d12145502e32e891ca42306ac0449210a39320dc8e454098d664caa79fce6b24213ace8f0932f265612847598936a0e324cc403880b1ec643f48388f3f2371501e4038f62a80b350c9f38d44a1f3362c87c8d88a1df43bc4885403a236)) (q (ReplayFast.packedGroup 6 0x24943f3883919fe203481888112a9e49040e785fb1ee624740ee893303b60764498954307820efc18491590ac217f432e865f18aa4c740a594f100fe05bc0b38fa2a9e31f9c5aa94f09f37244c48b89291026249c81888112aae550ca9d8931061248347cd892ea9e32e1c5ed8bf51e5a50fc595891d2106306ca7883c10612337c4938d81160254f49859101291651bc02a892519562444a7184a91f32543c7eb8f5f02a63c5c9ab4fa39f463d742088e6f1cd6456c982548baaa650bca1a8aaf2915555e48b8929102211a4498544d877e5132a87cf051e024782a37c91d0a8651ba964c3b521455476432902aa20b04e44a7813aa843218c9a34f8190ca4a5aa9dd53b125240c47c0891b122e20444098809101a24c449383052a86553c8ac83b5204e0efc1e0892f2842471441887d5034e1f947b189251ee6244c9c1902b20b221944998409081610347b0891d0bba188c88292412a7e111c9ab855122ea3d7411792e328ee54c428682c5266d441632e931aa843244c801c3b5125e409c7cdd0d31f364a327c0c929206254ec7c089171022204caa78926a7fb260c990554f9262412418291569f0324a4818953b1f02245c40888132a9d3e067c0807f01123eb4489819f125254ec0b789171022204c4988927076a409c1df8305125e434c8ac89252706446c41c93fd263646ac143930f20064bcc7ae942121354ff64948917102224c41da892f204e54ec4898813124e434c492938322364ff40a48831205641641829159077e3e040b7816700fe02247d6819f206249040ee81db22fa475488292f32136456c2088fa31eb944164098927125e4e0c4088931060a4564818930f0f323e8c9f293ee9f03244c0cf8929206254ec9fe89171022204c49889272a860c141da902722b224bc86989252706446c81588391f0207f48d58287220a2444a9e951d200619a48f25003858a3efc1a789910f51547682c951d0c924534aa2c99f25fd3e069fe8929122e2044498953b2062204c4939543076a24bc813891321a624949c1911b0fce05240a5883919fe364c4188d8b101242646938daf060a45641e08dc1033e47ec62a8fc1248207740ed81cf23aa3c347f6891d2a7a4a94aa98ff50cbe24745fa8c1b126617eca17943516aa20444988813124e0c1440694f120622f6c557948a9f332fd4a17943529e203b408a816502e62444a6990fb17b62abc7cc53838e6a1d04a9a4f9b8e6a1d04a9a89249f47249c14382c5069e0c4472e90fb020a456ca4c8ea126114c16493828725560d3c982823f02693e666f88b4d16ca2dfc9598bd117d6436495c92372aa63ff47cc9011166a2d245b08b7b25622f345f3908d254e3e246458c87194a32f47b59007201a2ccc5a28b5d16ee40545e48be325b64b547c28c83194232e466b90131a0a3e8c7cd938321b63e049c68faf2a8a537c66892df1a064ad4aaa8d0125ba333465a8c9b1f0e324496b8e6127663d7491c8e0f27622af4951900aa9172e1c796943f165637c45a68b6516fe4acc5e88beb21b24ae491b8b011ffa3e648088b3516922d845bd92b1179a2f9c84692a71f12322c7d18f9b2706436c7c08cdf124e3604a2f8287190e522c8828ca512224e2433194d315b237d47b5900520064b3c8d88b33201e402c64f8b5d276232fc5bb92391f5e40549d98bc925ae2f8c7c192db25aa3e146428f87197632dc66b8cd320264b7c6828d03256a555468092dd199a4edc9648cc7195a2afca968f210952488ca875555a56e4abc6aa8d571aa2525491a5553952e42ec54c55519262412498c554faa86249a882d105124d5536203954b85923d72800c5a722f24002aa4cc79043e31ea85bc21d01ea42da947d28f1239551e4df8930aa8b024c04b8f5ca20b01548824df5a20237d4985554392620c148515541827e2472a9fd241088a4752a45cfa522024414a45553d922e39cc20a930b0cc62472a9dd4ad08d224c2a05d3ab10be3fa2a26c0ef06f65132944cfad09ee4a22a9bc08321854e5e5579396aa3b0454a8e53739222085c97e5129a25225f498453fda7fa24a48189373126254dc1da9538aa6f069c48993fd125e24a49b98931206254dc98e82112a724a3441882fd22ae412448b91d7281554e649882fd214554dea9b93732a5d54de49787350e821cec4929535124e204c48b5535850e0bec1a1553392620bf48515531923649049a093490c462194a38552f92620ed488353fd9252549c23489309ed3244498a8f6927f94e1e9c389329ed315f437f8f68aa5b2afc2a18abca8cb1a44a32552b9d7647c2a94d2f50c2e3f5aa93c811122d5496a3b933eaa4744944e78f4ca06340c44945521a532547e7458fd2a49f4124927551d82ca3f4aa8dc305124d49068a79240aa334a6c999551784322492a8ac3d11fa5544e8958fd2aa233a4494c53a5a74a0442a6ec37929b951aea35891aaa1f47843548f5eaa1b1ac4996550ba3da4272a84c87b267d541e3c9935120b222048875505843e42729c9cca5197a33548098faf1a0a4e4c9ea8f93190635547c28df925aa340c96d92df17c633445e48cb9202a327c5bb8c9319221af4a1f55039dca4c52a80c219265953fe75a92e6a9fb324c4bf8c90a9f731e41118c7aa9f3077498d54f7839e4c6aa7acabf0a7a2af2a33d2d516ee519c96d54f39792) (q (ReplayFast.packedGroup 6 0x3d72adec911124a40a49aa821909564782794c8a51ebd463e8c789149e5f3cbc794891b10ca51dc8b452fd922203b402a8039042e020c97e547f9cba51faaddd55b28355106a208924aac724bc0d5956326a556e649781ab2b4d56de7078f5cab6b2d7ca17900aab673ce476b8f629d53244c27992ff1d524c3a9c3c93311f24e1aad8c663122d3a467488e8d208956be39a8912ab5b400c49455ab92620bcc86855a9922a4404890830322c5569e9a98e55264156964088928a56b4e3c66a90131a0a334496f8d03256a333496e8d01256e4abc6ab90cb246942a69d78ffd2152554aad1cabf157a53d48a0891cab430f1c9905043a87e561c82150a9957e42a455e559f9aa6559e9188d8ca01b4034ab35575922a0354aba559d84462442acdcb6f0bce2db2ac6cd05256a37e4ac65521aa42324aaccc4f31ebd4d3601a800d2699565e4088928aa431af4648507981d603bc74f90792a41565649781a312363e044894fe7924a249c10c8fe6aa6f24640769536ab27456ca2fc14f1fa553eea7d945f122156460408f5cab1f4ad495b958d9aaa3e4aac5cb3d28ee2ceaac4c30508753afe9878ebf22994fae5df8bc127d6188448e558796de2db4ac2c5e702862472ac1c91b2682271499e5581922645344d491f0aaf7418449889290de655ec493557f920624a283bcd551f1a354c918557d9c263f4a85ecc930d76324293fc2d1247d497e7ad925eaaf7244cab680d52af611a417e84af068649fc85e89ab0aae4c3a85ec4692ada0bf406a957b068649fc1a38913217a12bc91089171f4a01544da865f1222247427b91f123c24c5435f86a90d5655f492081d5039e24cc48d8ebb0f1241dc98e81ad21c224a283bc93320ee17544948ee120be191c87e88b1269d55f69058975263555ee48984af0e661bc43d28927261e40e47d684f12916244285ec69b2179481e2809206aaf3073c10850bd8d3a42f2abbc2c706260d12abac2fb244155ce4808932aae341448bd50bd922e42f43348918a48b0bec88050bda17a184c494556f914a3aea85ed0bd126219bc48b50bda17a19bc48b50bda17a24bc233956f248a55b448b866d0cba245448e82fd1c7643cc9729414aadf55bc49890bd206224bc1da846721460bf448a866d122d55be3378916a40f143c90390baaadb445449452898f3a0d0aa66cfad09e240f2a99d4e7122149163488697248a245a936c6391fad42f6489873b0fe244c485e891b251a3eb448b86350cba489c48e50bd922644c439d87f1217a069c93650bd92261fc439d90bd251a44c4257914d1f5a17540d386430c8e4d1c45086351e12234481e89171d7619b432e8f79122a2474a998157206224a492c9041248a5292936d28d24da53349448910aad7388483c50c78782431aab4c669122d45ce8b98914a02347141fa911aa6ff19b433192ada1d22472a1ac9270de63af49768f210d423d7aaaac6fd0df60d0a801d1150dea0d0a927d24f200655529e8d003249e4f429ead003249e4f529c9d24f20064e4aa2ad003249e51527cdcf9b249e50d480192aca56f493c95b52cba86a3e6c96552a99f3650d495450cf9f3650d486750d7a86a3e6c86b5009a0124dfa970d43525c13ff6a1a8ffca38350d48e04f6ba86a3daa9cbd435272d3e56a1a8f9b1f29403e7cd900ea54750d4951522ba45640429d7d435275d3fee9278ffa9fef3e6ca1a8ff6a56b493c95a52afa0064aba805cf9b20153e4e8018f92a463400c9185391a49e4e426fcd24f1bf148d69279234a45f50d47cd922ea19b3e6ca1a90cca1ab50d47cd90d4aacf3e6c59955659f362cd26f8cdf1169d54dea9b8918a94b1beca525001a002169448c51d1920e242447c834923a24c6aa52c6fd0de652941a1556385aa4de2ab0d2f5029a45c448d88651d76484aaafd377077a24baaaed05907de4d1aaadc5b901e62442a61c9291022530aaacd027117e412484b50359236219481a530585ea3d7278bc287222a480a7ccc92f0e5221b48155149925e1f544349148a5934b2449853999c3a39ac9cc81f0a8df178c2ec8936a91701541829100aa373e94265951b22013b16488877f0f02488c98a91e10a5e1abc762906aaa7b24cc4329350a0f33a7c83c4fa392320ed40d49166a9e324544d793169e1b244c27784a7261d4cde10f86a7124954c666386d119894d7e499935f266a3a242048f60a073244c2539038aa5354a430b89189fff1a849744f9fa5ba40749dad4ef2769387e70f8f60aa9724bc91f82cf2a954a7e0cf9154a5eb056497a891ca01337c48048b55253e2cec4b98b3ca45750d49158ad915ae3e7c7ff54ef99ba53bc66f524f9a4a4dec69350039b0640c46c04df19be23e6e7cd8911165603cc5944f9b922e2cac2dc8b28a53f2d3494f4fffa75e3ffaa71cb3d0b8a2ceaa2fd45f29c62492aabc92f2a76245c494881112620c2440989272062203440492412aae4834aa1954f22b20efc1e089131f36246c80190d3238a20c43ea892523ae4754927953f1ec62474223840908163dcc84186231ec24d5c2b091751eba08bc97194772a62143416293369f37244c48b8929102224c440989272062555ca9d830922b2553c9068d93248236bc4978dc1101a20248fd81dd12663fb49c38f97254a3fd47cd883123aa493c8dc8f0d10fa349c40989270fca) (ReplayFast.packedGroup 6 0x5372b4bc9310cbe19c448e8915081a57fab4ad05910ca443ab45c37d2d154ab6334865f25595a4e337866521ce247270dc1812d063f5a7f7d23b06fa3fbab46c3951ec15a3eafe863121855a2eb4589289d8f1acc8f05457a8ae3b1c7af568b8df62492ad6d059238a21fc990542da85a24a2afed5fd122d44564e39251123a453ca1d4e05834606b47e2891aaaab1bccaaa82f9124d56be2588912ad0f48ec306931cacff326c96f8cbb19a1409e2069318a6eb47144459352a9ef53dc48f555faabe4dd2a33c91d1836566ca335669936a4d0ab41d683122a59a448f80d5204d5a268b184152215409eb419669076a05b40b98175204e5a24b3f892f24765a1c716891f03f6490448b8915125256bc9bd82fd12260d0c1a48df522021cecb358e05222a38747178fa5124a249c49a8813212600dcad6888f10fa1f7484d91831eae04143169168ab5b56b449990e70cbe2472b43c91f08d24c6ab3fd669123e0ed4497816d204e24a448b902b2cfe2194499845d21ce197c48e567fa04e05b41da892f2cd2247c494902b2cfe4164b448917029648ecb41891502d205cc1e08175077e246ca7c893311f242048819687124a5a2c84d915b1efe4264b478927298a0c1497e8df52a365a34aab931b2226108c70d95b7227e197c140824d123a47d4a67956b2d2339847b7568f922e24a4b3895712d1b245c9ae865f0bc224740e7841323e95a2e48b811d1f9a197c48e5689acd2247c0b68469263959ae39a937b0e76249423482f92cd55a1e3f28925209a16c47bf891122b65a1601c909aad0719c448b5373a77e4dcab3fc91f27ae21acb3f8932ab5b247c497908101aa24a423482fd26f623e48a195ad2ce248ec92c568191f249eab3fd4f9123559f60e781d524de246ab3dd0871ffd59e68189156acef102c1759156aa47548c4975675a062203c8ab56738fce4492b38c813122d59be857877722ad56de7368e5d2b6d59b68ad9104acd70a1c1a156698cd2245ab33cf4d20b2597ab32c91b227e3f4c87d81e7012e24d2b31c45b06260d22b30c92f10ca23f47a6514f83da453c48d86891265597e48d917f22255906b209096ac2f00e4b0b565da22a1bd437993f4ac87590c8f5565b9262102c1759096aa3f55aca8f565988be24cab2bcdf712695956494882121fa501cb29c7dd24b15946497837d221d593e3378930a8c724cc7f68f9728c5593648c814d244e592e941924cac9313ac27692fd123144a64938e991d4a44a2b23c2d1124a12bc48954a781aa0d3a9a7c933210a27549a750afa15e529c48a53e59cb64f92b22c9131d764bfa87ac5070a0643d2b21cf7f28ed59062209320ac7f03aca6e563da2b647ac99f563ba40e444aa92d525123558e681888132c4e249a751d3651d46442ab1bd1f51ce64d92b1accad29fa32aab19cf3d230558c675d891b240e456c858562f8c1a245a7a1c9291dc243f47b18f43237958b6b14891cac5740c44089542ac5324548cb94bd060201fca67562792620be48515625926255644c39550ac4741bc34992412635588648f81a92639587e1e48932ac3b0d1472d9194a0cf24cc48d921320ce3aecb0dd0fd20f5586625484ab124a585e1be8130a3ef02248fb56158d662442ac8c08b2b21584e91d8613263941be8378912ac2310348ea560f9266246c9e6886520da42129e3c40b082a4f1ab06c9310aea245417e91ab212d47de8fb8914ac173d4c84250b591fa42d291dd23b122d58260cf94f8aa371324a8d560792664b9c49b878326a1581641b907aa9f31174a7c5107926211a488356038fca4962b00d4a72a7557fe17e90969f1b244c394850b25fd4e4e90d9392a7bb140c9ee55c38996570aa83c7a12a0d48c69188f8c9be337c45b355659be22d92915d22b2ac957f62dc891101ee16d448c54a7a94e0c24498506f8b0241bc48f53fba7f624429ccc447273150ee209943aa4670c449195279936649e2af4d5e9125141e64b79078aa37546c48a54518cfa514290bce6d242d472644191c8a423484448b534da69a2442873d0e7123d5706ae0892ea023067cabc5595835a5652a45d48b122954be236952ea60f0b3c98354b5a96a246a9b0d03126c14f5e47c93d6a6ef4ddc808544d872e5132aa3d54723994a7e94f8918a98b531448a53f9a7f224a2a69d4d3122157ee208843aabf348148fa55f785d6455c7358348abeb215439788f90fce219445055f3923a075420691f4abe31be497d55efa5f6275492c55ed88264c62af5c7e72101501e4059406abd31bd4929880b100e43f4a6d93f8ab8f32d465b95c7195942261be82d126a5486ea7d921b124d557eaaf9088abcf48d46ab54afa95e4392af2c933229e40daaf1d29b26b93e067c0892eabc30b4449255df977e4bd45e054cfa99e2452a12d425123557763378930abb741641f88f4cabb34ddc4269166a833020ca0c55c7995653f47c15577aaee4654ae383472baf0c3482055d592363aec99e5419922212a4a0c555b9232556c0d09166aba7340cac655d1922a0bec8c75419810624442659418a853246c432942927993e9e0508fa6ab9f4084ac68d032b9b4b7c80f94ef1999572e10e8f60ab93144428b9314ab8f0d2c4c78342ab8b04fc82155c38b4611e49fd55c190c61ca47a655bf862e56fa9e6d3cd123556fe18793e71ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x442c0e7818f1f7952fe82c892f12123ddc1ec8e5f1caa244c8699125124a4714418828728824bf483d92232b7952de8049549245637c49f5921b296e24c418289170cba19a484a955f076a0efc1e09523183a2f6c5bf92b317a22faca178b490cda2b6448e93f7275e40148068b4516c62dec9588bcd17ce4b1495c8bf5211a4a9c7c58c89270a4aec95e814d19be0684b1794bf1fa63f340f58c531f12321c6529389271e5a8c7dec92f1212557cb17935920de5b34a29919d122205bc48990d3124a44141438fbd094e0864a0854bfa01255249158df127d6486c49883050cba19a484a955f076a0efc1e09523125e242460e8bdb16fe4acc5e88beb285e2d243368ad9123a4fdc9d79005201a2d145b18b7b25622f345f392c525722fd484692a71f1632249c292bb257a0534b178105020252fc8b1933322163a940e781e926b241bc8ce962926ce0c2ca4c54bfa436040408294b712620c1432e8669212a557c1da83bf0782548c48e814d19be0684b1794bf039e07ac6298f89190e32949c4938f2d4724bc48491fb1b5e4d64b5190d312255a8eb4c8e3f1b82249465694d9122632f464f857f19aa32e46a8901319a251e496f8d931a065a8aa5fc92f121224748fa910b222651fc74f8ea5013a3984a5f8912aa4724bc484891d029a06848a891f5221602748b1947f26fa456c08281012ad63a94a9191131cc2244ca5fd0d3124a44a4a5f9498aa47416472f8e55224a548c8e2892529c244a408b91d8a6fb4df47e956c1a70e5b64b6b8931122e197448e8669034258bc182840d0826105449989012d824454077929922b6514482c83dd07a25934497955f0782108c89295231e9a20c44928913225a45849bd872f050e56fc1a656c18cba2474498840d1266240433496c1084646cc06a9010ad831054209814d0342506cb2696c125320f740e7902ea70f5b5c4988917060a4e1c7f4846525913fa632e891d081a24cc4809251209258bc182892f1fd24424432940d10625b049a38913040a59aa9c3d6d71262245c32e85fb0bfa20244068813060a42548ab955f076a24bc48493872db647143f287d5106224947b192fd08b624cc884953d2cc23c6c785891324463fac9bd872f11763d7c9d5944108f23f9c99553878cfa116c49956d9ac5e5b5c49883051236245c409880d1012197433686690bfa17ec48e96d9270e494433e915708b624ca989c73122054e1e4978909123624c49c3955f1fd2455cb6d87d510623d8c22d8933221254f4a1496611e36244c3978ebaadb7557c497912510ca116c4994fe9925e2424824840d221224cc418927aa70f24bc484891b1262428c84a9049133244249c38933106250a44329347224a3bf47f4885f27565b6c04189130e763b8428d8fe726255b6ea0b846920de4d62b6cc93108ca4b22b6bc66f122d5b5654b896315315b4e65a95cfad32573ab1cc8112c714a26ab690af251158b6a4b8fb72c593e7e9db8f9eada350fc48b56cfa45655249f5921b2d322d245b08b7b25622f345f3908d1ffa40148068b4516ba2ddc80a8bc917c64b6c9608f89190e247460e93f725aa4b847c292cf1906402c65093b1197248e466b93b31f564b5c7c38cb52b9f334cae756cd922a020ca2956cb923a055c8d0c91d013e442a8d1d1a3232a46828d1c31323455b26464953aad8f3e942659629124d5b160448aaf25c25b0e79395531235574ea0094d92532493486154fba45640246f893eb24365a645bf92b317a22fac9c092bb25a22d545a58b6116f64ac45e68be7258a4ae491b8c89271a403c5ae8b77202a2f245f192c7254e3e246438ca5197a559496a8f851906328465c8cd71f5653ec64d94ef196a574aab2d3eb2ac93d9e7b3891aad83247c8d9c91323564d62a7dd22b1be24024b4c921b27d64e145bf92b317a22fac95d92d127162d545a58b6116f64ac45e68be7258a4ae491b8c89194632f47d7900f16ba2ddc80a8bc917c64b1c9538f89190e327c65c8cd72026563468192df19a632d464d8c831f0a4b54ab2d2db25b22fcc91c942f20164ec2a70d4e1124940266f88b87201137c69158df116925594a17891aaacb48ac6f88b492aca577e8c98b54a7d74facaef8918a437486c49294fb2366249a773c45b22d64fba770cee11dce45a2977c92f1206212497756bf922212a435591e0a0e317449799070a14324c422d90a0ad7b0a0c1448934a45748acaa4cb0320de2c02a79cffd200a401c56b93f725c1405eb4c891927d62f645bb9019179a2f9c84692a71f12321c9ea8c831f0a4b549d892db202e53ca8d9d1b32a922442b5dc66112315ae606a920aad6f251c9855551917e55427accf591eaa46e2b5ac0d505f64402b59c54912395ac65c392b0a9fb329465e8cbf195653f464f567b97ce42328a3d1472cf63d7aacfcdf9246a3554acf56af814a45ac7ae96ad879240daaffd5ff1261559eab390251f1e47e46e156aba2a64602a38c8ad114a51c2b54c9172d5219b448a56a986ea25dc337893105fa425c9648e9525325374334865d22ce055448e524d81124932b53cf751eb95a9649486f3101e4962b51d58d28c55676356959cad4345ac998569f8996249aae9ccd1199a408480f95d2ad3b56fc1a3569b923a24648b3964d2506458c94c841b22155a6667f956d19f9564e1bc891b2b26) (ReplayFast.packedGroup 6 0x4014aa4865d123a307455792e1259e5814b999359251e19f416294d926fa045c08c915b2b0e53ec6a8833f22c24d547309112ac0b24bcaaf90d3195a0f047d6906f0a3a15fca29928d28063544a6c8ec18fba50fca7d4eff926624bcae0891b2cc2219433e851d1dfe4494760960526b15cce8a881ff26b1479e48d87dd213621f48f35659a022244ab7ad6f520155cc6485892f2e6224c447b9658ae63242c232892ea6274c4c497572f827e3d82b96d0e312f643eab95d2cf25ae5ca68058fd927655c9eaa49005200e2b64a7a92e0a5bf4b7cb705725a59e402a808cfad09ee13c44889011124e0154b929245123d5c963348916ae4744a47b0572180723ee2b8fd06f0afe4c72afcd5f91239491606a9244ae3b24c43ae88a523995ab6499840d2d595a2eb458fbcadff20a422b53aba75624a2b3dd2b12cf65bfab8dca97240e2a62b8cd16b0699404680889289fe74ec47c292392dde4ecc65092d71fe55c5e96d9384a04b370c8125715924a0b247f4910eae274dec39a910ea0ef37e491a90769c4f4d8c713910aae23392c87f521da43a46e2abcc1a32af15c3eb788b8720295c3617e90a0ae173d748b582c506993fce65f97089ff324447fc8ff3001e004449a57099f0e32ecae3970799ae5c1aa0ec91b283a3d7ab83cfab2b9d527eaf08406ad672af4b6996b3293d519ea33891aae0b388471191f4ae07238caf25701a5ba5bb2b7fd2a72df64e4ab7ed2a72df73e24b72544b96de512c5b654b1a02a3e14b7894b0ada72afc7d38abca3672d545bb90152de22f8c9639565254e4b547c48f852dca5bbc8d953d1a7a23e1cb1a8cbb2da55be680a96f0adef3e1465a96ef19355bd697092ceab8b2dbcae28b6cade72a5c2878a98a70b4b54a44cf852ddd40ce890896726015a66b6e8b612dd64accb738ffd200a55245a28b5d16fa4ac4b748bed2702436496192d1195a249448e8c1d27ee4ae49709237259e5b8c805938d245a4e3c80a96f117d242349538f892dca3294b3f8cbd2dde33547c2901325aa5a6496d96e117ca4b7c91c8cd1276232e45b68c9f028246c2a75d6b315793f669d89238a3cf590c99e518d92362294a334fbda38a496293fd27f125d55a649782d12ca15636b528924a01b417c2ea52319b2648c2b02d6051ebd519e7af8ebb28cd404680884f7122213c427e84ed1f5a18ac319900d01aa4904ac682fd08d2522c880930b122e3e94ab488130ce6197c48e81d5039e4a2c0dc809f1266246c84b8fbd231a3c7c82083b323ce458c91d90931fb223fc47c89d5069253ac97d4fd992663c7c8f3923b035a410448d8fd9069249648c18e5b238a40ccb4a87dd29113c7e48d892f279a219428a902aa31b1bcc801918d12493f667af89330dea41ac7ec8f812b2a460482091e71e3e3fbcb4a9084ab1b24c43398916a01b247c3348916acf75ba4b3d546790e6484a80bc3411aa1486e90d9016a7d74faca3355c7a436571aaa4d54920195a66b4c958ca56b5a6495a53d1a4365a649e853d5ad324f529c9d3eb2d324e4aa2ad69928a93e6eaa4921b2d323e6a965d21b27d6552496552a9a7d6552490d92a8a19f4facaa490cea1af552486b4f95aa923e52951d54925454b3eaa492cea57b486c95e4f83a4363e0a7fdd6991ff53fde9f595491fed3e1e90d8f86a7235a649c8522faa9248ba866d54927d6433286ad3eb2a924352968d21b25a148e69f59238a01340249f59384a7034fac8049380ade34fac5e456efa436320ab76d6991a0137c66f88b7ea45748ac5a556eb9be22e02b74d3eb17995b9e9f58bd0adcb486c64356e3a4363222b70d6991a055b7eb4c8d04adbb48ac5a453ab9b26518a794ccb919365b4e66b96d2aafb246c1d883b3284a456cabe8f5ca81b41bc8d5931aa7fb4ff49405011a022503448f8f2901aa4eac49788f91266118c4ba920aa7574044a0681ad123d3e767ce8290ad672afc9fb96b29e53503448f901109fa13b406a8f2912ea482a794c4691e5224c27f5d55f212d50363348916a02340443348916ac6748ecb19927c9e533ca423684630ec224bca068932ad5f24cc04f96ae9e3747147da4fe99cbe471a808c4fd09da247c8088fe908d211b42318931125e24ccabf8761281b2134ae08f5e9fd3247c27e84ed1e5311a42368463126224bc499880f2afe21348e695c11e51404648f80d5263546ce65293892cfd51463998739247e24928ecce7b1cee48ecb51d29525f539fe84b8e7f22ad3ef67bb8f990766458aa5fc5b70b463d8ab66c675126159feb4c8ca5194232fc66a90131f5656349ea8d032c6a59faa5bc3cb1fa55b66b6c8928aa47456c9be56c1923203bc88a56d9adb224643348916a70f2494656940129f55b5e83d8f5eac97592c81e562fa2a24d6289bc80d226d5b66b6c962f2dae24c418289170342204c40688090cba19b433485fd0bf624740a693872d824254aaf83b5077e0f0449789092a4652dc8ad96cd297e3f3487d8e571cba244c8699359124a41bc2bf828706955b3649789092abe24740a681a122c6442c0e781eb12664d6483796cd28a624447d6816f1226434c492966d24d71f9c25391250baa4c54430926aa96f5b5c49883052db2245c409865d0cd24e1cb6090952abe0ed41df83c12a4624740a685f916de2e1c2fd85fd0cda0684a5b94bf22c6)) (q (ReplayFast.packedGroup 6 0x442c143937d28fe04541a580b51fad5d2648e8e3f1c824684211964cae8f068448e814d2e8a557c1e096671c7a524aba2c91d28364a0c08a937d292549aea1789171e3e244cb4c85f916de247c32e891d0cd22f6c3368ad90bfa17ec4978dc1126236bc81891fb18a62e1c862906f0d1e15fc8d58d5108b60bf44948d9328c638ec84a880910262034aaf83c1124e434ca3c918f124a32b4143926b16aa2abc8a58bf52db65984418937b0e5e54f4adf834aa29730748048df125665b9c5f592bb25a224749fb93af200a55249158b4516c62dec95896e917ce4b1495c92372dc64e3466f8b5d16ee4054b788be3258e4a9c7c496e5194a32f47d7892725b65b3c96a95531f0a520466a9454a4d72444935892ead33247c48b866912315ac67d28553232d4c8e1e79322a293505c48e5493a2a23d749e3928e9f874d74758932aa997442c05296669e3f24cc48f891708b619bc49856b38eb61d9c7af4effa8e63dcca0f50c5a18a11b477f4f0592324c9c81e92412c0b4bd49e65421925e1ca4a104eff9dfe581448b860b12513bfe77f89132c0a24bc7829731122e5acc48d88651e3e147c49487e710224bbc93c91cb1032403278fc92f1e0a5acc48d96052e623f143f38928ad67245c489901112324314b028fad033e035423496b3123a05340e78fd7024e593c9934effa18a11a44984f05a18a118c4994ff3923a306ca2592d51fe54316862846512623c1448b50b9a57248dab8bd7172cfd4316862891f0cde245a862d0c512515a3e8b08fd2a18b244c8088919126224bc86297312c0a247c7d686130fce5a3cb999359217245c448d8eff03423f5a77fc91b123e246477f81a10236544ab47c91f0a3a42048708eff123552c6b778b7729614626a98967ea18b24cc22d8917126219bc48f572ba5c25caa784c8a3100a4732782c66f123d5cc6b988928ad67245c3328930a34f469c2ea5729a59e5ca27edd013204253bc668558fadbe4aa47fb8cb719a657347cf96e12dda563a732ce651cda4c2a6fdcdfb1fb5596648f906f138e4d62b02d605123e11a4b2c552daa5a5acaabfc18522095966b02891f08da59629a5c261269559664948fad2cb258144978931123e55fc2ac89172b2e199448e891327ee30746df8919034e3c14aaf8f09119a22f47d890c5109254dc91391892d1e4bd4077904312365cf478f80d5125e1cd47d696591232581448f92271236069ca9b891109d6532c499906b1f86461441a88370f520cdc28891012b063e94a4954cbac0a118c48f4f1fac0a31545f9965917b62d542ac8ad9275e4014aa4922b16c25bac5c392b32dce2fac86c92b9246e5b8c5bd92b12dd22f9c84692a71f125b946528b4516ba2ddc80a96f117c64b6c96a8f852dde328465f900921b64b449c4891b1e4e244427591fb1b5e247c6a884631266364ca0294632e124b5c9d992392762402c9678aaf25c13c167828fad2cb258144978931123e55fc2ac89170cca24744898919034e118c19d80d5067e0cdc4998f1f1f02551c48d879d039e489c0a693271fae0494091811524fa4df43f2971128a53c167d696592c0a24bc498891f2afe156448b95970cca247448993f7183a2b648fd8daf1b7e24640d38c5517b62d546a8846301aa24cc6c99463170e3c7caa390af1e0a532c880930b1bea38ec04e91492bfa03b4077891109d65014b58891b17e63e6479388652446434c97791250ec23c4c788973d124e337c663934f230a2abc0299465106e0524b4c935cad6324cc78280ed122213aca0280ef01d624749fb8c1d125e247c0d38c55285e073c0a69327029604540a496b12daa3e64432922321a64bbc3b08f11124a32b48218cdf230a46c45578f9b29a643f2b58cc1d123a4fdc9d790052a9248ac5b096eb25665b9c5f58b4516ba2df4b5896e917ce4b1495c92372dc6402495d92d1125e2fd47e6908d20b24a9c7c496e5194a4e2481585150e762abc54c92ef195a410c65e96cea2934ebc8029549125e246448f81a718aa2f6c7d690c31fae4bd40a681af037a434c48d932716da24946568f2710ca052c0a48f4d224a46c428a8aaf25c24b3ca7d8d431a8a51e49f183c5006e479a78fc665123a247cacb892f1232069c84588a51e3e57f4076891124463ddc394914922963e64b6387dd1236073c0a6932723ea48ecaf14f1f914622944978919034e3eb47eb92f5029a434c78f95c112362494a3288d911ba488c91d8f4d25de3b44488903f0a2a00e47b195830b8a04d2b02d60508ca24c43378916ae871c949115741898a12f4b03573f924e337ca6f967eae7b2cf4b218b3aae774014aa45739a90259fab9bc0ef03424a648ad83d71fa55cd63378916ac0b5814498866f122d5a9649487e52d495356a6a92b4ac0b581449450b5a44e42d277fcfad2abe489c48b90b58cba2472b02c92f2c0a24943f2845b1266596448c90b51f5a244c39d928d21c248a448d814d123a197448b560588b624cc234892f216a596448c89132c0a4bd48b88eff029a247432e89169dff24bc499891b1dfe4f344328f090a22145475d934720f620dc9ac5605925e596448c891308b624cc6c9846918a60bf485a91fb1b5e2f6c7d692292abe10bc1df83c10846434c6e08cad28c63bfc0d08fd701da244448b8b8709de13ac27c860d15b25acca02971b275e) (ReplayFast.packedGroup 6 0x146427f8f4d1e7243f4a9e907b235e5a9ca3353d5983a2f6c5c38df125665b9c5f5891d27ee4ebc802954924562d845bd92b12dd22f9c96292b9246e5b8c494900925764b44afe892f122e246c5fa814d2b760684a17908d2abe0f045578fd7168a4a9c869947901062d747c48925195a24445bb96e522964e342d194bf0b6e405465291392a625bc465e8be32d9e4b6c54c971b25aa14643578f8525d25bbc36c8cdd27a95d4648b891f125e19b456c865d123a4fdc9d790052a9219bc6e08931183a19a45ed8f1f12265d2c6d7969923f6314c8628929207e5d449ac906f0afe15ec2b78d5108b60bf49d58e3b2db23c9c432950323ee020ca3c8911155e4b84967942b124a32b484a96b125ea4f3ca6c929d0bee3d447718f630fba44947e28f370a425042b58d42b195a2494837892f170e245c9e6851921c21f9c3ee943f29f65364b63935d1ea25ac284acf1f122624a4b6c942b195a249448b891f125e19b456c8f270cba24749fb974b2a062abc97092cf2ea24d64837866f126215fc17e8e3b23ee51e48fd8dc11b5e116c9d58d510ade15ecb4c903f275e4014aa48c1d0cd22f6c6298b87218a05349e794d9212a5b6c3f38ec0a12b536448f857f23ee51e449882fd1aa246ac81f892917b6314c5c389172836425407580ef216644eca7d529d9252247c6298b87122e2dbc9ae94fb097a4a743f384a7104a469aa15c92f0e7650aaa81d6d9122e247c497866f1262244cba8935905fa41bc78f9699207e24a432e891d0cd219b4ba591011f4a4d747a895032d624bd477192291ec61f74b6d56b1925e21948b493cd1dba14647b187dd21c1540e48f892f26b243140a681a1216a3f5caaf96db01da59843ee85212a063d8ab6cc917123e24bc32e891d2e9619b4489975126b241bc33789310afe0bf471d91fb1b8236bc22d93ab1aa215bc2bd892915b24fdc9d790052a9248ac3348bdb2012307478f969918a62e1c862891b17ea0534a1790db168a4b445b196eb25665b9c5f590d9257248dcb7196d923ee020ca3c8911155e5ac4aaf90d3124a32b49c693cf1c7a5364b6296c319464b3c65e95b520162df495896e917ce42349538f892dca327c65c8cd71f56573c65a8c9b2dde3e1496a92db17c65bc480a8b77245a3e545b78b6d16aa4a847f885eb253a11d497353cf8106244448e89172d8e4f3c9ae56b1955e245c48f865d123a19b4837866f126215fc17e8e3b23ee51e40418c53183a2fd43348bdb170e2b649fb93af200a5524915891b285e2d145b196eb25665b9c5f590d9257248dcb71900921b64b440a68d51125e46ac2b7857b207e24a4a0d909501d603bc8598b5516ba2df495896e917ce42349538f892dca32949c496b10bee5cb44928cad197a4f3c71e96c32d9e44eeac3943f1ec2456c95587dd07ba08bc89d91bca79f020c488891d1c7624bc81f89291eba46b47bc85eb25361f74a1091bd25ce1284a0893150d6a4f3ab96c911207e24a439d84a92d7e44d4755905b25cd5ac604189111236068483793f7275e4014aa48b87122e2dbc9ae96b122f638f449396c5072a4b3c7b0915b07ba4e1cb96873b095242ec8f850b381de03ac041891105fa15bc2bd8929122e04a4095929d21661f9c25388252ada1754935935d1d5a4c52935c083122241bc25e96b122f64b9c71e89271d5e0e548f88f6126f61cec9e25749923647d49478e992a455b666298917123e24bc32e8c1d17ea19a45ed8b870cda2b6448e93f7275e4014aa4922b123650bc5a28b632dd64accb738beb21b24ae491b96e32012436c968974b03420534489975126b241bc33789310afe0bf471d91fb1b8236bc22d93ab1aa215bc2bd89291e3e5a6486292291fae4a2c880930b2db2557c1e080ed2d863e948b181b521a651e4488935d16da249465694d9271a328c5578cbd2d9e2d5494e87e7094e209498a8ead0ba95d464948917123e19bc498865d0cd23c7c489974b2d32454433e917112360bf40d097512e9202d4885842324d55d268a8891b03425d2448e891724523f5caaf83bf0782108c07690d32926442c8fa8911124a4df405b915b2252050c265935caea33c7c48f8913125e5d2c8a889170cd245c433e891b0cde24c432e81a12e9224a434782fd2d3240fc3368ad9123a4fdc9d790052a92370460e8bdb1b5e47ec6298b87218a5d3c39a937b0e5e1cec6a88925195a116c9d596d9011251e4a49971b155e51fca6c92e106964b3cab690b31d824962b6cc91b03422474914910126160efc1e084231f4a458c8fa935d2db24df2ba7c67d123606848b8915112622474ba78089292638f49be9667020e557ca0d926b253247d474c9094ae9f246c0d092292516557c1e09666ae9b0e54493574b923e245c3348918ae8b4a6c8fa574792521bec3ef9258ab3f24a487e9134a5bb3e1cae38cbb19a63334ae692dd2dc25bb4acf56d98286456aa8cd51926b95a6648f89172d3219bc2328930a4d7246c48c915122e24f1c9e491672c9603bca915699923e245c337891f122624bc8188f1f122e24c4b4c891b0cfa21949ac91ab05fa24a484a880d2abe5b6c7a688390a3250a489c5699922e247c78f89132d32197448e8669125e24c481890c5029a068493593592e6619f4ba482fd1252204c49396d92e8e5d1439a937b0e760f0421189252926))) (q (q (ReplayFast.packedGroup 6 0x252c557807f2e3651e4a6994f3254655243378c55264e049ca7d93872e9556d64949731122656d448d8fc517e65b6448e93f7183a5d44a338931109a24645ed88491096557c6df8daf170e245c8fd90c5102250ac0d387e70faa2d54a9b955d1aa2118c06a93ab2ba6577433a88bd15b231542318d51122250fc6568f272e622abc7ed913921fa3d8c8e991851ea24ce476786851dde454c78c952aa2a755b425284a122a6160c38193ad0b113f6e6f892b32dce2fac86c92b9246e5b8c9d790052a9248ac5b08b7b25625ba45f3908d254e3e24b728ca5197a4b84967900f16ba2ddc80a96f117c64b6c96a8f852dde328465c8cd71fb6402486d92bd271a3ebca6994e32b1d477e34291deaba75d44498884d1232069caaf87e7122e21243ea943f195a249448d891317e6212c5c390c50cea19bc56c8c552ba54b3648b8f5725a74b9c805c4bd26b9574e60e8bdb1be24accb738beb21b24ae491b96e316aa24749fb93af200a55249158b6116f64ac4b748be7211a4a9c7c496e5194a32f480490db257a4e347938919155e4bfcb2292e109fe3de4967940529f65b3cae98e772e795576a338931109a2f6c80496d9183a56d45f990db170e245c42497311226246c7e287d5287e37c495996e717d6436495c92bd2ea224640d3955f0fce54dc5aa942b195a3c9c48e93f7275e36fc6d791fb292a55742bf857718aa2b6491b90052dc655249c6922b16c22dec95896e917ce42349538f892dca329465e8faf08c61e949d5913929a6538c8e08b45259e2d748058b772762405491c96f117ca4ecc96d92d325ae4b34b778ca11f0e32e465a8cd71fb6334cae696df2dc24e4492796ed1f3e2abc954555dae6256d448d8fc528ce5d4449889171022244c48d884910965cc423188cd117a56ec3bf87971d76460c89c88e5285156ee3d48835230956d6494891328ce24c4425884d2ea224640cf955f2db224740a692832e362abca79954924564fdc9708fb1253e252c03f8917039e30745ed9009109236fc6d78b872e6247ec408942f01d603bc8218b451be219d43378b6325662b6462a8b7b2dce4b3c9588beb2b6a402cb7492bb16ee2f9c9689015258a5bc495c8be3246e4b1cb7192a71f125b9465293892b76354423180d528f24eac81f9327024e2d549d8956524724b547c296ef194232fcb8492d72766433c5fa94d328563d8c9c38f7f253156ee48b9467126219bc62a867515b22134ba8955f2db2247494f891912260534add819f1f62252c48880eb109203bc821881110964a0cb8d81cf1b7e5cc4aae906f264e40fc0938115024a048c5aa9699087e10f47e6819d23ea4a3ca158e57253639849ae94e12d3d5a6660e8bdb20122e1c6f892b32dce2fac95d92d1123a246455794f32a9248ac48b814d285e2d145b18b7b25625ba45f392c5257248dcb7193f725c24b3cada8b77202a5bc45f192c7254e3e24b728ca52712559496a8f852dde328465f8faf292a36bc8fd93ab0f4a496489c87e529a6249465690cf19724b5c66b8fdb1f0e5b7cae3939119a65734b70924f2dda3e7cb4c8f82aabb5d44231891728ce24c433796d91226213448e955f12320534ba8819f253e212c94190c5039e557445e88cd2e62035419f833b264e04540928123212a41ac97f850121621dfcb225095923a24640a681cf033e1ea48c586fb106a4d547e2969ba6fa3f34747969aaa071e143c189371dd63bb2aaec8772aba4bfab6cd4671262199448b546788d25d42759ceb312213cd662a8df125665b9c5ed8beb2dba2d845bd92b12dd22f9c9628c1d257248dcb71908d254e3e24b728ca5197a4e0496192d1271a2b6455796ceadb7020c07691a8ad4f3b949ae51b38d663b9499551f7ae365b3a8e0caaf23814a2e72b94e0aaff058cabf555b9236420c94d891d039e0534b1d91f4ae6715c428192fea7b72a5c54c850527b558ee48d81a7039e1054209943b029a593494c83dd205d52c65ae94b0a817557ca05555dae624384aae963b12353f9e499868123a942e685c96e2a90b24bc3ea9484a8173c1ca058fe6a8ab331ca2a5751922e5cc448f89bb2ea14f56999914b017a2b62a77ceb126293eae07581551fad3ebe7d78fab29de3352b9cc92719be5ce2b4cd4012e975364b4d4f1f8e763f1aba8c91f122e5d443378930aea31194ba895fd122e247c497866f1262197448e86691e3e5d2cb4c903f27aa4d64b99867d22e2445448d955b221606848d483bf0782458c041937d1222456c7bf94bea7ab314c48b891f125e197460e866917b62e1cba885f516de37c495996e717d619b456c891d27ee4ebc802954924565a6478f892924f22d545b08b7b25625ba45f392c5257248dcb71903f20124aec968866f1b8224c4489974b1b5e47ec862906f0d1e15fc8d58d5108b60bf49d58e3b27aa3c9c432942b124a4a2c8fb808328f2244455794bf1e8a4b847ac953d259e331c8d7900f1eba458c8cb8b5d061e46cc9b38cdf04be3372945cc53183a2f6c8048df125665b9c5f592bb25a22b6448e93f7275e4014aa4922b16c22dec95896e917ce4b1495c92372dc650ac656938d1e4e41bc48f857f05fa38ec22d8d512bfa4a2c8d48bf3211a4a9c7c496e5194a32f4b5392f526520efc1e096db155e51e479a973d2d9d5a9e49788651db250ac492906f279a) (ReplayFast.packedGroup 6 0x1cbc3378c550ce6434c492914b15b250fc892949723f636fc6d793ab01aa354465681a71e4e2e1c99395d12a8e3c2484588a51ec65b2c75d8f5f155e538aae8d7510296052448b946712625cc448996d92d36246c4088f991e6a118c499886525de3d34397866f18aa19cc5ed90d3229650fc8929497183a24748fd8dbf1b5e4eac06a90af11865744493876122f63aec7af8f650c4e560c76b8edd26b93d96b98891328ce5b64b4d891b1262245c408975108c624cc43292ef1e9a1cbc46190af26f603547b190fd2272516c8bb91850dd61bdc36986850d0e0d2cadf93390112416c6fa89371eca4f8aa71cc1d17e637c495996e70fce2d5448e93f7275e4014aa4922b16c22dec95896e917da436495c92372dc62f6c5f3908d254e3e24b728ca5197a4e0486d92bd271a246ca718fdb0c4e5b3ca9b80ed0072479c1e29478aba32b643f38b55238a1cbc9bd93f712663544656891b1e4e2fcc5c395d1285a46bc87e8aaf1fb546be1a58933124a46148d7831b063e56fc8cb8213293200dc87f4f35adb25a6c48d89132ea25cc47c0846312655a6ea338931122e5a6c3398918ad3724a4ba89467122e5a6ca47819f2476183406a9326ad375d44231969aa18b4bcc84d569ba8ce5d44b4d819f28ce4314b4dc931122e19cc48c50c592264314397937b2ea25a6c49497312db2434c49995c1122e519c4988811292e247460e903f291e47ec6df8daf275603546a88b871e6a47143ee87e7287e55845aa914b15b219bc62a932728aa3c9c55793f7275e4014aa48bdb285e32b449292e1259e5c44a028f5f29f64e1c7bc94d9249a46a2b88cbdb285e5b745aa8b6116f64ac4b748be727ee4ebc8029549168a2d745bb90152de22f8c96392a71f125b9497092cf2aca4b547c296ef194232b46f892b32dce2fac96292b9246e5b8c6528cbd20124aec95e938d029a3dc4b8891a90106022448894792e124b5ca7490ceae232f6c09193871a8651e4194971125054e1e07696dd16aa2d845bd92b12dd22f9c9d790052a922d145ae8b77202a5bc45f192c7254e3e24b7292e1259e559496a8f852dde32846568df125665b9c5f592c5257248dcb718ca5197a402495d92bd271a5c249c392d72532433c7bf94d31ec5515648b914b15b250fca4b891d029a50bc5fa8aaf122e5cc44989497183a2f6c8048b871be24accb738beb25765b745b08b7b25625ba45f392c525724af4656908d254e3e2cb71938d1f125b946528cbd1f5e249448e93f7275e4014aa48b4516ba2ddc80a96f117c64b6c96a8f852dde328465c8cd728aa32b460e8bdb170e37c495996e717d65b745b08b7b25625ba45f392c5257242349538f8b2dc63e24b728ca5197a402495d92bd271a244cb798f5f2d9e3dc46a19479065202249418fd71c96398279ac93112522044a4b891d029a434c8de9259224a235cab6905910ca3cd4aa38fd3264e19d433990af023e045408e8e3b069646a4a3f808924ca4a3a862d42f2dba5d44b4d89292e62244cb6c90d3195a249448b893328ce24c44089497123a307481f948f23f636fc6d793ab01aa35445c390c52bd642047a68b550fba41644328b61287e55845fa96eb16f624645ed92b32562053479a90092dce5ba47e98c55264e436c5f58be7022a4b4486c908d155e46a495c92a700fe022491b8f8928f25b8cb72938d194a32f48a58ad92bc647da8a5c9310cea245aa2acefb114a5014aa387611e265152af1c917287e2b64a17891d123205345fa8bdb170e3dd4af191a900fe020ca3c89111de6452aaf1c91d122e57f408a80ed26fa24448b196c72bc64d92730c12321fd5a6e49996d92ea25cc4aca89130e6a5b644999081238a5cc48b09751122e519ca4b891d291e3e0449493132ac224640a691131fa640bc07d8f3501aa0cfc19d93272d36045408e91a926aa43fc0448e611d0a458c766cea31ec13cd63378930aac3245c3398930a47b3dd4b79ca9715325bcc2808f5ead37247448c814d253e048c08a969b26a95b66ba896d908c624cab64d05b201556d632385d4adb35d44a338931109a21244258dbf1b5e244c5c389172e6247ecb6c891d183a56d491d96c90e6a1cec39480d510f235444928cad08c64eac494860b0c1a2d5462a923d264e49040e7891b17e63c9ca2d958b2ac23bec83d9405104219d4a1f8f34aac32abc48d8f2729e6552491e884d1232557ca9b93f717b621244258ebb2ac23d7ca149349279a01fc0448f6328ee3b34a3c8f7d1e964414950929919264a8cac394faad9356d491d96d9123a5d44a338931109a24644258913122e5cc4b64891b1f8a035449481a70c1a20dc3ea932723ae55bca3e55619236212c75d884d1232557c7d895611e0951f64249731218a530c993924123ae50a4a3e54c3a0de4bfab64c92928ce24c442697511232067cb6c891d122e073cada923b0c1a035499355b5adb2519c498884d123221246df8daf12265d4448b973123f656d439a873b01aa2224b648463125240fc9d591bd298650fc40c974b0cea19bc91e8c5515b22fcc48d873b195a1cd46a88889109a2124aaf8b87122e54dc4888aaf1e4e24749fb8c1d17b6168ca9b8fdb16aa4036253900cae9730744268bdb170e245c42489192d9240fca1f94c3195a24946a8891d27ee212caaf819f039e053494f8fb12506)) (q (ReplayFast.packedGroup 6 0x24949088927298a3d9c051954902460b248e194e0a42324cc48b86f522be44e441394291db2141c90896069fff246448e891f034e5d4483794f7122615dc87389332e3e3f042b89623126224a4a9391c51ffe53147b3809f014a06bcaa495fd01da048c9148f771222557cb8e92230f3e1e94b5a90411e12460c7d2910f104a397ca70974709523da49ad4fff92325d440d389172c4624c44949527238a249c8af8fff2e2b557ca7395ad23d224427ffc91712322474ba881a7124e457c498876d126615dc4d6962320de24a4a93971d239a235c8f4891101da3f5c0ab92f5035e484c98585111d760cd47ff9715232947a6493876d0dea24cc48b8f4509964d7497686af0d6241747ab93489edb3db4498866f122d3db67b6891912521f9c49781ab0ba6471449897512a4e47a47d6808900fe5b848fc891327725c4c7bc93751eba5c74b0f51e9923e24c448e89290fce24bc8f4892701aa24640d597512c423f0409394d71ecd47a649487e7125e247c3f085d30b9e035448c81ab123a5d44b1090e71f82049c499914f23d13db67b6857f12253db6837891912521f9c49781ab0fd624943f085d30b9e172c3ec891d12625d4448f962121ce3f04a569623024e245c49991e9124e4bf4a6b96c91ece3eb48f889130a0e140c2be92e723061bbc3ca8937230a3db4a5d8f849ecf3f5ca36c1af298947a648b8929123224c437a876d22be57a48f4946d1f5a020ca11546d9232430c7eb955f28da3d9ab55c9270dea5aaab77d1c50fce4d4ab17c1cf2c5d52ee48f9751115252ec8fc906f1f8153960ea914f297653944994f858bae536aaa4c919014a06bc8b183bb2c955ba68f6909e9c3f045448d8e1f1fa55b9e343868524e158160ea914f2c095b8e80f8f931aaa4adc9dad701276a40729bcd05927f9387e48e83d31c3d5816499891b10ca212c7d8905d2c09387e1e891631d46387c9b253b9a7724de2b70d27512254ace8a881f726b1406e96f8ccd255f37e4b8095e7abce4e429eacb6d27a93fee7fd92aea7234e449574f939ff63e4ab76d3911f25407680e96ecadd75bac80d4df19be24acab6fd6eb256548ae9158b62a01f48ac5b056ddadba2d82967d2cf201d408681096dea03f407cb704f8b9f165b8a80dd01b2dcd4ace95996e6a0334064b7452b1a5625ba2803d0072a913e9e48a8fa7261542d685a891eab87570c48855bda38e56f2b8dd71b12294746b9891d0aaff060cabf5737ae6e246ab8ad715125d564e4bb9592ad2f19ccb4b564bac962462afbd5f7126149e693c8928a96352c449450cfa19e244aaf5d5eb125d5cceb9989129f573eac48c4f099e1224c28d4d1a9123149169228914ad8f1324b6356b5ad6a2452a8fce752a3d59deb3b8930a04f117481354f9a9f2247aa7dd031073537eeab6828e9de713e477951f1a3e2244a983c301260d502e79b940a9c2b38546fd570dae1a24c2819d033122941c691d9070a7fb4ff44975375aabe4dd2b34d66912315896aaf9624a41b42bc90654b18fba202c92c4ff3994a3fcaa79c925195a5364794571ba32a514ab72cebb0a5d3e2649888a52de148de6f892b32dce2fac86c92b9246e5b8c6518cbd2dba2d845bd92b12dd22f9c84692a71f125b9464f8cb919ae402495d92d1271a3ebc6a8971b2aca53ccae79549196a2d14a588c9aa58347c4987872b240d55966a195bf1a895bc63b091cc9de71cbc7795303847e4c0a80acb552dba2d84b7592b32dce2fac5a28b5d16fa4ac4b748be7258a2ddc80a96f117c64b1c95f92372dc64b84967956525823e24b728ca5197a402496192d1271a4b54a7d8f8529b25bbc7ae8ca12e123de4a7450cf8e6a4c3a8fcc91323e24c3c3958ebaac33244cb228ebb0e6647c4492961925f948f691e96c29f1f32f4a7e8caca5bb4b747c791f8ac1724cc432960b2a7953a696b8f5f29d2433a82ec93309fe3aec835905c9ecf4bd40c58f66a1f343e47b191891fe94f8e3ca917ca027404cb6f4f65a46e5b8a991c92f06ea4c8a8a5c8a51146452ab83ccb52e0d53a6a748910a8cf24a437d9602aea35d44a33846d125d560eb219582ac2f03b4b0b51f1a3e226b473354239222245ca1184cb2d4d516eba3959eaa2b246c8ad95151ec14c1e0449306a00b5c844885467aea211b4a3353d78e6a5ccc494893310ca22843ee93d72e3a24c448b8ebb2c8a47c42be84a1200a460c377879b0f2a3c24a9e94bf0d0a5746b648936a00b245c7a28f35ad924b9ab6cd56d21fd5a6e2878f5e9d9b246c48e8919253e489c0a680eb01de02d48178eccad935b2448b5467922e519c49889292d3619cc48c569bad36246cb6c9731293a519c49889172ea2069c489969b12365b64b98846301aa24cca4b8865123a3d3489292ef0e5e3cd491d860d106e4c9c8eb9241114a52ec8a5cebb28523d8a79ac9172e625b64a3389312ea23cd42318933292e3074b4d8bf3170e244c48d886525de50fc6f892b32dce4e0486d91250fce2d5448e93f7275e3d3439791fb1b7e36bc9d58d5121a632b4793914b15b24014aa4922b16c22dec95896e917da436495c92bd0ce619bc5ed8c5517ce48dc84696e3254e4e347c496e5194a32f4ae8924128b6562c7b1942909fe2abca0296ceaba3245ca3389312e62244cb6c969b12363e64ba88f3508c624cc43292ef1e9a) (q (ReplayFast.packedGroup 6 0x571e48d89130e6a549c48c857f2b8e532c48e841508265cd407580ef122e4a0c4dd962ea507246c8ad8919029a0684a8a8fd326fa4584aaf964cae6b246448d81a123524554a1d8fad26ee58bc838930ea997197448b55c79252244c2bf891912360684a93975105fa571c07789170c1a532c48e814d2c5e5cd421d92832e915cd648d857f1232245c306891d2c5e0534ba8952701de06841e0973527735d248ab54cb8cba245aae3c9130afe246448d81a10e6a549cae3891d235205348aa8fad0112557c1da9377261e41c4b1794caab8f197448b5743aabe0ed4b3050c185e64302aa2c9132a8a5d0a7c3cf872b8d535666294d4a5834a5489a4e1f81f6517ab47d2f3261d5766254930eaa4f549c4988665122d3b3648f97511232067c0ee9324a25f15249885055a7fa4c8482a89249f634ebc7fe8abf157a02a4aa95743a3e25d0c8a64f69998e0964662571596ee48b4ac3947b2e49549e49489312a4e244c498973512325c5448d81a1123a05344989751123e53dc93381cf1ed224bc39a8fb11f5a022405a94c3221644bc76695d922c247348898769240d3b364978735123a246448d81cf1f623eb4a618089034205340b781151d9a42c48b0884b240d3ec64978919123606840a691a91f620454b474f69aea2246448e891b24ce48ec48f81a129ee41bc0e796db12220534b458f691f5a022405a8ea31c3e506c1dc915b21624b0497984a70269387e48d81a1123a05340778e1e9ed3246c48e891f039e5d4448c92670342053491391a907720eec70f571592265c5448b866f12615c5648c97150e6a24bcba881ab1ed248ec8a14f69923a246448f97150e6a24bcba881ab1ed203548734f6992325c5439989251ed226b439a892f2ea206ac9dc837d26a6557c48b8fb5124e4bf44948931123a247ca938fb707765944392872b12665c7475d8f5f24463dc473392f3094e5c4ca709163297a3d7474792872c424c94b0c943901a207440b792991be64c04128841b293238cc9b3528792621e8c943571592525c5479a860d122d3cd648c971524765d4448f81a722855c56b8a8931119624644988f35034e247c33789169e6b3cd4498866f122d592628384a122993cd67b48929123a5d4448f8f3521c224cc06a90e69e6b24c44948f691e6a5924493891d2e2a5b84425887b123e2464ba8930724ce4c948a781d52c0a41747d692fea60f212cb45955f2ea2246494394672ada2494983962d1f5a01fc987964525e63de47ae82c9288e101ab16c91f2abe2464ba892272c0a03547e056e1aea2450cb8a955f2ea224c44948f69123e4a1c37d927f12495c5648b97150cde24c2b8ac9191ed2446c0d597512e2a48ec8a157159ed2246488d81ab123a247cba897151142219449980d521cd5c567b4911b123224c4494891f2a4e5a2c79a81ab2c92249cb8a8fad1f8e5b8498792f301aa58b2b8acf69223624644988929123e549cb458f350356592449380d52e295926ba886f5250e450a79ac919126215fc48f81a72ea23da4b8f87a5250d3da64948f6912323cd40d3891f0c1a245a847c75d0eda1da484789272c92591279acf6912523cd430689169e6b3da491d975122853da67b489310cde245a7b4c9192ea224c448e8929123e069c7b4892f0fba1f544898f3510ee212c7b6873523f23eb4b2295bb01aa439aaddc75d12661dfc45295ba9edb247c837962329ee439c82e893328524f068a593c0a3f3246448e891f034e244c79a955f125e24c4ba892272c0a03547e04f359232247448f81a72ea23e0449980d521cd3da648c8f691226247c8e297511e6a47e4aaf888b2ac63f1c93f8924a3f3246448e891f034e5d448fc80d521cd47e648f80d512323da4489808312223eb479a8931123a24a448f952712665c748fc84a5094212a49798917034e3db48e2975129ee3f048a78fff2c5a1f743ea887f11264f5cb9987691e124ba47b194bf090e5b249ae85d72c0d58b648f891d1232069cba88fc103a658840a48925122e0bec93f82d12ad20a1ca53816f29c2396c09a8e332c5a37cca4c4f3592323da4489808312223eb4498891d1252247ca9381a72ea241bc4d6857d0ae2439c8ee89331e6a24947e1955f111649fa7e1c929123224c448e891f2a4e244c2be85712ea2069cb8f906f21ce24cc48b891112621e7c3d28f092c66460ca5f92e72d9212f47998fc29e6b245c3ef959f0fae44d42d18f349fff24cc48b8931124e1db48af91cd11ae47a27b4c91f01aa245c7b48fff123a246448f81a7122624c44949527238a5d44a7b962121ce3f040a4814b1266453c0e9971511161f944498fb72e3a2494a6292fd2a923ddc91191f92e661294b5a57159232247c0d397511f82245c498891d2e2a557c91481af0cea5312b8ac919123e069cba8891d21ce58847e08933122e244c49889292a4e3edcb8e94c51ece552407681231eee244491191f90952249416497152ad15c4e9dc97132e2b397ca704f69923e035449889270eda24a437a8fff123a246448f81a71226549cba894f721ce3f048a791831ed25c548e64f699266249c3b686f51232236c46b87a923d21cac488905d01da484c97a8fd69fff247448c891f034e244c49889292a4e5d4483796230aee15f42b8971f29ee439c7e081490296074c7ff96b5a38a1f743ea887f0fca) (ReplayFast.packedGroup 6 0x2fac86c92b91eca402486d92d1122250bc811923b03f2048c092812728ce49d4a5e928316aa32b456c94131b82428c04496dd271a3a545578b7b25323ec495894012e762f9c6518b45211a32f45ae92a71f5e4facb7d9489193e326ca168cb9196a335c669901325be37e4a408ccd2e0248d46ab9391275636bc1e882d1080d5206662948104b651147ae501baea22494a33923b2285537e48c97512b8e247c48d81a101aa3f0293ac663122d4a2e492822f25154c2648c891b03423c6c86191672a6e2444ae3891f12261cd4494930924ea537c9de901b03ba55fc499923b2ce24f6a80dd5c7123e246448d81a12ea203547e054dfa9be246448d81a11e364c248b395c7123e249c80d818501aa2464ba889292b8e245cb15891b0342430c489873524ea3eb498e8fef026a4bcc987501b9232246c0d095c7123e5d4406a8fc0a9bf571c48f80d51b5e246ca1789190342549c78d90c312261cd4984927516aa5b7417e8089155e3ec48b395c718aa2fd45ed90092596247cb1d8c1b21b64b44ba8931d1f8253e491d81490296245c5c381872aae24ccacd8df1152e519c5bd8beb124a32b495890d917ce4ae48468f65254e4e34b7d8ca5197a3ebcb938b4516ba4faca448ca11972335ca6f93dba07e245c49489192a4e246c0d095371222571c9ed54df9266525448c81a122ce06140ed9527029e5d44811892719be513433290131b82428c9d58e951ec24aaca008135193600dc65a94df19a6406a984cf1b261257ac4935309922e24a44099308abd757ac48c95272b8e247cba8891b03423c6ca9b891120de244cb8f923b29f224ccb89814b122e459c965940d030a06240ec81db2c4615dc49490c3011205440a790492c56519cb458665124a101c851944d05923a547ae8f611ce64c4402791ed25c620a48dd91bcabd7246448d81a11e36549cba8891325965034ae3906f29f25c7c91d891f2c4624a48249557261257ac3d2879924b221dc9a753099232549c48d81a12b8e41bca7c893312265d44b8f923b207e245c494953712224f6e48f86f52962556c7db55ebab8e315448c95272ea2245c5fa92cb123e3c6cb1d8bdb170e246ca1781a1218602245578fb1122615dc56c973b168a41bca7c89330e6a24a4af58b5516ba4faca44971f24765034aab9467195a249481f8daf1836566ca9b89112e26459c0c4814f2046249ca2686651b82428c9d58e950f4a3d8495593db24b13c6e48c8f1b12360684ae380ed122257f4a9383b502de247c49480d527c7247c48c97511f82555c9414f1bab8e247c06a89192a4e244c48d95c7123e4b2c49489170e6a557c1da904903425d447e094f92d0e4904aab893328ce57ac4928f1b27c63d148c1879722f94f8e48c891b0342571c48f9527076a5d447e095571252244c96589172d0e557c39a94f9126657aca3389251e360efc21393e3207e26e47db89270cc60f04a16842925064d747d681671f4a4c449848e731d42456c8b0917f21f54f8e49492cb2a4e24641da8429084e557cae3891f1236068448987352ea241bca06857d0ae2588cb8f94f92aae245c91d893328ce40fcaf589251e364f8cb8e8fad01061e9492c91830fba209441390fd21065b24948935d1f6e24dc7d28927094250b49319242a7c716dc2d193e2a597571c48f891912360684a93975125962474a7b9267029a073c88591a1016a02947eb903d022a0f049be8f5ca5974b2c48b95272ea20bf43329096a97b199448b57139252245c1829601124e40fc4dc8fb6a5972464a93891b2b8e247cba881a1259657f4076891102de24a417e891722b20354941c9172a365a1c75f571d922e247c48c95272ea241bcb8f8fc12a3648ecaab8ebf93724d72965d2cb2a4e5d4417e90970cca245a965d2cb1251565e818959722ad4b2ea93891b2b8e4b2c48b8ebf05fa5d448ac866522ae5c749414ebf92320684ba8923b22855c7648c9527076a557c48995c10e6a500c94687dd21064c4c49287e726ee0efcae3891f12360684b8e924103ba3c6c7db8927072a456cb36813503f24bcca27930f1d7e546c27c922326ba41ac45a8f4522f95c7648c891f12360684ba880d51f813ede8af881920394a0ea9389192b8e246c48f81a112660354a7c501d899652fc9ae4f1b9232244497e94cb1e36249a965d5c7123e246448d81a11226549cba8906f2e3e53e448b923b125224cc9659537122219944dc9097060a5804493915f09963d149ae52cb9232549cba895c7122e566c48d81a120de53e449994f71836364c49489132e3e48ec2bb8ad9170e3f0448f962318aa50bc5fa873520462f6caaf83b5077e0f049bb928d22c2500c98995eb1b5e555c3ee8925195a2d5484194cb122219946e0946327c63dcca6985a3272e4d74b9d84cb168a249c5ae8305155e4fac8ab9489072a4f6c7b053e3926624a484c913921fa22cc9f153db970e37c45f590d925723d94a1796dd16f64ac45f3908d254e5bec6528cbd194232e466b915b2012436c968938d1f5e24a43ee94950aee2b6448b857d2802326c65a8cd320421e948c19139105220944138f4525c65b2411793db2da64b2aa65c9190342532aac4c3972b114b2ea1792e12e4a4ec491c93b325ae3dcc8ad8f612136500401c8f8329a64edc965901f203a37e4af354cb810600e47eb81850269)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103494b9161078224a448b930903aa5b2c8b5921ea613549c48e8933081a5d4448c891f0c1a4d648a895e52d9645aa7a9d06f0afe247c0d390e6a8632464a1889171ea6069ca9b891101aa4c227a9c65d123d4c269848929122e204ca1886f51226571c39a89192a4e5d449de84cb1ea60bf432e891f034e5a1c7e094b11f6a457c3ea90830cca198c7db935d203a425ca0989332bfa3d54223840b218655140449187298a3d727a9c9172612132c494881328621bd448995c70e6a2464a9397510afe15dc2be8571123e069cb11968729623ed48af87d5210619947db935d203a24ccafe8f55103a3d4c40d94f921d2459c861931325ea47748519357126e151c2a285412622507413587672d5555163ad87671d765512a18d431122e197406a891ea863244caaf95c71232549c1da8f81126624a486989250e6a4a343ee87e71f32500c9bb83bf26121bd4ba882fd122e204c841865d22f6247c0d394f91f8243a4b43924122be4d7433195fd2862244497e808300723f5ca94930b026a388c70b96431fba4d040af84ff27465acc8c092ed1eaa087c84c90dd1db637ac70a54319252244cae3955f1232549c1da90d32862245c32e8f811266247c0d390e90e6a4a343ee94032ea20bf4984917b10265a1c332908326ba57f4331915f1f8249048b083c10dea407440f8f551ea63e9c997918709121abc245875b2dc93e9eae38fa72a4d50c6489955f2b8e2464a9383b51f0224cc49490d3124a1cd494687dd0fce3e64a019377077e4c2437a97510afe15dc48f8917034e59c4b1190832d0e53e4874915f2862244497e808301da00e47eb9529026a388cb21934109fe5acc17e917b26164d748c092ed1c2e3d5410f8fdd213243740af8edb1bd64e8c70a54319252244cae3955f1232549c1da90d30afe3e04499891f034e43a439a928d0fba500cba88fc12612245cb43915f2106588cb38857722c20f0437a84cb203a4d7440f8f551ea61994afe93131f4e4cbc8c384890d5e122c3ad8ebb23e13e9e499892512325d447d3807f22d64cc4a62840b1eb93e9e49291012a5209ac9ab91571f4e111ca625313a15e0c148c05309a612035449489192a4e249c98489170cba069c989953712225d4418294312d0e4c74a338925259a57f4092812324ea4a0ca0980890cca26e484b90a326ba3a547d29299262239cc7ae822f058a5382966c9192a4e249c48995c72612245cba88929259a197498983052862069cb4394671f82490498e81492a6e244439a91672186062c0d98fad011201fc8ee930f2e6612943329097214626e48248e952732530c4998fe71e8a4b4a966c9192a4e244cae389272612069c989953712225d444948305122e50c4837857f0aee5c7cb4394131f82519c49292cd2bfa049409181152506022433289b9212e428c9ae90491d2a3e9494c93111ce63d7411794e11caa4b8c222953f105224ca966c9192a4e5d44493892926260c1448995c72612245ca1881a720de5a1ca3389250afe3f042bb94130ae215f4a9b89110e6a430c04491dd259a0df43329097209255344998fe7104a3d14973946f20155536220840b2a994b3648c95272ea2249c4949313060a244cae39309122e50c40d3906f2d0e519c2bf8fc122ce062c0d987352186477404492f52e3e05242bb94132c4615c42be95371222199484b90a320923a549cc94c312663f9c7c090e1296a3d1479892cca9872494493840b1eba5316a1682c5069d4c4e48c9527124e4c2448b81a71252557c1da9313124a4bf432e94c52bfa05bc06a93e2a29b45344cf94c2a98b571c48989291232549c9848917298a1cd494687dd076a557ca019083077e5cf43f3944b26263e044998eff22c24ddc1e08f2701aa2f6c5aa8919124e2494ba89023240224cc6d78917034e0c1466f8d9312525a1c32e8c5529f24c747e090e917e605240a58b872482078caab8c1b0cca198c6e08ad9254a3fd4b8e973b168a2d749f59489285a5354824840b088e45caa6accad17b62d54b6e8b7b25622f9c84692a72df6328465c96eb17d6436495c8f65194a32f480490db25a24e3448c8305231e2b6449289332ea2455c1ca94d51f5a01fc8cc930f155e4cc41a792f3058a04d4a4096d31d1a4ad47b08cb51c4a3fc47fb54d5a20237d412e91b129a95c765578ffca98b246449389131252549c1da955f2626249497e9309034e15fca6295fd02de5c72a62c9130afe2464a9395c7124e4c240d383b52abe3e04499906f21d20efc4948735251a1f74a0197512626245c7e09557124a420cb4396230aee45841e08305298a41242058447285a45ce1a782c51eba01fc8b9952926ad53162bf8919124e4c240d3893320de5d4449489171f82555c49292fd2d0e1e948c194c5233252bc99854c58aee15fc83789332ea23f5cb8e94c5297e385c40f96a0a613247c32e8916ab8f2464ba8891b0342571c48f9309123a0354a7b530992324c2448b95271236068478d92cb2b8e5d4449494df0dea204c766893327b648ec8a14ecd9232246c0d095371222245c2658929102657f448f8ecd081248ec94c94b126ba3df4aad54dfab8e5d4448c891b0342450c48c891b0342571ca938f1b2a6e4c24afe9751122e24a4493962b123e537c0ee89332036525466f82fd18aa4b2cb1d8c1b17ea2f6cacd8b871be2) (ReplayFast.packedGroup 6 0x45848a7893311fe24a2aa1c92f121a247a8a7c929229e550c492968b2ea2504c48c9319081243048b08907121e24bc48f81ab06fa552c990807f078e4a64861514fa2c224144945543a8265d448519543215e24a4493941312324584483892f035654dc48b8911102652a2a09c9192d1645841da892f120e24a2b71d3b72dc55a2e8b08931120a24a2a93cb6f16da561cb9751619232458449781ab2a4d5a2648e814d039e5a22a93d52724765d448a189171376549ea938928a61324641da865d123a489c984891aaa4f2464a939161125e0ed4ba889172c565a2c9a9833d282557ee1ca95faa8272464a939161125e0ed4a9b8911122e5d44b15968b2b4e504cab182fd229e3f047da8fad123e244c98784a924fe24927dac919076a5d44861903d2a3657f475f891d0362552484b86752615453ea9397511232458449783b5122e58acb4582fd2b4e54dc4889431011201fc7ae952705fa5d4448c9161125e0ed432e891d082a19bc84b5431a18640f4a8d95fd286158aeb158813124d5c7e20a8e73123a5c7c98854139232458449797512826453c4895413922e2464a939161125e06ac1da9537122241bcba8923b122615fc2bb857d0ae2247cb1189292826249c2658fb522be204c37a91c51e7a56b482a95a726a63d4c49988271e8a20947db8ebf123a58047aa97470d62249475992ed059e3eb485794529eab43f47ab8ee322d13d4e79e906f2ea245844978919035615fc7e089172a4e0ed4a9b89111ea6110448e8ebf297e5a4c7aa9313212d504e83789192a4e244c2bf89292ea2458449781ab123e588c7e085772476245c1da83052c56504c82a8fef20b2569cb20844b1c6a2474a3696292a9202247ae95ab082a231c21d934f04ba1e1c9b34e359232549c8b0892f03560ed4a9b8911122e41bc489857f12525d4448f96232476415482c8fc1089638d47a28fef2b4e15dca098ebf25063e9404493111eba39cc3329096ac834584497891903565d44a9383b5122615fc8378929122e58ac7f783051f8224ccb499640a29f41bc2bf9620a4d30b24934571f9f4a3afa912c919033e4892b00c91f033e53dab04d609123d50c675f866d0cde247498581c1212d571e78392ec9d7f3afc48b5109922e169c9414fb592521bd4a9cd67124b1458649491612a7224647da81a72ea248ec8a15161aea22464a939161122e0bf488495392b8e50c448e9601081a24cc43290491f6a069ca9b8911207e5c7c49386f522be52c4b2a80d51f6e3b8cba894f71f82453c90e571faa4e50c448e9601081a24ccba8891922c2245cb8f89130e6a0bf4884903f2a7241247da81a72a6e2444ae38e55263a4c948a6914f0a0613fca1e4e559232549cba8916105fa245c884946728622474b00840d126654e4209841520923ed40d38e5501aa3f02a1ec7352c9224cc43291d5269e209c4128f45287a56248354e55924a24640d381b123ae459cb258829024604540929299045e538472a92e2a21340c440890a2aa73549ca18891d2c02103449995c710ca4124928934f0f0a2464ba889130e6a458448b866f2a7240c47da81a72a6e24448848f45104a209c410860d2e3e519c91189270dea132c76294b1094a1284ae852239232549c48987352b8e50c448e91611f6a5c7c17e9601081a24cc43289170c1a49443369049221220844138825034e54dc4888f452ea219bca9c9031269e1dfc3c287812446477420980d5124a24640d397510422074c0e881b10372459c988930f01d64a64029804f04ce098c97992ab2dd1477648c81a72a6e2444101941723ba5914ac4d30f094a24dcb6487dd10a22282b00d75112323ed40d396012286571cb00958910ca244ca9382fd2ea2245c48c915922c2425c7da81a72a6e2444a18891d247640fca3389252a760354a7b8fc1211e453c49391e922bd423eae3958910ca5c7c48987352a4e0bf4ba88917123245648b090971f6a069ca9b8911286224747e0914f2ca63eb48ee8f8d261e5ccc97f908f094a417442588a125d21f7424484872d924d744638eecaca719d4a36553baea224647da81a72862247406a90e6ab135d4448c8fb5034e50c448e893301aa439ab00d52705fa5d4448b91610cde425ab8fc9171232549c8b08fb5034e54dc4889431123a244cae387352ea241bc2bf85770afa15c47a996232e3e53dc7e08933247624a4b009589282e41248ee91d724c24b9c4108f450f2a1e44a9d96532d91562648c95271226571c7da906f0afa15c4ba89431123a3d4c0d396230afe53dcb8f923b2c0224cc4328929122e4584a9b8911212e456471a91e912325d444899431123a3d4c7da81a72a4e588c837857f2e3e48ecae3893310ca245c494857d0ae253dcb0091591c6a519c81f91610876425c7e081d3029605242bb953712221cd4ac4839528da02248ee963d22ce57f497396c911a248463ee88a09c6b4d443ca9182ac7b249471d893310ca1cd497a8155035e4f34b1e8f6125564c4482e804f04ba099c131884b23da40a494b909f0592576c01b8f5d25c624d471a9366a8db51b491456019266219449483052c02249c81f86f5296248427dac9132b8e245cba8952722c2247c2bf8929123e0bf430693098cde4d6492890969d1740dc7459334a2c32464ba8891328622474aaf95c72a4e0ed47c089331ea6)) (q (ReplayFast.packedGroup 6 0x3f048b09143122e31541e082fd2c1243a448d8bf310ca440c48189d32dee24949f7831326fe3992b7bc919034e0f0417e96f706264dfc73256f792320ed46d792011b824a9460d8bdb170e2474acd8df117d6436495c8f652012436c96891612196052cba881a712525a1c7eb8d93077e557c17e8d51068e4fbc1a48cab271a244c7938e171ca62abc6488ffd2e4e328c8078cbd16f63ebc9588be7211a4a9cb7d8c9f1972335cb518409088a51ec6c48b451fea2d74ae793eb2ded5a8eab6892922b2455c99896a325f638c48ec90e49c2f4584ba882fd068e4fbc48c83c1077e4dfc70b56a392524564b519330a1cb3dcc71490e525263e74131934a9c2f55b449491012616385c7ae840b2cee456499882631c6247647ced4fb1f3a37ea881c919272a5d4448b83b50782557c8b082fd220624949f7831326fe3992779d395122e458417e97511de624a28a3cf5f09e6451a779c919076a0f04aaf904b124a4fbc77989332e86246c8d4865d12394dbe73291771f7d3bce48c8ee706263bcc0d3936f123a19b4a294ef392323f5c0ab865d1239412e4849102a31b24a492c91bd2ada3d1475f8fa509924882b36c1a12cd952ae7fa91f3a54a4802732cfd7261639948f9502387825d0c7738932a7574eac8115463a8c6408a900d20120453fb67f69022a72b24649ca94ab034e247a9f4c7db27d15076adf8344aa8f50ac49254ab926219bc48b520f92261cec9075395a72a247cba8891901aa3f049209143247624c448b95a5122652aca9b89111252240caa3891b2ca6507497a91672bfa19d48c68933207e21949df904b124e3bcc265935d1dc64f0442493fea09724cc432890322c20354ba8891905f6412caba83431f7e3e949bd924d26ba0c3c771934f2c163d8c45e9210a77f246c4328929120648ec81f956d285a4efc8c1892725de20647aa901ca31b5d44b49541d926252ac4898917272a5d448b0891f01aa2464ad2914324763f04a9b89112a8e594c48d892912064904a598933207e4f3427f94590cca19d448e941d124e3bcc9de8ebb231a3de493091912499507648d8933279a13fc432890322c20354ba8891905f6412caba83431f7e3e949bd924d1ef20c3ca0e960b2a7a212ca5f88a126ba1f747aa54599252240cab694591e8a460aa59c91f2ea20354b495653923624a4481953712225d448b0891f01aa24647e09241228648ecad290c3207a57f433a92f528b25a4c3328933123a4f34b298157035e13fc493930b1de64ef48ca918d23224982a2cc91b1252240cab6942d28b2460c49387dd09964d74b498f57296624caaa3d48f123d4e5648b866f126147ee7d4834ca95724c4a558903125152ae48c94ab2bfa244c49891fb123e458406a89172b4a557cba88fc1291e49048a1923b272a0fdc49493bf068642bc17d9547124e5a4c499903f229603b4488514b92363bcc9ff914aa77f24a4afe8917247655b4a16918324b2249c43f90730cca247407690e7122224cc2658f5526b952ae49891fb123e24648b080d5122e5694aaf97511f82523c48d89132482450c91d939507ea0fdc1dc892929563f5c03f808312224efc1a183452aee42bc17d919512663c244938317207e219480e94bf26a24ffc7aa53bf9232020c488893101aa5694a47891b248248ecab6942d277e460c92c892710fe5bc47798ebb23464d244998edf2ca952ae498891922c20354ad2948f1236490491d975125ea4efc1a18345215e0becaa394ab124e5a4ca38891d2d4a24cc0ab93cd232a3aec72c8ef3238e24429dfc9291236490491d89312ada50b492c892710fe517483987e52de245a49099643124a3aec09a8ef3277d534639d89249f53035483789192cb24d6448e917102ae3ea28fdc9310cde245ab78c93128e25bc29cac9292ea24e5491d91430c1a245a9cad39501aa47ec48b5395a0462abc48989311252240c6d7955f1b7e45846a897511232245c40891fb272a31547e09241291e2e1c48d8f271f32434c4928cad29a201fc04189112706249cb668ef315b2468c49993ab207e525c7c488651ebe3aec7a6912525de5b44a71914b21fa47528d1d7512d254e0e8b09751050e4e0c8d1926f20555346811955f122624c44948903102247ecba88919272a3f04a47891b21a632b44928f991e4e2e1c9208c55155e36bc6df91611aa25344b668ad92d1624cc9d5903f292e3e244328f4d224a4bbcb68872f26f6452c7af8ebb239a47547b894e325125952b45c9312ea25a4aa68c93122c25d444939535058a390ca685543a8fe4a3a8fdc9310cde247a811d0232e6247eab75cb7b2dd548ae5a2922a9e53328c95392d5197a5beca448faf193e3ca28b0d1611232550cb45893311fe24a2aa1c1ab034e550ab45d68b218252a49fe91612ea224a44879142a7fb24a48b08fb5125e5d449fe83c924762464a9b8911229e40c44878905123e3cf4aa5964b122e01fc0ab90c3123a57f4ad08ebf072a5a7aa54d4a912524584ba8890f123e035498e54a9a2c23ed4497914f2d16249448c90c12a6e2444ba88929120a245ca548f3d2b4242b4044807f1eba0f248209280ab4324bc09295a125313cf6179840b212d52a681883951d2a52a485790969f6b241c49450c192325a2c8b083b5125e241c4945413922203b4098568ba2c224c44828928a29f) (ReplayFast.packedGroup 6 0x3f4c8ad841327715996b3289091251599648b89bb2abe24649ca83b51e9a416448b8ef302de0f0407580ef22c20bf4ba896652e8624cc337866d0cba4c2c48e9163013e5c342068313204640c499892c112495996aaf8919272a0ed44898f4d20b2245c779816f01da24440b283c112de458417e97510cda1974880930b1bea247404e91631f7e3804b328283050a509c4944ef3922e45849ca82fd12325d4477989132866247c06a81a71f8254dc8619167228624a492089111f5a022403f92f5247658aca5988f913a6240c49990a3212e582487491991dce412448d891d068e24949de956d0952483c49392fb24064be413186a90d563d1c75d908326ae198c89754b3aea224649ca9161123e0354494962b034e450c91d916725ea430c044953712223f0492082fd2966428c84b9049036224748b28933207e463483987e52106249433193ef23c659847df917d285a206480e8926a2cb246403f808922c24e5417e975123323b9c1a389250fca4d82a59c9192ea245848a1923b123e03547e09241272a0bf4a59893322ca580448d945910ca0d1cb3088c721094596332891ca86750cc4848928a86750cc06a906f272a3bcc48b82fd2ea226ec994d3590cde445484b5433a86624244945433922e50cc3068928a8673bcc48c9395122650cc9948933122e0bf4ba88f1f22ca069c8b391712cc2440cb06909720921974842891d10ca5cd2881c66f122d598648c830f062e49328b2c65d123a506c48d867d26b219bcb064f1f9232245c8b0939505fa5d449f789251e3e19bcb065329923201fc044891722c24e5417e97511dce249478f866f2c1950cea198909125150ce7798919272a50cc48d90c303564ca448989172ea24594499966122e226ec8815165aea24e5417e89171de645943379096a207069c9ac88d12c193bce48b9161272a0bf448c97512abe0f041da8ef32206247c06a81a721e23f048a18929025a0484097814b20561f9c82c928d2102240c499960921d2246c48e93e92d463eb403f80831dce244c48889250b4e129cada920ead4724cc48c83c105fa5a8c189937f1cc95a8e48c8fd7126624a487883bf2abe458417e9751068e4fbc1a4956d124a5a8c20484451226385c2578e5324064b8c7b08f731c5244dc88490df21ba1a9c49351039de6440c4848928a2cb103432e891ca20724649ca928d0fce24a2779c919272a0ed46d783c12abe245c8b082fd1aa22f6c804975116aa3bcc03f816b28f22abc88189332102459448f8c5501aa41cc4948b87205623e4a4287e510ca50fc4928cad12362fd46f893ef29ee50bc7d88beb123a306cb6e90d921b62dec95c92d125623d94332866317ce4e346e08ad9211a4eacb9d92a7168a5bec5ae8ca527d632f4a448faf194253cc9268e6b1cd239b4b9c9157198a4c44b3f826b19b945969ca91031266459448c8ef302ce05ac7d683bf11fa5d0c48d911d20de035405a930f25e641c409a965926b2456c8a88ea2a23b24a488e955f12324e541da9103126623f47a690592e86246c8b28ef302ce05ac03f8fad0782245c825930f25e604c4ba781fd2cbe51fc32e9688ae9f245c30688fd272a0bf448c865d0cde4d64336974ea097557c48c9395076a412c6568925220624cc84087dd122e183488e9743123650bc47e940322ca3bcc0418911155e244c1e0807f28f2059c0b58b551b5e0efc17e9751235615d48ac96eb2cda04c47bf92f3213252fc34d8bf512362464557916100fe51e40418fad05fa3544ba88bdb18a619743378dc122ae3a645c3942327aa4eaab75d43f123650bc34d8d9317b65b74b758beb20122fd486c92c316f6246c7d88ad92e762d145ae8b7720322f9c84692bf257a458417e8d5118a63d949c6865d123a307495396fb194a32f4aa181e71c3a19bc6e09463170e5b3c54b8a992aa656dc04c830b26224ccc6ff9656a23b24649ca955f076a458417e975127de24948258928a2072464779808312222abc48993950782458403f947902d62d541da8daf077e557c48b82fd1aa22f6c80497512332440c48f8c5501aa24a46c98ee7068e0d24b0490e920564ef45c389251956246c5f9891d183621ac493911d0fca4a4c25488651e4e5cf4acd90db1e2e240c77f92011ffa5c9cb6e8b4516f65bac96886a91b824a945ae92b117d654b47fa8b7717ce436497096f9211a4ae43318be3254e3d9456c92db2df64e34b928ff2a2072464779919902d63eb49ca9751220641bc06a930f25e65c0c4848928ae0741bc48c83b52abe4ddc7a6813120b248ecb819358a20724648b08ef300fe4e541da83c12abe0bf47738925209624a2779c91712324e5477980d5123e440c4999743123646a432e891ca2073bcc06a891f22062424494550d8b6e5432881cef301aa247c48c9395076a0f04aaf89171e9a416488181a102c2246cba1936f123a10344dd80d5123e41bcba8935925665796af28313251d440eaaf8919272a0ed47a68ef30782245c7eb910312514dbe32e891ea207416406a891f20de4e54ba8860d26b23ea4b81d1152e053bce5aa8919272a0ed41e0955f122e458417e97511de6247c0d389291f825a1c815910312664594432908111f2246c3f2955729ee249448e93ef299624449f18f450cc64dba881c919272a0ed4aaf89292056416448f9751034e))) (q (q (ReplayFast.packedGroup 6 0x39ae48c9217123606849ca8ef3122657dc8d58df5111e39ac06a965926b224748a893c727925b040a695232c9939ae48c9395242e24a46fa891b034254dc48895f720923bcc43e888f22c24dec17e9751069239ac48b9639286202248cc96612c5e5b0484255f79bea5d449ca82fd212e19bc48b4df59de6485c4948913111e4e546fa91ab2bee035488a925126b2183448b5115a2c257dc06a8c53155e4e546fa842b1b8224647799217139e249449487e7122646ac1e0872f16aa1f743ea8d93112636bc656888f17b6246c5fa942f122e1834a1f965926b2247460e91152792103494c893328c62e1c91b55f7a72a37d4213842b123245847799217125241241e083bf10fa4dec17e9751069257dc48b962f24a21974336891d081a467418b934eac5f45847799217111e5d449bd939505fa183448c8349122646ac48d81a10cba19b448e8e3b082658bc8ce93e51cba50926fac919272a0f041df921712521f743ea8ef3139e2494447916126f60bf4ba889170c1a45646fa906f01aa5964337935922ae4544b6597490cfa24cc94a916b1ee60d3499a8f63103e45daba4c91d123606840a697489beb45849ca82fd2ea22464494891722b218341e08ef3242e273c49289130fba1f5443e888f26f60d0ca9a956d22ee249c8bd8df50cba19b448e8e3b1dce24cc89c867d10323ea40a696db1222407494d8f571dc647d432a85192c5d3ea67aa8ed926b937d68b0939505fa246448b97511de64dec90b89cf124a54d4493888f125218348ac834322ee55b41e083bf12261f7448d81a10cba19b4337891d1c76455c0a696db1dce5d2448889332c5e3d1489c85210a3a508aab3cd532acd4a56494893322d60d3499a956d050e4a5449396752305485e90b923b12325d446fa891f034e450a6fad2171252183448b52179232485c0448df501aa247c837939505fa5d44494902d26b259648a8891d1f5259949e392512792493448d814d122e19bcb6093b926520f7494c5665a2c237d406a891f1de641bc494902d26b24544b2c9217016a2464044937b272a0bf4ba8966523f6442a7d4cdf501aa247c8378929205a4d6448c9217272a05bc88a8fa8a773246c17e89192ea24ee290bcdf501aa247c8379395125240b49ac965922a2247490b92511236489c48e89191236053417e97512abe0efc1e083b50856449482c93b983424ee291bd401246d485e6fa80d5123e4e5417e97511f52425c33789169f534584779937b272a0bf4ba889191bea244c494902d01aa247cb32834d20de4d648a896592d961cec492955f077e0f041da916b1f524494499910b23ea416443288df016e485c48d93f9020e5c14b914df5a2c23bcc9bd939505fa5d4448c8343069255b46fa8e012332244c499966b1252249c47c9539125138067008df522c23bcc9bd939505fa5d441a1956d1232069c48b89291f823efc8e892592aae0ed4b154fbf9bea5d447008919034e3f048b093951252245c779937b05fa0d0cab6834922b2496448188f9212e24cc1e0966303aa2474489966b124e45ec75f95fd0cc63992700cdf522c23bcc9bd9751272a0bf41a1956d1252242492c9671124e59ac4894df5a2c23bcc9bd939505fa5d441a1956d0692246448f8df52332244c49988fd1252599492c93612356234c851935902de44526fac91f22c23bcc9bd9751272a0bf41a483431232245c336865d22024c2c6fa891d1c023efc20681c3282e06e40e089332abe0f041da91ad11fa49ec9194fbf923e4584779937b272a0bf4ba883432ccb55b4494890926c249644699156acf31994b3c8ebe9de7245c8b0939505fa2464ba88ef32bfa03b44b789112cca3efc48f914301aa24a409281151f82244c941808900fe4efc47c89031266428c84b965b088211149ef8e95249a394c9719298a77f2464afe896f01da24449ca891f12525d448b0914312264a0c03f80892c5603547e0923b05fa4efc851909722ca4124499918d123a4984868963b2cc24fcc9f79546a31b24a407689112bfa463475f92750fca3e94ab88925292248829dfc91f2ea224648b080d51f8249048a1939505fa5a4c463866512662474b009261277e59841a35283aea224649ca89292c56247c06a8fc105fa48a4941891d2c0206c4b2990969f7f3efc48489289f7f599448c8ef312de03bc48b939505fa5d447df906f01aa26ec337865d26b2428c84b891d22a23a5492893c72532246c85a814d2c9a0f7404493b89f7f599448c8ef301da244407595fd122e45849ca82fd2ea226ec337866d0cba428c84b891d20623a54b8f840d282e49344998fad1f7e244cab6942d2c1a3c7c4938fc7261e0c9472c917b124a4bcc9ae92ab22ee42748d99654accb246477980ed122225bcafe8917272a0bf4ba883c102de599448f914301aa24a491d8125022a3f04a8d924127c623e448189332c1243a448d891d1d7e40c48ac880d2cee41248e884090882111494c92e31efa394c89b90831eba188c331917526ad4f8e77989192ea225bcb328929123e03540b79395076a557c07689112bfa4f8c48e90e92c0224cc48d88651e995996b32890912515cde48d81eb2e6d5996b3289191de605949ca896f01de245c4dd955f12320ed47a6905901aa41bc1e082fd2ea259649ac866f22a24ee4ba192512bca24ca9dcc91d1236) (ReplayFast.packedGroup 6 0x481448e516192322f6cba891611aa24e544978db12ad2247c62a80d5035258847e0923b295a4734044807f010651e44898aaf1222245cad2919512623704aff952f05fa5054ab6892927ca0b1c16890412da632acb2d95ab1ce639bc9d789332756247460d8cc52e3e57f480085b71e8a459c5aa92fb238a4c840c4891b17e63c9c970892520122e1cacd8df117d64aec96890d925723d949c695b115b24c44b9d8263201e33749678b7b16ba59eab8fd71f09923afa9f2d28127ca0d228cad395125e46541688925125224648e68913010624449ca892f232a0b1c48b95a51f5a5d44ab4891f01aa588491d9693126623dc89a882110323d14a0796c70cca2472a07d13d26ba5afca075693922e24649ca892f2ea255a448f80d503525a4a8cad195122e4734a569395125e5d4448c9569123e458406a962103524d4c1a48343238a4664a465195922e24648e6807f295a4e5449797512ad2247c06a962103520bb48ca90412b4e4a04b0e91c507925236ab6893324fa23dc49451cda39a245cad2948d12324e544979569123e06a4a56903d218657f406a97511f82588491d95ff0362247475f8fa50cc644028e6d395125e47341668917291a24649ca892f2ad2247c0d494ad21865d4406a9621024a19d433294a4a39b24649ca892f2ad2247c0d494ad21865d4406a9621024a4d4aad2d4ad2ad2247c81895a5220d523648c9395125e55a448f81a9295a430c81e80d52ea2588417682fd126252340929352a91b245c820815729195296a52891ca95b24649ca892f076a24c41dd83b92abe5d44ab4891f01aa588491d81a91f8252b448b8929239a2474873893311ee3d9cafe816f02ca03b409286751222533c49384cb26ba529492d948f21160b1c1689549124a4a4ca6454a592324e544979569123e06a48b080d52ea2485ca29548fa72a5d4449789192ad2247c06a96211ece04940d4910f239a247487389331f82557c1da8931295a245c494948f12365a54afe923b01da24441dd816f0cea533c49384cb26ba23dc0919241215e0bb492d908b294a51d4ab694b926aa38fc747919b2b0a4a62a3ac9271252460c97686b11ea95296ab4891f01aa5d44a529474a99f24649ca892f2ad2247c0d4916101aa5d4417d9217299d3d9e48c9395125e0ed44989569123e06a4494975101aa473448e90e7126623dc7e0955f2c4252b448b948f247619d47b389272b1a5c6c0418913122253941688925226a3d14a0c54e5924e245c48c80831222132c03f8929272a24bcab4891f03525d448b080d521ce24cc47b891b1f824904b10923b2d2a443ca72961d2ada460cb19901d1eaa1ac497690af118659841a4571ba72a24bcba889192ad2247c06a9621247606a41da89311252473448e90e7126623dcaaf94ad1f82245ca4786751ece249cac6891b24823f5c97a8157035e5c6c98591212d2a443c85794b91f4a45a4a7292ed23064964b198f331ec63d5c76b935c9ecf24649ca892f2ad2247c0d4975101aa439c4998929122e588491d8fc105f63d9c8c78fad12223ef416382d12d8e249489a929321fa3d14b53913c9f7b24448b082fb12324e544979569123e06a4ba880d521ce24cc48d8929122e3f04920962124760d0ca9a956d25ee24947de91832b3e485cb4a8f451dc25b1c89e51cd9232245c9ca892f076a19944985475924e132ca3a548fa91e247aab4d395125e5d4448c9569239a57dc49882fd25923a54b1f95692ea224649ca892f2bee24c417e92c91d2a0ed48e681ab29ba459c0aa89170cba2472afbc66f122d4736ab4975112324e5449791cd126257dc48991ab076a06ac84495631f8e24928e6c66f122d496e85782fb24b64732afbd569272a24bcba889192bee259cb2792c91d2a54dcb1f9395125e2464b278931076a06ac8615537aad25d4448c9395125e57dc4b3964f259224c406a906f2a6e245c4948e950c1a246449783b503564a649909309078e55caa9bc919272a24bcb278931076a06ac861564f8cde245a744d3531d124a02afbd5f72ea2593c49882fd214640c44949395125e24640d595371222245c3069430abef19bc48b564fa72a24bc48c83b52c9e245ab0ed1612ea258741a1571b858e0b34b8d5217925e0b1c8878e5b06914226844892eaad355a4aff866f122d56368e2837d2b1957feba895fe9de7244c27f84eb1ccd55a648c9395125e0ed4b278916a9734e54497916105da41048ca97512ada52e41a289251cb655a29cad1612ea224649ca82fd1de64dec90b888f139e21f449295f7123e03541a183492a6a24a4ab689270fba069cb3891431f8248ec920891722f6517473289332d26111cb3183c1212d39968c1891712523ea489c5663a42e5d448b08ef326f64e5417e89cf124a57dc48f891901aa54d449381a7228648ec48b917b069243a4b31919926fe247473295fd2cf1517648c91612bee247c06a97511de64dec90b89cf124a54d4493888f272a0bf44949671068655b40d391432476460ca2e89171f821f743ea91c52c125804499891d1032463484194cb203a2442afbcef3242e223c9ca8929122657dc8d58e6b24a237d406a93590c1a245a6fad3952bee39ac92891611de6485c49490491bea21f49bd82fd2ea20d24b3089170cba19b48a4566192324664b30934e9cd724a4735860d122d)) (q (ReplayFast.packedGroup 6 0x19c417d96872abe5a0c1d983ed07d60fa4a4594a706860d2490b82632489529e488893305f623fca53929325ee0d3c72d924504ce40a487f8e331bd25262a53c93311fe0e541cb82fb20b24584a53916326223e941319093069e1e1c7aa9350a94f0bec72d83cf294e3d84ad29534a9170bec8b08055291656a47d68e5b242e529c47f92552a6a4bdc87e5245922a035492293111cda447aa64d0e7034e247a9b9c911009a4dcaaa4c039122213bc4895413895256bca09548f899203b44884e9baaf64582939d2730875396672c9590a9d753ac8228914ae9b3ff4b9d90072e9a2b62808c4f1202224529dad3b5122d4e1665c9384a7775a0c9a155a9ab5202149dd916305e64c42b39c92f10ca59caba6d04525c141de9da8916ad1f055c8b5549b8e5a526a8dfc919010246fa8a2c91302624514b4753b58cea19ccabc5465923e4904a32896b26494c9e48f819f039e499c4b59326a03f245433a89169c332a5c70c8a98a76f4edc80f93b520ed3c3683780d51e1a245277acef71dea244cacc930ea3b34bcc8e285d30261575e82b891ca1ab4b5c86a94f51839384e7af94b79e3a3c8c84255e7abce2afa9c2d3852e0d3abe99f8eaf27993a9e8f08ea72655561eac38916ace759cc49750c997b65a0c5ec5045957e51a455e57079946326c65e9706ab2732ec65c963519355596865956512655aa68579049118a425a816c91b039e50ea8ffd43b22155a361cb968ca4b7441cb3d573192365cc492d91ff205a068c48f8909125140b648d973124b647fc8168909125140b68168928a5f7133c976502d92365cc492d91ff123e07748168915120624c4992931b20de245c48989a70ce2198c48c891d1ece103482b9155029a42bc08a937d290e533498b4fa1861a3e82816d731125240b498d525bae62246c92d892f034a4bec48a95ab123e077406a931aa5f7496c497973125f65aa497d925b2e62246c49781a507964a041be89251252471448f81dd2b26245c822811f219252dc70995d71262102498c91d92e99575eb9888f72bae3a6a822d73126494bee48b86711231476691d89292e62204c37991d925f62754822525b9236496c48f81dd03465cc4a47931b122e049406a89150ce22454a0d86631239523e48d925b123e07740d197312649496e4848928a3ff47fc49754cfa5ea459a7b3c93107820bd482b541d85ea5072873d199122d56662749598a0af415c49854c7aa82531aa52d5652e573ff4b9d900f16f64ac45f3908d254e5bec5a28b5d16ee5be45f192db25aa52246508df117d6436495c8f6520124aec9688ca527123e3c7d794f32e12568cb95561d9dee4f84ab2967eabcf528455e56ad85ea0bac499916b2d5a3d72778d1c51da23bc492c53e7a7ce0d32a4ad2df276e5b8cb808d51256e5254af3548d929640f28ccc66d0cd255e68b08914ac07204cb01526dabfa3eb49365487a90e2472957ccd125be40846669479255d418610c90fea28f13fc2859146ab17562ca17891aa4ef1dd493b5535aada460aa63d585298d5a4e74f951f1ec155062f395409f1f32947c75521aa4246c449254b7a96e246aa8ac2eb21a149a61b992689e5b24cc7928f2b1e5a23fca76520592363dcc30f891d240a104c0e79514ab6324cc48c892f1b5e3e64a1595b111f22194b408925123a30747c0949d24324bc4b68872f26f65a4c48a9535124e33748305693ad26247cb49920b123213c4497893311f24864397886525e256c448e8f992af24904b6b933f20ca4d0c76b961aad2719ac48c50619aa22454830967bab56247a830c91527ee2b643f38b552af24182833d6d720cd41865f993af2e762464808893310ca23e47938bd9155e56ac9708c55241641849208dc12dae54bc9d5966917123e2aad8c92f1266246447c886525e2486430b96bb0d022454808865b2686247c98e81a320ca3b64b0d4f0fa7ce41ac1a44f0b9e163c3c97f5321a0620e5c4939001ac0624a2b8fc4a7007a2442737d55f2d0659a2739c59f24a95b5e49986190c3643f4b6b55aba2c219a448b56d3924a0b2c143821321fd58468249610adeb2abc48992db25b22fd491c8f272dea4ec2886c287236d580e37996029f77129c2578911124a00f47dd55cf9be24e0486d92d117d6436495c8f65271a4ebcb9d922b16f64ac45f3908d254e5bec6528cbd1f5e2d1466e8927155e244c64f8cb919ae404cae796ed196a355464d8df929124b7c96a8cd125b64f845f196f32df24b845bb972516bd5abe8b096af2219559e6c98d51124a32b4a008cb91936334465a92df199a5c0495b8d551ff64eac7fa90cb254a48d4ab3572fab0a5cbab67cebd2d9e4ceab94d1eb1ef651dab67c21f124946d68da8910a9fb458c819d30b128e40ca95ed009183a436c48e93f7275e4b84803900f2dbe2fac86c92b9257a3d949c692cf16ba2df49588be7211a4a9cb7d94fd2d9d3e2e6f88beb21b24ae48078b7b25622f9c84692a71f16402486d92bd2df632949c492cf16ba2ddcb7c8be325b64b54a448ca12cfe32fcb84953125ae562cb945033a62240cc17693baa7cb24442d884cb21dd54be6a18d450f1257fe3c59062a32b4decb23930eab4b3dcc87e5569aad2244a8e6ce4d21fd52b631e92fea7b34f64497549da93a24ba7e0d0f52621418e831891aaad34bfc4d28e66a72b) (q (ReplayFast.packedGroup 6 0x428c48b962b082624cc8b090111b8226d43388ad926164c449678e451f4a251c5ae90932d7e44f448893e51dca12a44938cdf28b6567c8f0839704c609746a888f90d5251eca0a8cc51b625594ab48e3b24364eaa71dd1610ce238eaab4d2e1122e5c943388ad8a937424448e8467035a53949b481b716da104c82481cf17e6246cad5891716aa58cc920891322c20ec486483f307ee54d4a3d92050c360b44a87d3b51b8236c49d5955f12263c9c5c389171266543c89b8f2d1aa2485c95e550f924a56ac5c3955f122e4c7491d945b1aa2485c95eccab124a56ac62a8aaf122645844da867115b240cc98892bd12223e94a0284a92a1e526a9b4d5ab08ce06b4a729091123a073c489891b22c2245c98e9633126648ec9da909722b239fcaaf83f307ee54d49ca861926660b44492945b242e26d43389033262224447d29293298e4d72848d579122d516e47f945aa0fb4ed4181907caa0355b437a883521fe540449351ab926623fc8b091bd23064d4479982fd2a0e3c3c3c791aaa0c341849745169a48221548b4948a9bef37dc8489369274e0e8ab09d45112254d0e9da9097214640c40d691612686185c48e840d2c26588c31e92ff2ad2245c9bd89252dde45e2b09c0d52c2545e648989330c1646f487e9179247d584e9da909722c24d0c30b891d272a06b4a7281b9122e3f44988930b1f4a251c4888913035a584c48e84a72a3247c28dbc91908ce06b4a729011297224cc8db92851cda073c48d955f1ce653f49dd94db2bd24bac48b55e988ce06b4a7294b91232404449991b711fe4a141648e6d039e246caaf8e732c2653f4af489272776536ca5390fd2ada1bec419932d0432245c8cc931d06fa04b487f54a7a97224cc47f9241237a40c4a5391cf23ae5942a6dc467035a5394a5c893311fe584caf4892705923ddc92091c50fd61f84a6d91112d2a43f4b6b8e5f239e4d4439594e11eb63d3cb8f925326ba1e547d2855d289e4402a7ec5a5122d4a167368919250a169448b5285aabe24648088467035a53940e7891b1ce60ecc8b19285124e52e449991b711fe584c92093bb29fa4e54a3593111f4a015448884a723e2546648b863f0c8217543ec87e1226e4f0ca8c546b9fa2245a942c467035a5394a5c8933236e23fcb0989192022557ca5c893312324a14af494fd1ce651aa8dbd1b71fa2245a8dbc919202246dca7e85a5122d53f64e093baa36f443449382d11d36119c9f783b32abe06b4b0994e52972490448c9011123a073c48d8e73236e2444a7e89331cb60c5c88895ef280e59d44389049269d46deaaf89192022246c739910d124e0b449f783b31266491c87e91b71cb60df4888910f2d2a23e4b0d88a0a36f16b448e910d124e0b448db93ef126640448b1931120663e948da86af2b7e44841be9695269e4d4482489012cea4c7491d95f0a2434c447d28933238a26dc3ec94db2d2a501c9a78f5b2125443617c910cadb323e48e551798e6a45e2b67d1812d9e5b628bcc86511f6214c3f188a0ad6f4984b5c5379922a3ddc9bc916301aa5ada9bcc9151eee0354ad45509aa124de499f56c7ad8e45e48904e9b81aa55b474d93f4addb3e3c7d7892719ba4f84b3f8cd52912404c96a96ed25b635545f18df92df24b7c5bb8cd116de2db4b688cb9027a0504a908c9ea8bb2e1c958569d859a5a72b4dc5012d3553b692094b929d9450e48c819f22aa252c9125671923e075422e9324a0cb2494168837d28855456a8a8930ac3724cc4488881206a586c83254319262055c0d890f305ea0bac7ae56e7adce484aab9d15522ce4bd499f53099262103422c9318aa6f4ed4498564f96ba2d7c5aa91932e493f1e3388914a357216c974557d8c8e190c9a75533a022458448a8fad09de54caafbc9332bee24741e381ad1cf224cc0ea846129ca24c4206957d1f9d5a5e3388916aafb0ed448c893303aa118420690371f420c4cabe89132d2e245ab57d15d2d595a5e338891512661034b4b83b32d5e54d2b5cd5ab2d7157de48b95798cbe198cabc56a7920650b29ecc92f11f24f627dec3bf22cd43567b59725276248e49d990d4a31f05240f09324abb313bcaec53ed92263e349f65169839e418ab01d6031251598682c8fa0ac6752e498d5419a0de4c3aa88c1312a2204caa72d31b2e37466448b53958c424e529e1d0492785563648c959129cd43ae8758930a3370fdc84054b983aa39b2a3ad199123d4ab6956967a9f97214c7e5504f9b5e4eaa956c46925594eeeaaf93baa2433e940649121060a413a736d161123a197c48b5535a02239ba795cb3b01fe2cf2792cf251e56562aad2cca12b2548160d69204a9d73bdca755499a76a24c280ad3b512615d36ba690149f533ea487e52058c324812a81d5031265541e9bd9506ab5356a448a56ad88ca5ab2819d0331229407680e89169f433e844994e739ce62462b40d681125d514639a9450ac93592448955fb85de57ea90cd219125d495692a8918a93713e4a4d4de9a332247a9f2d01127c9543640b950caaa3557caa85027a04e24c2aedd37b2bb555eeabd9160a50b4a148b05257a4ae4582a75cef929d53d267a495b2a48b25d490554a79182553aaefd00f2bbe48aa92ad01124a9522e32f891ca55b4ed44984e2da33253dc48d891f2636074c920931d1c5a45849568933136a) (ReplayFast.packedGroup 6 0x41acb5b5377a2c2244c8089091125e40ec98788f905fa4ed48ec8131027643849bb891b22b639f4ba890a2a1230354848517fa2fe0672848c2fd08ce06b4ad5963312664c7491d94e5248231545578913276a37048b0909129362d5448b8b87236e41f485191572592557c1d890c920924dd4793953526da481430d891d183a073c20981b9036e2fcca3d8b6d1e665554b4a91c506fa0fd4af78db1226e4eac79688711aa20d249a7831725795a56aaa891712264584aaf936d123a54d430d9049219224ccad5931d24764044b4a934f1e1e3bdc908950f1ce6516caf7910d242e47f4493914720664f92799d161122e54d430d8f27209224cc4928cad06fa5a549a78f0f1e6639ce4099137124e3cb48864f33a76a3704499955f242236c49d5837d0762104ca3d891722c23ccc7398821103243f482690049e6741248648b871be22fac86c92b91eca5b745bd92b117ce423495396fb1f1e3ff49fb92e1200e2d145ae8b772df22f8c96d92d52912569466b900921b64b4465293891f5e105449991611e664f0c47f8d51221a249c66e956920264ec491c93b325ae3e1c66996e325be3e0c7c98c931aaa3d0495b8f632e0254c46664f33a69e43245c38df117d6436495c8f652dba2dec9588be7211a4a9cb7d8f8f1ffa4b848038b4516ba2ddcb7c8be325b64b54a4495a519ae402486d92d1194a4e247d789171266458480885b31e6619c456c931126165c947d289472762424c9958ea71222478491c8eb1094a4ecc96b8f8719a6408488788ff1aa24fccb718e0b1fe24aa2887c9331dda540c3c68348a42323e4397921127854dd623381ad29ca246c0e78917291645828dbd5ab08ce06b498e814b212258cc499923b29ca244c8b09031236e2494aaa95ef238a1f949ba87d70fbe4d4c88783b1076a49547b1945b1efe0d0c1a48e2f1f3a40c448b8e2d1cd946de81895ab122e06b484884672c6624cc98e923b29ca4584489837d236e5554af787e526ea48fc1d983b524aa516c8869217124e4f9473691630ce240ca92ac9170b42495448d81cf2af224728dbc37d206256ac48b81ad2122119cb198933263a48eca72924112264ed48b091b7039e246cb4a9395212e48fc2039049037223e4b089261104a209cb6394510efe1e048b488a10fba4f0c7d494291f4a3f02b63c917206223e481f91611032413448d834306924434ab693611cb6249c9ba87dd2caa3ea4b639254a72b42440d6837d08ce56acb19893329ca46dc0e7891b2d2a244c8b09031122e4c740a5923b2482557c1d883b3076a109ca9a936d272a186430d92570ce246ac1a1910d2ada57bc3ee921722c64ccc98890331bed46aead58c5508ce06b4a7291b7039e246ca4d891712264584848955f076a4db460e8bf3170e4fdc9d78aaf1e4e4b8480395df2dbe43245f590d925723d948089633248240c41be89332d2a0ec41d984272a6a4e5430c861b24ae16cc3388ad9259e593c5be945d17ce423495396fb1f1e2d54b8a96f917c64b6c96a94892b4a335c656938125764b449c68faf03a64c740a5923b276a370447f91ab104a209cb9095ef0fba3ccc6d89651275647c4a2992f7124e337475993792d664bb47d295a92622440471f94d91cbe028c64d909d196a007414292af026a331474b91ee9d67249c48989110996478497684a52d663acc3929732a5ef40c497b5453a6aa43fc72f916328a64ccc988801b04ce37da8f8c93311fe244c979803923e224448f085070a065d02b90c933104e23fc48b85b312264044b9086ff2a02244497991f10a0e140cb0384bd29de424a92bc37d122e24ccad5931d24764584489901121fa495c47f915f23064d44493956d2a0e3c3c3ca878f2076418292bc37d122e45841a1917711f2485c8b19333298e424c7d29065262139ceaf791bd2ada23fc1a151b7922e55e448e5005abde4cb4ab686b5200a0d0aa4dce6d22c2244c23381ad2b5658cc499931d2476539480893b5039e246ca4d90a32592557c8db8e7324ae24943f593710baa55ec2e09137122d526e23381ad29ca073c48d916112264244ad5963312664c7491d9011206255ec492949b2092109cb77923f2bde23e493095f51d36584c3bf87952c8955eeabd87eb2bdd424648b90912af22472848d161212256ac48b85a5035a119cb198933263a48eca7281cf12364da474d964705a224943f585d52bde16ec2e09136a6d3119c0d694e5039e246cad5891722c2244c8489633126640449da88ff26d240c4b15880d10124564964955f209239cca76536988ce06b4a7281cf12364584489909126f64044b9995ab2c6624cc47f9369122e169498e923b24824b9449282c9059e526c82481bb082a06dc0d88f5d0ce24c2c98891ad00fa3e948db8911212640e4253857d23e23aac98a8ee51d624d0ca8c8eed0c8e5422a4dc91308ce4ed484b90f3236d4da604f80a52081424623381ad2b5658cc499931d247653944899161122e42449b483b307e60fdc73681cf0372458c48d91590592485ca9a89250c32516a9b4d091122e06b423394e5276a425c0dc957912394246ad581ad16aa119cb19931d2476539462a8aaf1226424448e8c1d039e246c5f98f2726d206dc5b6949b05a224946558b87157a4ebc9709007201e5b7c5bd92b117da436495c8f652702436c968938d276a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c947ec52dd8812455a7d9c2211f654096a67916703164cfa95bcccd2e024adc6aa8ffb1fea4a947f6902521964b72845d5ef12514126824908b12615ae648d90f524253f1ea8a9590a12353248b64f29aabe18bca6792f529195a1e9da893108d25a1ca64942112315d46ba88f28a1ab5d4486a9090ad2f5a5c84855d9abb24242b27d7512c9d41968329090acf759ec7e34ef59dea424293bd2772121579eaf39090a91f523c848501facf6407aaa4d549212151a6a349090ab33566484854a5a1225d44a525487a90e4242b95d0912ea25caa822d04521215bd6ba896f49f175d447c555cfaea2573aacac675212149d693a9090ae2b5d44b8a5725aea25c92967d751259d5ceeba8973aae9b5d44ba656bbad76424287ad0f521213aa67549090a15342a48485581ab024242a66d4cd2121568ead19090a6ff4dfc84854f1acf653c2a7ad4f521215286a509090a8c351848485437acf650daa41d483212149269249090a89359eca245443a88642427cdd7511f35435eba890d6a45f5d4491750cdaea243327e8cfd1212145068a09090a1c312fc848517b8ee64242843d087212159a62679090a0f71dac84856d78ebe4242831c76f212140ee3b29090a787132484852f18ae6424290cc56d212145a62799090a7df269c84854758aee4242affc555212149162ba90909cdb26a4848537789de4242852c55b212150863389090a6d759ec9b54fd5acf63f52891d67b22454fde29f9090ab5714ec8485317acf64c5a743c9131d76399aa67d4cf1231496e97f925b24254586a999011076a2462a2fc6c125d14bee848892710264bea873d0e7123d388648d8e2128bd46668cc8916a9a34dec203928106fa5342939d27321453b0e17a83c121453b2e7658ec32799496e9bd955f20b221e4940566facde4242a5cc931081a116c98c56af923a24cc20696aeaea359ec56b5091922a59ee48b967b2af24ed44988929212224bcba894b91266496c48d886522c23a1cad593f7284240acaaf90a5212e3a549bb906f1cda4914a724e6da76a24c4a108e87125252e449991612122496c48d8e6d125e5d449fb886520564294aaf90971d2a4ddc8379559122657fc49288f928ea49849f787890f1645a2a10c9292ea2496caff8925276a24c484894b9123624bc9fb9421126623e4489921922c2404443292f127864dec06a88892cd61cd43948343124e55b481d924120c65b5c83d9669106e45ec7325421a76a24c484894b9126624bc47c891b122648644328e6d22c2508489290e12abe4294aac937b01aa51441a19361207648ec920959520c54fde9da82fd12613a1e9da893124b639b4aff8cad124a3a1c9fb841312524244a5c8933125e23e48b0891b10ca4bc4ba8891320224864b5c90972bf2557c73792412b825b5a743d3b51d063a1c88355ffa97224cc9da89311252424492d891b2856244a9fbcc1d24b64ed44988929212252e4499892f11f2458448d886525e25d449fb94011ec23dcc87e89132d72486406a903b248251d4a9e907b2bfe4fba9fbc92929724ed46e08d93126242446d79463170e5d4492d891b17e639b49fb8933125e23e48b0886525e25cf4ae2903b248237c49c090db29162d549d793c312262abcad58f2718aa4b849689007271648ac5a28b7b25622fb486c92b91eca2d745bb96f917d2423495396fb193e32e4b5c94751aa24864a9780d52e0e522496a92db17c62f6486494c902e203b484b968712225844a8d8fa8a43324bca5c893322c221543979218a8eb52e449993b5126224a4848892f24b6246c4328e6d2ea223e48b08f812ab249843c0877f22d15ae69da82fd1261522e9da893105fa522a81dd3b5126240ec4ba96b89e535b74b6f8b7b25622fb45f492c525723d949c092bb25a24e2c5f192c72dea3ca292dc1a32ea203547e59579123957e648e93b512624584209909722ae39bc74c95f8ad9f3a5484b53c3a76a24c49e1892f2d9e424449453c3acf6035481893b52786557c92d53c3a786246ca3a97512c66539492089292416553ab19d4752ea258cc81a53c3aea24f0cb3d81a31f954f0eabc891ca4174ed449890911251553e81894b912664ed447c9681102620c4493954f23a940d648981a3123625d4a6494b901aa56c44945633835a37a2b67d199123d5bb6b6f938117d6436486d92b925a23d94958938d17ce4234b7e96ec9d7b3af4b6754b9acf64ed4498845d2b560354a5c511f9c8a447aa5cd4b9248a58caa45d67b01aa522c4949035122e46644ba920aa06b4ed449894b9126640d4736548ba76a24c449494e5297224cc81a91612916245a7e5c1cf29c9466e9bd919aa06b49048b09091125e23e49da81cf123640d443296731f964f0c7f55377a12224bc47c93770fce4d1c432891b03465c6a81dc46901aa5392b8dd3772ea2424449788f90fce4d1c432891b22c25c6c48b948b01aa53da9bbd091125e23e417e93b522c24ddc4ba97511226404481d8e6d1c0a246c90c955f212e1034833924101aa5392702ce6d26ee5d444ba971b01aa53da833c92f1226404447c891b10ca48648708f8d25e22154833909aa6ef424449788f905fa4584489901126ee068c702891b1cda4ab43f289252432556442a9645208e565606a96b927de1e249305047a2c2068c48d9047255a39b4aca88552ab2) (ReplayFast.packedGroup 6 0x455491295fd2532048c09290672da6531c0a0907323da53849bd82c51f8a3d7470390b0a25724648cc8c55202230745ed9009170e53ac9d7973b285e48acb6f8beb25764b445a28925125e405481a8927289a247c48e81cf155e053448b8cdf1df63bdca028f792abe0f04895955316aa4b845ae971516fa5174b7c8be717c64b1496392b9254e3d94b7d93892cfe522496a92db2dea2fd4a1f90732d015a160e7891921ce450caaf9684a3ff24648739199123e404448e9327247624bc737903f1252245c9f781cf202a244c23494e520de053477b8ef9285644d440c93d9297e4ddcb3d940f01da51a48ff53d992524664808891f123a24448a1955f21a6244a833d23b122e4fbc9ae4e6f9ef2246487389172332247c808891d1cde557c4979537077e24a4404880d122653ac9d7973b2b162d141e09553155e4b8483395c51022370447c9031039e053460e8daf17b640d44938ef71df611a417c90a129ca455c9d5906f0826456cb4293d91aa25b5c83587351f021ea47e9883322594f668cc8c55170e245c5bb96f917c653ac9d7973b101a2024ac5922b16f64ac45f392c7254e5bec8048df117d64aec96892c525723d949c4892f11f23bec77b940521a64f644928cad226e3dcca698f61245e500491c8c9f25b24e12b42c92f2a6e2464076943b28565a04b428924acf74fbc98b4e6fa062466448f9035124e4ed47375011aaf2245a8c0c91f21ce118c7e552dd872a4b72b8dd579122d439e0cf90e6a09f46640e79324a06b40d477c8efb210e3bdc48b96692332247c82793b512623704b8d9579123a073c8c0901120de4c5cb3d946912320534885840d24ce247448c95fd040245541da8daf2755404648f81a31f95460648b9181284224628c0d199123e40d482789172af224740a692672302204c4945181922e466448f9579123a482c9da893123020efc077929ea30348ec8cc891f24165c6c9da8dc1126240d482789172cd23be477d90871dee073cb00906f2af24c5ca348f2126ba442c9b2840d298e24cc9d58daf1b62411c83989112a1a1ac4443933b230224a2b8dd199123e5c6c48e891326ee40444888919033e0534076938cae3755e448b504f88d211b42318dbf209d40d681a971b039e466448f571b923a55e448b50359226466448f90352e36246448b9579123a4664b0089292e3624648cc891f033e245cabc891d029a54dcb348e05125e0ed48238fa3299a57f4877927f12493816702971b1232466448f819f122e55e448e814d24ce54dc17c96692d6e0ed48238fa3299a2444afe93b5277a43bc96482d106fa048c80356b7ae3624648cc891f1c0a245c77c8efb1dee41bcabc891d212205344099669033e421cad5931728d24d94751910b081a24cc47c9001124a51348ad96b7228603b401c955f205a426cb4056b791f2245c409903f1e423c8cb348911230241cc94d935d203a3d1499c51819222204cb3491bd24b220944138f450dae1bdc7539460a25723e48cc891f033e557c1df912b2ce638847e981071ec156ae48c891d029a466448f819f271a4ddc0768910ae37508448b4e059c0a245a8f2c9192332247c0cf91e4a23324cc0ee91189c0b38148cc891e9c0b3be477d90871c0a3c84494971b206a56ac48e81cf1e463bdca34966910264ceca1a91812d6e557ca4c8aaf23323154864956d195a354460e8f1d170e53ac9d7973b280a3de4a108919029a580493383b521220f041df910b1d464d9406980db2aa63cac20692e124562d148338b7d266e2fd4b768f3b1c564d7299bc92f126623e44329185106a4492715ce2b266e24940a09541298e5cbc95586b123da4ab448856b7902624740e79669284224648a1929f029a424448895fd26ca1ac49ae80ef298d411e48c83b522854ab601c909ea0cf2d7ca1797249c0b4664a1089192cd23be477d9087123e40d40cf89132af224740a6960120de4c5c9c6937701da2442a8bd5171d155c6eb3488130dea46027f5c467125d40d62349536a63b0ed4497545ba8b624a2922d06f248a4c72aa7cbdb0c6e2f628b0c1ad22c1482ea108916a3b724a4aaa908b238a1f948ed5633a38a422aa8dd421122d58565bd92b0ac6b508448b5661a102598498f55d7a76a55e4aeb5373924a0b449b95477a8ee042448d538d9f5a40447eb5389a7124e34b1a8ca2a9075cac7fa4e338e764d12a8bd5b703393f6684692c717e62f94a178fd8ade75bcc489559dab3a545a9b9c92506fa5102871c9250072085c0768287123e05240a5891b288242ac08f8fd321c6059c0a68def26e64c6c48e80d3126a38cc1a682f929054cde99b9614aa5f2fd40c68bf2a71724a44e988352ca9401e132826921fd44ceab58456a9eb2afc55e94f501622472795cb3d16763cac899548b9a865caa9c0d241237153067ae95912981447e48c891d029a073c91293652c6e447a883cfad262d56063978ef4ae8b5d149ae5169922645a475d95812b313a1e4898e870e5e4c3aac0c7292b015706a6494e6a1ef43dc48f571985f25c62a02d0cb280a24ca8f2d59123c9387e70f891aa56f3e1c95b51c1a76647047ec571988b65c62737c93108d2589a9c9ccab1ffa5cec91596df17d6402495d92d121b24ae47b2938d168a249482292e12e4a2d7c5be92b117ce423495396fb2aca4e4aafcd3b31fb3)) (q (ReplayFast.packedGroup 6 0xfe41fd83f7058e116c9bd95d912224584076958d232a4c3c97f91451ef2596cb22890324fa49dc425945eac6b55e4b1a892f1252116c9bd891d081a420448d81eb1bd246640d1967121d2463c837833122b2390c3ee87e50faa274c49282cb23364a6c83395fd2d2e411c8d489192abe3eb40b396832ccd466e48e95f3029a508448c4e43923a37a4840891b28422464721814d2be5390e22d891d081a24bc6f489292332420448d81a321d20cc48ac81eb2ce24dec48c814d2e6e442c8b391a92abe390c8cd8e092cc23942b9bc91b029a57f4b9b958520cd4ede5f192db25aa522464d8aaf1b2624a4ba88cb51fea4edc6c5941f1f060ea42db92d71ff238648665081a102508448c508188b64204aaf9199299243a4198959520ad4206497892926f640ac82c8865081a116c6f4919903aa40dc193968fa1d225d485f5635925e24a422d937b2c6a1f9c48c9199123e5a3c815908120b255e448e81d5081a40dc19394c921d15a3eaaf968f26fe58d4a6489189ca339447ae568fa76a116c19890572af22472863c9132a6644c285fd0bf123d438e91d9073101a4962776d67d29c94dce48880ed2992482ca9b8925050e0be41a693731dda085c871893322de386c863968ea1c7244407694c9233223e4b40912512364164b3e915521c6499a776d1c5288140362d3900c9dab421476a8eb51dd93c966c989290b4e52fc2db85a316aa3c9481f941f2e5652aa924d0e723524924883526da332247c23383b521d538e62d1941e9c7b24a447c92789c833e64acc4e03876a557c7a656838fca249448b83bf2d06102c9f7923b1c0641bc48b91c51c8238f471c8f79276a55e48ab891d029a58dc8859487298e3a640558e71015e419c8ad95fd24da04d48d4967b00724bcc01b891126d6244c9868935297e023cb1893a120f645ec7808fd5214e4f2c981504788ba575a873c9172842439aad7d5af007a2492808d72f20cd439ea9b891721ce55e448e50e79232439c8089199123e411c23383b5244a3eb485193b522aa05340e7971b1dee3be4a34936524ce40d44938929122e24449e195fd2332247c23396392c4e244c8338397298e5cbcb5f83d106ea527a851d035124e246487389172332247c8088467076a05340e79155244a3f2c837904712225c6c9e18fad2bfa499c7bc967b276a42bc8519031072e419c4898e6f26ca531cb9796bf07a20dd408381232da653448bf4e6fa06a249c48c90e72332247c8088467076a45549128e6f08263de470490412c7e482494c4e6fa76a43aa808d537125224648739199123e245c808891d1cde24cc8c0814d206a249cb38840d08ba57cc17c915927ee24648739199123e404448e81cf029a39bc499840d221611747bc8fd722ce393c7048f5d07b244629fbd199123e245cafe80ef01da24448339595298e43b4aaf9292a30324948cc9011123a39bc499891f206a249c8c093b521d94606494891921ce245c8cc9011123a39bc499918120de247c0e7814d206a249ca9b9671081a1174af983c1077e442c9fb972f07ae3a44a8b53f7a7ee466448f845d122e24647bc828705f2456483395fd24da3f5cb3d8e092dae5c2a737c92f1cde23e44944e6f9232439c8cc891f202224740e7892f1cde40544899035124e0be42349327247605348ff903b1e2224a481f95ab2bb6557c8aa9143244a425ca6695fd022a048c0929299214a50ac8968e8f07ba2064a078fc5223e5382a15d035124e3de47e9819d2856381c94596d31eb9576e48c90e72332247c808891d264e48ec4978e6f207e24a40e7901508d253948378913029a245c77b95db0e7650ac3f2913527b24d1440c8f4527864ddc2549059281e4c3488991430782481aaedc919202a40d44938925289a404448e9199123e11a417c91ff207656ac8ad95db1e2556ae1ca841322ad576e48c892f1cde405481a8927124a513449491ff1e223c54b6b9199123e404448e9327247650b40e7891308d20be40a6891720b2576c892834d238a41cc22494432882462c48895ab1e8a43f483395bd1ee6531c747925da4ba47d2789c919125e405481a8927124a513466f91ff1e26331c873919918aa404460e8bdb20122e1ca7593af2e7650bc91596df17d64aec968891d168a053448f81cf264e244c494967316aa2d745be945d17ce4b1495c8f6527124e3c7cb903b1b825b5c6a8846929ca41bc55782f91b5e245c77d8ef7280a3f4c0ce96d510ca5a0428692e120564714839971526f65714b7c94411fb22f8c48892a72dea4ddcb7d92d51cce3e3ca4492f319aa3284b3f813520264eac075956725ba3d82b39c1212ce6544a8ffc9192332404448e9327247639bc4979035124e50b449491ff225624444929035124e085c48c90e72332247c808891d039e405423494e520de244c993814d122e3de477b8ef901da00e49c691e52cf65114a34811f2d0a442a895d1ff124a24648739199123e404448e9327247624bc737903f1252245c9f781cf202a244c23494e520de4ed46e09035124e50b40a68daf1dee3be49bb967b289a51a4790936522163a8c663840d22b64eac7e2955f2256354419e8f8128763f4cafe9299024a554e74795bc9f8b249448c892f1cde405481a8927289a456c8739199123e404448e93270292073c23494e501b6034c0a689171ef2) (q (ReplayFast.packedGroup 6 0x247c1da81ad283624ccae0892520ca0df420383c92bae53c68cc891f215e0bd4175967b29e23d7448e80ad081a07540ab910aabaf24641da95d6ab83506c49991612a6e1194a1089192332247c1da89292c7206b439d937f28324bfc2548911291a5704706808b2aa6519c91d96712af22472a33c9290fca4964b0194672ada5c644935553a8422464a9b83b508ca458449496392e623e3427f9553215e0be482894352cf5554e1da95d6a8374584a9b8465284224648cc891f076a24a4b1c941b1222554c39d84a928325a1c8ed5553aaa655e448e5553aa6e508448c9199123e06b41da8465124a0df4203941b12224f0c8b089292c72554c1e98e5b1cbe0f3c48d92c926aa40a4979930f1de651449f6834d215e0be4b3d89271e421acc99d52c9aa6e508448c9199123e06b41da846506fa101c82c941b122245844949639050e5954964916d276a43cc0d8841325323e8aaa9d537284224648cc891f035a0ed42329277124a0df42039059283624449e1892911f24584b1c9553050e249c9da92c921e6415c82484131fc2595491d916d24ce5444925891b25e650dc9878ef327d9595614389272ada24449e1892911f240fc8bb88192caa3d1480e94231dca50249e94fe1882655b41be892911f224648cc891f035a0ed411d8e8f253254447d19155205a04d491d814921c605547f08df322720f942e293a4a593249cab693c3125223e448f90af06664becb43931b2c021ac49208e64aaa754dc232942112320ed48b09199123e506c4888925035a0df420396172786554c49393b5259242bc17a94f12cf63d748a081571f4657f47638e8f2532104c98c8e9926653b1e488935520524bcc76352c9aaa64ed4a9b94211232466448f81ad076a1194492837d080e506c87992c9082642b47d192291d064a64a7d8e8f073e40a49cd8e4d1fbd42b68b09553124e4ed4a9b8465284224641da89292332247ca0d8911124a06b41be84072c2e23e4b1c8155029a055ca18891b1eba4c948b68f8d1eea42b47478f61043643fc979930f1cce3bcc44985070a06421caf791bd28921bdc97350ad924a0df48cc891f035a4d5481481231c9a42b2aa9d53708ca508448c83b522c2466448f941b122224940d6837d080e585c9e182f9289a4ed4ad59553215a3e8c70681551eba3d847268e8f2051554eafe95532531585e9da9514a83749dc8b0953708ca508448c9199123e0ed44949639035a5704a0d96172b5e224c39d95ef2ada55e47f4891d276a3f1aad7d53708ca508448c9199123e0ed4494963922c249dca0d9617035a246c43295c10116523470688f92b5e222caf7956d276a55e448e81552a2a53047f4960328ce249c17c926d2b560d34a6e8f3e9fd324941be8fe9080d56bea1089192a6e466448f83b5035a458498795af25fe13fc7c695c1011611944949639114247143f28407288224948328927276a55e4843891d2cf63af4a8a8f2129823aec72f950525d1585e48c9199123e0ed40d6891b10ca523497a80ed125223e491d860f0c1245b4b0b9241204a2494757873b0fca4c3c4508fc925822144b22957928c22474b3d96711e2a3c44842541ba84224640769537076a506cabc891ca4ef55e449487e70c164584a9b8465284224648cc891f076a58e40d6891d24ee42b48aa8fa3299e383448d96d92d5a23e493c95ef104a209c4329309248206c49098eaf2d72140c9da90f324da42bc493967b0dee53fc9ae5309923a54dca108919076a466448f81ad24ee4554a678fa3215a3834b6c8465125258e48b0860b02aa5ab498487e72bde55b448d8865104e209447c903f24f2465499290c71f1a249493e971f09fe140c87a93b52a2a43cc824841320ce416c93885d5219e56049f3957ca0b7416c75a8eb11ef659ec7b0908724d20dcc49395911f764c52b8fd537284224644949161123a0ed48cc891f035a49dc8aa94cf1f4642b470696d908ca58e430596ad11f249e43f395ef1236219493e90c7124a55b440c91951cce4bfc99e84a72e3e223439a905f12224cb41a693b5043e545472c90aaa4fb11948cc891f035a4c94412891b076a58e485782f92cf6249c83386f71d6a49f4b738e66a4fb141c281927ca61324a44149537284224648cc891f035a0ed4232840d03aa43a49da951520ae3d9c1918f5d0792115ab56d421123254dc8cc891f076a119449981d52d5a575ab6cc9290c1654dc23294211232466448f83b52c725b648e589331206415c0ea96aca4ef2474494860b2a6e1194a1089192332247c1da9639035a57f493b96d9239624cc48190572612075487b95f72d5e3a0c808527792521f9ca1089190c1657f48b091952a6e11948cc891f076a58e40d692770baa03b40958129024e4fbc48891b52c4259c49ae9419218e24cc7ab888d2bde491cab689272b3a43fa93bd4211232129c0768910a4fb42bcb5694ff2cf54586a9b919922c2247aa46c9192332247c0d683b5291a3e8a960d2f30952504c488837901da590c09d53219d263a5422b5635ac6a508448c5635a332247cb1a81ad26fe58d422d83b50662575ab7fd6ff206d4516b1a82d1124a24a422d83f707f60fc4abc891d081a508448c919921ee247c87496392476075483783270662451422b843b2e62387c99092c0a28b2464b1a891312520b4449287e507e2) (ReplayFast.packedGroup 6 0x3d72a20d2b7122624a49bf893310ca40ac39795651f3241149bd9681238a434c65689251aa23c9c55790bd170e36bc5aa9441276a37049d594a5a94a5d345f98f7121ce4fb28e6d2b7183a42f45c38b55155e3c9c7fe973b201e5b7c5f58b7b25622f9c96292b91eca1cbc82292e1123a4b3c5ae8b772b264a9cb7d8f8f20124aec96893892df22f8c9bd91c512521f74656892526fe546c6d78155029a055c5f992db25aa522465091cd1f16249ca26973d2e4a4ec491c93b325ae5c249d593b51b813e2e95b8c1d217a2d548078b7b25622f9c48e92cf16ba2ddcac992a72df65be45f192db25aa5224ad290092dbe2fac95d92d1258a4ae47b29389276a37049d597071f16500466e82f9289a56ac7b051cda99241bc6a1940528f20cac27f83c11cce430c97991cca38346646fc92b7122624a49bf90d3124a527448e8f811aa242f48048c1d2a6e2e1c5aa8aaf1e4e3ff4b9d900f2dbe2fac95d92d11f32532406d80d320de45140ea840d2ce242448e088652d0240ac8e287dd0e5e510ca1f904516f64b8495892cf17ce2d749628b7725725be4ac98f6517c64a9c9c496fb1f1e3ebca479297124e337440993b51b823d9c72091ef2972415c85783332cf651a48859363029a4a6c5f9935d25b657f496a948927c248e49d8972516765cf408e8e8121fd47be95b8df91252204c85e9009183a2e1c5aa8aaf1e4e3ff4b9d900f2dbe2fac95d92d116f64ac45f392c525723d949c492e1123a4b3c5ae8b772b264a9cb7d8f8f1f5e5be45f187dd03aa42441df973d2e4a5bd49d892d5247252248f795fd02ca4d74a6395f2a3df46646fc891d081a07548a294c9231e354449493e12be6442c6fe94a12cf642bcb3790a71d3224d48f7803721354f8695b89290fba532460e891d217a4dfc6d792f5029a2fcc9d992d72e024f84a988ebb2baa399ca3b90c49c8324a49bf89132d021f74432902b299254dc9bb95331c82552428a8911077e439c076938d21364bd4ac1548f9bf2532448e80db01a641bc191948f26ee54cc48883c101da520c8b5548fa33237e448e959b1252075484894c9231e546ca4751c1a33237e44949537123a0754848840d228a53248c7891326fe434c4928f811f32546c06d80d320de4704191959b252a523ea47916b210e055c0778fbca91f4ed47b350879bf2466418c8313123a5324b38840d03aa4514492916b1ee2055c8ae910b290e37f4704967b126a386c84380372bfa0494a47892729c24d748f6972ea52b53247d693772a663eac48883bf078203b494a948382ae4e328e0cdf9256e48044949537123a075420691452196244c9bf90d3293a3e046a88aaf1e4e3ff4b9d8f992992307485e8b871b5e364c5aa921f206e4cd481591250e5e47143ee9045287e4b848e093b52a6639046e08f67077e439c952973d1dfe2fcca4151c19bf24adc4948925252e249c4098cdd288624740ea9091081a432c6a88c1d217a41bc6c98b55276a370495291c1066653c41ec8e5f17e6471c7c589111d8e38e47fa51c19cfe0d34a579176a52f0be4143834c9f0337e4a9b937f120e0cb47c09297126659f4206921eac2b3d7c7b8974cab371034acb52bfadbe2fac86c92b9257e3074846959b2c2a2f9a85ed20b17b54e5e95b8df117d6436495c8f652dba2dec9588be7211a4a9cb7d8f8f2012436c9689389272e5cec5a28b5d16ee5be45f192db25aa5224ad28ca12e0e5c2485e92d7208a470295bd19918a937e68cc891ea46b439c91e8912a5bf0bd4a5055f9abf24b5ab80cca12b4a335c8099700ab274b1cb878be2ae03432c7c38ccd2e02564c66992df246a354c6c989291bf24adc6aa8f971ff648c48f956bbad76247485f95b0a09f068c82755edabda24c2870c91721c23ad49ae56019cbe40a29bfd37f122d45862068fcea6ff244c9bf957912394dfe9bf8933125223e4a9b8465284224648cc891f076a58e40d69161248a48ec837931b2c4651d4b008eed24ee4194af791bd2ada4bc4492873b2c065554450892720ce0be47aa955910a25a7493052f1a6fe24cc494953708ca508448c9199123e0ed4b1c88f9035a4584922923b20ca46f441295ef2ada49dc83796011dda588ca3a92f1243239b4168910d2512414c4938eb9279a4d2497a948d20ce3ab41be93fa9d73209c412891b11f248ec97892190a32141c450893720ce3ea475c8f372675419693b953708ca4584837942112324664b00891b123e06b4776937f1266491491d83b5125258e447c903f2c4651d483987e5124a41948868fa91cca4d74493953d22ee59747a8919105d63d8cac68ee12b9250a293bd53708ca4584837942112324664b00891f035a3bb41da89292c724dfc49992452476588cafe94cf2ae64f3428c92771f461f94af04fa3a8422464a9b9199123e06b42329161248a48ec9bf8933076a24a4b1c906f1dda580448d96232bfa55cca6793cd0a3249dc7d18ed911f24c6ca3a91db124a4434493938b276a54f48bb9191286149de49488f9237a228440c8f48a6ff54dc8cc891f035a4584837937ea2c34584a9b8465284224648cc891f076a24a40d6927728364dec16882c707f258d4492930f282624cc97984a9247623e44889603291a03b4ac6892725ea04d4afd8fb322b647aca5a891d276a5452a0dd1612a6e1194a1089192332)))) (q (q (ReplayFast.packedGroup 6 0x546c4949537078258e491390671c8a3934a6392932139383e8cc8df9122603b44889377299224747cc891b029a073c993811526fa42c47e995950246049407795fd125242a449988f921ce546ca9b906f1c1e4504b1b8f5d1eea0f04b4d9227212e3914726841325323a3c84e93d30e764c32b1bd23b125254dc48e9637082a565c8ab9067298e5cbc94987dd20ea4cb47479361124e567484f5141a15e0bd48a0967aa15346646fc891d1f32246c0e7814d264e546ca6489292a6e41bc489840d2be6442c854907911f2568c07681152e6e24449be959b26ee4f0ca7855a39bf254dca8d891b2b4642a420681cf029a53248378913253e4e341df93b521424144a78937d07b244ca850cdf9125254dca8d891b253e0efc0a694c912264e340e790e721423a648ad8fd320b2380c3979631224e431473355a3ab2a3d9a854d1991bf237f448d81cf029a4c9ca6480db01a60c64191913f2b3642c4b9b95b707824a7a83cd199256e37e4900891d12360534af981cf081a442c6fe8bf5170e42f45aa942f2dba4afc7b29327029248ec9bf951b29923074557906f1b5e24a481b8e8b266a41641ec907923524a7c9c68e4f1c1239241df90a92b46521c7ae959b2a4e5cbcab596932e7659ec7388b7b20ce42c47b98b45198a4ac45ae8be716ee4234b7c92a717c65becb7a8f8f25aa3354a4495a519a2408483196a7120e1cd470156a79bf24adc8a290cb285e036c06990bd170e4dfc6d7892916aa35441a692972d4e5af46558dc11bde4a9464893b6a0c74adc85e900917ea436c9688b55123650bcb6e92bf1eca4e245bd92b117ce423495396fb1f1e3ebc873892719ba418c9da917b1aa23704b79970125c257e27ccd1991bf24adc9bf951b299224a4a9b891d183a2abc06d80d3217a41bc5c38daf1226364c5aa8f271f323ff4b9d8f811aa2527448188f913a637044999201254a463c86581d5081a3d9cba68e1b124a32b49629377201e57cc8b38fd722160efc6fe8e09210e46c48b58927243e3a2ca86902b2a4e3bfcb9e872f1fea2d14822975116ba4b84b8a96f8a01f37e495b92c52786244c9bb892920de2474a64949d11f224cc4818f672e9a386c4929537081a07548a290cb26fe36bc9008dc1254a3e046a890bd201230745c38b55155e3c9c7fe973b201e5b7c5f592bb25a23e640aa814d02ae2fcc8b592bf243e40dc7459335252e3d948158cdd27121cbc82292e1259e2d745be945d17ce423495396fb1d3a0dec1df8e7f29720ccca788e812c014b166fc92b71252244c837891d2992527447c893312063d9cba68e1b124a54dc20681d5228a432c9bf8daf240237049528f811aa242f48048c1d170e2d545578f271ffa5cec80796df17d64aec9688f992a36036c069891126e600e466e916f243e40dc745933520561cbc82292e1259e2d745be945d17ce4b1495c8f65271259bc0aa952f211a4a9cb7d8e9d06f60efc73f90b71d02596cac6833328893a7695b8d9316aa5c54a398f612df23fd474e8be3198a5c5ab37d1991bf2249c4888039123a10340ea94c9231e57cc9c6916722163a7c1df8dfd29423d84ab5967b026a42bcb3790a7069a53ec49a823d07464d349d39122a5d3055c0408fd69c3737e4a9b840d03aa4dfc39d90d32056244490f916fa2d645bc0ab8e1aae9b41bc48980ed1222434c4928df9122641bc076891121a64ddc0778929293a240c48e88f912663d9c7c0937f1f32036c0699537210e5d34493872f0d5e45ec97450d38e765762ba6cdf923324adc489937f12523e6482280ed12224ddc6c98daf293a23e490089031b824a94077893301d651cc7fa9537123a5324b388115167657f47b3840d03aa432c4e98f811aa23c9c60e8aaf01b6034c85e906f170e32b484389271026543483395c5298e4574ba65087a33237e448e892903aa42448a294c9231e0be494b959b210d52764948913123a3e046a8937f1f323c9ca9b906f170e36bca4e90d3124a470449988652d02390481591c50fba4dec397943f1fda03ac07780ed2e7a3e5c93993ab276a3702939d2b7183a42f4557904525c22e1c5aa8ffd2e76403c5bd92b117ce4b3c5ae8b772b264a9cb7d96f917c65bd496a94892b4a244480496df17d64aec96892c525723d949c48cad124a49ccab294a4a4e737e417c8cad124a0f04b69927325e60e547798f61280a5004b834f97a56e307485e8b55155e3ff4b9d900f2dbe2faca1f8b7b25622f9c96292b91eca411497092cf16ba2ddcac992a72df63e3cb7c8be32dea4b54a4495a519ae328480492bb25a24e247d7892912663e5c65689251aa2249c66e93b5202637049d5961d05ea0f0476190971d2a3d84a0095672ea254c46a194051ec60cacae1561da56e42f48048b551ffa5cec80796df17d64aec9688b7b25622f9c96292b91eca4e2482295652c3a58527f6d2b7217a402460e89292a6e2e1c5aa8aaf12263c9c7fe973b201e5b7c5f592bb25a24dfca4e91c112665a043ee943f16f64ac45f392c525723d949c48f9910ca40ac397904525c224749678b5d16ee564c95396fb1f1e3ebcb7c8be321a624947208fed195a3e046a8951b299241bc6d78d93239a459c1df83c12e7a5594b7a92d5291256946509441124e33749da8dc127564a94a7997072cfe587487c94011ebe3dcc7b88f611ed2) (ReplayFast.packedGroup 6 0x4d4a3c81551e9a562ca928681183a4ed46e0951527565634b9582c51f7235427a6c93310ca3d34a9b955f268e47147bf95cb1ef2545442588a3242a5912ae5c925007256341629445278a572a8bbd1991bf21f9ca8d955f2c72460c3f2892522ee24cca9b8919299222243ea87dd2da22444abc8c1d170e3b8cafe94bf22ce055caa7931b2482475c0d893511146425c3cb919112625454982554f9bf25aec95b951b2a9e40246f88beb257654dcaaf95fd253e2fcc86c90b9271224449e1963912663c9c5aa906f28322abc97f9649094a12142448ffd276a140c95095df126237042fa8f6b16f657fc9d592cf2c9e4ac498b8b7717ce5be4ac98be32dfa4b6c7c792d51f5e52246508f590d0a190c59e90d51dde24dc75b933b26713bbe77786eb0dde351466f8d5127a13d668dc8f592677589499d4ee3a33224449e187e72a36557cb1c95371232532444487dd0faa41dcaff8ee329ee45548379225262d3b8e8cc8df90faa1f743f3951b111254dc48c94c912224f0caaf963926ba41dc77195ff276a5b245c39579183a460c4998f51262e48948b381551ec63d6c8eb921d26363b4ca0c9649094a477a7b1c91127861f9ca8d953712321f9449287dd0faa3d8cac585d71dba3b94848933d262a4caca2684a528161abc9ee4f519bf2588c7a893cd267e3d0cae44ee39dc63f94a5655ffaabe57fc78196a923163c44b2252259bf2546ca9b8919111257f407580ef01da565493a973d170e438449893ef183a4d74a63922502c652b484881cf23ea4bfc3229610a95b3b8c7b18f5b295a4752848cdf92a6e4242912cdf92a6e2464912922925ea4246848924123ae497c99f50459bf22464a6495332cf641dc2349381ad524e02861cdf91266219448b89192992539c48893c324524bd48619533268e1cbcabc891d244e055c8229687276a25ac8b6924103624f3484b8ebb215e52dc98b50459bf22fcc48b893310ca4d1c3948919299254cc48893c30e5e55e460e891d208a1cec39a8d5126f63c9c5c39595126211a4b0b95512dbe4f34b0790851d763c44b3d56dfa33237e4b5d92b7126211a46e08bdb2012436c9d795df2dbe2fac86c90b9271232b4492893312325324a328127024a048c08a8aaf16aa2cec92c91bd27564b845a2956d11ca5c94b2790ff1a8a48b45be96f920322f8c5f392c725b65bf496a8f8f29123ebcad28ca129e65c1c7ae94011c8e3b0cb679298aaa337e48cc893108d257f4a9995512c4a5aa49b08927262e3c8c75d8f5f24263b24a32812527f542468cc96bb1bf24adc48d893310ca24a46e08d9328c63c9c5f9891929924c6c83790911262546c4888b5517b61f94798888920865ccc6a89419155e4bfcb2484a50a064b9c8c191df2ab20c8c17a948aa3bf24cc48d921d23be462ab99d199111224cc432891929924c6c8378931122224a419c94192ab25924b9984a52a064b9c8c2551daa3a4a029bfd37f22494d1e9bf9346a2374dfc88d531fa6fe4c7a7a6d37f1e9954761e4892e9f970b1c497573b86ea24ba968c379125d46968d28df89fd73fac6fc4e87859a24baab9d573123153c682894f0a983530448c5169a2d23a1a761cec312615606ac089129c3f532470f55d9abb2244a83bd07712614aee95b92bb25a1436e95b90db25a13ff67fe973aa75f4ebcb9d50b9a56e42e2b7ed2b72df95a3eaaf953721854e068cc8df9247645b4b389380aa6f508448b566b96aa5caa90ad1991bf247548eb962312ea4852a51d37f29455aee6d7937f1b61546e9bf951b2d7659aca8d95372af22472a9bcdf9125254dcb478fcb1266547448d566b9bf2546c494953726fe244c9bd872f0e6a59ac4939669102655e448e96872d1e24cc47c96bb1dda3f2ca729125123649043ee8e651f5255b4801941d2a795aee6fc9199122624a40d194c912ea5aec48d568fa3325a3c6fc54b1925223e4a589138aa3b4dfca8e551baaf2546a974cdf901da24cc0ea840d25d23e8481b831322d60f04ac6551baa36508448c551ba33237e4a9b891d01b65324a8d8f9912364c9c0a681cf029242a4b6e902d23524a7c88591f51c9e0efc6fe8e331c42444c8178ded2d263d84adb8ea51d324ed48ab83332d223922719d1991bf237f449495372a36246c94f83bf2352393c816893311f24c9c0a481cf029a532406d80d3122641647198925257e244401c8f65023e456c89f956b1d4a3a647b782291c924ed48ab4f6f924a0a148e383271edd4afe6fc8929122624cc47c90591c6624946fe8e091236532406d80d326fe4afc858937d2b6e3d747b28e71006e006449a936b050a02449d48fe32a3e3a3c7b74f65a6fe426c89252bf9bf237f406d80d322b644fcab58ea51d320a149da91570646392472f8f6eadbb46646fc92b7125242a449988f9217a402460e8f9917ea436c9689537170e2d5448d942f2dba4afc7b29389123a4c9c0e7814d21ce5324557937f1b5e244cafe80ef01da049409181152b2a24447e990b126fa37049bb93c320b24eac7078abd22164d9475193af082a4a64b9d923d1d1e2d149708c9116ba5c545be945d2e1e2f9c5f1908d25b64a9c96a96fb29123e3cad28faf19ae4a4c7ae8e111fe2435c91c93b325ae3e1c7c18cd3204238cc65696e3292a354466f833d06823b1a719d37f0fca38ca949d199264e)) (q (ReplayFast.packedGroup 6 0x43ac857905105ea0ccc19889272cf640048708ed31e0e52844928e2722164d8c955815702823b1c8e18f5c9e0f249c489872f1e0e4bec37586f71d5224da73bcdf91d96245caaf8469209e24a4b1c968f20ce195c920923b2992244ca998e771cf239ec209814324ba45749b1814d12363e34a349467212e43aca7390af05ea59eca50872f1e0e4d1c41a92faa8cf37e473d8e772482245c23489292c723d9c813946722d63a4c76888e726bd51a642588cf28d15a3e8cc8df908d2532476592412636245caaf904f125258e491d89132a66482c5578b872bfa5a3c94f91671236055c79394451dae3dfcac384131c7a45149da8df9256e5aec86595871efe482cafe929f17e6490485e8dc12a2a3d9c81390572af23d748b58e9306720ccc60e8457266a35447928e5f11ce244476891c69c7b37e4b5d92b71e72562c48989292abe482cafe929f123651147938bf32c72364c55790bd1266539c71e86811e8a23945aa8c1d1222351404593b51b82425ca3183391aa25caa76bd1991bf2244c82789292abe482cafe929f1236511449294c92a663c9c8b3815702aa2fccb478f3908d23b2c920931b122e58e46c9923b155e2e1c9558ed7167a4dac499903f1c7a1a04b688b55183a539c7a288e5122235149da96bb256e022c49292ab2416532485e8dc12a2a518cae590172e55539e49494e723054dae8cc8df9256e5aec492920b2abe5324afe916702aa4aac489929f12363c9c0ab8bf32d1e3ce4234931b209e364c4948149155e2e1c48b90bd2196451420693b51b8254548768f67204e415cabc85f522d63d7419c8333183a2dbc6a895cb12224dac2d385a3011e2d54a0f939d273e5caca7d8ff51cea3a0495290292402397c11490fd0756115a76bcdf91e7257f4494955f0c86172476b92ff1cce4dec44492f324b246f409a956d21fa590c87f8933276a3a048134ecba33237e495b96bb122e557c234904f125258e491d94c9122654cc9058aaf170e42f476581d52196451420690e9246a246c5f98f272e8a5a3c8b394cf2ae605540ab9213288a24947748f49276a3704a8a90ed1ece409c82b95790bea45ac7ae90af06720ccc60e8b6f2cf6354499095cb12224dac792808f273a53ec74090ff20524bcc72f95811f2240dcb7f906d116223d2990cf7f1d2656cc81f93349e934aac7688f7f1e913ba66fc8913209e24a476592351236511449294c92abe54cc9059745299e459c0aa95731f1a10340ea891708d258e491d90671dd24c848e292ab1de24d1c0a196b91dfa4ed475f905726c642bca34d4692cf54c868cc8df9122e557c234904f125258e4833891324165324ba2916702ae0554a9990e9228a48ec9908f57261e3d82a22c7e50e764d1a987cdf9124a510c9da951521da3d9c82b89271eba0ccc1178ec69eaf37e4aaf8f7b1eae44d48c191bd2ada22249da930f2a2a3d9c81392f31eba3a04a225321aabe5324a9993b528cf46646fc94c921d2245c8a281d508d224a4b1c951521da3d9c813905727de249ca33916b1eba0ccc9908e5f1d8f471c7635745a33237e4a6490e9122e45140ea955f08d2413c48995332bfa03ac07780ed2b2a049448890ed204e415c9f790d3124e0ccc19194f1124a3b1c72f822f26423d8291ad1991bf25324874840d122e45140ea955f08d2413c49496392416244c8aa814d244e450cafe80ef2b2a049409192752be62444833951520ae442cb9783331c12434c9e24ecba33237e448b955f08d2413c4949639247624cc81f94c9122654cc9058ecb21ce50bc0e79155029a489c8a194f72bfa03ac07781272b2a0494091927520ce54549f792352e8a497484290492d52556488592df2cf5421691d8933207e24a44898b87122e42148dc8f0b10323d7ca078f71124a50b416293f0a85b37e4b5d923b126640fc4948469278a55b4a16834121c63e5a92ed72f24b95d166fc955f228624440e78913122e3c0c39788511dea3aa4b3d9745094a412476a4ecb9bf224cc48b955f08d2413c49496392476532448995332416246c7658f750e5e212c4288f071dea3ac4a8a92f3238a3ea43f294c101da3ca449282c521363cbca21952521fa3d62765cdf92992244caaf953312363e3448b8469209e24a4b1c923b24163b2cb3d90af119e4834b5490d1212e42142098f111ebe591475d8f7126f6222439d8e6724b64d8486192f3299e04949e29298a09f46646fc94c91226557ca99920b122e11a48279671264a491448d8933248259f47c693b51c263bf4442873b124a3b2cb3d90af2d52425c84284131e223d7c75d945724b64754a6794c9122603ac0768911255641a4779972928713b2e76589329c2746646fc84692992244c92293b5264a59f492096711266413c48d955f2a66482c48b930f25fe384c7588f3123b203b449489112c724f0c7d48837107641148e4938126a25894ae3906c9f53245c48893c31266246c7d491769c2723e44944eb190ca4d1aba2c91922aa0534afe9744a5cf20cc9738eb120cd3b2e7658e12ab8b571448b54e7a9ce5324a9b8918a9cf24cca7387e72946557cb1c91ca9eb324c4aaf91b92d523d62a73cdf92d764adc85e8f2712662194ab68b552a36557ca9b9639123240fc89a91bd1da224943ee917711125b44a7380ed22863ca401c91bf0116459c5f98aaf170e) (q (ReplayFast.packedGroup 6 0x58e40ab91a52972545498c8ec3126606c47ae916d2c66569aaf6cfd112324c747f593b52bd9589e7e88919263a3fac8cc91a5211224943798927276a589a8ccc9191fa24c748d2916702ae05547f591992d1a5cec74495b91d0e3d749da9514a333466481889191fa24c748d2916702ae3fac8448925124e4ed4a8a92b720ae425c49981b1264a48ec49486f3211647149a995b91d0e3d7295bd6bb1bf24adc7e88feb12324c748188927276a54546e08cdd122646948aa891b1e4e459c0ab815517e62e1c8448925122e42f455790af05ea3d747bb8fcb2a3a569c9918933238a4b4449493ab1ec21bcc97d8e9721161a8c3508cc52d0e45b4b9e83390366354460e93929fa3245c7e889291bf2244caaf891708d2546c7da932729921f9ca51937f223624cc82c967d1dda1cd4397840d206e0c8c9da8e7f1ece4a92993d1991bf2532448d9327029a04b4090812712523f3482c8f649f6b46646fc8913122e11a4aaf951b29923ed4905891b17ea50bc0e79327029a53dc7e7812d0242049c9c6906f07820efc4948fcd213644c480f88f920b23bd498f87292401482e8cc8df929923ed4489891708d2557ca8d920b288e0f041df904f263641bc49488f912064a943978ef51e1a41649748910a54b46646fc89132abe245c234951b29924c944948121025a049c84d92a5025e4c6c83789331c364514a21840d2326482c9008bf321ce053492491691ebe42bcabc85cd1ee24564af9906722d63a2cb9752a58e5221b498f5201ad7646646fc8cad124a245c234955f2a365324992812f12664514a2192011b824a942068929024204b4093909b1b264c6c837923b24162e1c7d695792bce57cc7eb910b29423824b3d916b215e4a5c745933522b20d34493972f2be24d742d494aeabcf37e4b5d92b7183a579c9008dc1254a24cc20690cb1aa211a485e815502ae51cc8b58ff5252e3a2c99a8f612a4e3a7c74995cf26c6455ca6c91409f5b46646fc92b72bce32b44928933081a245c8a290cb299211a49928d931252557ca8d81271aa2244c9058b87217a3eb49bb938d2b323eac488937302ae3de4a39916f1eba3fd4745957929b2549c60e95cea09f37e40ea893311f224a277ac9130e5e3bd42e9931ea88f37e47e781d5126623e44944fcfa33237e4a6489132a66245c234955f2a36482c992931b025a049c097906f1252459c89888f91206055c4999515228a10347b390571f9e3d741999446aabf46646fc920b2992244c48b84692abe54cc4949639209e275c44288f9126607548a29731081a43a4876902720ae3f3c837941927de42bc199832329e2397c97f97451f1a4bccb3d8e8b266a13fc8b38e93286a05547b08e7d26a9413e6fc89172abe11a482789292c7248eca64920b1cee4164b3e88771dda46f479c906722c2246c70f9155029a03bc93a902f24b945866fc967d20b211a44328933276a458279ccdf92cfa4164aaf920b2992245c23495fd1e724a7c48d886512664ba420689110b46445a73bcdf92332245caaf8469209e24a4b1c923b2992244ca99920b1cee41bcb1190e929ee24cc48d903f29ce2064a3a95fd2b6655caa3acdf92c4651d48378929122e419c7aa87dd1e6e438c9a3956d26f641fc29090531e52478273bd3b5233237e4b5d8e771d96245caaf8469209e24a4b1c968f20ce195c60e94c924824c6c0698d930292052c91d89132a66482c5578b87217a3704a8a8eeb081a24cca31903f28f62af49d78f752d864b84839881911ca35148168687288a2494656922717e659146a892592ada20d49a390c31dfa4d948b3815502ae06fc9558b6d2b96577c4885259a56e24a491d925921c61f9cb68958b2cd5591648987352c8a3ac4781950aa6cb48ec81f906712525324aaf9533122e03b40b1891127de4d9494d8f3721c64cac8f08ea7094a4b9a913d1991bf25324489955f2a663e3423492412636245c82789292c72482c5c390e7285e455491391430c8a03ac0778127024a048c94c92ff26f63bf49f68f71285940b66fc94c9123640b40a69227022a398a839d23b126640fc8de94e720e6246c94d919e9eeb5aec8cc8df92abe413c48b8469125258e492094c92636419c32b8c1d2a2a3bac20689331b82364ca31947b157a4ebc91d903f01a605240a589132a66482c5578b871eea38dcac68911226a249465682cb1c9a05540a681bf12362fcc5b68f2725c2539caefcdf9256e5aec60e90bd2bbe2dec9588be7211a5bf4967964f16ee5be45f192db25aa5224ad2900921b637c45f590d921724e24489893308d220644728d452c8a3544b838c931922500411c8f612e7e3dec7c587e72019591648987352c8a3ac4b6b950b906a1ea2726cdf9124a05240a594c922ce40f49b2812502464a6472681412a1544d648b8911278644d4494547ba47640fc49494c9122654cc9058b87122e07040e19167207a2db407780ed024e049409192991c1251ec5aa93ef21a63d747229135a26a2064a074e459bf24adc7268e4501a605240a5923b155e244c85e8925195a5b4c9e2909d2802249c66e956d06560d048f68e8f2962350c6a894f5205e534c7938f9aa1a72444489891721a62494162822f2caa4f12775d1991bf211a4aaf9515122e413c494963920ce3bac32b94c924824c6c0698149029648ec4899533212e) (ReplayFast.packedGroup 3 0x10772af2508448e5579aaf2245aa10c9172842245c4898fd1234a3fac48c931d211254cc49291992bfa03b40758911278643bc4938df92e764a64b4695ec9bf337e4b5d89171fa2246498e8feb233257f407691a5122654cc844892512224f0c49496390952478435480ef2d7e571489e8b87195642f49a995632b723a1cb1a95651266491491d8127022a419caca8ebf16aa2ceca638ee51b82545460e911f28b64eac7ae8bf31aa24e5c0ab8ff11c1640f2922c919233203b44888fd11fd6469498e9089124a244c92295d8a33324a48cc89191fa24c748d29167122e3facb1393b51bf2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x210000000000000000010002000000001000120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x210000000000000000010002000000001000120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x210000000000000000010002000000001000120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 60, 97, 112, 184, 189] 0x210000000000000000010002000000001000120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
