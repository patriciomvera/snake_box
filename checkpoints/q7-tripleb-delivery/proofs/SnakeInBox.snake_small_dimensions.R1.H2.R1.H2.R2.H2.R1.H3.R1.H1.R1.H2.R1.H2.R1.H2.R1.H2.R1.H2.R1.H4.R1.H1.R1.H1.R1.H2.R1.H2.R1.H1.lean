import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6a054)) (.fork (leaf 0x19626c45883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x113e2043e)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021c43786d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd5da4246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b826)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb6565234)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121e3c272)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15222414809)) (.fork (leaf 0x1a224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xe7dc838e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1e61ec39863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10e615266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x2023fc60881)) (.fork (leaf 0x20220438841) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12964b276)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3ac5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xca58d240)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2444788b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1005f93f0)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba354668c5)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1722dc1c837)) (.fork (leaf 0x110197) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1338b6)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12c8a8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xba56d236)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x125643484)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c336)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a626c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148860))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12a824)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb255d2b8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4781f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110e1a432)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc357f23c)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12d653278)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc8589310)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f725e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac568ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e22442)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x1021c436851) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10a60d418)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d86d) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf15db256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13a844)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1341680d)) (.fork (leaf 0x13625449883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1318b2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe9dcc252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758e3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11be3026e)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdd5b3364)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d88f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10fe18268)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13c8c8)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x121812)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x14620c11803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1025fd260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac668cb)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x117e2826c)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14167b284))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x110a1f)) (.fork (leaf 0x2022043f841) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf55e3258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbd5732e4)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca15424845) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x132834)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb4561234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11fe38270)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x144858))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3345688d)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c436)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5b036)) (.fork (leaf 0x1922a444809) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x12f65727a)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239464869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758730c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x73066)) (.fork (leaf 0x19a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x114621440)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c437831) (leaf 0x141852))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x104a07) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf05d9256)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11b806)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x122e3e272)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1bc35867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x103e00260)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e43b869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1298a2)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac738e3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e)) (leaf 0x10f1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1131ef)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c2c857)) (.fork (leaf 0x10f19b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023c460881)) (.fork (leaf 0x14622c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf85e925a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12a64d276)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac718ab)) (.fork (leaf 0xda1942682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11620c05803)) (.fork (leaf 0x15e27c4888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1308b0)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3946a8c5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762726c)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x142854))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda19426845)) (.fork (leaf 0x1b22644b889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbc5712e0)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126645274)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd2d9e33a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x107607262)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xecdd2254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb355f2bc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ee36270)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11161b434)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x15226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc3d802fe)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13d84a)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2402803004003004)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xffdf825e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac578ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x115623444)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021f43a86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf25dd256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb956b236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x124e42274)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd159b244)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde13c1780f)) (.fork (leaf 0x13625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021e434859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xeadce252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb155b2b4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x1ea39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145683286))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdedb624c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc33863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619430)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c651278)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcd593242)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12222408809)) (.fork (leaf 0x11018f) (leaf 0x150870))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe75c738c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdbdb035e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2022043c871) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12d82a)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11d80a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x128649276)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2644b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x108e0a264)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee5d53a8)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb5563234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1398c2)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b897)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11361f26a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6604c)) (.fork (leaf 0x13623445883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13065927a)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc758723e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x72064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3945a8a5)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c437869) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x109e0c264)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10317b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb6d66234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12263d272)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21bc2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xced96242)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19222424809)) (.fork (leaf 0x16224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff3fc)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x106a0b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x129822)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e)) (leaf 0x3c43c8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdcdb224a)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23542c855)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2023f460881)) (.fork (leaf 0x12622c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf7de825a)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbfd782ee)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x129e4c276)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2444788b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x130830)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da394668c5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc738af)) (.fork (leaf 0xf61d439833) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1722644b889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10c611266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf3de0258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xbbd702de)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x125e44274)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12a8a4)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb2d5e2ba)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11e635270)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d81f) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b268)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5602c)) (.fork (leaf 0x19224444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfb5ef3dc)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc357f2fc)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12de54278)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x120810)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xff5f73ec)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x1458da))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c124e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x17e2ec578ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11562326a)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3945686d)) (.fork (leaf 0x1021c434851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ae0e264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d85d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf1ddc256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13a8c4)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x105603262)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021e43a859) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xea5cd252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11c63126e)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12689c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110619268)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12be50278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac658ab)) (.fork (leaf 0xe21bc35867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x121892)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18620c21803)) (.fork (leaf 0x10d18f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xee1cc31833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x105147) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22e44c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613424)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043e841) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf5de4258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbdd742e6)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13b8c6)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd45a1246)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1328b4)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee5d5254)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb4d62234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x139842)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3545a895)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13583a)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5d03a)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf225c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f80e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12fe5827a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239454869)) (.fork (leaf 0xe21b43582d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc7d8830e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x79072)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x114e2226a)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394668ad)) (.fork (leaf 0x1021c436869) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce12423843) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1021f43d875) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf0dda256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb7d68236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12363f272)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x122814)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xba1340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x151872))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b839) (leaf 0x14785e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738e3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11b62f26e)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x114a27)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdd5b324a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x11419b) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x20238460881)) (.fork (leaf 0x18622c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13c848)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1da1b43284d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcbd9031e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x101dfc260)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5388)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11762744c)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac738af)) (.fork (leaf 0xf61dc39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12589a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1942a845)) (.fork (leaf 0x1722644a889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ce12422)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xbcd722e2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x126e46274)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x123816)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10760740c)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xed5d3254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11a804)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11f637270)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32855) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc4087f)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c268)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x19226444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfbdf03de)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13d8ca)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x10e18d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf83ee)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63ac5d8ab)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xee1cc1b833)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133836)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12c828)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb9d6c236)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x125643274)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1540e815)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x105e04406)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc2d7e23c)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12ce52278)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xe21bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcdd94242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x16224447889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe7dc8250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61cc31833) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdc5b124a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x17627c4d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14426)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d8aa)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11d88a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128e4a276)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10616f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd55a3246)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda19416825)) (.fork (leaf 0x16e2644b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10960b264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb5d64234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12163b272)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2026a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x6704e)) (.fork (leaf 0x13623c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f82e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc658523e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x130e5a27a)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3be456a4f3d9df22b4a76fcedf15993cee76f8aca9e733b7c5644f379dbe2b1a79acedf15893b8e7718aae9e673b8c5564f319dc62aaa797cee315513cb67718aa69e573b945284f299dca293a793cee514993c967728a4a9e473bc45174eeb9dd6287a790ceeb14393bb67768a109dc33bb45074ef594023bd477089f29e3f3bd44f74f1d91de146278dc8eb0a193c6647682589e2f23b40a74f15847e1af44814f13811203b2788c59b0bf93c3e47f84271e1b09541594f0b8c06162c2f54dcf9b9e3aca784cbd917b63c1e12b88fe9e0b2eec7608bbc9e072ac42c88ab29e03194c32a86570cb23ae437c86fd12253bfe1a483309dfb067447a4efb91fe011415c8da301e13b760768d9701e53b5e42b88f5009e23fa76cc07100d93b9e3ce879f1d693b8e5518ebf15493b7e5608ac31db73b6c2d385a911f205344824edb91ea05240a588f90b562412774cab112822aca77ccacf1d8e2b42777c0d514f53bde77b8a8b14f63bbc77b8ef31dca2a2c77c8a4114a2298c77b8a8d14d629d2777ca551276295a77cca7b146e24cc51c4ef79dee3be47728a531de629147778a351dd628947748edb1dbe3b8c7738ed91dae35cc6b889b49daf3b5c4e14ed99db22742773cee713b53b8e77189e89dbf3b7c4fc4edb9db62822774cee9142d3be67728ef31de23bac7768a6714d2295452b8a511482290c51b8a31143e284477c8ee11dba27c44f989ed13c239544ef4ef99402037c4fd4ef794d629e277acef513ba3aec4ef4ef59dba2782772ca471d8a2922779cef11dde28ca778cef11de63b947708edd140628144fe89f113e627b44f08e5313bd3bce7768a129de33bac5104eef9dde3bb47748a149ddf3bac5114eed94163b0c5064eeb94323af450d4ee99db63b945034edb9dbe3b6c4fb4edf9dc63b7c4f34ee39dce3b8c4ec4ee79dce3ba46b88d6f13653ba676b89c09dcf3b644e74ee59db63b844fa4edb9dbe3b6c4f24edf9dc63b7c4eb4ee39dc63b946b78d6d13613b9676b89be9dc73b644e64ee19db63b744f14edb9dbe3b6c4ea4edf9dbe3b846b68d6b135d3b8676b89bc9dbf3b644e54edd9db6274c76e8edf1ad2359c4d54edf9dae26e276eced9138d3b6e76d8edd1ad635a44d64edd9dae26ea76dc9c91db323b44e24ed791d226da76ac00912ee002a769c00912ea002a768c00912e6002a767c00912e2002a766c00912ce002a765c00912a6002a764c0051246001a763c0051242001a762c005123e001a761c005123a001a760c0011236000a75fc0011232000a75ec001122e000a75dc001122a000a75cc8ef11d6243a75bc8ed11d2243275ac8eb11de242a759c8e911da2422758c00b11ce0022757c00b11ca0022756c00b11c60022755c00b11c20022754c8dd00153a9e435800a9d4b21a40054ea38da6001a750c6d1000d3a7e36780069d3b1b340034e9b8d96001a74cc6c9000d3a5e36380069d2b1a940014e938d46000a748c6a100053a3e34f80029d1b1a740054e8b8b76001a744c5b9000d3a1e2db80069d0b16d40034e838b66001a740c5b1000d39fe2d780069cfb16b40034e7b8afe000a73cc57d000539de2ad80069ceb15640034e738aae001a738c555000d39be2a980069cdb14c40014e6b8a5e000a734c52d0005399e29580029ccb14a40014e638a4e001a730c525000d397e29180069cbb14840034e5b8a3e001a72cc5010005395e27f80029cab13f40014e5389f6000a728c00709f20012727c00709ee0012726c00709ea0012725c00709e60012724c00709e20012723c00709de0012722c00309da0002721c00309d60002720c00309d2000271fc00309ce000271ec00309ca000271dc00309c6000271cc00909c2002a71bc00909be002a71ac00909ba002a719c00909b6002a718c00909b2002a717c4d5001138b626980089c5713440044e29899a0022713c4cb0011389626480089c47131c0044e21895e002270fc4ad0011387625580089c3712a40044e19894e002270bc4a50011385622580089c2711240044e11888e0022707c4450011383622180089c1711040044e0986ae0022703c355001138161a980089c070d440044e0184de00126ffc26d000937f613580049bf709a40024df984ce00126fbc265000937d613180049be709840024df184be00126f7c25d000937b611480009bd7089c0004de9844a00026f3c2230001379610f80089bc708740044de182c200126efc15f000937760ae80049bb7056c0024dd982b200126ebc157000937560aa80049ba7054c0024dd1825200026e7c1270001373609280009b97048c0004dc9824200026e3c11f0001371608e80009b87046c0004dc1823200026dfc117000136f604e80049b77026c0024db9813200126dbc097000936d604a80049b67024c0024db1812200126d7c08f000936b604680049b5701ac0004da980d200026d3c0670001369603180049b4701840024da180be00126cfc05d0009367602d80049b3701640024d9980ae00126cbc0550009365602980049b2700a40004d91804e00026c7c025000136360028023000d362e0028021000d3626002801f000d361e002801d000d3616002801b000d360e0028019000d36060008017000535fe0008015000535f60008013000535ee0008011000535e6000800f000535de000800d0005) (q (ReplayFast.packedGroup 6 0x2d4285bc763122542d632388f8a1670cac49c8334a1631a4c33750af84aa0f1a856c147078942ae47e90a9853a249c14c4dc19b8236fc77e50a7834a23d2852c145028623e434688f4a147223c4468912a1430cc44af832aa07723fc13a903aa13f1d2c3a38912a13b1c147b5cf6b120d426e47880d1124e033284cc8f90112126c83e4f7f91f215347bf5097885e05a420250958db2141c37450938b8a172c75a509191ae143a77ac8fb04361a5c47a4eef91ea16948094ee58bb6177475a4ef387822412778c433206d3bde75d85029e53175c2e78eb49e5737446f68eb29dc723e42ce86550c913b7e41c878b20813be6183830312213ba661782d5186142368468ee91df23b7c7998abf1dc63cac7948ef71de23bcc7728a9f151e2a8452a8a6b1dde29545478a27016623c2777ca2f14863bbc52a8a8f01a628da777ca51147e293c5328a751dde2a1a794cf2914be29ac5394f2b94d63cac53a8a891dee2a82774d07f15d1423657e8afb211a2bac7748aeca11b3ccc55d8f3b1e863bb683f8ae69e673ccc7768eeb151242347958a769ddb2a747758a8314f62a6c548893d151d3bae8468a6b14e5423e7938a5aa11b3c9c7948a609e4f3c9c846908f1dd63bb48458ef4a11f4204516508da0e628f2845c9fb200627f2844cbad1d962eba843cbe71d922fa281fc8ff17ea0a245fb5085a10a40fc4818d0b10923422842c8fd210a40fc4818d091096342a842c8f31a121064685503f9a12405c6854fb19f6234d48178d329f63240c7d88d35207e34ca7d8cfb1120d3c8e6aa8ed31aad420e6ae8ed51abd3cae7948a651e5641cc7798a409e533ca484190811e45420e8398a3ea103289c47b8a291f0623c283fcadd11f6177c56f507d83da23e283dc8f7112641e62c78632a0ef23e42d2868d0c9941d683a8f73027a06ac0d2507591ea06bc0218f70a0e728dc0458a389ba723d40ce8dd3034141c67628eb6a0df241c4498888a0db093c141822aa0d71ac437850698ee21dbc4895067a07e21b423750659d8209ec119822aa0c718e447b506199da0f9c677505f905a21ec415505d907220b282dc90506ba0f4c1e04f779eee3ad282ccced07b233ba82bc8f50bf2413c7318eb8a0ab240c3db89950f71414e3938900a0a3071c488504f91ea404c73e85f8a09b23d434d859f2025412e47c81f503da020475b81ff03f62442824c0811d6d411e63c8c7b1fbe1dac4805045920e22044ce8888a08707dc47c504190522634418503f88f240bc481503d88da241a81dc8ff1e9e3adc0228f8ca073241c45b8791110137ce17a8df305f53d4676d8f510b42241481bc255077940d63c387891d6940ce2f388f2a06323fc02582b2a05f228447b502d828a07b2815c3cf07a23ada814c40708162442813c6f70e023ae2812c9010e5a265439750239e9e0a5a810c7291201407e3d98902a03b33b43fa8ceea0371d9c3b68eb8a03320e436b8828a02f105c42088fca02b04cc7cb50138bee23d2808c90307a204cc1d0500f92060f4409983a2a01b095447f500b91e23b0c0198eb901a2032c4978f54a013241412683cf200f0f1c4a283c0a00b23e409f820103dd400e02888fea0032d941028b669f9b23d447f8fcd085e3edc159819d1be2374c75b4fff805a23c27fecd3b094234f27d8cd331a6a3ec444b89009ff716944824ff98eba1d5c75c4ff78dae1e744144ff59286068a7f9cf9f11013fc63ca87931d693fbe15b88fe9fdb2c645964feb91f616fc33b4fe98e6224027e2c35d1f893f9e2cf86469f4f22a47d34fe587da24427f1c8f51f3a25147b84fe19a3a3b3c68f4fdf98f20c2c63d4fdd99da33bc3fe87ff1d713f6e75c8fd98d621cc27ebc93101e13f562e0882c9fa731446324fd199623b346594fcb9a7e3f2a7e7c64f11f13f3647f842f056d3eb67d68d489f973eb46a34fb99f7224027e4c5bd0b423df27e3c8b1114a244a7e2c47708dd3f0e3f489049f7f09047df4fc18caa193a7dfc6bb12053ef62e488d1105d3eae7d588f89f7711dc2354fa991863ea27dcc2eb12ae0bb27dbc8f5085e3dc27dac82d135220aa7d9cced07a633ba7d8cd3308fe34d27d7c75912253eb66a18ed11a893eae45c8fa98b4a191a7cfc70f1f3d3e9e45a89129f4b234c3c888309f4739b475a4fa18b8220ca7cfc70d1d693e760d388f49f37193c47c4f99914e22cc4894f978742255c1d14f9596ca07f45b34f938d6e22443d94f9191f623442e486749ecf3d9c4804f8f8786256c1e24f8d91fe3e2c4ac82b69f170ae447f4f899da212c27c3c46b120d3e1613c82731d653e0e03a853b12013e06481839d074a37741e78eb69eff23e445d86469efb3afc2c285809ef7051c1de4f79920e22544414f7791ea16842fb4f759d7e16142e285809ee70c241828eb69ee3068447a4f6f8f321e6c75a4f6d86ba11c27b5c49108cd3d963a48f649ed30d0c1964f679eaa1cb47b2c74d1d713d8e47c8491010607b27b0c5a10f3616027afc4910926192a7aec53b11e203447adc0f901f63ada7acc8f9092a021c0f64f578e061c1c75a4f5592021ca474d872c9ea701c40644f518b3e168447c849112093d3e15f82c51d6d3d366b28d749e0b3c145e34f4b9e0a2f127a4cf0517853d1e7828bc09e8b3c145df4ef99df22b6a7a1cef915b13d0677c8ad69e7f) (ReplayFast.packedGroup 6 0x48745874eeda43a2c32846d21d211a2c4279fcf3f15e9487690e8eed1e863cec7988f331579487679f8af8a4373cfc57b4f4d9a9e3d327d6cd411f593ec66988fb0a43334bc7d850d99a5a436290bcd2b21b13f866838fe0a42b34147f0508b9a06422a909cd0121153c7e67f8f1e9dc332947704f2199463c827e8cca11fa2329c6554fd19fa232da908cc47241f30cc85dcc1d1e1340fc6034f2f97ae3cba79bcbd51e6d3ce65e98f38a10f2f3c7a0503f9e8a40fc8438bcd1e122f72843d08717d540fe81f8bf89e0b2e747824f4b97363d2a7a4cb991e9142265ca8f469e8b48347a29089172642ec5d15089a1122ec2906cb7d24172da4904cb53240f2cf4902cb2b24072c5c796cb031e6b41fc5774f3d952a41ca83fd08520fe3cf479a8ab515263cb283fd07f15c1421653e8f2394b229b2792c9ed1e49420e4f58f249e9b3d348418f231ab5420e8418d629e9b3d348428f231ab142168418d609fc33f8468d90851a213f867f08d24a117422c68c90851a1d422e7f08d229e3f3c7c68b90851a193c7e7f08d209dc33b846538cae9dc33f4465d4f219e42329c6564f219fa232e2840d081194e32a2840cfd119693cbe79790811e122f92840d08717e53cbe81f8c009e6f3cdc7978f0917c53cbe8438bf09e6f40fc5ff4f399e723cdc7848be09e6f421c5f74f39a07e2ff27a0cf411e723c245ef4f39a10e2fb27a0d03f17f53c167828f4121762eaa7a0d08917713d2e7a58f4121762ea27a0d089176d3d267a48f4121762e9a7a0d08917693d1e7a38f4121762e927a0d08917653cfe79f8f411e622ae479c4f3fa0fe2b92839d0731e7e3cdc7978ab6a0e741fc5714f259e4a41cc8408f211dc23c7c84552018b2623da8ffc375120a0da43c18902a3fb1e3c2c49140a3f732741a28c9aa0d7194c47e86570cb2195475c906920d547e636d832aa3ef3afc0b78141025542de63c8c7b208e42da866c341219947d61a08901112243328f9c905091e42ba8f8c82f086a23fa836cec120d947be75f8361025e04aa8f6cebd0142020c0364fbb9f76241a806c857120a217480683c6a3d73af4043806ca02b240c1e89014a3d33af4038806c9e173c2c47951e791f20ed41dc81ec9ec33afc7b051e58c1a06f45488a8f0af642fc08888f0a3c70bec4ad82fc9dab10ac76a84b909ad47866d78dbb05f1477e47b863b12f618e28eec9031bee37fc1d051db9d8e0f4409e81ab0266058a8ecc5391d8a197c3b4855ca3af11ac4834fd79fae03d27cbcf9712053f263cd8fc8a3ab19dc47d51d39d8a027a8e8c5f911e9473e2ff88f4a39b119c48351cb88de241a8e4c3bd1209471e32688f8a38b192447c51c38c6e23da8e0c63511ed46fe31d88f6a37b192c47c51bb8bf623d28dcc5fd11e946de2f688f2a36b0b9c48051b39d821a9a8d8c7b5120546be3f28904a35b1f9c48251ab9da223228d4cec90da9469e3f18904a34b1fac48251a39da6133a8d0c0cd11e1467e33988faa33b19c447d519b9d8a15728ccc72f1201465e39589009e2f3b6c78b51959d8208aa8c9c08b11de153a8c8c72d1201463e7668778a31b1bc447e518b8dde23f28c4c39d1205461e75f812aa30b0ba4480518385d624028c0c2ef120145fe7668358a2fb0bb4480517b9d7a01b28bcc0c711e145de06888f0a2eb03244785173819623c28b8c0cf11e145be14a88fca2db3aec015516b834623d28b4c29311f9459e7648270a2cb0e9448151638736240a8b0c3a11205457e1cf8902a2bb0e8c481515b877e24128acc3c71209455e1e28904a2ab0f0c48251539d8e058a8a8cecf0899453e0cf88f4a29b05fc479514b82f223ca8a4cec300c9451e0ba88f2a28b05ec479514382fa23ca8a0cebf0b0144fe0f888f8a27b07cc47c513b83de23e289ccecb044144de0fa88f8a26b0ad447f5133853a23f2898c29b11f944be14b88fca25b1edc481512b8f72240a894c5e911e5449e2f588f2a24b1b9c47e51238bca23ca890c7bb1205447e37488fca23b3b4c46d511b8dda23f288cc2bb11fd445e15988fea22b221448351139112241a888ced511bd443e4408906a21b19d447d510b8c6623da884c7b11205441e4438906a20b220c483510388d2241a880cebd0a6543fe33b88faa1fb19bc47d50fb9daa135a87cc3d507b624427cdc8f90caa3e6a775c03d007623f428588f29e633cc47758a9915222a3c08088f0a11f29540568a569dd73bac4788a6b14de423c52a80a714ad3fe663c8ff918f543de47d8671131619ca87ac17711e543ce141828b1d6543c648388b9208943be482849b120a051c77850ed816202bc75950eb86920cba874c8f5027606ac7ce50e791aa0caa872c213009203b2871cb130c0e2c527c9cf93120543861b38eb2a1bf23fc15982b70492368c75b50dd90ae436e4178999104d422e84589fe9f633ec469c50d99f6234da775ceeb150942068408a2aa0e741cc51d50d791f20224109907ca1ab240435b87730e51434e37588fca1a323dc32b8636a197344c68a90cb086a2412867c431083e2442866c90106860d2447e86b70e61432e68988591a29432661782c71861431e76285390eda1572862cb650cb62d9a861cc790e9e31ea860c8fd052a37dc14b50bf8c2a071475c90bd9d923ada85dcba11dea2e7a85ccb7316ea2d945b38b5912a2))) (q (ReplayFast.packedGroup 6 0x4e1e61c9385981a308a6cecb130c322c528f0d1a122ea47846ce8eb6a70746846ce9174a703240403983091f714dfe58981b316294df663c831b18f54dee4798eb7251200cc96953798936095417a896506014cc67739330a6a34d442489344a6ef2414779895922ad4dd66678ce0a6874d0c47a5373a06644a29b8cf431e614d0647a8eef0b4a4d029b7cb130c2a2c529b6c49d091e4d129b5cb3b16854da647a88f90b3246e47438fcea6cf24146178ee9054640ac8ac4f9b9f3623e29b2c8f511f216648e38e8723714d8e3ce935ca03731e480d8c7a9cff46f473f90b4a6c320fc414535f9fd239d48104f9b8b323e6a9aec6ab23654d6e4828487079a3bca9acc28705023aca9abcb130c1a2c529aac90519ba3ecc9228ce519ea4c529a9cbc91f7e2f2a9a8c8b7093e24129a7d02b22a94d3664d928119394d2e5e48f1517954c4e1e69312a6931adc3de5347917615347bf8e7f23794d1688389a922294d0e2d288571dde4d0672d91b8a63748f493d923f19264904790931aa67f022c17a532f8ca64cba99ec97923153f663b38fd8a67716343f99108a5af23e432a92d6a67314dc75a53379f0645d299ad1411d694cce0db9150a6633ad42c19140a65f196448951cf98c239766388c829cc7398c72e91cea65b01bc8bd50579c96391c72e9056a6572f249718bcaa653013495153279c1a2442992c34106594c8e8918e5f224d4c868a98eb6a63f424c4145033930240ca98ec8571ddd4c6e9228cc5262a4c66669931799ca33d298ad24d24263eb490b8f431f963cc2989c3cb12214c4632b8eb8a61f20fc2e0885710554c365a18b58a61723f4284883f2613434c4c8911aa20314dc88053078cae46f2982c6570a8a46f2742d01f1d0a4482981c50921a6398c81953018a0a3bda97fc8f90b3219548e352fd9d163a048e352fb91fa20e47edc6b71cc3447c730918c9ecf24047b38f650a723f6a97ccf651d721ac48cc52f7920620e43bd92eaa5eb102484b52f392021adc44f9020a5e3240475c8f650a724662977c8f90b4a153446190b4a5db23cc76181c50c3940be451902f120139ce8858e7320c54bae48192b3257d4ae695c88f8a5d3240444f90d4a5cf19f47f552e5815202ac75952e39e2a08f448052e191fa103401c916ea5bf44fc4a1913ca5bb02a4055928ca5b73ad49678ef6a5b316344039108a5af16748e352d5906e20c2956c47725594b4e479914b127e4532968c90104720c148c050c191e64304944914aa59f17442e68eb4a59b029419b52cb8b8e170c75a52c986c20d7c75952c78f42241c962c37b0f2e2412961c165230d4b06897895522613f0647c859d1f814afe481912122561acc2c68eb89d3b44ac74e901ea57b16348e052bb8cfa172433c52b98a82195c95bcfcf130e46f295ac4950942443a959c7f10fe63ae28ffd1ff06b60dbc48192b191264412957cef5233d410e47c9137126a410a7fac8f51fea3dc2956d02f220943861b290e0a557241445c88f8a553083410a8910a54f240494b928900e63ee2952c23123294a8e01780ab02ce45b2950c25323293f167e289069b8704cc8a14dc59b8a370c8e6529f920e12548e6929d83960724759529b9dea43f294cc68b0cf6467a94bc1ab035e3dca94ac16b21f94a4e105919ea5233acc097836d03924a3e0a09186a51b0de41bb8eb2a517451c4a490f4a51306ac0d78eb6a50f23f411d841522dd4a1623b8470a00f401c482502fa05e11fc48152838abe4402940c34f0ee6240293fc28d051e3aca93ec78d0f1e3ad278acf150d7223f293dcc83190a3f7c6368c5518b949e647d85bf0cfa443293bc6f7058e23f293ac905079a121c8ac527391e245dc4979172a4e3241424d8145239149be03991a0a4db3334671526b999a337a840ccc1193e4202934cc7d1919483e9078c6ea4cf3164637526598b231aa931cc351891498681f8c1ea4bf302460f5087981230927a3cf47210d42268449086a4bb2dac5bf525b96d62e1292cd20316a9481659f8b54a41b2cfc5ad4f2d9e5a2cb283fd07f16153d165788b0a9e8341fc582521195e22c12907d20f2422316a907d0bb241e312a85dcf09217630da784d03f1e12308281fd03f1e8e3d047a28bd0a07f40fc6054f47a4163d1c9068b96a41748249058b80a413481c9048b6ca40f480c9038b56a407480c9028b40a4073cb49018b2e9e5b3cd47968b1a9e6b41fc79a8b069db33af476c507f9e7a41fc57950bf8c1a06f485f525791f6174434985610cdd49562e687811d7e16842c485809da71a0c7698771109a227446d525390ce2192928c8d90c41493e46c85509f63236428e4f2391ae187a842c4a304b541ce26281509e673ccc53f9073210a2a5a79ecf331e7a3c8c5404fe19fc23ec290ad2151f6148667f09218a49b485490c524b99d633ea924cce919f5491e6758cf8a48b33a467c5243998e3362920ccc719ad48fe64b8ee0a47b31dc644523b98ea322291ccc77190d48de63a8c86a46b3144633523398a63192918cc2b188148be6168c40a45b30b4621522b9e5e3052782cb8b1e0948a65c68f04a44f2d8c5bb522596c22dda911cb6316f1488659a8b4aa43f2cdc5a6508da11a2c9a793d08d16493cce7998f2714b93cce52c8a709e9b35347a64f319a963d3279dcd4d1aa13d0e6a58d50a43b) (q (ReplayFast.packedGroup 6 0x51fe7618eb8a15337e46fe90a8a8fb1b0c8d9547b9126222aa3ac6c328e951e647c9137126244faa3bc8f522d624ac8534fcd809e3f32a3ac6c5239147de77a868d23ed51ce41c93bca3ef47dc47c52ab9c0a384c48853c992063ad493e93c8a8db51b447d51f7811241f26dfcdbf23ee050c955547184263bf2a2fc77d28bd51be87b919f1dea3e72a36c68d24f151ae478867d0d0223cc0199172a8d323cca319144a8cf19f4340914aa8cb03c46d780eca8c704d49008902a8c33c8476e8df31d6d3e8e72c8e931f45517e45b8f9f111551760798fd700fa0114815545b8ba623d2a2cc34106613a7e8c68e611d3d515e47e86b71072463497d8e9f9d3e3ae2790c0f900fe03ca6dad1751b6a45ca9aacb13162a06f40e28eb6a483022417a4dd9a1ea37648a5523f9db61694779534d81fa03fc4884f2d9c023ada79ec8f30b1e20ec89151e5810e47a2841ccdd248a49347d6945319ca33d490992171f96234c9f65449a79a512279fc8f5027a06ac8b5508f9d8e3ae29ccc4bd2219432ea02896128394c5698a90cb27314c5648190cb19ce492ca089314a6a74d4c478908f15fe3cfc58488f5210629ac58e8b1f16262c5490891e51e793d069a98aff11e2420c5358f4111ea3fb49f38f2ca3f7432c8fd934d185248b47e99237247e49049aa8cd3198a3c846498c8318e2318462793db187d4e8e86591fb269a30fc6278c39274551569a98b0111ea23cc576937f1e7e2c2458e531ba19647ec9a6931aa8a7432c9aa5451a1964c5290ad0cb242940fe8fd923ea1034d348fd90809e3f432c78f4fd1a3f63f4290dd353243542269a59088a6574d4c9a5932b207e309279cd34b1e713cde9a58f36a4574d2c9154eeda6a63bb2a27d3531e7d41fe995935320fd48769a9921c9e134d4c9a5932b1e113d1e995934b26a63d1a930d32b26a64d2c9305259a6a64cac92c5207a6a64cac90350bba6564d4c9a590bb1891513699593531e81482e9a9932b24154826995935324122dfaa25d35326563cb279ad35326563cd2a24d35326563cf2799d35326563cca901d3532656480c5ad52219e4e488290fcf27243d483e9a9934b2656483a926d0cb24993f868658fe0a433432c90c508ba196422a909d0cb2425490e9a69242a88f4d349205445a3f63c82770d1fb19323b82a21d34d19853efe9a68cc49e2b3c547df8900a883125c2128217097243eaa1fc145230d50f612982f4a87723ec92b86930ba63ad42af90fca16342c447d5439a17250de59c8b42a86b198432e8eb8a867095417a543181e603c4042804b1d6545c68b88925234150be8cb8991232150b6384870b1d6950ae05280f2a853508ca13cdf91d6d3ee64808f731f71509640f88232339508e1878317122150868f8882f10ae24127c1cf8311ed507e48388bb221d50761a08330a83723e445c85a5238d506648083411f71505e4808c571fbe4e2aa0ac8f90936051c89d54138efa4acc895541199ea33dc80e8cdd19c1503e67693d919dd503699593531e6a3fb479690e31601502e16082c31221502660d88ff187a30fca03d0c91846300c606540586820ccaa01d34d23f6332c4818c1b11fe303c6118c3f189e31846388c8319263c846628cd327fe333c6618fd1191e31fc6368c5d189a500661c8c3b2192300c92f53ffa196339c9cb924b2432484c9fecfad242e3f2c9f653fb815249fa9fcc4bd21f93c963478f24a63f20fc98f53f7866a0cc414092e4a7eb12f448388d111f54fce3fa83e312094fc613e908d86860cb29f5c83910614fbe33e88f69e4f4d4c79393ef15fe3c0c9f5908ca7df3bb48464f03a6fe2baa9a6ccbd258e32fa9a9cab126a62ac4559934d1e0623da9a6c13511e54d4e48192011565432e86588fea657420c478534ba6962404995935311f947ee47891fb269a23f29f6cd531e994fae79f921ca5f34be448053e99b5e36b48d04e9991fa141c84a8e9921a54f9e8718aeca7cb241412a93e3884e47229f0c87f10f2469a9efc9010a721db48294fff80823ffc8b64ef19de224129eec907091e3f129edcc1b18454f6640388051d714f5e21b84291055370e0d58dc2a5a34e049688eb6a7ab22e43c8888aa5b34b6448153d3886e10a441853d1849a0c1417f53cf8d521afc8d953cd952204045474e979d2e46929e5c90311fa1acc8c68ea122114f26356901ea78f399472a8eb4a78b095417f531da63a23d27baceb51fe2168c7ba5305a60a23e29e1c04b277d4f0645d88c723954efe017916ca77b240c47e8eb9257e1acc750918ca68b241c45d9344a77722ec24e82fea60f23e42a09306a7733ffc01f916ca57b23dc32a92bca0c723dc32a858d20c53e8641f8fa0a76f2094411910ea76b21249d9d01712054ec611a93aca75f434c74c911ea6633ad4794859526613a0e8858e8323854eb61289194a75701ec9964e979d2e469a9d4c48308e611c29d3c5790aee244a9d2c28521654e8e626931b98c631c498d533da67a46329d0c54d0ca14e7e1658eb69e1723cc301858b1e1625e48db539d80f24cb29cdc6031d714e66673924b262a4e5e67a8cf71f66336c6705395962606e458a5393920a04f41e88f8ea723438c5809210a71f11ec7c4538d88fa468a9c5cc5d18da31fa9c4c8f7238226048e14f258a8e42d2799ca6b1e65420e8418eeb1e49) (ReplayFast.packedGroup 6 0x33246675493a7e6524a744d3231d12449aad7c40f276a23f2ad6ccdb075e3372ad5ccf119e64074665926aa5f333b467787ff28fd4e7e6178c311dd24e7a8dbd1b712f2449aa31d46311ed392e7258e4f25f1524ea509492ab5324149f184272b4f375c8ac55a5884e0f22ad1cddd22c95686a99910aaa87145caa153e3a7c624126dccdb92279529648281472949567e03e80f2ab3b109ca10559b8cf61a248865599985e409c618559791fe10ccacac04f222d564e2d191409ef73dec4825591aa6e0fcc417558f9db6167c2d188f5120a10cc8e4558d886623fa7bdc4331ef5562e81784772225562680b8419120620ec479558781120bd2ac2c6b10ebe4662ac1c8f9115a19648e2521d972254cc5c75243a4864874ac08b08a43b4874590558196262c54580894d15fd51fe676947f19dd54dea9b88feaaff49f499a557d9206163c35b91091342407aabdc8ff04920bfc6fe8f8aaaf340bc2289112aaef1e144815575866e0d1c19d89109ea723c475992e51ea545f61239194a2f301cc8bc8dbb22f93cf6479867d1e7955ce12888fe9ef724142488f7aa96b52d476c5571920646c44c9912aaadf022c783874305e955b62af85611d6955ae47f804f222d55a60d881ad1221559e3c2888aaacb05147795563906226244135561920a3bc421982552abf25a48ad555d98c233d4aadcc7119ca320ca8b94aeaab32bb47a288f3163a2c7c9bf8aff2421555e8c8942f2aab0d1447e554784ea551a741ce831d71554e47a8f29202555466788ce1199e553ea76954d98fe32048618c6924c93ebe3a88faeaa97215c9cd85c10c01552676b8efcaa8f0cf419a55458e2e407aaa1c8f50d363bbaaa0ccf12115488e34790fca58b241424792c51de1489e913922316ca2d9c5ae8b5112a22d3aa9fc9031126407aa9ec24f05e93cbe2af85611dcd3ce6a7d919c9f7f30bc61890c90dfe23f2770cee11f7d511e77094469e933d2479c4eed9dda2c82921d21d16453efe7df9242a6973efc66a4fd19fa231f46484f379e6e4d2c7978c16aa773cdc60954439e6e30427e8cfd12885511664a9444aa733f7c480901b0c26183c85b5537aa6a241442b843b11e954d621a88feaa6754cc10588f0aa6723cc34288f6aa2b40d4a8a54e19c865382a63ce41298d3e8642b87911f41504ea098902a7630a049d855038e0a540a6dfcdc91b7d370e6e188f2a787028c9e1553190ae241447f8255086a4722a97c27506654d1e9a388f8a9730d7c9d853638dae4d8a973d2e711f54a6694c88faa50714dc9415095a12a23f2856c905092242b27bace451ee953de02494f6a15342a447e4e6386ee398a82ccced19de4164a5c547f87e251fa836c365046a41b2a17d42f12013c9679288f8a6134c2447e506586be094c832552d8b0a170c8a0552b8a7a14d494152c1a58223f27a2d21b1e8949be93788f0aa5301f407955278d6e20e488f5525912a441aa91c8bb220d54861b883731d65547e8ca8eb2aa3b2244483551b8d6e227c39955198d6e23f2a8bcc9328893de6483879f1ef1545675a8f290b3e5432a89c90308220f2c8b25511920e1c1444a9344aa0b1c14a82550f8e0a241aa86c5892281542e3c88906aa13012c07a511d913a4472a83c6c126863ae2a82cee72a07225478a55019eea3ad2a7fc36b06da3acaa64c8f31206532479e85cb206953f6a6489029eeb390471e8f74a9f702b447854f981e624ac07a503fa07e511aa7bc0a302ce4efaa7ad01d120953cea6f94e3122153c679a944b1fda4dfc57f54ef98fe53b6a218c8f1fa153ae1508c2ea9d32c4c0dd8b14a5bf4b7c47c539b8c0a4e6aa73c68f0cf13a267448eb8a9cb2a440828a8ea823240c6648ccf19ce492c9268fad27da3f2c90b94112425538e61790811861538681a86af2365537e6188c2f059e23fa840c2d311fd49a69349080a9bb013c07a54db91f616fca6cc68d2219535e488842303623dc2a6ad01d19c2332c66754d3809e23d2a68c5db0f2a209aa67d1bd130a4712817d02f11ed533648283d1027e4dda8b8d17111e1532e42b8f29104d53262c7883b203d531e7ab9100a98b0a2447f54c3a626043c08a902aa98337f475b54bf91f22d3c86294bd96b22dbaa24c8f114d6512298ccfbf26313e56a329288a00340047ca89109beb47246fa9156a977214442d909e9f533ea447c4e63846209cc9d650f981fa03fc87c8f5aa1732dd485c8b4f16b14ebe86993af1cc63ae2a5cc3df12213f966768cef20c23f92a1acb65286a2d9aa5bc1bf03862442a31d4630b2223caa5ac0a101463acaa3fc3d307de241475b87fd28fd52ce64194b199ea324c6729445295f3efc66954ad84aa0bfaa55c08905f552a633f88452239529e0a29376a94b241421491c8a94724142149156a9430f843fa8904a93f240411c9184a93b03b449b80eea403240c90091089e2b22ec44552e3a5c63c5447e5185920246044979184a93737dc1668eb6a92338fc71d949111f5526634790b49f6f022417d4fcd91ea3f3447f88f5008e10bc7f78da51f6d525e0228fd69f073e0c478549591e61034a445493a7b23b0c75b54918cfa4b2c8ce548f912a222aa46c8b91115522e76183151d6d522601c90f4a04723f413b9022a90f011407a548582864722a41c131025e23cc47b867d112a442aa40d34d01e9)))) (q (q (ReplayFast.packedGroup 6 0x3d6c7eb507991ee227c83c563996ca58e45b351118d2a4442b67c8fb11a217248ce56cd875a4262b65c59f22815b2635b9052ad8f22ac48956c5a69a03c2b61c2df2d015ac657f96b111e95b06a78920524b94e1e60d88ff11fa30148649386ad7f173c2cf95c0a5ef4bec97b56b1a89a5ac2aa0d245295e5502b5ed03f24895aeeb1c8eb6ad7323ec46890b0ad6f36ec75b56b5a6fa3adcb59cc79062a31eab58cfed27ce53c2a00cc1b11fe303c6119400ad5f1ddc888554199ca333c67a8ce12a824ff2a45cc7918f64df4a45901aa827240c7248e4d0b1a504ab56c9030d6a5882b55cedb2cf95aa630686151d715a9e5b28b6ead4b3b1475c56a3a0064742b50c89511ed5a7e38493d4ad3b1c143619362ad371fe43fd8912a34f24148d38eb4ad33518c8a15697920e11cc24091caad2b3f7c62a55ab920a336c67095aaad27485c7e555b188e611d44885453a05e227c8c452338e161c247725449893658f448255ffabfe51227fecc451ffa48ca9f6cffd27d957367fe95cca62b3ff49a5931528a656c2a78cb292bfe53c2782cc451ffa3c12a08cffd2821420e7fe9082ad233ff498a53ff9ffa4ffa9d1cc451ffa4e8a8fdcc451ffa47eaa01cffd188a500a7a0d5ff16523d02a06cb292bfe503298dcffd26354cae7fe9452a8a33ff4a285263988a498a90ecb292bfe48749955235988a48d27e9cc451fa541feaff907e9e1357fc5948f089e8f2ca4aff8f46a4c357fc5949260a4b357fc5949258a40f57fc5949206a89b57fca26520babfe2ca49055209abfe2ca4904544babfe2ca4a254f35abfe3cd2799d5ff1e653fb65948feca4072ca4aff9202a4432ca49104f2796523c9c59a8b4ca41f311459495ff243a483a7d6cffd1f593f2e7fe8fcaad1f3114626568d96522ccab45cb2916615a266228c4ea34f3fc42d191a6ad0f06b489c5685920e11cc24191caad0745941d491caad03241c8e5894f220559fe1548fd6acfb23d434985172aa54c4632a9310a30f04bc8c3516d806245b2b3dd5db202559e610781032a51386e876832aa64f458499391891c364582b3bc8fd06864b82b3ac903120e11cc8e58e1722c942ee5948c452bfe306c85d53fd9ffa48649fe5673a9423b149ec567191ea145430a95d0a403518c8d889a3240159be5b88b3b240959b66ca82bcacd720ec2e48828acd356248a55489907223f4ac4883b291223cab33d58921e9529624d94a4aa7f1624a9f5665965257fca268fed1e06512ab31c5112601598692d8f48acbf3b6c809565d91f243bc47a565591e600e4b2a565b8f2243c2b2cd5891051595e483889322095956479812f082a43d2b29c8390f0a20a2821cddb208537867008de11d6d4aee34792baaca336ec6d194c0ac9f142475c564d9bbe37748a6564b827204b48c3564991fa10548b44ffd9ffa59244828d3b118a34f27fecffd11f1592669d849d1a79487e5948b33243d591e5af90b8ac8b409c47f8427050a590e12a9118ac833b6c24e87e126ed58fe77a919eac7b241c4688791222558ee96786930cf158e632d820311f158dea6294fb065558d625e919cac6717640b588f4ac6304bc947543991f22d445ae9438ac5f241c24a903ca4ef30bc93b8c30a07b241c81e91ccac5b4a0447e4da19b423adab15cc7f2bb958a61a19608a04700dc8115627a95e3392b12c907092a3eea7eac83f1fa9588e2e990dcac43240c3f89120ac3f4974844561d920608ec23b9164ac37375c6f09042ac330bf449a82feac2f3dcc178561596ca08045b35613a16623c2b08c2752c11583e1018b3916ce2d0ca5e560d86662584198560b814a0cbab04c0a50665581eaff8a7b279a3cd2b02c49521ad580e04580ecac035124affca5529f6295aafecb4516b256caafdd443184d57e61a095f7814a0cc2afac6d70db23ad2af9ceb32be3021c17a55ef920620e4890503d92d640f2af6c8570ef620b2a42c905251a0954a4255eb8bb645027e1cfc3132e4692977c8f90d364bbaaf4c89526d9423e18a8767211d579e77580392315579647880fb2b91578e12a849b2481578604482f4abbf3d245b78b82abb75714aed55dda9da333aaedd02b247d3a0e7b993d105f601fc75b50d1a1a23a0aaaec12f23113d2e8da8db723013d2690e8f489e0b48749138b5f1e0a2dcc9158b8724623d2c7e99443246e309c81f8c3d248a313caae9450a113487484455d9a43a3d2a914d21d2451575e90e8f049e1348747845261a43a498285dd21d2175575612a88feaba7240444a90209f2f240c759812f1f2d423e8478eb6ab134ed4ac488fc9f2f240c964902b1f2d57462e9869323a1573e1229194ab9b336c482934b19ca4c549258ccf28a2332c80e8cf4a2db02c4024916cab97241412a91f31bae4722ae4c8f1006649ca8fec59f23f9571e0a383c8ab8b0bfc6d982f4a633123c24e9112a22b241c44a8705222948ce6068c292b8648b4627923318c248dc638903f19064914a8b931928a1570e6149408ab831e24a8653ed98ba31cc91e903f248a49347d693ed1f96485c9098cf519ca52bca8b95bf990649ecaded0c318d14dae5b990b9218a4daaaddc4bd11a2472a9f9c04f01e139d673a87210e3e3a7aa50d4a127e63adaadcd0170f564b1c8c455b791f24da44be9364ab6b2c4c30d8b14ab672dc459c9204ab63) (q (ReplayFast.packedGroup 6 0x241463488f314d63d04902925d21125004bb2968f18aa318cb968fdf18e233b4677923724f60fbc3fe903f2a2e5ccca5792612f9d45a648288f322d223e4bec879111f6234495a88f1226623fabeed4ff2df544ce47e834304ea44cc1539586ad772d945b382012d755f6e0b296faafb323f4478834311e6241c8b488f9092a23fc13a9133054e561abebc21301d93cae483962f253e072c79557d58112084ca4e538bab9a5a3c9c594ecaf832d445b795b32f8250d2be9cb6516ce50d4101820121795c7667293ff2496333c665901d2e3945a648288f711f645a446893d4a2d345a447f57d1999e40fc9c3d517295e4ffabe7d3ff2d2a57728b4c8fd11e20d0c48388f300722414a9b827522d2562420a89030ef65f3c6028aed289e490c90f968d16722d1c91395ff2ab25a2c5a19647245248ac5bd8b872bb2510c47e90c9245e23cc47883431836309c61e9689246a23ec01c9169082a23dc862898f0ba65ef49068b6f17063d249c3968f19165d22be7c82f097a42ca8c8c62d0c5e4642b82c1ad2e095f369a58ce4af9704bc75957c9a1125cccbe3d75124b958ae9f68c5d24f633b46778c6d2a2e0fc43ff94af291658ac9ff57c5ae66481abe1d16112d6458abe0d36f1fd95e1e66d89052e5a545c6768cef2b9a0fc43ff9786af7f04cc99357bd95da23cc47a8b0126fe5ddabddc02f11e15ee624d88ff299a5cd6044849b11fe0954a9e95f321da012c14397351fad5ede611977eaf4b3ba4bd257b5a98a42cabd9d4fb21f95e06a7d90fca04b2344a9b878521b6174cac657af920e322c5bd953721b6123c6948aed289e490cb46921f11e633f44818cc910725e243bd87870f121b64a628cdd2f1a23fc60d95ff04aa10cc9e2955911ea0bd4b45868d2f5e50ec0458b4929f639944788a6b14f6489c1999405279a53c4af196292bae1dcc86a8c55168a59bc9b48c03245640943d3964717061db43b38cef170e3d2475c95d92a76303482b8c272b86308c618922d2f015ec681a9760af5f174c34690fcaf5b31e463d97ab86225ea618c8910af4f3be417f57a598d230bc61892772e7a1c04b998fed2cde2e0c7a4974b1ff95e8e580819915fd5e067e99780af430ceca5bc033296e451abcfc11329855e767638eb6af373b9cbcccf2921b55e5e1d583a907a25c92bcad0ed06555e4eac49760a62b320c62e951718da3b84a779314af232e1caec5781ad125e02bc7cced294233ba847c31b211d5da61899768adaf23f401c96d6ab1b563447a578d9dca40d4417543d891e50f4759578bab8a36966d294c0a2df2c74b455169a2d245babc4c82b1346209abc3d48b29dd5e1603f831b05ed5e0e85f8b14af035cb4bbfcc392d1d5df6483889522095dee1098f12a11b09d48465169854645a2bbcd37b1eb65c02bbbd2111fd95dd6a6290b2aee739a485a57719d6e4124a118dbb041a44e2bb7cdb11b7a0beab87d2892e1e55a2bb6ceeb0072447abb5c18322955da61868910aecf31746365167857e459abb2cccb28125a246308c6918e248f481f8cdb120a5004a01968f18f231ec9be972d0eda4be2bb1c08505e95d86416898f10615d7e41c877b27d6263c416575d9d7a57d2badc14121ad5c26b848ceeaeab545c63f9754ae17545cb8557599fda2d1278ccdf305ea3c1c78c5757a1b65be6adc882aa43b5a3c90e8f0918755d264828cfd12065d24b7c8d28aeab53b4ae657539c5e10f2ba8cfed24095d3e7b990489f7f30bc6188fbf0df6244aba6d58910555d2e63c8c7b26fa423aba4ccdb120a240c664901d2e59596eb2d8906ae8f3c7cba2d0d91f955d0e6078c22a11f1db48474f7791ea3ca47bb513facbe44faba0d2052c3d5cfe61c968f18b95cf661782cb18615ceea00968eae733f1c44557378d6e57bab9acf8b2ca20bdab99cb13162a4d5476296a8ae6331a45ae936b170e5764a218b5916de48bc6138b83187a3d24b448c0d246a308c9d1572f810e3acab37cb45169e52fc5ac966eae5b31a46319720ae5731b4a77504985fe0bec1249048ae532e0c7a457279fda2d145ac572585fe57147965723849e0bd2b90cc71247a49ec81f971faa2e4914a578ce52e3b33d4b8dd21327f944ce89988fcae333accb8bc24f23295c56a11807b05f95c4e2418e1f05fd4fae3bd93eaa2634e1cb475133a26624a48985711ab1220c2b87c4832b89482e9059088ae1b02bc04280ecae174914a579317a62e5142b84c3ef07e23adab51c4732b624d340e08de52d4603c2b6dcced2ce633bab4acc5f18da5534b4a8c7ea59b240c96683470676029447994f72cea5b6cab4934d0422081c8a194f91e42370c9bd812f010a5c1eae78eb2ae0b081c8a557038b465432b80c07f29f15be63bd88d12df1470e8e191c12a665a62b70c6b710725b82b7fc21101e15bf62c185972bd55bee0e49630a7ab22549ea56f991225232b7bc0892939440e8179102adeb19f447b56f391e20fec9d288feade356dc7b34e75868620e444f92e9219a14dcafa8e74addf55b485856ed9d6a5bae2a49282add31adc41c889f203d498693090bb24c65b9e8648c02adcb25ec7b352efa5de2412b71c79111a222dca4752f7a5ee240ab70c58d0f795b7e92f9262adbb1aaca3e56dbacea55d2b6cc74d285d5b5e47e834322dd5b5635a87bcada7241c44a9104ada3) (ReplayFast.packedGroup 6 0x576479b97672f9e24148b488fb11ee23e4bfe953721b623fc496935d1e0e4f54bf988f12f6a5d7c48188f306da4aa447888fb11ee23e4bfe953722d2436c7728ec1120a5fccbda975f12060db49728aed289e490c90f968d16722d1c9138b4f16ba43145b992292c465154b458b43297e2e24aec8f3711fe306c34792b927aa34a46658cdb19fa231422d92d716f6322c19590a105464d646018c2f275651fcb9852a9a07a0bd46d597d0aecf5d9c46288ad130e22fc83391cb05ea0bfc23b808b1f9e194c99790690ec63fa2bb3cb4f16ba23e48628b73297e2e24aec8b7b17063d24a9d8c271e0e1a3c48292b919b631a496b8c8b216609d41518c03185e5cc46069231187a33bca3f8c232d121f3c9be8c39246a42d4b4792370116318c81f82fd18e20c246418c552ece5e1abe8d4ff26b24a8abe7c8f9120a23dc9ea91692fe623c4bda953711f65d7c59c88f52c465d2453d8f332ab25a2c5a194bf279a23e469490c5169e33f45bd8b831e92322cbe757498f2623d42d297fd2cfa3fc2bf9c8fb11e224144798e2b2fe64b1c3c8877b0f261e54483890309665d2424a97d125520294044821329f20bec6f9946101fa03fcbdf81332d8158c60b29630a5532414bf987930f2a23ec47988f722d223c43c88907258e1decba497d1092a4aa448193f52a6e23fc49696fb1056562447988ff2fba4fd449696fb2ada12cc71592232c6a4a6ca99957aafbb12541558287050257c4af981652fb955ee47f892d0846125447997172af64a8cbb8818f2ef15dc64798dc326f6360cbb7977130064122bbcc1651d66072c7ac56fbac663b94b7d8ebd26b25c5c9518eb2afa312cc9fa8e2b11ea174cb7792b511fd5efe48180fd01fe5efc7ad52b5892a240c05280892b0e52ac6f982b11fae03f407f8f5b02664c9cb60ce0b269a56c470f915eae9323cca9b88f7167245a447888fb27ea5fcc4828791120e5d249bf8aed289e490c90f968d168e489c5bd95d7169e2d7447c90c516e62e1caec8f370ef6240c69487950f2633f447f8c1b2d824ad44159589244629ec9e68f332ab25a2c5a194bf17063d24a9d8c27245a5024b44923514d65ffc5808c8b2fa15ffe052892d03325c34479868d033206540c4939927e6519ca9980bf228658240979358a44755b491152b591e64dfc576944f2486487cb468b47244e2decaeb8b4f16ba23e48628b73170e576479b93f519fa174c7728b0128aa5ff4aff968b14f65ef49e692052cde49745c190891e92303ca9d95c318525a249169235191629acbe856c198362bb4a279243243e5a345a3922716f6575c5a78b5d11f243145b98b872bb23cdc48287910ef6240c694879511e633f4a6295f519160294bfe95ff0666501453d9559068631549e6968b18062d0ca2194bf184e2e0c9168f491fa65d948448a6b2d815d2647c90c5169e2dec48287911a521e543c9877b11e633f447a943b14f629acaff93cd19165ac4aac968b2cde2e0c7a497ceafe723dc47d890527ea45a4b1188f511e223ccbf9974927ea4ad4bfa962311ea54dc86d85db25525d7c481980511fd5d2610996f7125a23fabf9caed289e490c90f968d16722d1c91388f711f65fd45bd95d7120a4fd48b4962328aa5a2c5a19647170e576479b88f52a6e436c2ed88f32c6612cc71588f119b633f447c8b4f297e4314bf98b831a523d24a9d97492ebe5d844818ccb2b125ffc53d80a51e665ef4902925d2112303cae18c292d1248b491a977919165cb4a00968eb00b58ccbfa892d300a3af494197dd01164a8ca9e9290b00b58cc772935d1d823c1caf897dd25464a42beec2872fba4d62c01c1ad28454aa62598e2b298a57d447f8ebd0a6e5ff49418423125a022c95182fb2a7a3acc0e4814125be41f46f18e2125523be4188942f205e227c44a91d706da240abbcc8f711e633b467790610ffe0fb41f783f1269a5de4a7c9533124a01fca3f92890cae51a48ef580181f606bc8a457ffa2d254dc47d88f7167223c49fa89052c465fd486d85db16f623e45a797f31a525154b458b43297e2e0c7a497492ebe2bb4a2792432d1a2d1cb238b872bb254ec862921f244e575c79b8cfd0d1e4ae460d8c27245a5024b44923519165ffc844925d240a57fcbde57ffa8125a24665890319b62414a00968f2eca5cb462a8ced19de3f741a0847707e20fbc761961700e63adaba4caed289e490cb468b4728aa5a2c5a19647170e5764a9d90c5243e489caeb8f3719fa5314afa8c8b183614dcaff8c272f7a48b4a0492052d12497491a908928025a3cba480a52c1250149748c552ec95ff62a39282a5ef227c97b57fb9dea554a9aec5db1dca57d49ae57f9a33e263c87f57f79fe2436abfac90711a25b4abf9c8952fe32344a4657efa49e464aaa9ceb51cae554abf6d2b925ae3ae2bf5c895120d5fa641c86b70b121ef2bf3d4c506555f9646288b920795f8e763939eafa35024b448c1b11fe332c4818c6911f22d3c86292611e8e5004bb2968f18aa318cb4a8fdf18e248e4a768c832fa15f868628b50af8f5f1c844507199da33bc7ee83f107de41c2befc8392bd944ce96997d9113e240abecd2d3229a518c80f57cf95da513c921921f2d1a2d1c91395d71e665564b458b432c8e2e1caec8f372a76306c613922d28125a2491a88ff15fe23d4665890319b6))) (q (ReplayFast.packedGroup 6 0x23e447b97fd2f625ebcbda97610f121e1cab6868f301a43fac08c0a530165d84c0891cb239a602404481c90396478ca1e82db1d7640d429b938ab0133324c089537107223dc052980b2ec21e24baf8cdd15da513c921921f2d1a2ce45a3922714f63cccaac968b1686591c91493cd204a34a435b889f18d223cc67e88f9169e52fc8628b8914d65764a788f37240a496c7a4953b301214e429b97b12f1223344678eff191657e419890a125f6315473a8c03281e16348318ffd221219ec40090b6b01323dcc0880a5091e3bfcc045815a5d257dac09c2531d656046a9b88f7014a602c25e97890ba623d421988feb01720e436b86d92f6a602c25e85372f19603e41c95370dae1b64bda88ff097a10ccbc688f51c8250eac03c8390c5a44249ec88ff2d5754dc21996ab26ed6036aff88f716726034576944f2486487cb468b47244e2d3c5ae88f9218a2dcc91495592d162d0ca5f8b892bb23cdc66490251a5220e4948848f2a6e33f4bfe97b12f5e472cbda975f2ec25e2466e90350cd2598c6458b7b17063d24c03953b18063034ae18c292d1248b491a889f091e2bb447988ff183610cc9e28c2311ea2bfc16d92112af6503cbe7580d814a381c77f941d25e5381ea9b8839014a602cbb08787113e38ac25e84b32f12174c772866711ea4404210808b23c653e407e8ef91c0e50bac05d4c5066650149745809aa364bcc4b193c511fd601e94188feaf5f12f4bd757b19072176c2ee95f52f614a46a9b92c706ba240c41c97612f6a23fc25e843328b6436a941c2752165600e77a910caef33d6ca7c576791e25d9c47f577183fa2442bb3c8fd06860294a975805841e4c4a9d1d31327455d4e963835d2fe93e0607f890306ba56c47c057e1afc22dbabd4c343053d388e7118e1d1221381e70397a8a6cf0a1c14095f2ae5b23d4580937f21755e2ebc582feaf4b0cf4199573199165564b458aed289e490c90f92272bae2d3c5ae8b73170e576479b88f911e623fc60d8433211a23d457f8c03283a4844b988c552f493e6e9f4902a9b1f2c4c58a935503820c3418990ceabd32bb4a279243243e5a345a392272bae23e48628b4f16ba2dcc5c395d91e6e57fcaac968b168652fc5c18f492a76306c613922d28125a2491a88f511fe095447889031f66332c9fa8cdd2bd2225463488f319fa4f1417a95c5011642146018c0d1846363c34d8f9b19165cb4b478c39185e30c49b39027280a55ea6c7caed289e490c90f968d168e489caeb8b5d16e62e1caec8f372a76306c613922d28125a2491a8aff11fe29ac47888f319fa29ec9e68f41240a4974844940124be5a3c6318c71247a49eca239083295e5114b4a926324c25cf49aa5085920610541a1803904ea404478ccf4f053d5f761268eb6a7174ba419857c981d20bd29d1d5b122c9583e7f68ec92c1e4d52be7d4092d1223fc63497cf27465a3c93b973d2f92500286ccfe11e3e3eb486c8f3b1f963d32be7cc692e5a12f498d51699206332c7d9972ca2cb240c8b2893f22bd5776aee9690afe7498caa652a391ee241447d92a32fe623ec4789169120a54dcbda975f12065f3c24a938b014a0224ac397dd11a258bc19581c903964d646f58f191e5642148728d8f087e5d4ca4e57ddaf9e4e2c47888f32fe654dc482916911f65ed4baf8903234623fc24a958701120294158949d2ef638bc47a97dd25694a8e48387912fe95f769639622a7175f3c47897f32a6e24148b488fb2f6a5d7c481938b11a258bc0e481cb2d8223fa9c5d7cf120a45a447d97f311e223dc47988ff2f6a54dca68938b11ea1254baf8903125a5f749519805258e1e44bb35805aa6e601486d557b8a721db4a1756fbabd6518c8a356c1a6b242ca954d7fd259b3b949115767ae2e4a7a9c5c5d32c461e4cb7757cf91ee23ec59c916911e25fccbe78c8b11a242cc052941d2142315460188ff15da513c921921f2d1a2d1c9138b4f16ba23e48628b73245248ac4828d292a6e5ed4baf8cfd054630bc60d8b7b27165a2caff9558a71748c47e98b4f16ba23e48628b731996240c66d890518d22d0ca5f8b892bb2510c6138c3d2d123184638923d207e5cc45c18ced19de3d243ff83f1181a522c6118c831872545c9c557cf91ee23e447d88f311e25fcca9b890522d25ed4baf890323464f54be79767259a4b1cb4288ff2f0f029421c8423125a4d34078821112220cec19851a3882611d48d152cd95da513c921921f2d1a2ce45a39227169e2d7447b88f9218a2dcc914976714f63cccaac968b168652fc5c495d91e6e5f3c482916911f6588cbde920524b63d24a9d88ff2a6e45a4bf988f12f6a23ecbb0958921b623ccb19890511ee4f5469490c52ebe332c4818c6919fa10e4211892d259a02944b597d11d7a02149ae94f91e0e5d8c24191a326994b3696682750546300c6178c1b181a48bcae18c232d1230e491a968f18c631c491e927b288e2dec92e908924be498c62f8c6d19165e1a8d1c3470412468abe8c36d2fa15d9e47c890511ee5fcc47897b52a6e23eca68868f2ffa5d9c3c9956d1dca43f2bb3c8f711f223ec34789052ffa4f546948aed289e490c90f968d16722d1c9138b4f16ba43145b992292a6e45a4bf988f12f6a5d7c665890319fa436cb1197611dca4d74a2a883d106e1aac783968b11fe306c5a194bf1712) (q (ReplayFast.packedGroup 6 0x174c7a388d111ee436c43b9797120623e434693652bb6095447f55db91f21a3446885d321b621dc44a80a5091e0bfc17a808b216a46f4aed86571d863ae4358876723ee11dc7f48773066147de24788f311a2174cbb197b52eae04bcb6088feaf2f22540528903091e38ac259846308aa45941d583ad07a243e4bcb958705ea47dc47c808b273239fc8de95330c4a51ac32b877320153d1e9518f47086623fa7a3cd2911e2604448192a311f65d9c948848f1e8e472c7e2902f11fe23cc478981112063d1c8d197672d5629ec7998aed15fe484447d88f50ba6513c921921f2d1a2ce45a392272ab25a2c5a19647245202949518fb319964a4424788f718d254dc67e825508624f1495a95c505ea23e45a794bf16f642146c7808b218a1a345c48b8318063fb49b495d91e9248aca218c0d240a570c614925d2d1248b4844923528025a3c9a98cdd19164c6a82fc7d50fa242d29a9c8f92af64d0c75c86b10ece3bfc7f44f4791f65aac478981125465d9c59c88f711fe2bb4a279243243e5a345a3922714f63cccaac968b1686591c9148b7b170e576479b84bd096638ac57f93cd1206332c948848f18d223cc67e8255278a4ad4ae288f9169e52fc8428d8f218a2e0c6018f492886303453595c318523d1c85d9689245a500491a968f18c65a54638923d24f6511ca2294af27fe333c64594ecad574a8cb55843311fd45a64798389071a602e8a1892522895156a2a968aad575aac478980b2ece4a8c47d92912a6e23d48b4935311a2436c3ce879f28754d4e24791cd03960724b6088fea2d323dc95188fb2ece23c4c08980b2d5645a44bd85370a7223d434997b511e654dc9a988d120be436cbd9879d10ee3cbc773963b25fe4a4c28b8ef72cc618943728eeb0dc63ae48de933701160d048f187671fd14d4e576944f2486487cb468b39168e489c47988f7254623ecbb388f13022602cb55916926a65a2c5a19647245252fc5c495d91e6e2bfcaff921112f623fc481848f1f8a315494891cd1a5223e48628b4f11ea1a4c8d197b51f66332c634953719fa09549e2967b05ea571463d8dab210a363c6018fed2886481492d8f49181a322cb608ffd23f604bcad697492f2645828b4c8f5252254dc8b488d121b63cbc8585169a2d2123c8e681cb03925b0447f516991ea1a4cbda848f11ee23e4bfe916911a2417c86d97b31dce3cbc28b8ef70dca1b8ca0e95d2a2d323d4349890311ee472c7e2902f285e59ec47f5421aab25a2ab3dc8f911ea09549e282f52af61d9c04593691d723b0c28a967aad574a8c47d85d311ea10cc47f580bb0224a8c47d976711e22ce447b980b1f0614dcb55935b0c4a2d9ca10843311fd508694888f32a6e508425e882b2b1240449ad953321b62bb4a279243243e5a345a3922716f6575caff95592d162d0cb238b872bb23cdc2598e2b091e33f447a8aff0d26495c85892112f023fc47738c8b19ba34a48b488ff2bfe2bb457f92112ab25a2c5a1953710563374c0a929111e656248088903091e0954a5b82f523ae079c2399377079e0e34bcb97a123c145a65a88b5916de2e0c7a4953b22d223fab55d2a311f6174c47a843311fd602e47b8b39254623ecbb388f13022240c948848f11e6602c817889522ca475c69495ad07560f44b5585d311ea10cc47f56aba6b6189c5b396ab086623fab55caed289e490c90f968d168e489c5bd95d72bfe5564b458b432c8e2e1caec8f37284212cc25e9291091e23cc67e88f515fe42c49088c8b296e2d445ac8b6f17063d24a9d916911fd602e951980b11f2578c47f54b7891e60540f082f4a6b74e644bf9634b017602c95188fb2ece6044a108b7b096612f471595370d1e57fc9ad88fb2546174c47a843311fd4d6e9cc90db21fa54cc2b08c8b1fe24d6c21988fea6b7337447d95372ece436c797882b2b122ce4aac968b1686240c95188f12522123c47b8aed15fe4844c0a88ff11e609549e282f503c2079c7dd91d726ee4d6ca17838d2f2e0c44a5b5815aa6e436c7978d29252223cc415958920222bb4a279243243e5a345a392272bae591c5c395d91e6e43142478cfd169e52fc5c18f492a7623fc8b4c255278a57148428d8f273e300c7f6922f181a4814ae1925d2d12422491a9169210e5dfac07cc3b2d1d602e95184bd1c863904a1d88f5086623faa10c4bd2a6e266436b88ff086623d42e98693287650848588e7b0ae2404ac08d2a311f65d9c4789291091e23dc4799537204a227c41c86b73022602c8129291091e603cc0a95371072603cbb087870f1212f4a1d88f5086623fac0ad1cb071e6054a9b88392ec21e1cbaf88f7091e5ff481a96ab11fd60562479291204a473447c81cb03925b0447f580b814a602cbaf97610f121ebcc0a9537107223dc052980b2ec21e1c44f84bd2f123b9429b8e07221560567e291cd302a14dcbd890352f123bfcafb90a12eda447c73a8e531d8e5cd476395330cca3d74804904eae6b418c47c81c92e696046bb38839254623ec81288f12522123c47b953730224a8cbb388fb204a23c4948848f2f5e603cc06953710725d843c38789097a50ec47a843311fd60368e681c903965b0447f57af8d6e20e447b889f204a4a44247953711f25ff434797b12f5e5ed4baf97610f121e1c81a956d2cc6603429c980721fd6036a9b8839204a) (ReplayFast.packedGroup 6 0x241c24a962523ae40bca178f8323d64d64b8c580986525c5c972581f814a607ab68c8f711f223fc881892d120a60b43c889070ef6240c3c98795258e23ecbd788f1254623cca9b96d1234660240528ef7303e3b9441595892f0d608677295f510555e1eb3a9786b01323e446187930f2a5bac2a6868f1dca3fc4afa91bd2f6619e4b57882b2cc6194c32c93110c4a189cc0d883720d23d52b68c8fb11fe440c2118439125a2414c168791120e1dec48187930f2a4b1cbd788f1254623cca9b84b32552029477b981f1dca4fe44158ef52b1203c4827c0fd01fe4d34bdf8e2fab620fa48b2581f9c76607a77bc6d9303e57d2b17c5d32f41440e88188f6a98f4d34a15535391f2152c3468fa8a20723ec47a85d3120a60b43c892c711fe5ebc47892a32a6e440c9fa880b103a4d4c482982d0f22241c3bd890311e2440c9fa88ff25463af471d94c70a9623e4b1781c92d814d4e7f88ebb26024bbc47a85d3120a23e4c0888c30d1a1694777854526ca394c7ae95071d724c2475091aea92f03eca4b52efa1660a0494f510391f623d42e98905305a1e44483877b12061e4c3ca92c711fe5ebc47892a311e654dc8818ff12bea3aec980882b2b124bbc9a988f3254623ec47897af11fe60b496389050ef61e4448388f50ba61e5488195f51fe24c04a9b882b2b124bbc75d87931c5612ccb77911111ea241c9fc8ef511fe5bbc05280891dee58ec0798e2f23d94d4e9a9904f2c5e029448381cb0392253c9ac8eb3239643ac8ca902f1ece0ac41218ec72da1413e47a85d30d26413ababc0a52a6e0d0423b96092eae0a04b1d812f01063aca888c0a5039607249ac8eb3232a0ac41219199af7e3f5a717c0bd06654bbe47a85d312062414a9b88f925de6044461868d1dde0294045854526ca4fe48018eb9234603b407a8ec91c5e5efa881c8fb11ea174c482982d0f22241c3bd92c711fe5ebc47892a311e654dc75e8e3b0a6e531cb75808b0a9623e477b9775105620f441b910303924662881c0a53036440ca17873721ee4444c045199a6b242ca77bc0a5120e240c71584b327f23bd4a4e963b01e6012c15880fd01fe465475981c9025e4c9c705934d2b6212147c3582db05a23dab3ec5a329314bbe97788f4a09f598c47a904f2cfa145c4bd859b1dee3d9437286e3233160b647d982d30424fd4c1388d111fe23c447d97af2a6e4a8c482981d305e072c0e49359216560be482962f305d60d61578fd6a603144c9805833854642cac18c92d2fa25f6c9ac90b2a09f23d428b96631dee413c3728f66b05f240cbaf9735913e57d47e1c58923f560b6c1388fb3042322c4688d292f5e4fd4467898f119a2bb4a279243243e5a34a9b92a3120a57fcaac968b1692489c5358c1b11fe23c486188f319fa23e45a790c516ba2dcc914982919962ce45a194bf1712576479b982d120a23e4461854d0d1e52647e191bd0b4657d498d97612cc620dcbf68f65265e1b04b9a582d94f64f340528f5d29e2606c601920518aa510c92d8c271e9248b4a048fd32d12318491c903f305642245bd925cb057322c60d88ff2802497cb478c5d18e6320ca8b95cd29da31fc933926321660a8c6175829aebe5c0cafa582791ee38ec75e88fb30422344bd793f52a6e4a8c482981d11fe23c429b94c70a9623e4052981b3046240cb1781c92d813c6601c83431e31609648289032eea5d7ac11d75f25d253141975821aa6e4a8c48288fb2f5e436c2ee98192c4623d447f892d11e2029447b981fa98e5bac045854b2fae23e2c0ec90711a240e2795c2811e55606e1a08330b033176c2ee931aad375a6c677549991f21534a4c53a19186168c9d05817848646529c5cf5b01e150f6a99919ca2db09fc8b650e5a1ca4a72c04c67b213d601e2a59100b01b059c0b28eb2a413482484457af91fa23c447f8f5d84ea58a28b6c16722d95cd63ba8744ae135c24676571fa07e320cb8f4e0796f65ca29b8d3711aa64fd47a6581191f2230c3469810a3c341f46d89136a22322f488851f791ea23e4461868d0b4a47dc85a57a18d1a43f2a5bc08b293959865b79660afc35f84afe5815ad1e4fb2bc9ce53209d47ee48188390d6e407a892d18b133244927e1c90511f2230c2ce8fc31d1647127fec5a3263559ee47c85a323895c2e641970aa66f5804aac968b15da23ccafe8b6f29e24004548810b151d5b96b728e4aac770abc0765317a48a4c5a98dd5f52dba3ad29a9c90708ee5a0295ad263185e30c4774870120e15aae7f6920ca0172ce490451f78a96554aaedd4af199e33946708cf52e6333c486cd21321b15e5eac484152b2257a63bd8902aecf23e4461854d0d3660462d290b4a5474a8cc08843311fd6046951981104aa23fac08c8ff15da513c921968d16722d1c47b88fb3022241c951889526da5d9c4789025120657a4bcb9587169e2d7447c90c516e629ec79995592d162d0ca5f8b892bb257140528fb32fea1e4466e8ccb258e349c4798cfd210a300ca218b7b2e61473eb4491cf2a2d5e5e47a890711ee5fd43cf879d11a250eaaf4d2a32bd2095447f55e9a5465d9c47d9811120e409447b97f5258e23c46938791112a4db4ac38b39014a2decaf44f47abca3dca948d7b12f1160469519811086623fac08d2a33022578c47f5811a546604447d976711e24a44479953711ea))))) (q (q (q (ReplayFast.packedGroup 6 0x53ec67e8e2b27ea12cc5bd982121b62e0cac492c70f223d246948c0d11ee2ce4ae18c2923ee43149029689245a24b492e923521125004b478c63247240fc90788f9118630bc61892772e7a0a8c38086e10dbe5efc19980f50682022c77192f0a41f306c47c90c516f629ec57688f3279a53c45a7920524ba422492f937f24c6317c6398c832a2e52bc9ff8ccf29da31fc90797ff1601402e80590889ffb3ff4a9b88fb2f5e23c4c0c88d127ea23fcc128f2ba1660a1c7955819aa6e4a8c48288fb2f5e606447b88ff1ffa54dc951890511f65ebcc1694fb303a23c44798ebd0abe469c481980921b64b1cb408423125a10e4c188fd7096603f407f934d2b62608c8b25681aa6e5ebc47988fb11e24a8c482981d305a53ec7fe88ff1d7a157c5768e6514d657fcaac968b234e602486d92c719963d74601944f2486487cb468b49244e4f3453d94f1168a591c914922b1cd25b8c6948c1b1916430c67e88f515fe5a0457f88f52a6e5ebc47988fb11e24a8c482981d305a53ec7fe88ff1d7a157c5768cdb1cca29acaff95592d16469cc0490db258e332c4818f5d1806513c921921f2d1a2d2491393cd14f653c45a29647245248ac73496e31a52306c64590c31c5612cc5bd8b872bb2510c613922d2a0e2d14bf08b392419541e5c18f4928125a2491a950716a24c9cb04877306820cec9b88b13162a4d5c70781c11c9624447179732a6e323fca4b93cd14f633f41a0833b18aa318491c903f26e231cc62e968f16724824a0053719906545ca578ce5249649347d693711f96485c9098f2319e95a06c0d8c552a0e2d44afe8b892bb2510c613922d16f63f4c5c18f4928125a246309239207e60ac844900b26ae4dbc7b2942f205e5a02c11c3e907d63d6a993c9032a6e5314157935910563f5c097958901fa03fc9934f239fca59e4b84550791ea241447988c30d1a16948868eef268219448dc867b20063c7432b865526223f5c28d950701f23c8c8d790bf0fee1872c04c9030ba658cc47a8213084624b421c983121d203c4be884b33011469e47f94fb0ef6588c47a8213125a3c4ac0fc34125d13ff67fe88f6b0333fc4c0c90da9ffb2d3c576944f2486487c47c90c5244a5a34951890511f65ebcc168ffd14f63cccaac968b16922d745b9922911e24f34b718d29118654dc64594fb218623fc60d8f5d180648acc0f898f27ea19b4c0d8b7b260a4b5c62a8b872b32576491894431fa6309c61e968918c248e48d3877b304614dcc1451a7999640fc8d394fb3036315479995592d1623e48628b4f120a2bb4479953719fa3904721935323ee29ac58097bd26fe4964b37925b24ba3d24844982aa34f3fc498d8e450b46564c8d390b5238e18ac39c8629285d607ea9b92a3120a23ecbd7982d11e223fc7fe96e329f623ccc0f981b25de440c47995372546241447d97af305a6074c0f88f129f623fc7fe981b25de240cb7185d30bb623d498d892d0872108c75e97d12da1440e86d92c70f2a1e4c8fb892d0872108cb6852ef8ef6608c86d85373031607ea9b92a3120a23ecbd7982d303a23c447f88f91ffa3d746018b4f15da513c921921f218a4894b468a7b1e665564b458b4916ba2dcc914922b18364f34b718d29191653ec66d90c311e633f471584b316f6607c977975f0ef6531486d98190bb619ac7348fc122054bbe5c38ccb2bb2510c613922d25de2d3c576944f2486487c47c90c5244a5a3453d8f332ab25a2c5a48b5d16e648a49158b872bb2510c60d8c27245a332c47f93cd191653ec479953719fa531436b960906820cec62a8fd3302a436c3ca8ff123ee4d4c535937f125a108c58097bd24b25bfcb37925b24ba38dc7a490891fca5024a0096892d1e31849f652efa9a24c6c721935323ee29ac58097bd26fe4964b37925b24ba3d24844940928025a24b47923518c648e481f8b392176317c6398c832a2e52bc9ff8ccf29da31fc933920f18aa30bc1519404b03f240c35b975f0ef6227caf794c521b61fcc2ed9102a6373fc498d5815969e2bb4a279243243e23e486292252d1a29ec79995592d162d245ae8b73245248ac5c395d92886306c613922d1fa623fc9e688c329f623cc67e85d30cd623d458097bd260a4b5c9bf892d084659bc53595992dfe2e0c92c8c3d1c6e3d2492e96891fca4224630940130293ff647c88c30abe52647f88ffca20758241a08e74af0f1a3498e4e0d9c163834be1575598ba31cc64192672ea95f0ebe18902b05b23dc47d97af120a60b43c8877b11e25e1c9fa881d119e263c46688ff220624b496392a3303e3fc475d92ef11e6108c21c892d258e5b4447c88c32cc6153434794991f8246f4bf687c10fa63d948d4580981fa03fc9a68e2f1eb55b4605289071206468c198833b2dfe11cc8b28e1723955bfe9a696ff122146a635891a90dea1bcc997578791ee5e1cb688905305a1e4496388fb22064a8c47888ff125a607c7f88ebb25dd5e1ea9b88fb2f5e2414c1687950f264a8c47888ff220624b4c0f98212b125b4421184390f22241c3bd8903258e23cc2599787120a60b43c88907220623cc47d97af11e25b44963877b2a6e1e543c992a311fe24b4c0f98211dca20dc41e8ff11d76240cbed93f92532602434c909f120e240c96388ff304e072c77b5827a58e4d64b8b8eb2af0f02948278fd69def) (q (ReplayFast.packedGroup 6 0x107c4ac8b7b09660d748428c03218633f47158f812862113c23b96f11916114c5bd8aed289e490c2198aff16125804908968b16922d0c5af90b92f22510c79392271e7623cc9e68a7b2d6248345b79729181a30a491695c32d124e64a99841f0966240c1ae8e2b097a56b47dd96a329be392cbbf56f1ade25f0c91f9281025e404cb0491a126b2400c6d3543195da513c921843315fe2c24535960124225a2c5a48b4316be42e4bc8944311e623c49e68a7b2d6248345b79729181a570c69489591996240c71591652b720ea4ad6812f1f0e322c954944f24862c24b0092112d162d245a18b5f21725e44a218f27244e3cec614922d2d124f3453d8fb306820c9419d8c55232a4c4cb469239207e49149268fad1e9a5a4c9098cf519ca52bca8b8c8318e63174a1881dd1bca2d3c589921ca33329ec6398c832a2e52bc6728cf524263f847d68f4d2e8a3c7c6788ce1199e53b463f92672862083c6f28b4f162642ea9edd3db2efd3d263558fe8a2232304b5754019626070458a5731a10e603c91acc1b24bd369e6d380f49c97306c61156a3871a2bb4a278aff16125804908968b168623cc9e68a7b2d6248345b79729181a4c4cb518b13228e481c019961f2056421c76296792efe56dcacc52a9ac1246846d493589f63487c21988fb2c1e23dc25e88f50ba65e84a9b86d71f624aa42b8904c9f6342146018b7b15da513c921921f08662bfc58488f3254623ecb078f3711ee29acb0092112d162d2459c8b4316be42e4bc894431e4e489c79d8c1b184e48b464594c5097a23d42e997a10d1a23c405290c52a6e436c20f89590966240c7d9835d1996430c67e8e2b14f63ec49e696092d6239941a09281241a31547258b6f1fa65ca4606940918465a3491c903f2de20f3cad692352e66491469492072ba6587c36e925f1862603c9318c5d24ce31cc63f8c85288a53b4a578ccf19ca4e5c6709730ade323d44819165205e113c239923f269a404c8dc90031cb63f5cb78523599962bb4a27924316125804908968b16922d0c5af90b92f22510c79392271e76306c613922d1fa65024b468c0d1846240c7d988f3079e56b4b9992072c3e497c91a581da05e11dca175235b01e4fb2b3fd2230ae241327d8c6d92bea158c73d8565202646e47d88e5b1e393cdeb0788fb243e3cdc2e988f5086623fa79bc4bd2a6e23c486d97890f125314afa88f7113e14dcb04834121a9421647d921f11e6421490f88fb2c1e54dc25e88f11e6e174c47a843311fd3cde41c882b298a58a2842d0850ba623d421988fea10b421447f4f6383963d8a842c8f1068600e4481835d1c5612f42198275210a23d479b88f92cfe42c4a7d83329e6f23c4052868d1b6a54cc9cc567f84ea107c481841500720d0c7c080a52cfe0a7aad9d67926253e0607c80fd01f63e02b07c8f111fe3d7447e4f6391f2084c7b157c196a223e4be0960f2b655e0ebc18b129f77240c7d98ccb2f5e3eec91c96bca92733b4a498ceead532c4cb548b149f773ecc694924d1f5a3d34b49921319ea3394a579517190631cc62e848f1f763152b8dd34b282233947d98cf524965c6aa42cd7d1af252128bcc8f122f22402a5acd7d1afe52d2b7ec7952df95616480876f2b0948a69148f36abaf575c79b522ba45248aa79dd5d724553eb67d68f3a9e873eb47a15689ad1248d2bd7d68918c55a36b448c609ddb3bb4b465243a4865a32aeccb892bb15a2e58f968aaab3127448288c5094223e2bdcd7b91209559e4689566a447488c47d51c3a44623eab77d6ef11f54e269c491c2af435e8447d557baaf62402b02d60511f15296a5289049c97394472555d1aba223d2affc3090936020412a8300a9c338fca704ffda58e1e8abedc36d2fb5468e25991a2ae071e04b8157f9aff223ea900d201120558fea7d963eab235624ac853b186be4ec27c7cf8f120936fe6e58dbea6c71c249b14f1da0063c72b4ad695282d37866de8de0abbb52bc63f95dca43f487c47f582d806603ec0d780432291487e47b8aed289e490c90f968d305a23ec7fe95ff2ab25a2c5a492270ac229ec4798a6b11e24f34a788b452c8e48a4a9b92a3120a5ebcc0e8f5d180648aca0086d92ebe240c2ee8ebb1c7e38ec71e8cdb2dc634a47958f5d18062d14a9b975f1996240ca7d8e2b27ea12cc5bd982121b62e1cac492c72bb24444a218b39241a5f845c18f49181a570c6149689245a48d48cc953721b64b1c48183412eae58244988ed9264d466662a9199183631847ae8c03181a525c6459537184630e4b4797fb125a084cb7b57fb99fa4fb467797090f825fec7905199985e5cf41549198a80323fc47b88f12a6e4a8c48288fb2f5e60b4a7d981d21863ff4a00981b18aa23cc36c975f15da513c921968d2bfe5564b458b490ac229ec53593cd29e22d14b23966f171257647ae8c032886487c91392291e6e23e44618b4f1996177471f8e3d191633f4b7191f7218a34a49bf892d2da219b45bd930525ae2e0cacc8f49181a5e8c91795c324b23f4cb44925d18c2422491c903f30555b4621c892d084654dc86d92c72da15e8e58097a3296e6042a00caed289e490cb4695ff2ab25a2c5a4856114f623cc53593cd29e22d14b23966f171257647ae8c032886487c91392291e6e2d3c47c95370db25d7c66589030bba38fc71d8e3d1916) (ReplayFast.packedGroup 6 0x545c6418c7318ba5dfc59c8c2316865d22b41c8fb2d063cdc70694c521655a0e47996d711fa09d447f4e0d9e6e42cc47f8e0d26b202a475e8275055e5bcc90f841f086223d495188f32132240c1ae88f71d3e23e42e991a32a6e3cdc9fb981b0ee65a0c826904f28f1413647a868d20ae145482691d11cbe462c355956d25b55a0e47b96831ecd3836b7992a311e64264481921f2a6e3cdc0978e0d11fe10c413a82af12060d74479812f231211dc47a88f71d3e514c47c9161250257da8b0cf6712060d74479812f22c23b0c81591892b5a23d42e9868d20ae3afc1ae96710a2a45a48e88dcd1cbe5b348c588d10d56470aad6cf81014a52ce03f80f4ac070664b019810a8a3491462e945118e652ca74fc8f90d1a601ab41d02f112a5a0a979c53725e545fe059917eadb314e4b6c535fa6be3a7c7f456f190861fb48904f49aa76309a8e7cc3d239d5f8ebf19598a3db072c8f64fd1a4ca3f42c03c8f90b321954c0351119d0e3ae2777c8f50d1a174428b8eeea66b4b3c99a52a992fa3f3abc9cecb1225418e47a85a5268246e46d38eb8ac17306c47f8c0f2e62308c60190c92efd3ede24a8fb6a1335bcc84c575b91f212540e4975aad874c448ef505ba41a5f82bf4d5332af551e60509478a5d31abca3e567791fa09f4b3b4f31a62218f27a1cf431e615a9e87690a0a66f021c17d557b91f61a3487f55f1892a57c284cc8ff1e6e487c84c88fb204a55ec99b953710725d8447c92c711e25b340e481cb2d815f06be096a6a66f487cabd88f90922426447d9025266e263c79b94c5103a23fc4ac843311ea23dc974889f2fd21624ae0925523f63b6c82d52e9abea3af429b92e906560cd4058928d2d854ba6974960b11e155eeabd88feb00f3f3c4be92feaaf73cdc951921f213220e447d93372af654dcbb088f111ee10cc47a868d0f121e1c4c786b7107254dc7ae95f9300e57e444f866920c639d4afb5807b00e3ad4afb92812f255d266069199a97e5ca2bc9ce752f26447aabdd099243e3cdca6288f72b1a14dcabd88f09b4f18243058912ab1b1b6436b95152b1942664788f3711fa23fc13a90b29c1338244884fbb9e664842993cc3d2d194c566138c3d2d1248dc98a533791fe487c2198f3711f623c4a9b88f50ba65dd4bc4557bb03e582ab66c48f23994c56611968d2efe31c498a574191ee2ce486297409e6f0fec79b55d199a2338467b92131fc23eb47a697451e3e33c46798fb3199249aa8cacc032e61553e933954eab733be417d4de387f63cdaa3cc08501e9413e8278902ae435ebcb90508587f63cda9d1d3a312053cde79b88fe9f6331cc641560f808640aaa8fd4f72a3d3cde47b84b3243e3cdc481835d2c1e23eca9b92a3097a23cc21988f50ba6436c4788fb111f2124484284552dc6118c3ce879f22ca5334b7783ad079e0f34a3c8f5b014a3f5ca2e94970552378c6f095b9219d421690f843311e64a8c47d960f1e6e23dc7d888f9092223c425e953711ea174c86d84b312060d7471590852dd642c42b08ff1299a4654817845308e611dc21988f50d2623e42e9841f12b254dc2b8934d2ba2404c76d937728f25b3404480eb1bc60c04867957b284638146f090bf286146562198903092223c447a85d312b212cc1ae8e2b11e645947c383cd0392072c9ad93592a66465475994fb086654dc2b890f92c12012cae8833b219e083c0e080f7039e44e2842cfb116a22bb4a27921f08662bfc58488f3254623ec79b8a6b2c024844b45890311f22ce45a18b59210a300c5bd9243169250e4bc894431e4e489c79d88f111ea174c20f84b306ba430c67e8e2b097a29ec05293372e52303461495c3245a5a24993845308e64d347eb82af0552306c6178c232efe322cb048fbb0676337486783b9041e4262993c0a509222564259890306ba38ac25e91651f0e0f4487c81c903963f5c993804b2a3d56e619d917ea86300cc8a44fb191e64a8c90f88fb2c1e3cdc47b8a6b11e212f4a9b843311ea174c86d841f16f612cc4818fb306ba332c8428c03218633f471590c5014a1a34bd093992a662ce47d8882b202e50c422a96e31e5e4594adc8cdd079e0f340978c8b1f02369c576944f248610cc57f8b092c024844b458b4916862d7c85c979128863c9c9138f3b11e64f3453d96b1241a2dbcb948c0d185248b4ae1968912b20d04192833b18aa4654867968d247240fc922919918ba5cc4b0f9205240e2d3cb3c93549b4f58248d082af1b4e4d62a18d60f11f6487c21988f50ba612f4a9b8fb1105620dc79b8903202e421460188f3254623dc59c868d273219fc33d95332f4223c405290c521b6107c8618cfd1c5650c4ba48cdd255240bc23b9111213e50bc7c188f52f4223c42b88f81209a45c4b7792811e914aa669488f312060d7480b8b7b15da513c921843315fe2c24b0092112d162d245a18b5f21725e44a218f27244e3cec20f84b32a6e38ac25e91652b720ea40978f87191623c466589030ae23e04ae892a91f660d0419d8c55262607045898fed241a2dbcb948c0d1852570c91696892d1a48e481f9245249a3eb47a69693242633d467294af2a2e320c6398c5d2e62587c9028b4f03a2077489c54319e6e240c47d921f086623d42e984bd2a6e3ec44159017167223dc34693992a6623cc951960f11e202948628a6b21b6))) (q (ReplayFast.packedGroup 6 0x470282bd2d328d25682b7cd6f9104d3b2e7df8ecb29e5550eaa188f4aa33546488f548191ea5204482886120ae23e447988fb0d1a174c98e8fab120e506c25e84bb27f239b472b88f11fe2588c4139591298a5b5aa0dd41b1996240c82b948111f6584c47a890511f21a342d28fa91cd642d4774890511f223d42e9886119fa1a347d589071a522bfcbe788fe9f533ba447a90572902241447c88fb0d1a3ea42e988612836332c481961319fa3eac4838d2915fe23fc9b48e951fe23bbc3888713249e23e434689050b4a23dcbe79077216a195c8c9536991ea174c48288f910c233f43468fab1a52241c57f91a52f9f23e44828b7b1186300c6458aed289e2c245a792431e4e23cc47b8b39218a58045a3922524222d7479d968b26d62d0cbc894bf28865ca460695c3185248b4b4497cea837520447d961311ea2414430941b11fe4a0c478541b91fa5d7cbda88f09f5724143c88faaa34b23d447c89050b4a4d0485a91a5238d3ea639f8fa8a56b0a04b8b57cf9806303463488f911ee431459c88fd19b624145a78c1b18465f3c6768cef0ffe1ff41f883ef29165ccc91b8fed207e5d0492f960b2f5e31c493d95172b9a53b495a96949f5723e448288b911ea16947d5941b2682469673791a4a90323d447c88fb0d1a52049b484bd11fe174cbc088f12b1a0d0ca97558d91f252049b484bd11fe109c47d88f50ba623dc82b868d27f239b447e958d12063ecc66590c5169e2bb4a27924316722d1c5ae8b7316f65e4457f8b092c024844b458b43297e5ca4a9d8c03181a570c7939225245230a491696892a6a436c7e28d29273219eca9984b319165e044ac88f31b1e23d447c868d0ba656dc47893cd12063ecc66588f7218a2d3c576944f24862ce45a38b5d16e62decbc88aff16125804908968b168652fcb94953b181a570c7939225245230a4916968921b63a549638fc51a5229ac7368cfd11e6123c39f873d302242d466e859f247e3ad4c108ffd28760f4472b88370f4a29ec8e8925128964bb4ba0902b2e6201fcbd7830127da3d1c62a4d8f884e33f44ac8c69091e4f1417a95c51b1e022c7f6905f2e823374b989720ab1b54d4ac69788a6d323fcaee9368af5309d401c98332f5157767ae88f09dd3428405288f0a0235db48bb536991ee306c9b488f511f223ec34688ff084e174ca9a95b720ae1c1c47e94810e7e1cf498291bd216a167c80892c706ba4174481501191fe109c47e90570e0e23d447c859f2bea52042478c8b1336430c67e841f12b2404460188fb239648fc47895f72bf21dcc1a38c551dd240bc47e86b710720e3c97d90531d7218a49e5536991fe2564a40848f2ec64da41bc83772f294da6645953511ea23e447d868d11fe109c2e9948112b2123c17a808b26d25714a568c691836300c5a78aed289e490c79388f7218a489459c8b4716ba2dcc9158cfd202234a457f8b0911e6472c16d8c552bba123c8e582db18aa322c6018b4f289e490c79388f911ee43149128b39168e2d745b9922b084e33f469488fd2a6a2c245bd96012f224844a21968b184e2d0c91694bf2e52303447898332bee5ed461787732ebe4bec98a55dd9206332c7d984751b1e2decb00916f2f2248445a194431fda52fc61397412e5248b4b058c0f210e50247e997af18ba5f3c6388c6d19ba48f493d9343207e545c80d95dcaf2b4d64bca561387fa584ab41cec9262142e619d8330a02323f482b948111ea54d4385870910fe21f4bcc842711fd520647a88f911f61a3482b89070e161c24967948111fe2344bc0952f068623c2a40d057120e1c2c47a88fb0e124b3c3828c69191623e4693868d2a6a2bb4a278aff16122d3c9218f2711e623f460188ff1836109c67e9025290223444818ccb19ba5e6cbcc8fb31c7a4b1c43a982126ca56248088b7b24ae23c45358a7b2c0e4f34b45944b169257f45a28b5d244e5ca485c8f3b181a57646119443184e570c91696892e425dfc992d39f1d8a56626f1c33b262538361a1952e9f8b1c2c384887f10fa5e62842d72921332d0ca5f5345ae1a3aca98ad01b2629415e82b88fb11e64d144839099210a3f144788e0d11ed415eb79921ea68b4d14ac488f92de654d447a90571bc623ec34685d311a220ac87e88f1298a53ec9928e0d11ed415e47c90572a2223da9a2d345120e5a0c4785345a68a5a0c4785345ad42415c9a288f8a0bb57d482e504d9eca184c84f4fc592060d7423b8fc5075245929d6c28127595d26052960ca34b469474b92fd1d71415eb7992a2ae832d3cba088f8a9030edc7d583b5267d5fce92f97f2a6573d0490257e7810a478a7a6c8cb0cfe44327d6cfad1e993836b7995372d06562447a85d311f21a3479b8e0d11a23ed4bd997e69c1b426448196f32546487c4799683082a23f447f8c551916300c2098e0b218633f479b8c1b1dd3240ca9b835d11ea174c47c868d1d3e3ba42188aff19962bb44798e0d26560294a404ee991f230c477492772b32415c9888ec50a8a5d22a40c8f511f21a342e9890306ba0ebcc08931d22ca022c80184732901383657f88f511f25d9c2a6932b18623ba493b959920ae4c447629749a60a3f3c8159640a6572d3ca2792431e4e23e486292251a522c245bd96011e764844918968b1fa62d245ae8b732f22510c6138c3d2d1a48e481f932b295e) (q (ReplayFast.packedGroup 6 0x43b2ae1c7851e295e5e33e9480a0b72ce45a1905b11ed48be25e88d1120d3a4e88389a7220954a607c95289ddf0294109808928c152068ce897f2219363e6c788f6abfb5ef4afe4ffd96de576279bc6d92fed363e6c78f371ffa23ec479948126fe2d3c47c8aed289e490c79390c5244a3bbc25e84bb16f658046458cfd1e8a45bc5a48b5d16e65e449148e9311fa3014a2188ff086643244828cdb245e5e5c2e985db0bba5ef4a168f572bfa34a46349729181a570cb44972111fa531420a96d711e15c864818cc9203a5c84bbf9741210d5e5e47994811ffa3bbc25e8e9311fa23fc21989051b1e5314bcb96d711e13a4ea408ffd1dde12f425d8f371b1e54dc47d94c51d264da436c8d2911fe10cc48297f71c821c1c7358e671cda413c4788b7b11f243145a78aed289e490c479937f097a58047a2916f16922d745b99791097658bcbde95fd2e5254ec79392252452306c613922d28125a24580890519fa322c7e28b7b11f243145a78aed289e490c479937f2c023d148b78b4916ba2dccbc8962f2f7a57f4b94953b1e4e48949148c1b184e48b4a049689281231a466d8905183623fc64588f92e82582cbd78c71247a49eca8b8ee12eca407444f92bd2e424914664924d082a3eb4601969324be484c67a8ce5269653b4b4a9263185e30c493b95990e02434432b9388aecb322c481976518aa0294a024fc5a1b6488c052877b14d629eca028903279a315492c961f2ec9413e4788f372a6e23ec6c78e931ffa3bbc25e84bb0db2520447f8433120a5fdc7368e41084612cc47c8e2b11e6413c479948102d63bbc7fe8b7b26fe2bb447c84bd2c023d148b78b4f2a6e23ec25d8f371b1e3a4c36c88ff08662414bfb8e6d2c5e5ef4afe97291c565314259962918063034862944f24862d245ae8b732f2254ec79392252452306c613922d28125a243838c691cce390466d93691a5233f46458fc52e82407444f92bd2e62497cbd78c71247a49eca8b8ee1248a49347d69693242633d4672934b29da5a549318c2f29be5cf4acc82a72e1e3ea2827d0db27f2488c05292c70ef63bd482793f2a713198c95b57f79dca5fda777c8fb11f23cdca408907133a54d4482843311fd363e6c788f6abd309249bd4d8faa6e23eca4088ff085e10cc48288f31b1e23f4af488f31b1e23fc47e82752dae23c2af4d589082a57a4bb04d8faa6e23eca4088ff08662414217975f1996240c47c90c5169e2bb4a27924316722d1c5ae8b731b1e3ff45bd979111e64dfc25e96011e8a45bc5a194bf2e5254ec7939225245212cca688f371dde34a466d8cfd084638ac9c4892d085e54dc0c9816702d6059441392c71d2a4ad49119344a7134e24ac484152ec220ac6018e950ba6177460698212f7a3d5cae18c29191639acba08c69245a5cc4b44972119da33bc1f687ff0f7e1f0479290b5238a3bd432b947f11e201fca63538991e223fca9b88fb290210cc482842f2ebe240c47c8ffd1b1e12f4b008b7b0966534479b8eef1a5233f4211892d1c5623cc7e28827014a4b1c74a92b52446413ca3c93f31dea060c88694672a6600bcbe591429f8b23e48628b4f15da513c9218b39168e2d745b9979111e64dfc7a2916f168652fcb94953b1e4e48949148c1b184e48b4a0496891996240c66d89050ba61774bde8f572e8231a4645960b2e425d946768cef18aa0fbc1f887fd0ffe1c6c38e834108ee3f149c481af2c2e4a227e2c47719da33bc1f88657262251fc76196169b1f3cdc47d948111f2241c4ce88ff086654d44824f379ffa23e479b88f69ffb3ff4a6290b311e139e673c901eacfb23e4461967c9ffb23c44798ffd2a6e363cac488fb2ec2520447f8433120a1dec481841511fa3f1490f87070f263b9441588cd119e1e547ab841313361e4421c892d1c164b1c47b97a911f2230c347854d257255b4a4c9663256e4b5c75c87c10fa646a2bd4c0a521725a14b7f51cfa88652bc61391ce9f8b3f14a6290b311e13f16a4088ff086624147e28d8f25463ff4ac48e0b2a6e23ec4798eef2ec21dec4818413258e10cc482877b12065a1421c892d11e623dc47888f92bee02949a6833b2dfe4bb448895690d1e022c07482072272196c95b4ffd9ffa23c2bcacef50d1e5c34bca4ffd9b1e54dc47d948111e63ff447f8433120a5ea447e97752ebd3ff67fe88fd014a42827fed4811ffa10cc47f576b80720d0c8b94ffd920a3f147fe80a52172363c48188f3234654dc47d936911f2520447b832b2ed61a3c47f892d084610e4c198287055659d44b594ff010a4bb42418301062e0c4c70f928922c604cc75b8f5b286159d647c9675209e2444ab48207042244e492880f6aed73f147fe95f7014a0cac85c890311e6468ca9b88fb1b1e4da4a4088ff125a108c21c82872dfe5a14a7f94792e1a030405f81932ed54bb69a68911042203da928c65b23a3022c95bd2b711f13bbe38587091dca3bba9b4c70b0e123b949b44ffda9025bcc21988feab6f0cecb064d8fa90210bc47f4fc5920e23eca4088f911ee2254a9a8905086623faa9ac907117258f2ac6c8f114d6581a777c87f10fa209a9b4c87f10fa436abe7cd851b06361c9bd4ee9987a5a227d4c6572711584eb0f90c511ed5bceb79921ea83723dc92c941aac2f01ccb0b4f3787f63cdca8892a2a8374314b0f4fab8a72) (ReplayFast.packedGroup 6 0x4cbe47c932f256d4d862e49360b0b731cc91e903f248a49347d69693242633d467294af2a2e61667ef8c82aff75fec47b5857892a0bd29d9c84b2765615641c9040b0a745bc8719420aeef2bfc47a88f315d6438cbbb55a7ab4e4722c28c7530eb6244aa53c9050922529a885d5591176473270fc0ff01e541567ad90f920a937de4828df71d6d56a648282552b5145f6116917ca407480cb94526dae8a56ac9368e1f1e3d576e92295daa8ff241475b902b28fd4fbe7c193ef2215613e109959ea04723f42068d831b0a408ac26c8f525123adc09e9476b09723c46ec8f5b24e5612647881ab25123d6cc23c07322e136b648083091b5a460a996c07726595576aae8902a96703e4a59584580e245c2bf0c905035606bc944824d2fc152d604294b4b087544c77c58419dea4a4ac1fd39f03f653ca99aceb524fa162499a5595ab2a23fac1ec207227160ee8b58edb1fea60e647c868f216960de47a8169085e4bc286cc8f90112084c86b9460ab57336c6688ce12b5633dc86c4e9d9d3a241ac17c49524813bde4ae9134a71b0d349c64f01934a20a2a6ed4dd0de63c026d6cdb71b5a0bea6d7cdbb1b5e0beabd4d21b11ea2c0458497a8b04f2d0ca1c8b5f26d5474e184807f01f2474ac0ad0031e1d440ea7d832aaaab1dccaaa52ef89360c0292dceb321da012ca325017a02e20fc8a1582991fe0954acb808526b13c8e12a95c4ae6f5cdc4815217a98a09d4b2988fca1eb518ca998eeb0bc243d2abbd725205655dc98c57e1ae4a401a901d60124362c248b78b4524065f8447b4fcb86e60dc49725705ae0a23caa52c90504a60dc4a524e2f814a0d0cb064e0f99ea4ff690993fca6e312fc25d90449e1723cc2df8f0aa68f23e43479346aa0f3e0c038942eae175d2cb85579391e606bc01997d8a6bf1dcc1a0935eaf571d8cbd5876b2f254ce62c49338b04749fc1939831810a53e2afed5fd2bb15c0607c9700a4132d44904569bad3633b2bebc0832fad602ec0588f2ad0308e4944518b94f64f34a2653fda4324ff4b49922f1e854e56963835d23f54a561a488f0a5774aec94a88f2a6ab2c4c58a935511e6438c47a9395231560260eb81d301d9469e045857501d9435e47c813b21ad609645c955911f260660448df29b434b4c6ec8da0afff10041b3836507fe4b941a0832ca5e306bc0238ff4af7f24149649006a71b104c9c64e89a0564c4c0218211020e03c2b8dccdd2e362412b51d4fb23a93ea6afa94e11d694876142921c9bcb379448154dda65e1bd478057a391fa211ca8c4e9d89223e1a90ed21d1d3a5e8c48388f729ba4b1cb698fa92d455376bd1890711ee19f490e94dd2ce21c2438592cb233a5e8c48388f7243a5374b38870b0e124b2c44a867d29f65e5c8868ef5009e3c4ca9a88f8a9bb5e8c48388f70cfa5374b674df7a056415612591589f531c2438590eba5965e5aa6ec8f129f65374bd1890711ee19f490e855f12fe43ac38492cb221943ae79796d2a0f3011cb9256a7920e2244b5356a386ca5a8ab0bc6fb2c2d5376482804f1d3a10bc8599609096a12e419d825529ba49d415e82c92dfd5a9e93e9104aafb12ec9a2531b9eae4c6aad1d5a323113dbe7b79592aa8b54ccc0157a3af4623c2c01c04f300603c283dcfef1be2445aa4ccef529313a76481883b120623dc74e89070cfa41ec44f858f243a1e14aa291049d3b172474e890311ee227c1b789052afa23f41bf837d12de5a9a74ec90310763a7447b867d120641e44788537243a3d7425d8f3911fa1adc8758fa89d3b240c41d890311ee227c2c7901f0d6e23f474e90550cfa12ec6fb8e731d11483e3478678a96f1df4482582b809a3aca844c34325ca54ba868c08721a149767e99236af4712ec85956d1843243ea8fbc13b1d6d4bf694481a89d173a2c95492fcaff714dc83c51278cfa163c893568f842a4e22981d30311f93b662839308a5d31dfc9745391ac024e42894c60522515d5e44a8f669fb73f6c47e521da45e4e944784de5913e55f2be1c8f70b16449c74391dead87162cb615673a64659ca725c903108e163c7c956a3809e4b1c1ad8367120a43b4878977b11f155f648188472af945a60278089042643b407b5671920e225474955ad89360954ae351618f961ef2a6ec04f085e24149c9825524ea0af4478804f216602947ad84b9096a56dca6e96ff00fe0b4475b54539206211c2c3878f1f25548ea918906a94724140a394a2a31706d475b5525aa4a241a72fc85520d14c5697283329dab125c10a8ed4a4a304f47ad5431b00603b270fcfb319e159d675b8f4f008e0af28d4c8f9039606340c88f58addb3d5cb764ddf9bae377ca3b533da67a23f2a4ccedb0bea3bf270cc67d2731385e70b8e1922a55ea69c88e0b9e0645ba840c04f21020b3cb7f55cb920a123cae556f7809e084cb7b521f8d0e4432b0bc6ff122551fe09e94a2a68b0a148594e958dae55b27d4d095206948d691a9262ae1f12344885389891a43ea868c8f90922051c83e52bd8922571abb2c67d2339582e5a194bd2e5137de2069096a7233d148b793912d1551f67b7947ca717374c9c55485920a123ca424def9bde37dc15e559f81f2567a827d04f12093f166f78df72269413e09e83d126ed39aea149048abb731a4b4a927b29da5114aed5721809e1254bbd80892a7a)))) (q (q (ReplayFast.packedGroup 6 0x5d947c8948129f617cca698f12acf754b4a3f88d10f0a59ac33e88f9298a3e44b67946d0c7e190c3208fa311ea59ecc608904aa5b51fc46887852cd61c2438590930b1e54b4abf8fa3292151fe38287090e16163ca3f877d31c612fc25d88fb0cfa4b2c87898af26e252048ce910d11f2556477a8edd01125834c1280f305f64a546dd8eb728c244ec76d952d2afe3e8c72a88f106865e8aa30c20123bd638e47893a511fd51fea3f88f1274a23faa3fc7090e16163c44984bf11f619f496598af233a583494a88f11c5e23f4423947f0f1e49f47d198e2a8ff1c2c38488fb2596520471788fd0e0a443477a8f21120a4c647c9947f11ea536c47c808928c240148ef58e38a0e5e8ab2bc9070efa595a9cdd0c5286a23e476196151d6d593e479964f2735638638294591201637e29c919a9f9b3f3447f58dd8f265b72c6dc0b5016646d2c6cc8f5214e24b47ce58d791f617243478e18adeb23ecb7a9480ad4b241c25b91ca9b3b3674b5293549baf375c8a758d58b8238263c88857105d426647b8b392131385670a8e08a6e723e42cf868d26224aa2c69c78531a54e6e47985c127364dca7fdc8f92ab2123c7fd90b49e2b3e7c78a53d1891e4f42b53c9070e125a9ac69c893316563461a09846b19f4054c4058cd9dce241aa3fc90506b610a49c9900928fe3d6cc65c04301e139e673d8e78b1933b6cae058c7850a0caac62c1ab02660602b4cd1e51d6545068a08f7d2d31630e81784552225630647f82552b2d62fe66d87c919b962f6b199537131a4bc2c5dc90708ee0d7474e58b9920a12441ae94ccb16f53b4a78cfdf18fd4fee77a90fca2ff241c3c2906eab6f240c1ae9880a2870954180588192063adc81598809f733b6c0a390b4a24723cc9659122a4ff1a347f550e191a23b9c9b04dbf893657caad0c213009e06a2bffc90308124052c23c8f11eb6611c75b5707897243ea956d2ad0b92174c47a88f32c6610249dc89012e0e0d049c097ff0b9223cc20488232c66174c47a898f205e11dc23d895708fa241cac598b32ab25684aac85c911e61024b1985d311ea263c25c842d2166583487d828d080253ec77a821525ca4a4c47c8dbf1b864dec45c8df4ab4356844ab8341270223cc20480a90156438493f834111e606ac94b81ad1f7202e4480941900e211f44ab847b06824e04479937b228606c4ab497a72b6e37c48bf527fb01604bc099927f25ca573c75b55a1ab6e55a4c05946302663ee475b8f8300e256848a1570f89065c3ab83c34125a1399e24a9048a55b5ffc48053b991e604cc0d5980aafff0d042e488f3081258cc2e988f5035e5f3cc0597ff025e4ee42e488f32c6610242e988f5035e602c09780331046263c81792ad20ae399c7728ec125ca432a9dcd3b92e0e12e4216840527f65832b83c2070412102477c841d2e0e02e486553b9868250648c08071017208d493f93b91d655c1e0978341236a08d41c892e52666368c8b8514391e610248a1914b070604bc017927f2e0d3c3e483942d2da549c6482825524e161eec3d8f0ead635804b58540da81a53c447952db9d6a145c96d55aba74a23fa776ceed1626490ca278aed15d6252c58a4e8b91f6241c46884c0a40753ec2b14f1b91e23bac78d535f86864d7ab01c19b2c0539d673a8900a307460c47851f7a3ee23d295dc68f25753dbe71e8f6ea897512c90157c3af8623ca981d30311e551f6721947cadc3227cb705825916e6092978d2f111e9485e14292169d033a0474555ad886656b2bcbd79711f55daebb588f0ade35bc4481533ba676240ab6cd6d912015b36b6689069e9b3d3447d55d1aba256aab17d62f11f55b7638196dcadc71c14b7158b5aa6e218aa1fc379039250fac59c9072226267c88254cfa99e23e2c58c5cd1ec14cb6050932ca3a701cc8e9538d84124e32954c8f92552471a8d3cef5234d4ca61439328b15f48bc79c5481a90223ea9d6c37727595e069179780add71c1cb755853b0a65ea27f9ce3f1c8a241c45b8ff2b15b361c6c19354b15736346c49354b15324149ca90acb14f23d415682ab04924a248b555678f22240c9f588912e6e1f14ab352d5909e4b52c52d5332705628e44988f6b14312642449568b13f3dccb0c5739a1465ce2c4ec8f101f201bc8b8559bab3623eac4dc83f0b823ed2c4cc78530a9373e6f68d931b9d625eb118904b12b44646cd91169dbb022476e58938f0a595a945d28b11e5419eaac9066aecb23ec2e49764b1235d9447d5777aa6e20bab58d6b12eed623e7a7988ab11b0294478588b91fe3e2c49691189d273a4c4835889920a45644a39154b10f0a14c3552f586c64bd2c42ccfd11fe0a14382890130d623c2c41cdbd1b6644eac40c23922c961fe25c8334b0fb224c889584b91e223cc01c984ab0f70a1447f579f808e3dc2a61d4c32f3e04348155427809e51928c1c901068201c4c3c9171230636eca13526f81f249bac3cc901068201c48da5877a056240ac3ac211020644e2b8fc3cf1c02332463c971eb0bb617448251f79fea429c02391f6b0e73c1c8ad4f019e0220aac38d49930df25248a753099ca64c22c36c309230561ae1a09608b0d320ec41c88f3007223f277bc8ff0866013c77b9596b0cf1e14b3557a9af525082c32d27d120d618e03891ecb0c348bc47d585f920a4a34c2ec24b1ef5) (q (ReplayFast.packedGroup 6 0x3ccca108fed11e229ecc9b93cd1e813fb6b038a7b1e665084c9b8aed11e64dfcac68fecb277029495e54f783ba07840765607ac0e241447988f12c025084c9b88fb29ee5ef447b8b39168664ec47f8f5d014a23f49089329257a651425e84bb1d82588c3ca943aa4235804a1094f711e223fc47b8b39168664ecc9b97bd11f61a4cb03890515fe4844b6084bd0ba658bc2b8931cac17157c7f85723ae463acac2bc089049e615a908c8f715da23cca1092112c1642fc7f65607ac0e23fa84cd6012421581eb0396012841581e5bd97292c0e23cc84c8ded11e2029447b88fb2c0e1754b008b7b2e52426459c8b43327a072cc9b88f1279a3734ca18aed11e63d749ac88fd28f6072c2488dcd02ce013c2198213257a4a7407b84b3096e094487c95c6a8f72bfc9088fed16264d5ca0090bf02e205ccb05868d32662404af1960921660d1c19d8453096e4fe4a3d8f412d7e29ecab687031ce937b647a804f0866051c109986eac0f5804a1099372c0e37b453d88f1279a3d026f6d421326e5ef4576960715fe48447f688f31bda57b4b3f828711fd59feca2828111fd57b647d88f7217e582caf6994511e24f0c47f55ed8ba61a3476095ed097a59fc9fc55eda16623c2ab9c4b3096e2442a7bcd791b026512b03d4212c0e2dec84c9728a57b4d641954df5809e5272b03d42111ee084c0a381c9039664dc479937f1fda5ef447d8ded32862bb44788a6b2c0e37d447886930ba623dc0e481cb092223cc95e85710abe1584a7b81c903964d6447f54f7a9ee4a74760956d2a2a167c4818601036655cc479951f297a571c21988fea57b23c434985d327f24af40e581c926b223fa95ec0a5065537d6b0596391bea23fc219804f26b206a495e82bd1bfe4a226facdf504a64a726fad4f7050e23faa5ec38b0722602a6f6d94315da23cc6f688f9092223dc59c8b7b2e525804a1099372c162d0cbde90bf2c7252f47f6921115fe54dc42b8df511fe4a24ad04ded9bda5154c9b96012f7937b66f695ed1c0e379c9d688feabdb37b447f95371c0e215c1289903222e57b4ca180e30656115cb008b7b23925084b9481df11ee50dca5f55ed94f63ccca10993711e24f347a04ded9bda012c47f4dedaa6e23fc12a8287222d37467ad90f9049a401a6bdc0f900fe03daa38c8f5028e51c2ca1d9431af6117c6e88ded21da0caa6f6d943050e23fa6f4c9030d661fc4890560b96a22ce45bd960aaf835f04b945943b28623cc6f49601284264dcca288fb2f7a0df46f6837706d6241448185d32bda5f7cac496d711e137a6478845f2f69381eca2960128416516ca28e06b287650c6f4845f1ba22decb94994521da0cac14388fe9f2b06147ca5945a53a4262ca1d60128416506584916ea97b23e45a881cd297964fe5bd9790b27b07840e78b51297b2d94a5e5121a242240ac9dc1cb327352fc7035937a0b62decb94593592023be48c24effa45e3bfac99d35930d53df67be88f6b26320a478092c4b25f362c6c6988eb25b092447f592b9b1636346c3890308ee56dac94d0f929f144fe96f913ead1f12dcb475927850a09d447e992591a21e44b114de3868e378ac91c1c70c0e23caae4cef91ee6081c08995c8b243083ca634da1a2e636d46d0510191f61a4ca7d922f2f02495c2e692cf2dda50b499f9100a35f11dc483879131ed46b648291ad134a46bac8fc8fb0d1e5fe2a42c90508665212c8ecb5d16e5646ec4a9724b23320044018912b22f36c46de82fab22b2c4c58a86110c2e244ac77c28531dd644e77295f52ca53676ada8d9cb22304dc7ce590f92062244b9b55ef92061dec9598eb90d6657bac86d5591db607a479252a5849e4a92c85d559092a444ac84c13b03566362c83c7c72255641601b81af2295640e47f82512b2d64064688906ab872344ae14e7f91f21a3c2a68e7eb1ff241c24891ccacb34b1c1fa9658b1df531413a98eea25b10e487d5121a242260c89658fd8bb65c0a89bd07d226e36c4944588391ea6364c419288ad5f22f434c88552d5d634ec698906aa9354dcaa45851b0a231eac7dcdfd3115623e47f8275311d55e6aac9578a17b585485e9434b1f3174c42b88269edb11dc7b658f7a05e11dcc5950438276410ac7accdb30b54a1e47e834b00724a1abcfc8f5035e5e7ac79d54711f963c611a92b4b02f08bcc0b55cf845e573ac77d75f11f963b6971823b22415fee47b867d2ff55c6ea8b94ed1dc25c6a87cd0f907ae0f749a650bf962a2c4c5b28b672c72198485f58ebaec61174a5a5473a8e6240a9a2c4bb268a23c2c74c90108ee4b42c36c90100e661b2868d0d111f1639ea6298c0b1cb163c891560591f20504b02500581020beabd1d39b2c3d44ee59c920d28c35804bde539bac724e6a875d0eb11f5383e67292471c1d43c6482841b07966222965c8f5252e6362c71d02b294257baa48d015319e362cc23538d896a4e32abfcf7306013c4e3498ef50d1a3c4c47c54d3a9fe3acc11997169edb123c7b657658d1a43f2b3dd1c71cde42d2a3dc90306ba4c4c8ae4fbd91fa23fc35b88930b1e1e143de91fb28fe23ec33e97f52d9e53ec7de88fb11a251fc3c2947b2fea54dc3e2890507a65d4c8f94fbd9f7a12ecc63547fa8fe23eaa96c1431f1d51fea3f883b0f0a3ef447f952d2cf619f47c88ef511a219f4384870b2126) (ReplayFast.packedGroup 6 0x50dc85a8e05011615bcab780ed04225c3a850d0a1279e558c72285c911e658cc40d866728d1428685088fc9fef23443c8902f2b165fc43848900ab0f4a248a48eb69c8b23fc7218e45318e23443c88deb29f6561cafa8ff720324d84ac488f329964b8c74786ab291a40bccc188f0a99723fc9e798c70f22561c4688e431c8a57d49b08ff72b12406448194cb1c7e51f46f5997f29f623c48708e91291a40bcc7596a12a0d63ae48198eb291e23dac75c8f3120263ac1a09933254e46fa870d363120211dca8390e0b3072404c35981b30f21184aae9358a99753ec783824926c623c4870c90111e651641a08463254e52d4c9991bf82ca415e097980aab0f23f447f8f5d11e14f3e47f98c721b223c2ab1ce431c8a23fcab195f511fa3d7447855639c86631c4688791104e558cbb0866711e65624b1990a111fa5ec4a34526d9206332c667939724263f849368faca8d3240c468879132fe51a4384948f11ed51a647893b911e61e446f594fb120211dca839469279e21bc1a0958725a24a9c7c1803320ad51a6478890108ee541c9dc88f329f60d04ac392d1254e3e0c47b8ec3006651a48df5507aa0e2402850c8ff11a21e446f594fb04ea5e9448087092d425232872d2950661561e47988f127723d6c1a09170afef4ee47ad51bfa62246fab4ec1371d6d541e182949eb26b084410c9934ac0b5554afb88f0b18f12eca7d98c711fd435e933954c9bd737ac47f56d7868257da6f5c8f901121254a7d8deb0ac2157c478957d1eba436447e8213009e5b5c07b80f921ae23e4c31981b3266118cb0250d79202435c23181c92a0d435e02788d111f2022486b8eb71be60924b4e83012fee37f4ac34deb91f253ecbbd88f12afa4362ac3d537226965366c6994ca1b31e4447a88d12c463d7447e597fb2fe23c2bbdc04f2ef565fecbf84bb274a23facbfc8b7117223e4cbf8873134e5564a7d90d908c60224cbe832b2b0e23d46f590e4a1b365fc45b8873134e22e4aac94fb32fa436447a597dac4663e447e94c506860ccacbfc8ff116e157c2b088b911f221b4aac94fb32fe65f485084bb08c243842e985c911ea23ccb1999871c1a23f2870c8b911f265f443989a732be23f436b96232032436c87088f512061f5c47997db26c66604480597fa9f6657c47e94fb117223e445b956d1d7e65fc2319981120221cc2af84bb1dca520425984b708aa11844bf856110f221b44d388b12ab25fdcb1187d9109e23d4af5946329965314199929533064084a1790d525c65c5c8c4915f1c2223dc7a690eb2f5623cc17d93292e5d532ea7d88b911f255b475f997f08c666042af8561299621cc4d384bb2fee3b943ec88f7290218b4af554cb920255b475f855f0ac221e4439886d134e53eca1794cb116e25fc2af88b911f221e443989a71162556404381cb05f623dc850876309764b5477297392901532eb6093590976118419994cb21c24a5447a88f320424ca49719718b30f4ca472299872c624a3c48194633309661e76099812be624047839362b30b20e49e459838c5a23dacc0d40523ca4d62cbfc8b911f24284a83c1cb2d8142864bf855f0ac222dc43c887310da269c458955929f6507419590a11202531447e88ff318e649c143828121c2559c96a88f511e65f6c9ac95f3010e47ac78382fb11ee541c9ae8763221a5ce67a6867b2e7165f623181c903965b0447f594791f2022410990d7322e3d6cca38eb6b2f712ec9179670b2f317244689796b0df23d4219814728e2084c027986eb2ef2c047768f2728aa2d2491396012f7a2d14b239791245248c4b448c3d184e54ec82d9728ad93227cb645975a5c61adcb3b547d9c8a3e7ca3e5037891e40daa78cc571202499ca78584591e24b94c22519b8a72195c3a6919aa57323e434792b8b2e74dfc47a4d9b9b36368c7eb597180fe36bca7c596faff640d2c07d80f1836497acb6c43121f551c647a804f086651c2cb5c4331e1965a623194c5216623c2cb3c90504a23deacb2c829298a3c32cb1c321063a55a2779c905027e0f4477959618b9e5ae2891c8f31c7e38ec42385072245657ea97834311e16576a7d90fcb2b7213c41b8832b2b30294b8059579ee63adcc9682feb2ab5314199595398f21d8c63d540998365022958d2c708ca4ac2ca8c9070e0a549277ed86f1df9653e60d88ff245a48c4b739442a81354eca04594d9b0e0924abf594ba98a09d4c2a88fca813309ca045949838e508a707d4af1c1d40b647c84912059651e02180f6adaf03ec02280f69e1b3c3447f5527aa4e23f26f8d56b1be23fbaa5fc3051bf24a8c4804de791fe093c6f3543785fa0bfc04595592169379e14191169c0f23d457f90e3328159fec139790abdb15e48cd57bb8cfa5eec479514ba52a0cc2c9cc2133271583e1e783d11eb603c4790960e9b334a747b55943ac2a50d476199429b2b36546cc914aad635ac4902547bb212650a821d04311f1650e24a974ea71310e49c4591791f20204c8b913cb1e7642447a5905b20a23cab4fc8912d3d58862e9885710655ab648196ad2c42240435998f2b27b5314ac483f9208137b676d90a520254c76c4a8eb6a4235c948ac553faa7e240ac2bd85725396146c288c789e83241412583cf311148b69168c1b184d3a0e2478e82b26f4fe48594fed9672609ab03d60714f6))) (q (ReplayFast.packedGroup 6 0x118422c84b7252a0cec47c90272be664b4ca34e13b11a23f44788e0d11fd412e09d914e9edf23e434794e70b465a7c7b75587a6b20a0499484952be64a748f5939d05420ab405e80c32b0d409e47f991711f2093c95a95cf2c32622cc4a92e327be3adc813813b026644948258eeb1c264a2a8f7c14323dd4c7e478887f10fa1c143858709014a23fc706931f11f9658ecb188fea40f481cb09596391e621fc43e87050e161c24cb188fd11e24c7e7fb931f212620fca6297752bea436c230845928a654dcb3788fb08b211847fb909320f25dccb6788f6a0f3413c83c566f91ea63548069531120a572c1d8991aa0f324148f9825520f26592cb1c8f1014a38327dad53707fa3ed2b67c67d2d9d46de8db88f2ac5b23c484d962d234137c64809289047237c4cb1832523015c0e76b953711ea453c4a49548b0e323d477a8edb30e1641e481950d0b12224c41c9906afe35f6c9ac520984ea5e929b0d36111f9584eb099208afaf013cbeb597d90aa5372cbfd4c530d5449689288fc9bd71a1c9974dd781b2035c6eb8f5a9fef12ec9d250d98f8e1ef2873d92721ce42cc19984bb0686631eb1188fcaee723c4bb98c55120223fcc6390d9009e4f345358ff711a21e4467e8deb32fe53ec6458f5d32fa23f460197f12e0637acc638ff711e223fc86c977312025fc4665890314d6580490d92431e4e53ec3c888d132fa5ea45a4922716023d7460188fd1916315402793cd19fa65fc75f956d14f65decb809665169e59bc5a2964724565764ca78fd32f2a23fc75f88f11eba23f448088d126c23e8ca4788f6af2b23cc576937f2f2a5a040b291a326fe23fcbbd8b4f14f60db460d8463096e2dec8c3941b2e523b6c0a181372e76497ca048cdb273e3174b46926318e6499c91e8c852a9a40fca8b94ed295e333c6728ce124964e5c9098fe11f5a5d1478f8cf119da33bc83092f907da5b14b3d5681a1722deca0d97292e76502462e968d18e648f481f9681043212348965681920623cc097816523464dfc576977b169e5c0453d836d19962c04468879119fa5a0471b847327523f946e488f71672629c86296e327aa42ecb8995db0e164da48ae8cdb1dca54dcac49964af2b05948d1937f11fe5dec5a7970114f60db47ae8c031916013c9e68c1b31820cac1998cdb08c612dc19d8b7b230e506cb9481372e76497ca04939f18ba5a349318c7324ce48f4642954d207e545ca7694af199e3394670924b272e484c7f08fad2e8a3c7c6788ced19de41841f696feae075c0c75e80851dca23dc86d96e310aa213c634979508c6116499682f51be609549aa8cdb20b6580490d92431e4e5ea45a492271672609c9158b7b2f22653c7e98b4311ee43146658b01183623fc77a8213327238649cc8f4d169e502457697bd0cf65a34ba090b718e25cec92f92391906317481f951718da52bc63f8ce529da492c936505ba93a25fc2b7956d26b6168caf586230ca15e5647f8f5d11fa3af477290db2a6e43ec60196012436490c79394fb32fa5ea45a492271672609c915884f10aa23dc86280851afe332c4818b011916013c9e68c1b19fa58dcbca833121724d84414834711e62bb4bde883d26fe416c5bd910d2bb25ca433d994f281242dc7e9968d247231c481f8c832a2e52bc72c821304222d3cba08fe52e76497c9238c5d18da31fca768ccf19ce49b272cd4fb293a03dc2b7956d017a168c8f690b4ae0737acc6388f111fe4364bb989010f2223447ae88fd009e65fcb8185c926c239642d18f7ca1bf23fc88b90df049e374c0b38eb2a4db49b4934926524c642ec6178c3124ee29ec38097eca1f7086424684b721f55a0647995692dfe628e208980aad8b3bd4b624e599cb22404468942d291e23dab81c8ff26b2234447993291d66093c88b953726d2523c47b57f191fe3d7447e88d10f222244bf8870b1dca644cb8188f6aee723fcc6390d91fee23443c88deb32fe53ec850986b303623f4a62846308c211549b094b532663afcab6977b2e025dccc8998a31cda5fc2bb9c8f302ca240c8c38edb2aba5624414866b2ee63b92aaec8f3120604bc0b2955d2d02602ab4fc623238d3fde4688deb29f63fdcb4f8901232639142e488f3279e558c0d8924eaac723446f58ff72d3e240472285c911e658cc9e79563103619ac42b953711fe013c71f8e430f2265fca7d88f1299646149718fc528fa60bc8d9886f28b24284ab7846308c211641a088fd0ade661cc2494692169464e259833f0661493ea7d93cf11fe65fc722866b1bd6013cab188570b9223ccb1995371fea51dc76d90b52cf623447fb969f1202206c2b78e3f1c86428490188fd0aca1ab4927947d2325532e4688deb1fee5a7c48094fb08aa5072850c2752f493fde72285c911e658cc9e7956310ae54dc47f804f1bd665fc4818ff72142104c20894cb326a240c72285c911e6428420a88fd0822104ccbf93cf2ac6206c335879129f64d8cb6e982eb26b23c48c2c901230a64d494b8f709d1f3b6c8c354cb9c7e4f3cab18e4510364b8ca3e953711fe013c7e289030b9223cc850841511fa104420996330cd6215ccbf94fb305e4d8c480956f0ade23c41a092a7307555be027977b2ade022c03f90b5251251a676d9476aadf03b410882192b721164b878339066160bea9b88ff009e3c1c3ee9135305e) (q (ReplayFast.packedGroup 6 0x1d643aa8eb8b1f762ac9924f6fa1325d4298fc14307765d8c75958e58a0e6392c83c8f90d1a42d2c46c33b2dfd459e11b9166acbb23ecbb990fcac3b5874ad18f2ca2032d647fe4dcb9b962412a10c5d321f93cce799916f2d1656047dd5665b2262c24b458e0715da3eea6e0c90311e63cf4a7e967f8a0e40d2cb9cf452eb22bb4871997315d54886910967ea4b74834cb292272b2a496a916d20d32ca489ca1c925aa8f751ec47a5473a8e623f282ad05512095726ae488f0a0ff644c83f568d987e5a32bd7cc3f2f5d5a2661f9688a4c730f4bd74f099e12498aa9dd53b2459575ea9d8c28a887510c91650dfa88630a2aeccb712bb15ca65b897289ddb3bb45a353699dda2d22793ceed1e4d490e9218b46b2cb490c5a4520da4863c9aa06d40d24194816a0692049e8b50345a25601ac023d1290dd60124353cce7998f44ac075d9cb014e75868239d29b5c84726d550deb0c9436a3e347c4cb254d3928a23fc786814326b161166bf98449b3336644834f95830e3e5270cce1911f55d96bb288fa9f0b3e14a6952dbaada4b6aa24c49528915c0e42b9702ad935b244805037a06e2412ca5c285329537b60a18decad1f10e4b47554990ae5522c3ed87d120d49be93788f0a953226ca5456a79c865a9a7fdc4951ff5624ec498906a3df05948f74fb5a98a3ed2b67d6cf11f565e6cbc88faa33715148cd56af919e5abac6ec6d731b93a0674088f8a5d31c0c974585396f6580490d924314f6658c9e6985326d2437caeb97911b825994a06946d15d94dae2c792b30d6e227c3de57a98b9220fc78050dfa6d2437ac72c8f30cfa6392b32cb0111ea29ec9e696649c272dec5808eed11f22d3c70996012bae5ea49b551dd91f64774a108b011dda4404bd4936916922decaeb97911672609a880cf3332f229ea8eed42128c15ef6a2a8b011dda3704b0097bca9cf234479794e6ab0f2c2485e916eabfb2c04776945516924da45a795952c0257f4914589391a2624aa30cb011dda51549b48b7b2bae5e44a308dc0a84323ec5bd94210cfa580490d924332f23e4434695872bae5e448ee985314d6658aa10caed289e490c5bd960128424da45a495d72f222ce4c13567fa44e59fa86fd5d723ba5e4292dd7912bad59feb3f95d6a6d74dacbc851dd969250e2c89cf33243537065a48b452c8d372e0a39560ab2b23e45a790c5323942f6b1c98ad2b6a42f2855c2372155561e793922716722d1a9b4cf271692489ac62c41531894dae5a48b5d26d5658e53d93cd20fd384e5a788f91e4e489491390c516762d1a9a2d3b125c952dec85849b296d5126aac9448b2bf657c9a288feb2bf23fc47d995f11fa3d74478595f91fe657c3828e1332c621e443f887d0e161c2477293692a6e561c76b90dd2e0623d4aca8ebf1b8e372c6e081372bea644cbcf88292b12477475b995911e1561e47f8905091e578c12a88f905ea022cac788f50d1a42d476d859f2b0e40da8eec8ff0492477489a559591ea5c3447f93592b2a093c92d90ed21be03c2ac7c90511fe5214c14595f8e0a21e443e870b0e123bd447d88ff268a3b9487e995f2ee623f44829369091e578c12a95372ec60bd404580e5216a3c3476d935906f240da6cdcd9b1d6d60e6a9994809c27384c47b558786ba0dbcc8989029c2723ec384870b1dca1c147098905091e23fc12a82f5011621e443e95871d7e60e423084bb11e2563c87795f111ea4d648808e0d11fa4da4a9b900d312a569cb92558791f61c243858ee50e0a384ccb1887d285a55b4ac3846124ae470cb2e58399d7e2414247825505ea022c47890b32d82485c043890306ba563e47c958f3071384e47d996310fa1c1438497731c2650b42ee88f711fe6234c83846308c2116422a84b709664d6c9fc9257238623c4a998ef511ea23e498f83291ede361c6c698fa9edf02a438288ff322e23e447a942d1d76658c43e870b0e124a247b7813b3212410cb0d915302ca07fc0fd92e5049e622c17f92ab28164574c8988fca63f1164231870511fe645c47c8709285a177447884b3096e118475d931f32c621e443f887d133a1c2c70688fd2bea644c9b48829120654dcac497db3302409c47c97db322e0a049ac95f3010e43447ac8f0705420ab412482fb227a3b6c09d91ad25123adc71080332292044c08a957307ce4cca813c333252a0cec813833b322e23e48f580871eb23e0c06180bd05f644f46f9813b251638849448eb728c6011c8a482d12ee24702813ceb3049e409cae798952f39641e2ee97732b0d63ee12498fb20913dbe47a9963251223fc75b80471ede093cc838eb29edf623c88b8f6f11f9641e0b281411f393dbea9b9368ab0f3aec92b91c321fa23c447a88f91dea42cc24a8281242e4a7448197db26b24fdcaf992e51eb2092409d9586b11b3fdc478595fb2ba657a709c8f71c2623c4c46870b10fa21e447d97730e123b947b7931f32c621fc382899d320e3b9475f943d092a3afc47f8281050e0924af9543da87a23fc6c484952ee6439c14082872be623d415582ad25364a24825543d9dca23fca629773287a3afc14290e726b220a447a95892b0e0cc423193f927563bd434792891d6e3d640198edb2df5641e47f90e71fee4da447f8e0d11ea4ca47729907234654dcbb9943d2dfa3afcc9b90b30666501477a868f08c6) (ReplayFast.packedGroup 6 0x660424796dd04aa534ca56833132e211d41e48e031d1165aecb588fea9bf3da46388c832a2e5c74a5794ed19ca31fc9258c6d27fa317467a977f29be3f9288ac907116e4452cbed76132fa4632ccec5db1e1d3df662e8f7cb33759ec75c5999842256e2b55d6ab2e5150de1249436b32f603c62e5995b0c664cacc9cb092f39664647c88c325ad634e46898d2b31f05ac87e52eb9c923934975505b96a2416acc6cf451e065d62960c8fd04ea0b14960598b8bb64e627ced1b32c3d5b1e32b853f256d5766bac95d8a5eb0a1425d92f49d533aa4b634f8581523e1289bc8f91d6660340a091371f3943b687697d71d65568eaeb92ee9e97240c4808477082a08ec19e91811e9609d4ad18f4f2c3a00dc14f4e019c024592cc4cc8b1e09425e1429096b30b5dfcbd7575792021c14bab528fafc65b7ab18d2e53035565e9cf977eafe35f5cbf85563aac6565ab8cd4fb23395ce641c903510515196a9b970320f63fbc09d9464ae5f413c6fb55d996a22d648d995d8ada3122cb6857ab82825c0a7a5c23b08ee3d2a8afcf492d1942f6aef90bd2e515c5eb5d961e9ed33034c0a4fa19f423da282dd75920b546febac96aaad4305aca40545f9126517ac75d0e119b54c6eb75931a9d233b047724e0fa64e60547a48c0d1832482460155bf9836303cb9d90f118465ebc638923d2b7e383a7f1d5631fc6123c86882feac6b5dccb1a4dcb920a126c6e5565ba056042474453d5a7aa596a870c14708663bf2cc1c28526c1440e881919cb1e30dacc78593591fe64d4482548d9fc606bc7415297a6b242cab45d68b120d4f56468995f27a95b76247835d23954d8e44f877b0b1e20ec31e86572da964d6c60948526b151a6cbc8906b02b575cc0a5987920e50b4b38591183566442ab7c70b2ce146ce59c9750b05f3efcb9f547d8d1e47828c2c9070efa61f28c0c901047611dc8c054cb8d22537277bc8ff04aa3bda927c7812a19558e1db83bb1df94f3e69497731a4d391691c8c5d207e3df663993869cb32414247928d22b1516ea9b842728b549b6349927915da5802ac0caff11ea5994a269580ae834114caf888aae1741c4b854d9ba9c65b7aa32d4651b355a3699394072d1964e68d58912a0b72d64b94526399ba498cc488c711fbe48e46418e0fa07e545c7074db991f201f46dc532d89161204488543dad2a50f29c3cccb1206435c93394ed190a333c9c35519a18631a4636513b96f623d4479937f28aa5d6489d9728aeaf5d5c480513d9dea1a3489e4f739ee60c02775d7731d2545de47984092771426e478909b22ee58b47759518b2932c4c58a940132924d529d4c5db1051516e219945b104d45260d78047229160c6aca8b3b304d3f3647f82851f99386e70d90ed30624d62896c8d1120e123cadd56c5981a437a813d003204d4e5e0f281eb01d93faea7d8feaab273ad47729592aa9b3bd43468db99b7203ca6e8cdd112095026a0c88f0a55b4e04956983926f53c2e479867d1e15497eb0f90bd20155a066079086a1af435ca785155920a456c4b69154af2b487499488f2ab8f10a4ae353f1a5ca4fc283cd1bd299e61c48e2566f96f65e42a29c48f1e455666acc88fd219223fa9cfd39f11fd424e47f8285318143c68789688ac271154859593787a264dac96d6011c0e2bb2960c343258164de09f915aabc3095424d95e0adfb438c7dd97509c4f02248a152efa10e5cc4b468c5d3205599657f9664b2073374c2d9890b02b5a34878cc1b18454e3e77c8489271d42ae47e82bf21555bee77c9618a71f07fc1f5938e9eb30a14482825506b63d64b7d902b084e6252b36cd9f2cd95bee482849b1b9623d4b7d828506b64f9476d88fb21e26054c818693120e404c25d8819220642c2878c90528820a14040835b04aa43c49778e27014a23c2713d67906560ccc7139422aa1302c4a8456fb8ba623eac81c8fb120a0a1424d8dcb11ea60541ad93e51db61a4c809881711a2640c47b889511e23fdcc598f22ab035d649f38f44b2072414aff8900a93346f4a4c91c4a3fb17348fe4d8191fe36046bf93593205632e07d98caa6c3531413a9360ad172344b2d5601ac0245bcb4595812131412e47d85d32161439e1948d989f9354dc7fa589198aa240466e93ec9dfb3bf447a4fa184ea23fab94cb3911ee577cb9490c516a25d42739c901047611dcc3c57c3af8639ccb6aceb925665b52960c03525816356c6a88fb0b9225847d08901312223da7d0d8d511f623fc3c884bb097e487447a8fa10db223dc7e48f0eb1ab63542e488faa87b53b4b8e579da2de3c0c799571da6965c74a0851c19b0e0924c4f4fc784ea5e92851d0a31f8e444abb8d7511e064812a9ad2891d6e06d48db58d5b1aa4fd441f879110525314a9a80a511e154d6480940511e1624633e98af280a23c2c6ad3f5107e635447a88ff11f623dc33e997931222254c5797732a6a5dec47c53338426022405280f69c4354dc217882ea35b06bc0d5974ea7c70dc412893e29eb324142139888a693211c9a450f391fe43ccc6050d1a5120c341899568a32f240444f9196a04f013c8095981891e0954bb15433891e50ca826c74b1b4e4132816c1c92059502e247825505e94aae29c8e712c0a5b22c72c8f3108e6392893d12711e5586ebc8994ea0873ccc9f3916eb2136594a1c51aba356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c648bf92c719964e4c9cf9262a467240c90b9233312555d6482835d23e5398e7319088aae724047ef8c6915da513c535960132ca5654bc888f326fe2c0484c97592332315c47c90c5169e3e74c0a8c711906496ca9d8fd3246e23c405293cd11fe23443c2890511264c649948cfd14f65c4ca0d8d2719164284b8d9195282d5c4e48282552ec602940278433290a43ec9468e5926b2569cb899725057a632c16682d1042255ccaba566da58e3cbc966939325764a4c75e937b1d660f3ca96534f8d1e241421988f311a253ec9a292bb25260d840a197cf269d3db648293b111e24ca412a8433290a0d748d1848f2b9647cc9a28eb3278a0bd41e58dab2b9212dc7b652cd91a21e7c3ce92ccaf7f013c05294b311e64ca4482825508665584bb1813d02864d64bdf92c91bee59b4a8f83912c1e5f841c5818b22895ff638597fcacd359a4bec521f8cf6487ab88d9bb2dbd3ce62e488d10cfa3ce48598e0d31aa23f2874c901068223cc9c090e92a6660e42ed96fb1e4a04ec0d597111d2a51ba874c90106824e0447997cf1e4a36349dc90e91b421044209820d042a3be4a0280b728315bee4928209040e2404978843908463be4a0c961901760a9c8a44fc9920223cc3c888d11f925314480834111e64e04b8891c11e4a4dec9788207041210e421182ab2df53f264818893296e63bc8d68fc8ae2323cc09d81ab27725c448b54f25a3823adacb4d7752bea65a42308f251d1e4c52951c8ff254623cc46887912c464f5447c88953216436ca9b8ff520f64a246d79332a26723e4040976f2e46072c96f52a391e64ca446893d511f21e4444a990b2e82588c67e8c69298a322cb2a90db242e3c04a9b87db0f8a240c66595891fea4bc466d8cef277246b4b5a8c551fa648dc81f92451cce349c9fe8cf519ca52bca8b8c8318e24c9c61782a12f15399e0d681b12346399ab2ac281298a23449ea88f90f222254c8585db0bba50b478795672fb64d64af98ebd1e0e4d7278cc27512020d0c479841527024ee411d8f18b0032bb484c88f326fe23c4ba8961f30025f4ac62c8f111e600e4c62937b2caa093cae24e67ad1e399ca1190d09b4323cc95392d2a4c75dfc93154b199fa349c9fe8c8b2961595647988f1068600e420a965525ca3682c82c8f3035e4bc4c8292a32b124b8c89957d591a25f5447c93d512023f7c63480a50682655460d8c5711fe5a346388c830f22209ca9b8f012b1263e458088b9169e4f34479937f15da29ec67e958b2a0e4a1cb298ccb288e375c9fd8b7b19164f3ca0d94029baf0294a5992892e1a5274078938b1eb6375cc068133046a458acdfc8d111e25f5447c93d512023f7c6348c5714f6644c5768f3332ca23cc9bf958d2eb2591c8628b4f16b23ff4906922724524f345358791014a0d04caa98f916024964b30953b1fa648dc45c94b319fa05ac1988c8b3186240c6649185203a40fcbb984b723262dec7ce941b337e6054a0b8c7129da61646679517295e491c6738cf524263f847d697451e3e33c46708cdb27a24f4cc208fe2b187234447897d511f222e43c898c327aa2404052940519163f7c6348c5714f6644c5768f3332ca23cc9bf958d2eb2591c8628b4f16b23ff4906922724524f3453598f916024964b30953b1fa648dc1a094b319fa541c944916d180630347b48c711906545c77097f711a24f544808fdf18d2315c53d991315da3ccccb288f326fe5634bac9647218a2d647fe920d244e48a447893cd14d62c0492c96612a763f4c91b8c031ed231c464195171dc2303447e88b919fa2deca0d9195282e53b49a5940b11a2461481297732959502e6658ccf27fe349c9e7940b11fd5fde66d97f712024f34479937f15da31a477a8b7b28364654a0b94ed2e3a349c9e7846108c64a4ca5a937b11fe36749ac57f781e25fdc9c5516d920223cc20a916d047609ecc0598792f955a0eb4191c4b09720ec3c291f0a7a71e1447988d12bca613481293d311fa5624c2557f7afee54dcac48fa4b383592c75b59bf91fe3d748ca59bd9b1a362c9cf59bb9c8e3924acc59b99c9e3944acc59b79b0636149cf5711aa6e5c427c8cef51f2163a6482835d2b9663a27c9c8471f262412cdac9011eca65c27c9d3491f260f4c1ad94a2b3670e1c1c29878aa1b1c24385942d1dca5432c69d8d3120d52b679f94acb363241c45c91849f3b3e7460757c391e6163c44f93232f85382e7059600a10f300c8ca90872f5d66becc891a71dc566b695996e0b35740d482e59a391f230c47df94dd33453fb6cb28fed327d66a674096e0b34f233446794dcb34b23fc4829981326951467e98f69247240fca28548daea25394a264e83a90a5b02ae1c8931f3e570aa56c8f1271652b4c23540b88663cfc47893d128163d6c741948d00663bd4070929324e5668e4579078b3435d647a2944d15da51b458051e5a51a4b748f25699a5ca5a62b24d2e527394a1e47e8039069608ec943895d2c91367609b9186ae7b66345ac549991f2151432b9498a8bf2344c7e945ea4ef5dfcc0792772e7a3674a0d54dbaeb23d14a268aed160219f4a6d52bfa7b24afaccfd123206a3cc629b99710e923cc2cb7c8f30cfa448ccb74e0391a21e14a8159718a6e1c1ca1754adb082579297ece8522964f147ed93df28e547868f092fca9a723fc21996d106ba) (q (ReplayFast.packedGroup 6 0x42dc66d8c7120b648dc6418c0d2a2e308c770977f18ba31b463f94ed2e3a349c0529857304a651abb9c8f111a2490448088ff0f224dfcbb98ed711fe23c413a96289daf23f46018ed726c23ce276bc8d1243648343c8962316022c248b79965244e4f54a1c922b21b623c460d8aed21325764ca795fb1dae4a8abb9d21b11fe23c499488d124822404a6d982b112a1e44ba088a511624f545a8944918aa4dfc60d8c690bb617242e985dd15da51545809987285a4264cb294392ee657645bd929928c2653c82d8fd31e925a34638923b1916595410994daacab63cc89988fd1806595460690b3184611842598463322e4e7cbbf8c5d24f631b4a8b8ee12ace63cc9cf88f116f65a3c5808aed21324ca49bf8cfd18d25f6cc47937b1d6e4a2410389251d86011c9788b391fc6108cb79975119b65eb4a5e8c7f19da53b4922934b19ca574493492652dbe6004b0f82cd2001623e12495cf2be544ce9948e0d226602a4c8b988f0492093c75b8047226d559e481956723f65cdc35b86d726721fb483495d29ccf06ac7335133a53a07241279133311d6316c628249325d60aeb7b88f0a483536c47f9241120955de7919576a22f095421991172be260aaabcc341235a06bc0d5957930da3c92714d4fb2809490624d8255248138460528332aef30294bbc4ddd92065e3ca6d8b7b042a08343c2889319922bb4a27920d11e63f7c24d88d119fa31a41d394a11bba638c708990f2f4e4b8c3568c5704123894714956d229a61e495797bb251a349ccc44ff59dea240c44988f3120a126c0a392891fea602ca31912b27923af42af92af2526519c6ca97bb1d6e5284096981322b5454e0e79152a14f429ca33963ea9b723e447f94db23e2536c47f88f911a2241477b96cf31ce23fca6d8ef70cfa3e440278905086623c4a4e8085014a583ca969932b1cf240cc739866a3e323449ea89010f22172433e93613097440cc6a98af1f8e23f2b67c5c90cfa234434794e732ba23c49b09404aa5b24141b0952c9def536c47f8901120a3bdc2e488d12f2e29ac90d8a7b11e2658cbce99652b2a013c47c867d1f225274042807f01164f344828fb318aa095421985c9169e234467e8b7b2d9e51b4709979129f62c04c0198cb289a40accc695752332349ca9d8fd33096332c8f8804f08663bf409e81431eb64ca49ac92c91bde547a8f8caeb1916383447e8c03107e3da460691f131224b1c8ca900727263e3ca0d95591eb63b6cada96829def240c41d8ef71f79536ea6d98c30f2223e447f88d127aa22e4480890333625dccb2e88391bd266fc34797ed1d8623cc4789293257658bc47883412652013c052986b283a49bcc77845908c654dccab81ab307645ac045813723d25c8acdfc8f111a2013cc3599bf242d59764788f5d11f9630e576944f2c026594aca88f9218a2d3c906922511e64dfc46894db0f2223c49ea890111fe4a1cb118b0121325d645ac8ffd24523f7c62b8cfd18d22dec8cc953b1fa648dc64598c30d1e5974a6d88f9191623449ea89011fbe31a462b8aed289e5804cb29595218a2d3c479937f0f2223c447f92872c462c0484c975916b23ff4906922524522dec8cc953b1fa648dc67e816b1e32300c7b48c0d18e2320ca8b8ee12f8e23e446894db27aa2404479879111e223fc943816b0bb622e41a0938131861a3cac59507254e5dcc8d198f125264dec09993b9202e10446e994c532d1374e47c88d129b64f5448088f30f22588c0b588f111fe20c4a9b804f014a507487d8dd308b203a4ccc57c79a4e66c466594af27fe333ca769417232a587c59c9750acbb43f4b2e93cf3362306c6658f49207e2ce4be39402b18723e446894db27aa24047ef8c6918ae2bb4a278a6b2c026594aca90c5169e23cc9bf879111e223fc943962316024264bac8b591ffa4834912922916f64664a9d8fd3246e013c052997f1f3a5074aeb98c302d65f529c5d38b22d63bd476d919f0c4e471ab26c90511e600e4c47964d027a456aa6dc8ff120a23cc47c88d129b62404ab9966d120666943c298c104aa10cc449917f3296485c98c93bb02d65f2483a566d91f255cc34788f129b624041a088f311fe4ca4482843311a24ec49c0966d11fe55cc47c868f11e223cca6d8901250e0d049c0934f120a5f8c9cf9307027a5564ab0534f920a09549a78f6d1a4e3ecc7ef8c6915da513cb008b7b24b66594aca9791329e315c7e99237183633f48e7890111e20d049c088f3250e24149d8932904aa10cc468889322fe20e498c93bb32aa41044149561060a0c1ca0e816b027a050c75b937b1d66011cbcf8207041266ccc2291351c5a38548ac51cf9996322c706903f1806473c8415573a9b624047ef8c6915da513cb008b7b24b66594aca9791329e315c7e992371836241447888f326fe23fc468958d334a630477b975918064664afd968d18e2320cab98d27120a33f47d997bf2ab245fc6659447210652bc6459516aae7240c3c2994b2ae5536e47c94db11fe241412a88d1112a5ff4966931905ea241446899a5220a60a43848ebf1dca488aa6dc89515da513c535960116f6496ccb295952f22653c60d890511e223cc9bf88ff11f2234453d99a531823bdc9e694db18064664afd8c0d21e2308c645923311fe013c05294b31a4e241421988d119fa31a47d997bf2ab2) (ReplayFast.packedGroup 6 0x4cee481889f0d6e20e4c7792fb0ef64cecaf795372e6e65f495587c520f15116247835d2889500eb6f99b72e95511698f8e890791369e82399531b4d5c2e66d8c69181a5a346118c71247640fca9c977f336e66ecb8558af91fe62bc7ae88f0b15f2bb453d8f3316f662bc920890711e64dfc47e8c0311e229acac69759233251149208907334a490448398af12023f7c6348c5718062bb4a278a7b1e666594aca8b7b2f2223cc9bf958d2eb246647b48c711906306cafd88fd24b6653c7e9923711f243145a788ff1a5233f464595171dc22ce4ba8961f2e76500ca0b877b2c463f42a22d9a512023f7c6348c5715da513c53d8f3332ca5654bc88f6918e2320c92d994f1fa648dc6649447120649049e68b4f11f223cc9bf8d2919fa1decb118b0128365ceca0b9445295e504464594ecb09b66dcc264fd19602240447893cd14d63f7c62b804f14f623cc9bf8aed18d2029499491a32966360459c8cdb21763f44b8e543dadbe50f2c57caed289e29ec7998b7b24b66594aca9791329e306c47f8b4f11f223cc9bf92411a5233f463488f114d656349e6975923323d24c57977b120633243bd901d113e59cc4788f5d11fd59ce47e96232e6e2c04a0d8c8b2b7e417e66d98bf31de6302bbdd8af18362bb4a278a7b1e666594aca8b7b2f2223cc9bf958d2eb246647a48a6b11e2496cca788ff009e23e48628b4f248234a44838cfd2ef623f405294b31916417c2e996230d1a1dec8868ccb2a664cfc66d96732c3e2ce4ba85673980630348788c692e76421cadf962b2bca5c2282fc04f014a52cc479890723464ca4576944f14f63ccc92d99652b2a5e44ca78c1b1e92300c60690f1279a23e48628b4f26fe34a46348b011b02506c66d973b210e31c491d927b2a2e3b84b8e94ed2d2a2ce4930533f84aa123c99f905e9b0310cc2479981278a360487d931f21a259cabbdc8f11eba23fac57d241334a241ab1ac907096611d4b6e584b98063034479937f18aa3da4b1591952c3e2ce4ba85675ab9659d2b89c905091e4ca4b89510386f2592ab48d56d323d4ffe9ff84bd2d2154e666d8c6918ba49ec6369517295e573498b94ed19da33bc63f87ff07e2522ab15cc6918e248ec81f8c552c5624026d3cda72a715b0e41387932445394633e8e491ca25b0ab39d80d28ed536e8cc8b391685490692088f311a223fca6d867d0b9259cc3c89361220624042e488d13095440e46887910b9219f48819635315e5b4cab7977b0e1243aab39c8f3120a372c877843304aa051c24d8903258e456c44992170b1e20ecc4a96732255490692088ff29b6234447896f7219260e47fa87912652504c48192872d32436ca9b901702ca084ccc396fb02765c0acc3c8f1068200cccc382811ea5405e94390db2a6e588cb4c96f730724bc4b7d81ab31e604cc94d90171c525766a628f00adf70d04ba78f252ab241149c0598791e20d040199895049e3d4aa09c8f1248223fc86488d1242e61aa7fac8ff29b6578448250c9a4364834478924126fe23fca6d88d10bb617242e985dd02d62bb4a2a8b0121326594bac92272c8e432447e8c0324560d047fa87912826661cabc96fb0426536ab7dd8f331b247040a38cdb2df6177446885db330e315c2e485d302d6322c3c8945511fe536cb7b92411fbe4dfc60d8c6911264074a5b99b12e9e5764cdb8047329e57ec77493271f9248dc63890e919063324b5e94b0adf7240c9c0937b2df63c92a09c8f10bb617242e985dd02d6432447e921b28aa65949bf8b0115da4264bac8c031fea49041a088ff29b61254b4791ad282650b49f0821329b54f86c6c947b1db6051c0a0804725e262f49f093f71f92108c78384b305ea3e2cbd381d71b4660f2a09d4db11fe490447896992436174c2e4945532ca4dfc5808aed21325d6486488fd18063fd43c88903107237a4449941302d65bdca95821329b554aea3d8ec3317a3ae4a9597b0ad334ca4c7897db253a5a627fad24111fe05ac2ee85d30b92176ca6d96f7183623444828cdd1b9643bc2198255028e126c9e295ff12064b1c978915b235a0c149658839313e45ac7fa96bb041a08541eb8ddd2f4e30bc71282a52165432690d85d30b925154cb2937f16022bb484c97592c8e05ac47892411fbe306c47f94db11a233f463490c90696477401c92312562315c7e992372c9a1e4413a95791e32240c664901d2a8e349ccd895d9191654bc81f913b1e925a346388c832a2e52bc9239411296253b466d9417086609540a39131214e0a4488c554791a205ac2e48f191206224ca5b82751c5259343c8957900720d2c2e995472a5e584c23084631b5a4a948448141258663640968ef52e9e3d3c94991492cd24b8cc6d564d82d6174c2e488d1120a10cc12a8147093646b413a95ff2c9a63647149840a56300e40b585dd0ba617242ed924111fe536c4688895285a51249588791330e3bac8d682752a8e118423192a52112050496198d9025a3bd4ba7929332094ac692088ff29b623444828dcb21de240c958932923ca624a920c8d12482240447f94db305622543c89741114a22c49ea944918aa4dfc60d8cfd18d223c4994921b2ee605acb50867b0cfa19fc5bd8aed2c026594a1c922d2f22653c7e98ed711fe23c413a96289daf23f4601962321b63efcafd8b01109e1f6c64593272132))) (q (ReplayFast.packedGroup 6 0x2d3c6948cfd18d2227cb9b905f2b7e587c59c9750a7b7240462b919331a23da49ed8d8118ba63d29edd7e327b563c647f8b7b15da513cc5788f92c026594aca979124b623c48628b4f11e64dfc9208d29120e33f46348c8b1eba4ca4601944331e22bb4a278b7b315e23e4b00925b32ca5654bc888f111fe49044838f5d1806510c47e80a519164ae48628b4f11e64dfc6948c691c6a05ac0b28fc1097a57e4bba92bd18aa66047e98b39168646646068f692bae31c4ae6961f2ea24264bcf8b00ab9b31a491d88fd19fa465462e927b18da545c77095cd29da31fc9be97e32fe53f064798e3502d662bc47c88f111fe49044838f5d180623f48d180a51916013c5bd8aed289e5804cb295952f224ae434790c5169e4dfc67e8c692d424aecb05921f0cfe157c2b0856b0ade15cc5808ff1256e3f0484c90db1836196431195992a6e213c42a95fb32ee41a4ac98b39227643ec99790b729ba3b0480c9751181a3b3491b918f301a332cb0f87633302021481f9087232a5b7c17d8cdb18e2576c241906125d963c64808c571fbe57e4c78997f1fa648dc25e96c316722c045a1909923325d446068f692c3e31c48ca8c83282e545ca768ee12e3a336c12a848f33024f1498f97c9301a4b2a71acaed289e2decc5788f92c02496ccb295952f2223c447f9241120e3d74601944311fa23cc8d180a519164ae48628b4f26fe34a46348e3504320844074983d097a263c19595f92eea31547e998a333022ce45a19199181a3da4aeb8c712f3e2c0484c97512c3e5fcc61794e32e2a5f8ac51c907014a42e447991a3009e5f44c51583db15e2bb4a278b7b11f2580492d99652b2a5e4447888ff2482241c7ae8c03288623f44798c8b218a2d3c9bf8d2919fa31a4b058b0121325d648cc8c0d2bae43c4c1e937d28a648dc66d98d118aa3da46388c832a2e3b84b8e94ed18fe31b462e91952c3e2ce4ba8583d95da513c5bd98af11f2580492d99652b2a5e4447888ff2482241c7ae8c03288623cc9bf88fd2c162c0484c975923323034aeb90f11c6a03a406e821923460294645804f257243145a78d292fc660f4c888c69180631547b48c7124763034479937f19fa660459c8cdb2ea2587c8ca927b1836545ca1e5911afa264446348aed289e2decc5788f92c02496ccb295952f2223c447f9241120e3d74601944311e64dfc47e960b16024264bac9199181a575c8788e3501ba03a4c1e8c551ed231c491d92b92fc6084410c91a32652322c34790c5169e34a467e86d7183636046118cdb2efe612c62e927b199631b4a8b98fd1dc25c74ab694ed252631fcbe796b52f5a10446e15911b22223fc47998af11f249044838e3501ba03a44788f5d11fa582cc1e92b915da513c5bd960124b66594aca97911806510c9bf8b0121325d648cc8c0d2bae43c4108821923464ca4645804f0d1e43145a78d2919fa5f44b4e95550676388caac848f09065c3c96b8cdb2ad21044c25980b1996518c3bd8839113e3f6cb6a4e2391fa013c4798d2919fa0bd417d972304aa43440978cdb3016612c2088ccb1c465d7c7c395371b9245aab4ec8ff009e490448398af11f223c447997d11c6a03740748f5d11fa582cc1e92b915da513c5bd960124b66594aca97911806510c9bf8b0121325d648cc8c0d2bae43c40528c8b0d1e43145a78d2919fa58248b893591f065a74aac848f08ae4b5c66d918730963b6cc868ccb238e4a443298659109e215483494572d915a7617a8df32d39644685c98a2ae2b0a84b8a579f99fa5f7c6658c1b2e155fce634923b180633f48ca8c5d24f631b4a8b8ee12b9a53b460d97f2b1a3362c6c48d8311e20294c6858a3a57a5a1409792ed2ad2628ac1ec8f1014a61ac1a0917100e20b74c9982fd04925a7615098a7305a5a7271ac8f3315e23e44789241120e468c05288ff009e1a3c6bd93891c6a12f419890b9307a5e7c47980db01fa02fc06092d303624344c88579f81ee022c0428ffb2fa24af481e91cb2d0a04bc6e4956930165e7c0d4583d920e4e24052804f1af623cc8d188f9307a013c47980db01fa02fc06094d725a6120c86882fab07b03dc0458085256e5f4432d968529ae55a4c1e4e35a482241c47f9389315e4ae447c88f11eba23f4052804f1af65f8c576944f16f6580492d99652b2a5e44601944311e6468c64590c5169e4dfc6948cfd18d238d462a8fd32c162c047f1909919b65d648cc8c0d1ed231c491d8c1b18465dfc59c927b2ea2545cb0f943caf3f0e546c75911ae1e0beaa1ecee12879582eb11904b24ae582a9c4c4b7271138d647880a5009e35ec47c868f11e657e41a0997f096e5b0c71a80f722e2021416e82e33266363cc888efd2f3e3adc76d94369c6b013c06d80fd01fe38d4a6b56c38ba6215ca6896c29c6b38d424195b8acb72414219965b2ae962be9208907315e12f4aee89012bf223c2aeec8ff2bba62bc4c79241120e12f44668aed289e29ec7998b7b24b66594aca979111fe013c47c88f326fe31a447e8c032c0a510c4788a6b2b1a57e485997752e265d6462a91991fa630347b495d718e24cec48395f918aa029447997132eea4f34634923b120e23f4b028c031916013c53d8b4f11f223cc9bf8aed1a5233f460d94d32e16332c97d97df1602506cb9d8c5d24f631b4a8b8ee12b9a53b4b4a940318fd) (q (ReplayFast.packedGroup 6 0x398c4818cc90ef6407444f88392c465cdc6f48b0128c25154c849791329e60640b590db317e56fac0cce6312061decb11946116f62bb4a27917d28aa6424bc8994f1072227c6f497370fea5ba4a318b01203a332447988ff11e24ca4c579241120e606412a943f2b5a0ddc6df581999b656fe576944f32125e4460d88f316a249044838c8b315e12549bf8d2919fa31a484c905b1e9256fc59c90992ea2587cc0c939a9cc723cc47f88f1265245f4c579241120e398cb7894fb092a615cca356f1a482241c47f88f3315e23c499497db1f0a300c8be8b7b31e22bb4a27904b28c25154c84979128865bc4cc78ef511e605ac920890711fe62bc73192892fb64ca424a98eb19961dec41c8f011c4261c475b813b0266453c8d4980d29fe5c8c95a83990726454c8eb58eb91e623fc9208907315e5a6462a93292fb63e146018aed289e5154c84979126fe2c0484c905b1ed23034aeb8b5116725d447318c8b1a5233f4c7556f191e623fc920890711e262bcb4c8c5531e2412ca308b7b15da513c8be945532125e4499497db1f0a300ca218fd316a231a4b78968d181a4bdc7b48c711836308c5809241120e23fc47998af1cc64ca4bed8f8518062ce4b4c8c5523465a3c645849526fe2bb46948cfd21325d44ab08ef525fa4a4c93d937aad1b45f4b4688f0b0e353140b58047312a61c4127924f2eba6032c75cc551fa65f6c60d8c2331d63614b0a97092c3e4baac75d39f1d6e5dfc02398eb2c5549ee9dc83970702475a731d7db265212541248e63050257ca97ec4950396076cb9152eb98d256fc97592fd19b5558663498f32ac24e7c0a3977f19b6317493d8c6d2a2e3b84b8e94ed2d2a31fcb6f8c7918f65accb0f876727355586c79956131b13e167c28e0cad1b332c47988ff2482241cc57969918aa2dec576944f31e2412ca2a99092f225184b78953b1fa634a467e8c1b1e925a341099132a5fb0dac97e51339836468cb4c968f19161254c79939f2ac244ccc6c8c03028e303466d8c232efe58aab78cb0115da426489d52eb98d256fc66d82551b7e0a1c88b517d96f6490448388ff191663c4c57849515da513c90688f326fe34a467e90c52c1623c4580945521326594bac917d120633243bd901d31fa227c41c96e92e6e4bac60d94630fea5bc4a7d855f2ada3834afa901918064a440b598bd317e51ec4a181e303aa37cc9449320a8f75a3c24a8c6931e651ec9cf948b1d6e31541248f0509664342b78d17d12061dec41c98f1113e5cdc3f786b72de2582c47996e911e21a3cc5792bb323e4a64949862d2f26084c920890711fe62bc24a88f331e651ec75b9049049237f418a988b2d92397cc77517d96f62bb4a2798f12c165154cb288f326fe2c0484c97592c8e5e4447f88f128c24f6c9208907191662bc6948cfd18d25a6462a917d29f6157c7f895e902d65a8490f90db0cfe213c42a90b72276383460198a731fa4064ab658a79996306ca218fd3246e40fc6068f69184631c46419517295e4ffc66794ed18fe31b462e977f2fc63efc2a0856b23b157a647997db26521254af4894303c60774a9e972305ea47acc5393150186031473355e991e6468cbed93292d1e1254c7990d12bd25584124824f23ee4a7475982ab23d6031498a517d91e6490448391a3315e5f6c47f932931e21a3cb47849525764a4c73395e91286078c0ee953d2e460bd497291eb314e030c19955e991e663ccaf490d0aac306bcab055f3a65257ca97ed02b2b59398e24a8249311e0dacaf94e6791e65f3c73392d2a1a3586417a95c503ce4344c6c5561a1a24122c78d8af11fe5bdc47858af91e64dfc57688ff248234a448398af31e22414a4295611206322c7319241120e63c4482848f11fe3c8c12a8433290a23c497e8e0d211209d496e917d2ce94bf692088ff31e22414ab088f11206227c4838255091e0bd4a4288fd10721adc97e88fd2482558448198af11f223cc48384bd27b64524be4816b2576157cb9c90352e695f2692088ff31e22414c5788f3120e123c9e284b71e4612cc86882550866013cbe48f70a5fb3a0c9fb9775015236ac1a091cd258e4bf2731c90111e20d049fb84bd1cc62deca2788f92c026594aca979112023f7c62b920d218a2d3c9128cfd18d223f46018f3b22922c04a2190991fa65d6491b9199181a3da46388c832e36505c8ca961f16725d428a4c5d32d7e5bbc82fc78720315586920890731e2241424788ff04aa10cc47c98af0d1e0d74aba9561209e49d476d93c52c6a0bd4b92808b1f9e196c82f88f3035e0f2c25b88f1298600cc8a48e051222081cbe7818b2271417eb668dab1d0623c297bcc69247648dc6388fdf18aa3da279acf352ee166b63bd99bb335a566298bc9071a524be498b8cdb08660954247835d2d9a40ac17a83c91b56050cb6053db9c7a38fc2ee91c2b1e362bc47892b911fe490448398f112064f6c25e8f5d2bf242cc0528eff11fa2404a6292f6a7b763c4481901d199223fc5bd8aed289e62bcb0099652b2a5e4492d88f1257223cc9bf92411a52241c67e8c8b1eba029499488fd1806582ca218c1b160257ec84c97592332303487893db31e2240cc5788f911e223fc9208f5d11fa306c6018b7b11e64dfc57696012c162c0484c97592332513c92d99652b2a5e44a2195fb191640743bd8cc9218a) (ReplayFast.packedGroup 6 0x5dfc62e8c6d18fe53b4aa08ced2e123f946f08dbb2d0d41b6479840902d2432c836871d25ca520cc05944923594dee04480fb0086029407b4f25920223cc0b49177068247049c08f2526f660dc3499292aa5b23c484996f711fd62861098089014a387c07988f302d245dcba48eef068e030405f98a125a54e4e1a393932a5a3744c1155d991e238bccd252119d6e09349085089a112050c7785093b34a424caec59b1a45e12eccd855d9abb223c4cd293a511fd57664788905245e23e4cd2999d014a432c9ea8900a2fb29ac8c551d1a79a29ec8c59770aef30294b8088f919da33bcb8492f907de0fc4c6586572ef23bd48e85241814a5072ccec8ff11e266949d2890709766692936d26d28a950968ce94250bba6672ba7d83731e65d3acd2d9a52482241c47f917d2bb223c42e4867d10ae5d6c42b890719162dec2e4867d1a5233f4862921b1eea55eca36868d014a483425e8e0d065629aca0e963711fa300cc77890118aa3f544818ccb0f263cacb488b4f267e2ce453d9963244a490c8218f3b2b2a2d0cbc89199288630347e995d718365c2abadc8f92eb65c8434984bd23aa662cb7794fb0f263834c635721a1663cacc778902abb35764b9059a5a48266944835721a482669448355d991fe576447897212482241c47f917d2dee172433e9481097a3cac6f296d712015c867ae88fcaeb75d6cb9055d9a2fa172433e88ff2482241c47c8f7511e2029470688fd107e576448092771996163c3bd889f0d6e1ef43f687ef0fe64bcc25e8eff2eea4bec9b1853926d54bce480919d243e443478086912bea3e8c83492f2a4ef45f44789241120e23fc47c867d014a383447e85c9107e57644808c5516f62c047938b4f218a48946018f3b1916486c5848f751a5249dc8be88f12482241c47f88f90cfa029470688fd0b9220fcaec89011bca31545bd8b011e4e2d3c862922518063cec645921b16123dd467e937f234645bccb295952f22510c7e99959119a12f477f90b32eea0cc4140833b14d64bdcb4887930d56447ccbe85e323bd4bde5808f27169e23e4862922518063ceca218fd3120e468c994937f18d25c048c5975923323da497b8c71207e5f4410c94452a7165665bd88f924366594aca979122fa379441f867d014a23fc2e492411a52241c67e8c6929024434780980314f6656477a8a6b298a03ec07e804f279a4e2460d996b2e12668466d9199181a3da497b8c2327da40fca6f98af2efd49de5759277119a12f477f9775260629ac705909932ca5654bc894431fa65c343479691323e1e4c355997d0ade4adab86c8ff11f245f40529241120e0cc419d834721660a1c1408e0d11fa172441f95d91202379462a8c0319162d3c67e8c6914f65c049e68f45233230347b492f72bae31c481f970d043251146018d2918365c2ab86d3cd11fe013c8be80a52e0229ec920890706620d1c85982871c1a23f42e4883f2bb224046f28c55191643146948cfd271237d4b8693f33196022ca7f80fd02025d2cb428c83167253cca8b9771295e587c98b97f30cae431c8d952779202379462a8b7b1e4e2d3c47c90c5244a3cec41f8cfd29023c0453d8a6b298a013c9e68f33183665ac7a2996519b64664b238c0d2f22575cc0a8c23288643c493b962aa367123c9e2544588660954a225539980630346949539232a46ccb0f57d1809e241c8d193892e1a4fccbe8980d01fa5a14a6b58afb3765d2aaecd41d280a12f4aec517da2fa2404c5788f311fe490448388f12dee445c2e993292d32240c71494c504ea0a0447e97df120a52146f44e29868238a419a84bd2095445e47f98af11e24904483849511e6445c48290ef290a09541bb95f29bd309546df511791fe23c488b8f5d11f9445e47f98af11e24904483917d120223cc88b81653329445e88b8903183620e43bd8de9203a3324a2a8b7b2482241c8be89011fbe315cc578aed289e23fc6948cfd18d26364c84922d2f22653c7e99237191640fcca1973722be31c46419517295e491c9fe8cf519ca578c66d573796a25154aef8b5916722d0ac6cd1171206306c80e8cc915da513c906945532ca489c58088ff315e2dec920890722fa24047ef8c57092a23cc9bf8d2919fa31a484c97592c8e5e44914994f1fa648dc64591ad207e636466d924527fa33d467294af2a2e320c638915f16725aaac6cc255028e0bd40f198d8a22f23c4c5788ff2482241c8be89012d3223ca8bed241120e62bc47f917d120a43bca42825506ee57c49ac9116a2fb23fc8be88fd1eba23c27c2d3292fb63e128bed17d131e490448384bd16f623fc64598af15da513c90688f326fe34a467e8c6911e23cac85992832eea240c66498ef18065f7c3bd901d113e20e435b8b0128aa5cdc74296ad18366594c5f98f129f64394c0d8fdb28e6426462a93df203650d4bac8f0529d65862c78cb7b11fe4904483917d097a23c49418c0315da513c906898f315e3cac48197752fbe5154cb292271e761adc41c889f0ef63a14c7896ad216663bcb9b87c70f8a62fc3f796e91602213c80e8cc9119e23cc9bf90992eb2591cbc894432b7e1a3cc8f867b0c4641a43288fdb0a8251ca8bed241120e23fcc57849511e645f4040976f2a7a23c4994929d2c92050410981f8ac931254040953d253a5924b91517d96f62bb4a2788f322fa)))) (q (q (ReplayFast.packedGroup 6 0x3cc4ccf901926925e349018ea7316a494c2b35123920a448c0a394a531a623fc96294a531a623cc41d867d0b1e172499188ff28e263a49ec9122b2df23cc2c7996ea7b3227c48284330b1e02947ae88fd323262a49ec9348a24751c447c98e911fe241421991232949667e44f88f3107619f42c785c92646667a891c8f30cfa20ec2c785c92646227c052890531a60cc41a188fd272a448c35b8f31206a37043de83d323e551c648099a511f25294c69890511fe51c496e90eea8e32404cd288f9294a634cc7488ff11e620ec2e491270b1e19f44828147068210cc9cc935b1dea17c4beb984f292e013ca3896092412453c6c988fd30be54d2cd2d4a525de634cc7484b7096612f448288ff11e620ec2e491271e7a19f405298d71c3251b48ce8ef51caa013cc0180ff01fa43e4c3584b3097a24142198281050e4d8496390351d7a3acc0a1914f26ee06ec99658e9814a606a907d56d241d4bbea5288ff1fee634acc7d329331d44468db9323222164663a6853922965b22740c8f91d021a44c8c56db8b1a3a0488459a391f2668c2a29598a9e3315c60d973b18ba31ccc2c923d2e3653c4b6f99b733765b6c97798e919915686aba8cc8b2db122c10c996c9ec72dec8cc4f71a2d63dc476d8ef52169478602788f9042624148f088f9028e3d8a8f0d85f11f22414cc78147092210cc0b281c923c1663e482928d32ce3acac26d9bd309946066648c5d320652ccbc7561dac3a4602bd2c2752f4937ae6f588f8a20323e45a790c522014386140828721d94bc6219804725e2438477a998e9f2b241c9d8929d31756176482843330ba659c0a397d730de3e54c0695a0a7ff332c4818d29120e317c6398c832a2e52bc9ff8ccf29da435c9ee8c54adaf176c7ab935ca94b529448088f12dae66941ff99a5333a12d447890932a5a10a424d97072be63bbca5199790426022405295c6a94b57cc84999a51dde5294a96849b333a23c444a95d9258e0d6c1b989030b1e51fc7c991ff11fa48bc9f855d9abb26674af9960f11fa211c7de55c7a1f203cab07ceef212654b4cd2849b294657cccce88f112060294cbc960eae0f0854b8355f3b34a23c4849952d1dde23ccaf988feb2eb0f4c3de55f3a94a126c12a90ef06e657cab07c2132c1d3bbe777999d32f2424c47896f711fd3bbecce88d11dde23fccd293a511e13bbe77799751202571ccd288f302d26674cbd877d112654b447884bb230a1f34b3b952d32f66694cce84bb230a1f341fb99751202571c47981690efa224c84988f12ae2518cc05957911fd59de47e967725c663b490094889ddf65d448099a511e605a4cbd90932a5a126c4788eef04260224a2080a52dae06ac70f80f323c666c407e8307282a40a46ed980ab2eb667446888f3334a23c4cbd99752b8e05a4cce877d1126424ca96849b2e821f348d8912128c656bcc0581ab1dde522640898392911571ecd288f302d2424ca96849b333a23c4ae3917711a2425c9568eeeb2f765ec48099a511e20d04ba4597bb2f6669490e88feb2f766744688903212e6694849952d2b8e23c495699a5120623c4479816922ee54b4849849b1ddd4ab648088f302d245dc1a092acab8f0d6c24d824d079e571a84bd9a511e61024a96835b212e667444a99a511e223cc0b491772a5a0d6c8498147093612eccbd956f0e12628477298392f9e23fc12a95772b49425e84b88feaa5b6674a969979333a234447f98c5333a224c84994b71e322404482877d2f2a23c44798039334a10340b490492af2519c95790f72e9d3c66cce88d111fe5e544788f1929f6383278cd795334a09dcc62999d1126424ca5b8f1911e605a4478840d00725c14a9689051fee0d0cb3b956f2cae44bc81190b330fe1c2416184b527aa3764a9992af31e639aa6ecc8f302d23764b8292e1218250a48024f19af2a23c478c94fb1c1a23fa78cd99d11a223fccce8f19120a63143be8893334a23c4479979502d23fdc8fd942528c654cca4a4f199e3223fac62c90311fe3c66bca99a511e223cc0b4952d120a424ccce8f1925ea234444a956f2ce21c24772944930726312bcad52d333a65e4bca529b9e4e489c59c8eecaf2b667446897951202669447883412e915e5647f99a511e26674a969795120a224c3be974111fa1adc9d2997b0e124a6c2b0956d0b1220e48b0950ca5376674a968905334a23c49d2997b0e123fdcab788f302d24f54772929b009e02946bd8fccaf2b669447890932a5a240cbca88ff12023c94824d4fb21954f5696790b0af2b2414cce8895334a23cc48188f102d245dca96909311fe5e549d28ff7050a65ecab787091dca51241ff93d5307255b4be78ebf2092623c75b80811b7654f48b453d5b34a241447888ff274a0ffc849999d112a5124cbd87091fee55bc772879127aa12d425c82852f2a10bc4798903081205a48bb88fd2a5a412ca12929925e254cc94d95f520923afcc478eb731060c3c18b8edb2ad2450294cd99d2a5a4a64cd288f12126240c44a88ff120a4e94cbd906d18aa1c247fb956f1a4e12d425c842f183623cc0b49177199649b46458aed289e4dfc60188fd19b62dec63493d5209650943c8963d1dca5124c848b0125e254cc33f88a511624a6ccad97912d6a41247df90a32bf64264cbb8ecd264e416c91b8c71181a40fc6418c232a2e) (q (ReplayFast.packedGroup 6 0x6176cb39329120a617487652f1a5e2241447f843304aa55aa978d1e1294a23e4cba88fd0d6e20e447f9123113e634ca6292f102d6176c2e985dd1eae380cb75868f0a9a40d47d499a926be5c6c19488fd3352227ca6288fd10721adc9af8f07120a10cc0278f3f226a123cac799350e820c04c4e8da51ee15c6e19880a91d05380e535921b241a23e48628b4f244a65d460192ef25e217242e9945532ca5654915912326fe2bb458090992eb24404a218b59294a47844c7816b11fe380c69490c331a633f453d93cd24b2598460695d721e22dec645941b210e465491c93cd050229acb8d89050866013c79f93cd16024ca45358cdd26fe6344be1984d1672361c784978f18be31ccc81971f2b415c6e62a8c5d18e6320cb8d90d716725cb2978c8ff298a4bbc8f094a511f265d447e98d325e25bacbb6973901523a0ab9cd4a532ea4bc48f088ff120a5ce447e94c511f21adc41c889f252a0d0419292fb231a64649e0865526224d7c7b28ea10e06414c31286290f7a1e24cd3920ea7834bec47c854d0d1e23f435b8839113e634c95491bd27825b6c9de8eb91eca1e1c3c493cb20a618b4b48573991f24bc4977997511fa52948f096eb298a5ce49fa8330ae734f6cb9c576d897a4f6cb9c53c186ba59041c793c0a5e323fca6292ef23c25294cba88fd0d6e20e489198d3014a4bc4bb692812a8a65d447e883923c2531497891230d6e5db494093f52bed551641492c72bee12cc25b9545091e2412aa2d0552b1e53e2978ca6b2436483447c90c5169e4894cba8c0322464dfccb1916f32ca565491580a5279a29ec47f8281298a4bbc8f094a51c0634a447e86b71072241421990c3113e634c67e92f110524b1caa2929506820d1c19292fb231a52a4c8c96d12cde503c60d8b7b243e6684a2191992f6e30bcacc90810df6163474096972211551697794c532ea23f441c92f110524b1c05288ff294a241421998d32bee12cc25b954521f247ca82ac90521f210cc82a813d26ed5516aa29172a5e3029447f94c523c2529447c8e0332ea23f435b8839120a10ccc6993f5119a233cc0d99192bee4a541a392fb231a503ca6e92f1258e442ca1380f91dea53e4954808b1db63d7c8e691c929d63dea885c347298a65d447e883923c21adc94a918d294a23fc05298d33036646497d940f25e24b1c48284332da2013c14088f91c06448cbf18f7b239a442c24090792102022c8d3982d325253e495480bd1db645ec8aa9359301a092cce04f7ba94a478447f997511fa029497798d330366464a6292fb281e29ac90d920d11f243145a792251806448c9bf996322de6594aca922b2cde510c9948281120a10ccb688e031a52430c67e994518365eda978ca6b2436483447c90c5169e4894cba8c0322464dfccb1916f32ca565491594a525de634cb37944311fe0a045bd91e111fa0294c0d9919120a10ccb688e031a52430c67e8c1b25e25f8cacc94271dea66a2978d7b723322ce45a157b7981a5edcc0d8c5519163374a2894851c365c04b2d8cc8b0bf52948f096eb22464ca4c699967253a24140a38491113e02a4a7d92dd25ca617cc06904b25e23dec75f97db287e592c78394631d6e51f487e85dd1dca40d47ab86af29c2203c80f547d9dea51f2c71cee50d5e177481a890526ba638cc39585d814a6172cbacf5d11fd5ba635b8839113e2414b74997531514fbe7e99238a9e34dfcbac8b7b2331570e79f97c2b0bb0de4c2e57c3b1a20d049448f5b28ee43bec228eb2a3c302948f092c711fe43bca5298d311fe5f0c8f088f92b864f6c81a8ebd12025214c9955c391f243145a792ef294a634c48088ff243648349128b7b2412300c79d93cd14f6241421991232f8647843c28d2919160d0462b937f19fa29acc68996322de6594cd0959522024664a218f69181a3f4caeb95c3183653c4611961f27de23fc02794a525de634c480981b120a10ccbe191e10f0a34a46458c57224633f433e85c91c3251b4c018ef501f63bf48c0813d2b2d4fbe5768b391e69570ea5292ef31a6240447f981b16f64f34891937f14f629acbe188f92436658c8b799a123326594aca91012412300c60695d718ae43145a7920d244a3ceca218fd31ed2241421991e10f0a34a4645834119fa1ebc3d694f12c3e570ca5298d3120211dc02784330682448c33e85c91c3251b49f7940930063bd48da8df924a23bf2ae1caed16723cd2a30d18332655f0ebe188feb2cf24141bb99669f2b2414248843326525f6cc5c8f9506ba663c6fb84632739478647f97c3120a10cc89193291916529497798d312020d0462b937f19fa0294c35920923c253149b0994b11fa300c8628aed28e22c04a30986f10722dec90d996521322d3c9d488292b2a5d642ee97912332570ca218f69181a34a47e990df29e2587c59c9750af875294c69890106824fd419880a91d0551c65769600a8ef05940a19476a247448ca38877b11e620ec2e4867d2f85448e97794710ef623fc47994a531a6240489184bd26c261aa891c901068202941985471a8e223fc891996f1eba23f2891d12311f25294c699471113e23fc482843311e6163c9918905315247ec1e99348a6473d7447e5123a94a4bbcc699123097a51c444f88ff11e620ec2e491270cfa163c9918f3d31ae66948ce8e1928da39543488f5d11fa) (ReplayFast.packedGroup 6 0x1724a40557db2fe55f4780519391fe478448092ef12060294cbf804f30d655f4c0d9193096e455cbf899951fae23cc1b697a9294e43e4482515798ae23fc7ae8c0312020294c0d8b7b11f2431453d9913241a2d3c9128f3b23c265fcabe91572f5251c4cb295952f22510c7e988f326fe2bb4a5288c325de240c6d984b719fa464cc35804f279a11dc6658a6b334246647b4900f19b64fec0b585db0ba61774580941b2e7634a49e7879108c23c546f8953705463e94c169589277255748c199329be3240c6d980a51be24e2c7e28e00a7f74bbc48091e111fe65fc4818db322ae55f4bd4900f19b63d7460180a530362dec53d88f928e223cc9bf93cd14d666848cc991332ca5654bc88c571ed243149068b4f244a3ceca218fd315da33f423b8ccb1e025624c22973b1a524f3c23093fb2aba37d404299329c033804a4f584591f243145a78b7b2c3e2ce479a573b98ae2404645973b18ba5de4c2d500f91e661ac14382812afa013c219992b201e5624780816b0ba6570a807c8f33256240c1ae84770682403caae8f5b3089455e9778903120223fc052981b096e3d7460191932afa47846458ccb120a455cc95937f120a3ecc1ae8f5d18062404052981b16f623e48628a7b322648345a792251e7612dcabe8cfd23264f341a08c57191629acc68984932c6306c705996533425654880919928863da46068fd31846640c4828c2f18624e7c840904f026604f470b5903aefe3174c818d2908c611648f79055308936ce052890101f201cca7c8db328316116c229932a2af4bbc48189051f660d7466e8b7b11f2431453d9913241a2d3c9128f3b19fa240462b8ccb11e62bac33e85c928da3cccc018b0132ca415407e80ff1f76565422c8481265a53ccbc88d2928863f4ca74975923323da4606985b18ba5dfc60d8c229ebf2414c95890306ba11dcc1c95e5308e5244815813d23b6562432d93d71ebe455a8f0d3f512020294c0d52efa94a4bbc8f094f111fe63f48b78e7f1eba23f273fc89f0ef620e4c6e86b71cfe39042c485db249e436479b516fa9e253149fa90b2a0ff41fc8b7575f82663d3acbac8570ba620ba891c67d0b925202aa4c67d0b925202c7ed4a531a6240447f98fd23c2552489154f1814a4bbc89198fd23c253c447f99752ebe383447e575f8ef6529441c975f275220a42ee931b0426013cb81946502824382a78c8ff27ea53c447e8275216553c6a7888ff32ea63f405291e125de5d7c46788cd131e4fd4a5298f922466464beb92e927ea3e82974d14b0d6e20e4974889f0ef64bec8c692b32dc21ef475c94570b121bcc829956d0c5a18a487f868b1d5264e2bebd7d704265eacc9d54f1a3c25294c69912311fe5524c7e5975a24623fc8f094a531a62404c7e954984266654c35816502825524c7758fda3c2529447c98fd32ea53c4b75997d2bea23f47ae88feb2fb23e4a52854d23c21a3c95b92ef2d5e5bacc7e98d325d223fcab68ee527f20294cbe834304ea0cbacbed8f90ef623f441c86b710522334cbe54f1b2ea478447c98fd294a53c473f88fea9e365d453588ff009e4bbc8f098f92436448c9bf996322de6594aca80a5279a29eca5296e31a52430c44f920d169e23e4862922511861dec67e8c8b1eba23f460188390d6e5d7c9158c1b2a6e215c42a8b0123165d64880994f29e223f4a5292e911f263f4461816b0bba3b94a4c8f570a6e152c77190790cb2194c83494572a3553c641493f5119a606ca788c55323230347e98f69335a308c91c977f18ba31cc64195171dc265f483c91a725522dec3ef87c72eaa1ef4b6f858f2cd539fea628f5d11fa1b64afa8f570a6e607cb04566b95da506acbec8fd0cb2194c834997cb2eb2404cba94c530d565d60528c572436448c9bf94a523c265d4bb38b01161245bccb2959531a62404b358b7b2f22384c47c98d715da4264bac91992a763f4c47f88c31cfe4ae4acc90c5169e3d7470788fd27d6587c59c9750acd70294c0d58f98ef620d44279760b2eb2404cba94c530d565d6535921b22464dfccb1916f32ca565448080a5279a29ec62b88f9218a2d3c97791e10ef65294c6988ff32ea12f4c2998f92cd62deccd08b0115da5e448cc941b23163e74a9d95d721e260549f5920911f94fae97791e10ef65294c6991231202013ccba84bd31f2634462b88f9118633f441c93eb10525ceca9b816b0bba3174a4c945f18e65f8c694923d30b2306c25b84b3097a013c994890131a2029462b8c8b1eba61aca8b8c0305023b84b6f90d729da5c749a58cdb28223cfc8d78df12f8651dc6c39460b2eb0294c0d51e1a94a478444f890522464bbcc6988ff265210cccba88fd10724bc40a39967253a6174b7596e931fe12f4c2f9291317a64c2c7fd2ef294a634c8f0890511fe10cccba88fd25e2448cc2e96eb2dd2051c24898ff11a21e14382985f2ca64d7484e8ee506ba51d2c5ec5db0bba3d5c48284910bba3b94c5e88152dae638ca3a939d251963fea5298d323c2241447f843332ea23f4978912330ba5bacb74932932ce4a74248903d213a448ca5298d3120a4bc447f932932ce4a7496e98feadd31b64afa90350b125ba284ed4a532ea23f48f098d3224623fc978981b32324ca4cb3929d0d6e20e44828433113e0cc494a92fb277a4b1c856909d25b24d7a9dece852779))) (q (ReplayFast.packedGroup 6 0x5e44a2193cd2cb6466460695d721e24bbc48192f519fa4784a5291f92dc634a48618c8b199648748ca9087247240fc92592ef1996322c5a78a7b3226483447c90c5244a455c601957d15da3ccccb295952456663447f8b7b2f22510c9e68e732cb6466460695d721e252948f091f914d6487484391951c36336ca2884b712064bd467e91a32dc634a405298d120c2616c9478c5ea497315462e8c731906545ca578ce524964ff4bbc8cf4a0c3013c6768cef20c25c241f6982d2dfd386e9778ccb19162d3c53d9913241a23e4862922522ae300cabe8aed1e666594aca922b331a23fc5bd979128864f34739965b23323034aeb90f1294a4784861890323f25b8c70d9239207e4bd467e8d29014a29ac90e91952e0265fcc68900eae03315462e8c73270e5c04947cb392e5a60442a28c1b251d51468ab8c0314f64f3447c957d15da3ccccc688ff2cb62dec8cc8c0d169e644c90690c5244a6594aca922b2f22510c977890325ea33f48f094a523f25b8c69480a52186332cc0d945125de332c64580a511fe606c62a8b4f14f6644c90688f9218a48948ab8c032afa2bb479999652b2a48accc68b7b2f22510c7e994a523c2430c9e6965b23323da491c903f181a47e4b71921d32da240c1ae80a525ea33f402791a31806322c8ca93ff2bee5a14c468c1b1b355146a28921d2329514666d8c8b18aa5de4a28521d96f623e48628b4f2c3e2ce4cb1557db31a4dfc8f094a523f25b8c6949157180639cc5a78a7b3226483447c90c5244a02949e690c319164bbc66589030cfa172441f88ff009e55f490e98032862315467e97a901f203ec08080d901165314b84919b3022306cbf18b0114d62c24a26979d2eb26594b2391012456510cafd8fd3264e48e481f8b7b23323034611977f18ba31cc6419517295e491c9fe8cf519ca558c66d598da3c252948fc96e31a52455c6018e73169e29ecc89920d11f2431491280a5279a430c64592ef199623cc575867d0b9220fc79999652b2a48ac47f957d243a600c62a8cfd01f204048cd8c1b2fc629acac69231331a3f4c88095fb264e48e481f8b7b2332303461198452efe5b7c7be51f9814a4bbc481890523f212cc25b942711e623fc21997012aea40ac744982d859a60b270dcc03181a575c5bd88f9218a2d3c9e68a7b210e587c59c9962acb729ac7a25427a3f239cc2e48e191dea19f425b84b325de240c05288ff284e596cc0151f9a5de240c8fc88f32346241405288ff32da42cc14094852e02596c70d51f991fe24142e4883f1ce602948fc93d72da242e497789032cde468c8f08ed30cfa0d748ab88f9009e600ca1880fd20aa022caac932d20f23b3c88694cb0d224c2ab97c90508665cbab37c83f0b924bbc48189051ce602948fc90b927ae59bc48296d106ba0294afb97010656123c1a38e89272559be05291f922ae20fc2e48e7323c233f447f890527ae5b445a78a7b3226483447c90c5244a300c5758f3332ca5654915867d014a52948a59803260603e4080919b14d65f8cb37944314f63ccc9e68f4516b242cc14080a506620d1c8a5981b25de240c4828fb318064314a5290c31672394479a97572cc2306c69497b6a2af3d7447f596394d63cd2739cb4f14f6644c90688f9218a48947398c0332c62bb479999652b2a48ac977890311fe23cc97a8cfd234652948ab919318aa234469493f5014a4f348f090c31916332c85c8b7b2f22510c59c8b431ec63034b80977914d63cd4b4b961f16024654c08960328a2022c87d8cdb1bea5754744835d091e065c1e45963a32631545a78a7b3226483447c90c5244a39cc60191e127ea455c53599632f3a6594aca922b2cde510c7e988ff243a33f441f94a531ba230c4688d29014a4f348618c8b25de332c48191f92172452c85982812ef22dec93f8b01289a66348cc8c0d1ed248e481f8b391ca24744b4b961f15d64654be894511dea336c98294e927fd3b66a6e8ed8b35f23e446199aea9d3566491a56979996322c7e98c031ed248e481f8c0d014a0cc41a3804f1a524f3453d890323a2587c8ca945119b60d74b4b93ff32da6234a7490baa4ff19f447c93533022169493f868d2a02151472b8e992a9539ce9fa83432bed4c2e985906aa2af4bbc481890506ba4fd44689697014a23fc027833132da10cc1a3988d079655d28c9d3f5014a50728f0d1e111fa3d7447f51e1a5de23fc481890123c2464c8ab88f32d324bbc47f8903120247848c9915711e64ca47398c031ebe4bd467e8aed289e4dfc5bd834118ae322c66594a511f22d3cbb392b91c26240447f92ef120647848c9915711f252947af976711e61a3c2a692b70cb64ca421993b13256476cbe14e139c2623e4347854d256e59f49ed8d29279e1e4478a4e13a18a51c45808e1319b6659484c95952eb25e448cc94431ed230347e990ad18ba4654479937f2c3e2ce4ba84e7392063d2c73994fea15b2404c2d938125f13c5678a8627323d3d7e47f92ef120624048f0919322ae23cc9948477068224141ae843327623d7c24897db253a42b4942998f268a3e540389879035e6294b5094bc9ebf23fc9778903120247848c9915711e62414c9593b11ebe05ac2e995c29ebf4bbc48091e12326455c47988f90d1e52942a680a51ebd570e2199329009e570a7afc34132fe63447af51578cfa) (q (ReplayFast.packedGroup 6 0x386c48394a52cfa5b8c62b88d120721c3c3c88ff31dca23fc97789031202483c943971915da580490d996516f622dcb1e919929022ce491098272f2260e48bc8c0328863f4c44796af111a19ec7df86310c4e4e0466d834131ee322c6658b01213244ec6068f69310a05a48bb92d0b10b241c45b963d111e234481c870f0f223fcc77298852dc6315cb578d2721b6306c4278c2321465dfc62e90ad0a863ebcaf6517992020d0413a8039082a08ec8bc829f2ebe4a2a9c0d4a51c36241cb3e88d120721c3c3c88ff31dca23fc97789032dc6240490792872e3263dc9c0986f26522404481816908123b541ad938d319e01cca0c831f064636ecab4905721dd61beb11986eae335b8c48088d10cfa6354b8c9458a41f386c48388d12332448c479567da7024bbc4818dcb11fd46669c096f711fd4e0670d890711a2529447c88bb27021a3c2a691bd233258f43c890391fe659f4313870f1dca483a8ccd4a51c3623e49c089071176153434791bd2332241c45d88d119fa6214a0f9523276e189ca735199a94a386c47c951118ae2dec90d9381120e65e4a3899652b2a5e4492d88bb0d1e2ce45a191992a763f4c468934725de240c48288ff1f663374983959912020d046938c8b1996306c8af985b18ba5dfc6118c0d2c22300a9c0d4a51c3623e4a8889010682315c48388bb218a2d3c4688d2719164bbc53d93cd014a4e04b1e879120723fcc447870f310a3b9447f804f2f4a6384b04988732aa66bc47e8c0331aa649c96a882711e62bb458095fd28aa5ef460d953710aa4dfc7dd975916b24404a218fd314d64964b308f69181a23e466594a5243e4874c2899a32e625b7c7225381a5de240c4828fb3014a4f3453d94a51c3623e4a8889010682315c48388d11a4e322c66593812e92582467e88ff2142300c915804f014a23449778903294a19f42e493611f2250c496398cb2e5d48ae5768b3911f243145a79913241a48947999965304e48ac5a1910128863f4c5bd99632332587c60695a2ae5f0bccb974e1ba5de240c70d90652fda12f447f8e4f23c2386c832931b2fda12f447f8b7b2cc6336ca5296e31a525bac977890331ba55249ed88f315da66445a8937f2fb63e14b4c9329289e64246018c55245a5e4459c944316863f4c5ac8e4729fe391c977890323c2386c832931b2fda12f425d88ff2a9223ccb4c8c55294a5bacc6e93db33222dec576944f245a3e1460199092f22510c7e98ee52652306cafd97db26fe33f4b318cdb2dc634a46458ccb298a0a041949359253a4e7497c97e3264e4fb4bbf8c23181a416ca689098a9ff53fc6bf80a9039647ac98a80bd22d153fe6018c1b2bf62d445bd84bb19fa12dc25984bd294a430c6458ccb120653fc75992b5049e605cc45949b2c72577c6068f69247240fcb058b0121325d44b0f919518ba4fb463993872e223f72a4dcccb12064be4bf1932727da5dfc6118c0d2bbe5854b5d949b05a24002727c8fd1f0a23cc2e496f49c8f529470d91e12dd64c6cbf698dd27b62d4425e84bb2a926644b71906525de240c47f88f326522ce45a18b592d3231545bd8aed289e48b47c28c0332125e44a218fd31dca306cbed84b70966598c66d8d292d5e332c7238ec51c9e1d342a194352bbe30347b48c2326f614e4762849519fa322ca62828126b23c0494e8087107a20dc96f86612bda637c2bb93a72d363b449f6983f2efd4dee02782132c124dec99980c1017e02f48f694ff1d66093cc0b92892ad654dc75b8f3702665ea2a68cb0110ae5344b7753db9dca12f434793db24464d6c7f895930c464e82bf6d31b23c25294b71906525de240c79588feacc74bbc4818e1b20ca4c6cb3184bd097623fcbf688f31f0a23f4b05986eafdb12f42e496f4acc74784a52931b2dc6419497789031e5623fa98dd2ef120641946e588feb3232bb4b005065814a52948f08e1b20ca23fc47c854d0d1e4adccc888c32cfa5bac70688fd31ba4c6cafa8ee52ada598c9fc97ed1eca606c8a586b12ff218943139052a90b233488ec67f107a4472832ce1b11f21a3ca5291e12dd6419405488ff290a3a0c9728e912f014196482848f20ca300c47e92ef12063ecc1ae8cdd228e468ca528e1b11f21a3c8f08c8b199649d425e84bb096e635c9368cfd16f6486c966996524b634a4aca97912886536c60695d721e223fc2199329290a572c77895751db6530c9548655264a43bc62a932727da5dfc60d8c22a1df0d049d890eea4eb2414247906511fa4bbc481835d228e468ca528e1b11f2153434788ff08660954778981b229655d493a8edb1f724aa439e90670caa196c7b38ec32e5e43ec85c52cdadd623449669502a17342e4ab49313040e61d2832d2ef120624141ae848f20ca422447f5147a94a386c47c854d0d1e4784977890311e619f42e498d7014a451c84688fd107e3b64482835d236e23fcc0d84332eea40dcb6e914b1f7240bc981873d1ecd46de47988f90b1619548db8e7d1f9d3b6647e883f0b9219f447c854d0d1e5bacb57967d256e6374907931b2bea233476c508d91f223cc0528e1b31ae423447f51478b9219f446894e72a05386e70d88fd1eba23fa70dce1b2dee23fabd4d7a925a6451cb19974c9c37386c66d8b4f14f6644c90688f9218a48948ab8c032afa2bb479999652b2a48accc688ff16f6) (ReplayFast.packedGroup 6 0x482eb9f9997337a482a873cc551ed25b8c7e990e6adc731547b4938518aa240472e92252dc6406a894d5171cba48949be96b318da4d54a0d928aa06723cc2848605206644a2a8ad05f2a29466689f973f2331422ea668df6a43324147d98cdd1ed24fbc81f94af2a2e3ec4b9f849b299a4e7a8cccdfb233144a689488f2a60b23fc47c99bb33724c94acc931126094f9ec968aff11ea51349f358fb969e23e460188fd25165cfcc7d941aa63b2bfc47a9063217d37fe6ff931cae4f29ecb328aff11ea462c9f3cecf27ce5c9a831d3cd2d6142be4828427215d44a62849128af476614bd1980ea16f52ccaa18f20adcb4dbcb7296a8ae5731a47ef972aa71f5cfcbd1928aa9e7599457f88f511e62bac8718fbb2e4d489ea8b95199f62546491354e3a9c653cc9c7939eb2a757d4b10504791ea31e463d904732a642dc3b6876710a6418a91dd23b249248648458facb10b62149ba526bac3e4a2a845d693211633c49359885b10a332a70dd3291c3561be7768e1aa0e34da470d53299e064da2a2ed99326d146fe8df97289e5323d442b8f28acfb545cbe6967ca9eb545ca7a5313a0564c4c081945ca4872ce492152479cba4662a7acee129e949865b39260a0a331b4a8b94ef20a1466681f9517295d5356a6a919919b6491c7d99328a9eb53d48388902a9ab5f34924924d1f5a5a4c91b94d524255df6bbe8906a5175a04ccb5071999642b2b23d6472b7a5a22a57d627295e4ca2cdbd3851cba545c7d7962729de491c63694a52e7e3d0ccdb8deb20e248da856d199248e52948568facaebf64543b496a89f5f240c6658faea653493491b9328abdb4a34b664fafa332491ca528f43215b37ac91b92131f66336c9ba57a3b37a66e4bd15051ac4e4dd4678924924264142b3ecee12cf95aaecc2973f2d5637ec873513f9fbe591ab9ed07f2e794146ba392151f593e269888eb90b321942b55cfdf27dd40e659c9826acfb4924b3e50e7a07e545c87354f5af9a4924a528fad1bd648dca7a9212a1cf589ca5790e7246e40e2aafc8572abe2412781d21b1e0664b2cc9d6653226664a90cccf72431484e67b9212a11733dc84550e799ea439a91bccf5242548ee6688ce0abaf303caeb574799fa5d1aa52ccfd2949493667e924ca42b33f490a5689ad1248ea7e9cfd324753ba67749236af5f5a2491b52399dd248e2b23d68924713d167a29646aeb35d64b23580fb01e5ebab96d80f18bd4a1e943972ca4c3498447f5973b2e65aaaa7ed4fd120558863bd9620ab0f561c47c5771aee25ac290fd21f11f5639671f98e4b2e741fccb957ddafba3dca6fccdf91f1150065898b152802414289ed13d227d4a1e94390ba9ec3126c713548d96a223e4b5d8eb7291a587aac0d581289a3d82b99d73328355df6385977ca0ff41fcc964dbf84aa36fabbfc903082a4052ccdd99b2015428e5bd941aa2ef6254ae59210acff31a47ef8e5ca9eb53d4b3f513b9992589ab10c8392c413b46b6f94f31da23efa943d2872dbd4e0612a9894ad5f486cb0099651e8a591cbc88f69264e666ca254ecf9e8a2d629dec68d25fd469648288f510ae4692730ce61277942feb0f90bf20155aaeb5590e3217e2bb47674ff9b3763fe2943d9bd2e653d865ac97c0b10b53d466457bd8ef665d27a9c5dd0db220a2c5bd267316d37ee7ef8fb0a2bb1cd48295189920610448c4915d1bf60f9475b517991f23ad42cf92a8a41b31b4cdb973ea487490c906522fa45e4b1c4b7989786ba625aaafd5372abe54c2ab2c3612ac965de7f890dcb3231c14af155439dea409a794cf292a853dbe57f8f6f11e93c468018f769b4f23d480d8da71e21666ecde99b92e65482e9aa920aa6cb4d94ccd4f6f91e62bac8718f6ea9eb3ecca7a592da43664b2969c90711764b4aa1cd36928715a869ac8332a5a71c14883510fa9ba471a7cfc90711763e7c8875329ad263eb2a64d2ef11f559f667e967c9d9f5034aef57adaf5a3b3c85b4f039e065802909ccfd2425561e5a899092b0e6472b3fccc926e953f647994fd2cfe5322b8cd8ab273d483e48388a732a13fce0529496a60b4aa498283d12c81587611d961c9e073c0cca050399bd63eb2b71cc6d33765cfa83fcf331e0641fab3ed4a519ea3d0c9098deaa48f4924a578fb319b546666679198a4d749ac67954afa95e491a8ccd4af19cd489e6398c84a47731c491d522598e23212793cf272449483690692269c373c9c913524d9a4e493290ccd2724315a4e6939692a94b34a492650e79a5248626f5cd292d254fd694a93f506616466c8c8900a42348444824eab9d5637aa95fd2bf12055536349954cab273fc4ac94d919b22439a826c7472099448e89188faa4db49b447d5971b2e22402b6ed6dd120d639671d98e4a38336348e04e519ca223da9f1d3e3120940b681688f8a81b3d14a0652a584e64a92b53ce3f2d4d457e8af88fe9e8b58047a252ef99164bbc6658903294a386c48388d1233259f4b7188b70f2240e47f9890118ae58f43878ee50682483cc5699b711fe306c960971911e62bb499481af006660e4969816902ca5a845bd99912c4619ec313863132ee45e47a98b012f7a2ce484c8c03050252e4bc88b432d56336c6068f693109483ea528e1b120e2344b3e90390e1e1e447f98ee5116e58f48cc94810c5e483c7b096eea41f))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3447f88b9120a0954bd093bb1176556479153bba23253049dd53bfa80a24026efc8d111f5646e45c8905318223d4a9093e5323654dc6ef93bf21b6174c47d53bfa0a223c2c8dcf8d117223fc45d890504aa5564c8d9158af4354dc45d88b9120a630447a95211f1a23c405288ff27ca0954bd09559220a4eecae293bf21b6564447e90a920754efe2eb85cf285a4efa6efc8d111f554867c69559117622e448288ff04aa5d8c213828520625484c8d91589f1b556445d88b9120a23fc12a97631f1a109cad48285206254827c6cf8d11a223ea7c6d5591172241445d88ff04aa5d8c7c6956b91fe241447a8433027a55acad3915b1b9e377a7c6c8f1014a23fcbd08f8d117224141e888f12ab222ec47f82552ec64f94a2693772abe0d8496493592786436cc144f8d92063e34c4c997f120249f447b4f8d91e2383447e4e1b98ae4e329e1c5c10bb24f0c479544daab222ec45c890511fe0954bb193e502724d64c14944d25920ecc818544d920a0f4480690db0ba623eac14d05111e14f9645c8905117623fc12a8c1b2f4231a44788cdd2ab24b1c43893e50f0a1e7c3ce890319963ecc47d8b7b191660a447a8aff2876621434685d314f653ec53593cd33265134a2e8e1b2ec63e3476398ab1de60f44bac8b4f26ee5904806979127ce375409c91b9202648a4ca78b6526b2396caef94051202315480d925c9f1b556445c88bb258e21c49f2879f0f3a1e14c148aff11ea29ac70d943b14f6517447893cd289a664c47d85d30d1a6214a7d88ff16f63e3460d97a11eb63c8445c88f11f1a4f943cf879d10e2556445d92c70f0a240cc1488f52876241447f82552ec62bfc5358e1b14f651749e6944d33266214a7d8b7b18365e8478b8145169e60c49f397912452653cb444f1791ea50ec47f890504aa23c4bdc8f1720e6130c9ac8efb066642cc1a38e2d1d153c86a988f210c8a409c7eb4f21969e60c49f397912452653cb44cc8b120a095447895c51c1a4d549cf8c032e525a22c14c8ff120a0954778814330520bd292ed15f24b93bee77d8f211d6d4f9647f92c7117255649f28edb2b523e3443888f1120a1e7c3ce88171046488c7ad90a529f642dc75b804530f5429647f88fb117223c4482988521fa23d4852804f28f243ca7c6c8f120a23e348048aff11ea66f443a8871258e22e448288bb11fe095460d97a111e2556492490af22b26264a9b879f0f3a240cc4d8aed297e459c60188f716724314a38986f1dda2deca1d8a6b304e3cecbc88a7b281a48c4926588591f61a34a105249917224141e7878512053e3645d88b9120a23fcaac8f8d1bfa4f127c6d4c5201223d496388b9120a23fc12a955922323e34a9b90030f0a208448183cf247e404c34688faa0134b1c45c955920121e14481572bae563b84924524d99165a22924d7cd24924934c428f42adc7577cb44cccb120657ec6349385330a5a2481f96e31b75508647d88d1284145de478890504aa432c2138fcb2b4d660e3af87612d5137e6576940caf4323fc47d97a1117622e44788ff710e621dc6fc890504aa55642e49983014a42cc706846111fa20fcbbb9176a9935324a3688f4af4322e448288bb04aa21cc4368877277623c47fb8df910f2556447988f720a2532447d88f50ba61a34bd0959b2f66436c8868f4d10a23e9c8fe953711e223eca6488f50d1a4144482825505ea022c1ae91a32aea557cae5921107963b6c0f38ec31f9e4c443129585303612dcae451fd9206485cc2a905f23fa501419986d91d6a399486a4df9917622e448295591e454bbe97788faa50f5b7ccdc92869f030294af28903202a11dcadb5809b01203fc07e89031f024d34ad88df8a68323ec2e98ee72b363e64a4755b7b1a256dac4bd2c7312d5d2eb32926d14f5665ec559846adcf5d0cb7354599836457ab73d9852dce603aa03cee9280e5ebab7ecaff2dfa23d2bcbc8fb25de23d493c979728b1666eb9f999b332d5b8ea8b967facfe5b8a823c8f5208e5d2c42f9340ae672d3c47c973f332e66f4cdc9732a4bb49749234fb1a7de3ec481f9517248a589ca5292371f59548e5bd8a6b2d5d3eb66f58f439e8661847d657c59f7665cc9c297c4a83f0ab47eb54599dea567a909c8fb25de2bfc8c593cd14f623d45bd8b3932e55f16b9f938f337a66e4be256e3a70a31a4b71505191fe23f413a9628ad4723ec97788f50b7e19f493c96a330c20cb293ec907120620e4c4c87850d6e1b6436b977d24f949aeba8926aa0d7537483553bfa80a240272ed74322e74a2cb73973ea2eb240c8ba917305ca0b8ca619164a64f49749938e5c9e2323d442b8ebb1e224efa7eccfd9120148968679574a1df43bc73056e5a58e1e14b6653afa02620249d7553f920254fcb72575792025d5c80d8c69244a4142b63d6c711f166de665953b24ba66dac42d693246e621490950ef920214e43a69052aa7f1dbcc8a527da4fa54fc75a4e49a6ae5b92894d3cd14f62bfcb9395df1ed23f4c81f91291b7555a692e8f691cbb40fc72e9568adc75b8c7249224a0af40fcab4d5171b77241466e8fb3295d4e3699391989dab1cec63456fd91e62bacb7e540da81a577a906d4c5215542f65a888f915fe23cc57594f31f7642f2a06d3cd281966de81f99b6a44b31a462a89011cba4894906974ab36f332c481915f336d) (q (ReplayFast.packedGroup 6 0x2d3cab5988529921a3486294712e823c9c97f992114d623cc576936930623cbc79d890319965e4453d8fb3288657ec9e696af1d9e577c9c2964731f640fca8c9757248a545ccdd936f2c4e506c91b96df242a499c7a195512e8d626671b991511fa23ec97788f5324a241490688ff11a2626419994c51b724c4ca2d879d11f638dc97788f50ba6234447c868d221a54cc9068333242e240c47894c911e6468cc42956b322a23f4c4b94c52f766494482953712b210c4157945b0f3e42d491f90f928d63e6c07a5313b22a36e447c8e3711f6234447894c931324bbc47a85d30d1a44347a688f311fa649447f920d0666485c48195752a6638dc47d88d125de23d4c8a88fd0ba6483419992171206625c14382812f764c4cc9289052b3623c41e883cf1eb64684a358f83205656dcc4e93e912023acc07a995f112a400c156942f23925e14a5d8deca16b4bbcaa98e69216936e671b88fb11a24bbc47a991511fa23fc2e9920d31320ccc90b8903312e0a1c14097bb324a24144788ff3253a36e471b88fb11a24bbc47a991511fa23fc2e9920d31320ccc90b8903312e5eecc9294cd120a23c433e88f323465a7c218841f055e3ed47eb958929863d6cc049376ad3f23fca668ff305023d04b4f908b1eb60ab403e80f49b73443477a868d1b72422c815963b294e020c9ac5899a41a5eecc4c88ff1d8238dc47d92ef11ea645447e992504aa2412760ce3711f6234497788f5322a23f42e9905f1206625c76090b11e5e436ca9b94810d266494482920d11e24724b4f8edb11f23dfcbaf808b2865626647d8e3711a24bbc47a85d321623cbca408693322a23f4c9289052876626490694c506656266c4c89032d96124471b88fb11a24bbc47a943b1d7e645447e9925120a483447f96a11c6e23ec46892ef11ea645447e989728763afc2e988f121623cbc86d885110b654dca4086931e9a157c92b9925120a4834acd88ff1b6a241447d88ff28d6365c6d18255226936d68458db505020944a5c909ead430954af896a0af771164198569f920a23fc47d91c9028a36d4845946b1b2e368c89a56cba5de23d447c956b2d96167cb4f4db591f654cc6da97bb253a54cc47d8db52f764e74759509fa392240476d995f213e4d04af5876f232164564788343241a23fc13a8332a6271154198520d814a23c2ba0c8fb11a255acba0559191e254dca2d959121b64832c90c89111a21e14ba04e3791e212ec9d288fea7234e4457f8b7b213246faa43c0fb290d3ffe0b68ffe9c7338e471b9920ab6756cc8155805b00a4c4abafd56b320d626e53d93cd20fd5e6ebcd86d93135660ecc1975f0eca6452bafd9832ebd3a8e7518e9b221142ae48284331e814ece9d9883f215623f2c55cf83213542ae13a90aaa227241cab59112a4e723ec47888f71fbf3f7c9638b7b191649cc47a868d15fe62acab588d10ba658bc3c887850f3a1e7ca1d946d2e960294886921f1e9a29ac4828903199629ec8c5985311e62bb49b497ff2efe0f449e697591806512cbc8944318364e1477392c70f0a1e44482977f18062344bff927311ea174c82890152b12306c9c296c512060f446c28d892e12332c66e80a50f3e1e74645868d2ad638ec36c8e571caa6084a9b885110b6471c482890307a25dfc828927311ea1a34ab5981b08ee62e422c916526ee4b8c76d910f2235471e7c78ec71db604fc8e3967b0cb256649d790691c353b9e7738ebd1cda39a47fc981b3266118c22c8dc722053fe6b628d851b125c2466e89051d8e441ca92862718ae533c9c695e11ff248626e3cdc726ed3f7e93988f51fbe41bc828927311ea3fdcc9288d10ba62414c4b90db07a254dc8f94fdf92061a3446885d332966574a02506f91a241445bd8c8b24e62bfc47a98ab1b123614ab5946d208a41bc8898aed2e96315c4818ccb111e22349b497091fbe38ec71f9257014a174453d958d243e29ac9e698872f4a5d64c29944b324a5e6460197912a76337460d885b2d8a3da49c28fbf23313f7e93988f528da5d2c57f98ab0ba63e7e9b4956b20de332c481904518ae51b4576911320a22dec645868d32ba4434317909916725b2cbac91bf24423e7cbc8953b18d23f7c8658fc7324a55a2977d2ef11e149ce47892ef11ed367e6cf8da324e555a66019568aad723c4052956b1f1a61841954f8d9172241445d956b1f1a556447f825505ea039c786953730f6630447a93e52c52436c2e988faac5355ac478962911f955aeaac88bb11724f9448288ff04aa5d8cab588ff04ea23f4142890504aa5d8c9ac8287298a3bc4818994b327a4104481883f259223cc097978b28b623eabc5c90511fe0954478915923925e2c6e3980aaad723fc9ac8287120a0954ab581392062652c48183d125924dda7c6d559117622e47c693bf1de223fc9df827511fa556445d88b9120a0954bb19359050e5314a908f8d11e24f94818994b327a4104481883f259223cc09788fb28b645648e48dc72f16602a778c8ff120a0954bb1935911ea10cc027814322b65e2c7788dcf22d55e2e47f97252f16011489a503191a223ea9dfd5211f1a22e447880a511fe4f944828255318223d49df804b20624f0ca598f8b2a6e3d3c47e90db11a223ea9dfc8f1014a4efc45c89052ab222ec47f82552ec6646c96489031122377cbd098951122) (ReplayFast.packedGroup 6 0x4bbc47a91c128da29ac862988514f637e4a9d8deb11f66494482917f12063ecc6659653337a5adc66e8c57120223fc60d97a51e92322c71c588591ee23ec97788f5238245fc48198852ad6594c6c68d87120223c41a08f2f2b164b42c69d2ef2cca5d2ca348a7aa38323e447b96531b1636346c396b7120223c41a08deb11f64bbc47a9925120a174c47f91c131a6240c19898f7258e65e471b8f4131025bbc715841f08f611f49a698352c1163deb29890111ee23ec8e098d3120636346c388f1068263dc968565391ee23ec97788f50ba62bfc47889012ca6495cc1c90b128d249b479788ff332e45fc7cf890326aa01cc9c19418b32f594cccb8deb11ee23ec97788f50ba642c479790db2a6e23fca4088f130725adc4808341324a2414a358d9f1b2e095489a599791ee51a447d926d16f63bb459c8deb25de23d4b0d8c1b304e5e4457f8aed2132322cb5b890111e20d04c928c5711f22d44b5d930d2bbe457c7a48e5d2c3e665cba84e5d99ba23ec62b89011cba5d0c6fd913f20ae545cc69972aaca723dcb5b890111e20d0497788f511f6174cb2980fb28d6443477a868d1dba23e2b29d65311e22404b5b8341308e49cc47f565391f22d4447b96bb11ee2dec7768b3925de29ecb3298272f22488498695df2a7637ac47d88f50ba623c4480997f2ca64f34c928c5714d65ac4b0f95d728b23ca447b8b7b16724bbc47893cd14f65ac4b0f9665261a577c60d97429e53322c82bcccb1206315c480917320ad5ade05288f0a70723c41a088ff014a45c49c192732d6d38e66019385271938c647894c52809624ec4988faa88f511ca52578791ea174cbc3588996f6577ab2cd5892cb23c04482824b3111415e89f8dfb20ad4c76977931d11e1392672489009c6738cc7188e389ceb37ac73a88f0a90b1dc4a424e3f9c7e38ec794581f9bd6607c478574ba5de5d2ac29d85311e144a689488f0a2eb45d4478538da71a6454b554f819f0223c2982d3051bd565cecb988f6ab23109cac85919b23237aab51d6a311e142b685694d4a9fb53f46f552bfa57e37aab27d64f1bd54d462489351120d3f9e7f388f8a80f501c47f589786c6625acdad9b51bd5364696e99151b21635ec6b9468ab7756ecc804fff85163ffa939d273120d392e6f58e4b120d40ce8198deaa17b4bbc85e573dae7a4f9ab1ad9152c6965c6cb88deaa1cb53ec87256c9ad9237aa8bfd56b22fd5a9624699152d495376a6e8deaadb35b646f54f4d9e9a241a8b9d17311fd5b9eb7388fe9cbb397447f54c9a99223c2785cf0b1bd56396c728deaa347468c47852dda5ba23c28eec8f123ba241ab2fd65f2391586ec1392212c355296b139245a48a529491b96931e8561be59c88f725de2bfcc374eed967223dc9778aff1dd937ae82888f0ad275a4cc8a8deaadef5bdc483579baf36241ac42d885120d3f7e7ef89069f3f3e7c483556baad6241a7d8d9151f615086a108906b36f6454cdb50e7b22a439aaf6d9152bd959f6c8a967ca9eb6454a7a54a5b22a5292856d91521593ebec8a8faeb24b64944835991b322241ab6ed9152db96356c6a8906b2c365844834d99b22a36629eed91527b93daec8a8f6ab21f643c483547fa8fe241a704ce09120d62eec8a98bab04b609448358b1b162241a74ed9151d394cd699a8906ad9b6454b664f2bb22a3caa812d025120d40f6c8a903cad735ae44835653aca6241ab12d9152c493cbe7978906a85b50b44835331a662241a6e2d9151b894a7ec8a929ea3eb47d448351d7b22a475a8e5d915239552ee45289069c6f1e74483548f8e16241acafc8b3120d5d064588906a23b1c2448352818f0a241ac4cc893120d3e1ec8a8f86b2f31e7c48355ab920e1c2c74956f791e25bdc82898d52b555bdeb7b997911ed5bde2e488d10f2223c4b7b90db20a15bdec8a968b11f223c442b88ff2dee23d2c8ad91511ed4836b0f9286b22b6454977920d11f6234447898990682240444a88f50ba642c479788ff2b3623f4940911d2e82657ca478e37322a23f447d88d10ba63cbc86d88511202657cc9289050ad615ccaf194bb1f323fa48c786dd0dbe4102906ce37322a23f447d92ef11ea64944829741092223c4c4c928111a20d04480911d112a657c19d8347241a174cacd88ff1fe6578c9718e3711e2626447f991511fa23ec97788f5324a2414ba08ff309220d1c90692c70f0a240ca6699931dea567c8458eb70862107c71380890626531acc9ce37322a23f447d92ef11ea6494482878512063ecc5358ccb11e262641a0890111fe5d04af190c332be2254b6c8c0316f62bfc53d999320e23ceca2e93cd092231549408cdd0ba6306c4688c8b24f244344798aed1e8a5e44a2195fb2d5e4fbc81f924516725f14a8c95172c4e48dc90a8f432e8e33c49ba94ef24ce389c04493792a0a3f64aab8b512d52189493052e3a1b654dca5d90cd1fd2240c9719897299a3d048458f5b2f2e567cb3c8fd711e6085c9d195b32a2645641569612aa0b38dc3c28903258e645447e88fb25de23d4c9289052bc623c47f9834112022254caf833b068e4a0490688d101124de4cb895571fd254147c192e31d7647b49d68eb3294e49c42189804ae8338dc47898990682240444a8c55322a23f494088fb25de23d4c928cdd120a2bfc60d88ff180623445bd8c8b11f2))) (q (ReplayFast.packedGroup 6 0x23f4a428f0111fe169442b88f130c2233cbf28f2b207a5dd49b29077091e3a5ca6e8ff110164c22cbbd9771cae58ba721d8ef11fa3c0442b877b1c8539a647890b330c2588c47d4e43ad7e23ec2e9905ca1bb174c34691b8b1df23fc7ae88f09e0323fc42b88f111f6174c7ae80a511fa3c043bd98ef21ba61841954f0191fe23c460d8f0118d223ec2e9868d1eba300c05293cd16f6322c89389031c86022c2a38e692866521c53d976527f243fc66d88cd24823cac62a8b4f14d623dc59c8eed30de41fc97790c50cf6565479d930d2686411c7fe95df336d390e48188f711fe23c442b85a51e0223ec2e9868d1eba23f481380a51c86390489392ef26863fec7db8f2b30c24fe4b778e6d1fe6423c7324ffb91f61a342e992ef26863fec893853711fe23c42d28f5d11fa521405299071f9e22fca6e93110d62384447d868d0ba64bbc9a1978711fe23c47ae80a51c763af489394c526b23c7447d8e431c8223c4911855f28fe61849fa991f11e640f46e295e7231a54cc6e696669e3b3c74917851b2c0a4244892933d1e3538461958e1130d64fe49cc95551cda189c8104f0191fe215c89387071e0223ecc77912711e2582447b8537303d3c0678089030a96449c38388c311fe169442b88f1243e23f405288fb0ba61a349a99027268646e43288e871eca3994c308f2a9ccb23ec2e98e431c825d94c4b943b1cca53dc9cb981d23ad487e47f8f5d11e13c0697788f6a45f23c405288fb25de5e1c80188570ba61a342d291b92686449c6f5948511fe618491793f927323c0490f99771cda399441b8e691ff64cbca7b96251fe63e1c817942f209a423c7db532f9bd64cbc95b876f2622189c358875f0e6540d647d85d3209615842af8deb224e240c82f889f206a3f0cb774fd39fa656f49f7505ba0b623d2c2ad85511f15ebea2196c5270a603cbd7955a9d47553ca8c94f4a0b74bbc47b595fae7e3ec2883c7150e46441a808c7190e4a441ab16d62d20214b4e48097eb16f6543cca8920f25a65b64caf935720b5465e4818ccb1f663ec2c32d2ef15fe4a6aa52cfb3294951fe97788f511f61a4cab692e69c972404bf588fb11e619f497788f50b7e37ac4818e4b31ca1adca3f88470b1e619429b91970c7a3a8c73b9110aa7f4bbc57f946d15da4262ac0cb7b25de2bfcac088f4a6af4bbc47a93572a7d4ef647d92ef11ea23e4ab593bca31723ec9778aff11ea23c484c918b15da16fcb77553f92024bbc47a8deb2a7e1dc47245127a24e23faa36d2ef28da23d2aadd03f2ab5449e893988512064704575944f11e623c462b8901191623dc59c8eed25de37ac47a8aff1c0e20fc5bd90e30b8251b4ac3961b183623e45a897912f7a51a49c88e09213229ec8af8f4914d65d449e6925f1cb95ef697788f50b8237ac41f88f12f7a4bbc47a946d11f24ec4c5d8d7725395ef6482997f1e01449e478890130c20294c0d5885b10a2404478834130c257dac42d88511f6470448088f711e6172441d88f1224e19f488685ef32fe20aac42c8f525de23dac2ac68d22f147068e088f525de23da8e0c8f1014a470448088f106820cc28e0c8f72382240447d985511f21a345a798851bd620e4c3097bd19ba306c47f85d320be56346648b7b11e2315c97790c52d7e5324a6c8aff191629acbc096ef15da5d2ca99932914f6614cc1893cd31a25794bd2979127ce5e3c601994f2bf6577c7b49385288e4e34b8c941ab0ab23c405291c1310a240447d8deb10726184bde8905092223fc2e9905f096e12cc4789855258e1e24b77997f30d6665441594a7028a54dc87c941f23916156c4289011bd661847189854ab1b470448088f12b1a65d47a58d79332a23fa7a5d1c11e96241448088ff2762470ccba558da38224047a593dd1209470e94e98bab2eb47045bd8eed167223c4c428f4b32ea23dc47a8a6b325a609cbc88deb120223ecc30961b183623fc2e9905f19162bfc66e8c5711f22d3c862868d2d7e53248e1930d2f022bb453d958d2bbe4f34c6897a52ee23d248af8c032c3e4e149059287227e37ecc5b94f4b2eb4bbc47b4f4bb10a37ac47d877b107223c47a588f50ba665d4bef98612ee93d2e97788f6b10b47045bd890111f623c41a08deb18ae240c665988530c223dc97788f515fe322c2e9922f1e9623e45a790c52c5e5324346947129b202945768a6b26d260c4a99944f2f22496c9e6997f31a25794b84961d1206470448088fb310a618447b92ef11ea174c7a588f929b254cc47880a52bca63446f5997f245e3e04815958910563c0447f95372ae958764828cdb2c46215c3c987951e021694b7795892aa629ecb93961d2d8e577c60197832a765b147b490a3288f315c480928b2d0237ec89f9517288d3d2e8e08901120637acc4288fb11ee4bbc47a922f11fe3d2c60185d319162bfc25b986108ee468c6658b7b11e20d0462b93cd32fe0294c3199331d7e07240978f871d3a12144828cdb2c46215c3c9930f2df25bbc576974b047229ec7f9944f32ca41c453598d124263cec7a29188ac3b240448184772c3946268c4970926aa2ce4bc8953b1ed24d34903917125160b5c63c8fb0a9b34bbca6c88f4aab7556c9224d779af235dc478993311fd621648088f10682029419851c1a382640447d51c191ee2dec7768b3931a6609cbc8922111e2) (q (ReplayFast.packedGroup 6 0x3b6c47f82af206d444e89399012502547488951059e02241489388f9220a23c485e8a7b322623c405280f900fe53e4b328f01120a2dec9168aff28725e4407988f9042e59e424d8b5119ba4df46c58d891b06300ca2191f3041223dc59c88ff2c726344986950904aa450c6458c552bbe0c3c18b8db7284665247b48a6b219e41648f6948d1cb24a2c1e58cc91f6147ce47880a500fe03e407988f9042e59e47808905093653e447a85d3224e1adc41c88f711fe227cc6895e32a12450c9bc830f062e36dccb89171213647b41a395f5251a508c8678e79079647ca882d90125025474882999111fd42f67ae88fea94b240c66594a4ada7449ca87990125de5b4cb7588f524ae6332a8ad2ef2a2a23d273cc9031cf25702c64d2ef11ea174c81a88ff1e020e3c82f937731925bba81ad2ef206a23d2813cc552fbd588ebf288f525de23da780d7e511ea4bbc47b5925aa3a56aa734cf6927dd5316cc29646afbf4e14b9f915f1f615f9647888ff2fca3d7447e57e5afca1dec47d85d32fbe531473457e591fe5f94c9288f911e2240c78098611e553c0647d85d311fe23c49e68f012fca2d445bd8f5d11fa588c3ca879311ee5bbc53d9665204e42f45359580a04f23c4bf288f911fe23ec2e98f5d11fa588c3ca87932dde409c77a98bb11e25f9447c992511fe240c42b88fb0ba602947ae88fd2c461e543c988f72dde3ba494d8cdb332a315481386950d121f54aa187c30fa2578c60d8c03270a449ca4281011e265cfccdd97e31f7e47647268e6f113246aa789c8ff2fca23e4c9288fb191623c40528f5d11fa23dc2e996230f2a1e4cb778b391dda2dec7808a7b2cca586c60d8c0310ae240c774929b19b61f54813999518aa2bfca1c979128b23c4c0258ef501ae40b407e86952bc6449c3449485200646ec8268ccb21864fbc81f9497312e4f345a895192a2e42b4aa78e432c6a3d8425b913d1da2072c94e935914d6573cb589716a27b23c407f80fd1e0223ecb1187d510ae174c8dd88ff014a5f9447c87950f265bbca4b95432056649424895e3312e475c89e907d23ce40bcad88dd532e2648c75b96511e6e59648a858bb811250aa8ecd7e323b23efaccad995039262ea813c8fb11fe64944788f5d11fa588c42b97e511f2174c48180a50f2a1e4c47b96ef1dd24a6c66d87d51836300c9c28b7b1e022bfc53d966528725e44afd8b391dda586ca4b98971916332c9e68b51224e409c80991b91fae396c53580fd2fa65ac493c961f2f4623cc576964723464a1c81f972d2a32545c856954f1c863d8462a84b705b211dcc214ee9a92e33bcb8487c12a8703e4acf95431fad4a6e60d88ff324a23c47ae8c03270a2dec7808aff2fca23ec2e988fd2c461e543c988f72dde29ecb3294392f2257ec59c8eed2c36029447c949725363cec48198971916332c9e68b5110ae449c7748c69092a0224861994d324a23c4bf288f912062d4478088ff183623ec2e98b7b1eba23f457f8c032c461e543c98b392dde3bb453d96652c3650e4bc88e43096612dc0448e332bf6322c9e68d892c2a5b9cb0f8a6b2d615b9e9c28ccb1206449cb739647207e4914b1395172a3245ccb968c5529c65b7aca6d94d2c7242dc2cd9325330a48e4535903f2d624914b0f96272dbe545cb969518b29b3adc9cf994d330a3154caf4ee991e23d7460193852bf60294a4b8c8b1996240c9e68ee914f64df4b1c97af2656587a774cee91d8e439ccca81c92c493ba675b939f2d663ba4cc2955a9c873cac47f4f01a5de23dac77d2ef11ed649647d99251bd55f9689397e52d1623eabf2c8f72fca23ec34685d316f663bc60188fd1e02306c47f85a510ae449c47892ef30ca390ca4293431e76322c4818ccb32ee618446797871fe24b9ca7d981b18aa3cac6d397751faa2bb4b03947116723bb4a278fed2c363da49f7903f21ca63746348faf336e3abc66d808b28653abe7578ead1d623aaa872cf012f0e3fc442b98ef11fa23c447f997730c25dd47ea8aed289e5f94a388fed2c0e4b9c87292ef11f6233c34685d32686449ca428da71c86240c79594fb303631546458b7b1806619479d8c1b0b4a3ad4ac98ebf2d8236ac71f981125524dcc39f86290c563d52973d8ef1806306cbf288fb0d1a4b9c576944f28e23fb4afd8b7b30ca3cecca788570b4a4bbc86e85d32af63a34b038f012f0e3fc4cbb88cf30c2390c665890319164d0c89388fd290a23fc47890b31e56369c140985531ba31a4a03903f1f5e315423b963127ba0db48d295592b75615647f997730c223c4859828125de5f9447d88cf0d1a215c2e99343224e63bc47e94851b4e390c4818f2b25ce2bb4a2794711fda581cabd978719162dec60198651e763c0460d8eb52b263afc31193592c6261546d58c551c7d3ebe634938519163da4cdb967f19b6545ca198faf011653bcac1982f18d938fe634943319b666dabc3d97730c25f9447d92ef2f0e400c7218ccb19162decc778c0330ca3cec57f90c50d1a306c89388f11c7e395c53d92e714d64f3405295f9322659944798aed2c0e53dc62a8fed270a54ec7b48b4f2bf6591cb99903f2a32545c7d7954f16724814906597791f64bbcbc385d331de23f47809976afcb63bc47e8f0111ee4bbc47d85d32f0e65dc47b8e43120623ec2e992ef0d1a4d0cbc3912731de) (ReplayFast.packedGroup 6 0x634c7998f01120a23ccc30937d245a0d7441f88f1014a233446785c91d8a449c97788ff11ea606c34690331e16593c358912d091e095403f95f72eea581481782f526be425499e99b50e0653748bc537d9c8623c2916c8f11c8623e2799c8f123ae618447e83432bed475ec6988f323ae51b447b51d7a3ae23c447c80a51916634c5758a7b1e66513c5bd922d32125e445a895c511e64df4762912711fe306cca7984f1eba23d457f94f318065f948718fbb120a3374b949995270a23dc59c8c552c723c2cb7e94591cd25664b0f938f2dbe3a8aae2d8d323ae5714c8088f32dea23c447c959f1dea613c47a927911ed5716c69990111e651b447b56f5814a23c28ebd1d731a623cca3488f6a3af634c47985c923ae6184b7a51d7a3ae23e472188f0a3af475cc6988f311ee5ddca6451d7ac4624148eb95c531a62baca2788f311f25804cb29831169e490cc9f92290d1e322c5bd8fb319ba3b1489388f111ee2ce472892ef11fe58e433e98d7261a566447a8f6f04ea3facaef961f1806606ca9d96c52d02603c62a94c52e7e5464b3e92352a9d57160e481cb26b223fa8ebd623120a322c5bd835d19ba634c575944f11e64df48eb9623120a0d74ae296cca3af23e45a8849111ee2ce477691d725de37ac47f9639323a11dc70382752f223154910930d1806577ca218f691ede587c9459197319261847b555c5b1a623ccc6b88f6b1a723dcc6995c51996240c9be8ec511e24bbc47f963911ea2bfc7808b7b1916241466e91a31b623ecca29942b31a63c0448288ff28a60954ae2890306ba3ecc24792ef11ea174c5bd8aff2c726194665937d1d8a36246c188f10d2664b499490392f2248a460d994f3112634c6f58f01120a4bbc57f88f50ba64ca4ae28903325a40e4c328b7b2f2248a476288ff28a649acca78c1b0a9a1a4c7d991a319ba322c893948519964df447880811c8657fca7c8b3930c212dcbc08c55061e0c5ca9f94011c1a46fc60197df337666e47c488c1115e3b2ac44cb4f1d3e5664c448c5527ba0d04abf98612f0260e49f45889a5de64b47808cdd120a322c47f88f131126184bbb92832d9a0a041438c03328a5f7ac44d2ef11ea174cc9686931e02337464588ff11e265747068b3918064c34c44542b94f650ac85e91d332265994a2e8b4f1d3e496c6018c5520725664bc8944318365f7caef8b3926196226c4497dea4d7634c780890525de2bfc47a85d326525714481992d207261945bd979124521a4c8d18cdd191658e447f937d11e223e45a880811c8657fca7c8b3930c212dcbc08c55061e0c5c986912328023834aef8aed180654ec7b4909924d6465aa15c9051b0601fc07c8e3328560294a7c8217061e0c5cad99224b1a723dcc6991272fd637ac88288ff2c462414c8095c5120623c4bda96b711f20204aff93692a1e5b4cca897532a5238cc39d80f903b2085ca1793771f06378c8b8536991fe634cb118f231209634e97788f50ba62bfcc8098d326d22decb1c91dd224e5fac60d88ff2c462414ae294e51d8a23c4aac849b26da4c64ca888f9169e4ef4c18911d32f2322c91180a52a7e5664bc88e0d14d629ecb9e923118065b8a9b6c48f26da241a882cc1b11fe588c48299012b8a332c4818ec5224e23c488295590936411447c8b4f1c6e65e464588f725de634c8ee95112c725adca3693bd11ea2bfc5bd943b26d260c46348aed2b325e4453598d11c1a48c462a8c032251441647f91052f6a23da882c8ff220a322ccbc8e3711e257144818c1b2c462414c808ccb29ca4df489388f916a202046e588f72bfe23d457f98d323ba5adc5bd943b18aa174ca1c8a6b2a9a5e4453d958124f24434ca780f922be2bb4a99976b27de300c81f93851b76666c91357b5ac46241489395111e454416b1189053202449c47b97eb31663c8aae2d5c51bd55dde4789861216557167808905224e5714bbb88feab8b6404940951d263223fc12a98b32b895ddebbb8789220a1e1cbda9861287663bc47a57b5a24e3c044829453191609543c487872ada4b1c5bd848f19ba4df476288f12f6a5b948e590b3250623dc59c8eed05020a1c60192ef2dd66324b76929f11ea4b6c77288131ca6141c98088f92b2a1a4c74f901328e2581ca0797912b32306c76d923f2c3640dc1c78d8f19920b848135777a20a3c0448291270d6e20e4478977730c2233c46697b52ec254dc47f945321664a0c140828722964bec8c68ea52bda4a5c9729631275601ec94e94f911ee23e43a7889f20d61a3c2a68fe90e7a46f2af6c9051afa0de4af6514b91e242cc1438905224e55548a593f701524b74af6d5ed1b9240dabbbc8391ea64414780890531de23d42e9905f2eee23fca2988f70ba6449c81a96ed06ba3d44ae04db19b6236f4a7cc48f04aa0c02882d127220a227c47b5105a20a444c7808905091e23c4052807f01f203cc77a94f911ea03d48938d891b0643343c4967911fe09548a194331ee61d3c6db88f70ba620e489394d932e254ccafa909aa19b3c0448291052226123c47880a501f201fca7c88f50ba6449c35b88391b12360c47f8f5d04aa450ca198f730e9e4334c3093f52f6a3fa482995270e0662aca9988f72d7e4f1cabd50cd8ba623fc4788839224e3d4cca59609219a1c1ca8a88f6acf34b1c47a85d320066184409832b2026)))) (q (q (ReplayFast.packedGroup 6 0x23ec47c92ef11ea1a34ab5986126e25494ca8948f223a4b3c87e956d258e38f47f38e7b240659ecbf78564a58f23c447d92ef11ea23e4ab59525223a1a34a4792cf21fa55b4052960d2aaa38bc96388ff277a37aca168fa31caa591447d968b11f1591648284272c8a3b1429c86572cf6533c76d808b1ce23e3ca4396c930ed59164829645101a434aab6c8f90d1a55acab6856f1fcd4216a368aed2c022dec59c9084a8db23ec47c990128da23da932d90132f24112be6d7cd24ca49a491d51139eba444ab69cf5d2da564967ae9924ab573d74ad551079eba441a808cf5d20215bde7ae96f6b1273d74c4951dd9eba4772c80cf5d320165e67ae9978aa173d74a854e379eba38da9decf5d27794b4e7ae92d29c973d74725579b9eba5e6a7efcf5d1fbd55ae7ae956aa8433d74a1053279eba4c9a91dcf5d24755df67ae977ca95f3d74a5759919eba6642b45cf5d2d15483e7ae920ea22b3d7488a58d59eba6352a34cf5d28d165867ae9960b2a33d74ca8590f9eba643ac3ecf5d30f93c3e7ae8f0ead4f3d74b5358b39eba62cac12cf5d304962c67ae98b0a66b3d7499a55259eba5492b38cf5d2ce13a4e7ae8e929e9b3d747a650259eba4092bfacf5d2fe95ae67ae96b8ac7b3d74b1e55119eba5442797cf5d1e5d50b67ae942ca3eb3d748fa50459eba4112a5dcf5d297563367ae98ccafd73d74bf5548f9eba523aba0cf5d2e81543e7ae950ea23b3d7488e52819eba4a02a8ecf5d2a3962667ae9898ab135624c34912ea2fb45f44785519aa3237ec4804f5d91fe23c47ae88f725de62e4c9696bf12062dec59c9085270a315423b88f116f623dcc5c92ef28ba475c47c992d167242149c28c55068223ec78089052d7e240cb1a848f11ea1a3c1ae905b31a6449cb6e96a5225a3864bc088f322ea38c4019902b319e4034ba653859836300c9c28b7b11ee62e49778aff28ba475c47c93292b2a5e44afd98651e76510c47a88fb0d1e3c0448296bf12060d746658cdd1916449c7b49647207e5294a8b967f2a32601c982545d91f6475c478945d30c257e462a8a7b317223e460d8f01120a5afc481835d199633746018c8b224e2dec47b8b391dda4bbcaca88f52cca5e44346961b210a57ec9c28f692c8e40fca5295172cfe546474f9305a60a5cfaa2ed8b911fe23c405288f923ae23ec78089052d7e240c1ae905b31a6517462a834108ee65fc47b94c929b223cca9995e529226204ac4882b2a6e572aa2ec8f716f6300cc5c8b4f14f6644c9218f3b11e24f3447c8c1b2d7e332c8eb8f0119ba2414645912725de4314a6488f515fe59944798aed28ba40e453597912e4e510cafd95df2a464e14b239733207e5464ad358b9a3ae23ec78089052d7e240c1ae905b11fe634c4788491317223dcc56902b1bee3adc9bb9537083e10c476d96351e5661847b092ef11ea23ec34990b10ae2404a7b0c0891ec238ccbb45123a5de64b4c1358adad7e240c47b88f111fe3fcc7959861315a448c57658ad9836300c5bd91d711f63c0448296bf12063bb447b92ef15fe62b490d994120725e44afd88f111fe62e4c378f3b31a64e7c9188b39199633746459127213246fc9c294c5330a40fca5295172a325cfccca8c54ab4f545ca52558196a256028acd1592b4e37fc88c56bf91fe475c47e8f01120a095489386b7107223c447b889f2d7e57d4c3097772eea390c14082871b22366494693f530364b1c87795f0ad7f23ec8eb88f725de23d42e98aff16f6300cc378f3b1dda2ce460d88fd1e0224142478cdd1916634c89388f111f22d3caca90c50d1a5afcbc894432bf6417c8eb912730c2581447f91d711f65ddc143828111e223f4c309775119e2dec601986f1e7623dc77695952f22510c47c92ef15fe449c44f948518363c04482848f0d6e20e466e8c8b31a6549c97d918d29ba57b4a9b841f086260ccbb08c2f258e5b948e58f03328a5b048eb88f925de23d447888ff2eea20e447d97611e02241424792c723965b94b5f85d3224e1adc6be8ebd015236ac6d493f7335653e41a398e51caa3874bf4934d2c595b06b608dc926ee0e3c96c8cc920365f7c47b889f19de524c3d48faaafbf5f7c62a80a52839417ea64905f29b26574a1d8a6b11e62bb4a998a7b281a418c9e693852f46587cb2392872e5a5464a8b94f51dc2553c62a8e312bca3b7cbc4978f201a4914815913aabeb23ec8eb92ef11ea174c893889f1e02241424788ff0d6e20e4c6988f120be57d4a9892c706ba0de41bb92dd272a652c7a98e851cf24c54a029339252a39d48ae95e2aa634bbc47a85d3120a0954a9b900d2a62569c76d8f2d2b825bbaafac8fb23ae4bbc47a85d3224e227c41c8f01120a23fc47890db10561e24afa95e3011265fc9bc99709e5b3fcc7968f60abdb475c89388f111fa23fcc30977525f6549c47d9777050e0a0497788f52d7e1a342e9889f1e02241424782550d6e20e4af6929725ca58c475e905d10265b341ae8e6132324f7c9e256cda3ae449c44f8905091e23fc12a96cd239645646d5838f257e6464a19505da0ba66ac9638e532cbd416e2e9905aa3af12ec47893a511fd45d647d92ef11ea174ca6c953322e9634e47b98d311e6475c48190bd224e23f435b867d113e5feca7e50bda17a23c28ebc8f123ae6184ae283432bed571647b95c523ae) (q (ReplayFast.packedGroup 5 0x543c0448e3314d6626c53d991332ca2ce4c138b7b2f224774b118e2f1806510c0528285065612e4b06834718d25fac62a92ef15fe45f447a8deb279a3fcccb98f691fa659fca8b8ee131aa5a2ca42963d28922bb45a89741304a52ac98e97ad2d76652494590bb2a9e5f32b3fcc1b2cfd43f6c80946d11ee588c87e88f12c46029486550fd92026644b388f58ac4723c4a368ff3224e588cc698905332243f462a95e126a251b4ba991272c46624c481890533226404a6695592a4a23da9a8c8f72fd64d44bee5753a8da588c48291273126240ccc8975311ed43f6a3691272c46624c4818905332243f4ba988f6a1fb51b489396233126240c48290fd0936533287ec8f128da588c48298d31fe6449ccc8990111ee5494aac97dd11e251b46458a6b313629ecc8990fd2c46634c893989312063fcc75b90ab11ea1a34c84939f1e822bfc47b8b7b2f222414cc899012a4a5564bf591dd1bd62d448be86952a6e416cac88e3704965c246658cdd279a3b2475e97632f36483c96996d92a762bb460d93571e92402cba199849d9323c4a3690fd2c46634c893989312063fcc75b90ab11ea1a543468f412a6e2bfc482905b32025644764939f2056332ccc88a6b1bd65faca9294852ab24ddc0a293591e1623c4a368c8b313629ecc89990916f65e4489397eb23ba37ac5a88e372d664f34ac0953b285e2bb4bcd8c1b2f723d24a629970a85f2dec89397eb1bd65acc482942f1916449c76a9983264e402caeb542fa85e14dcc668ebb1d6608bc9504f0b91e63c2c9d9964f2db25ee2beed46d01125f7287ec8f128da322cb11890531a63fcc8939893120640ac665999120b6640453d991314d6626ccb293cd11ee2ce49778deb23ba5facbfa90fd2a4a448c7ae8f78a2475d4c89188f515fe2dec71b95592ad659048c592792f224ddca66908b16a25cf4bb888f315da051475b939f2a6e5f0485f96b32aa654ecaeb8ebd0a6e5cfcc9988f0ae7f3154a1794c59daa4c9ac49d46d120a6644c4988f6ab2351b4ac88f40b26f51b4482849b04aa64daac4d58911e166168939985298a5cfc81f95192a2e52baa36c8f711e229aca368aed169e513c9218b7b2c026594c189791245223cc47d8c8b11f255ac9778deb11fe431447a868d210a54ecb5b88f111f623e49b8890125de23d4346911311e223fcc3093a4a227432c2e9995cad6f449cb5b911331a6588cc809265284254442e9890319962414a929045285a3cbc7d18c6929b23aec72a8e0d2a66300c8948c551fbe3d1c883901127625794bf3911f276a3e5a894cf5d22514dc647880a526e20d04b06537191e223fc05282850656) (ReplayFast.packedGroup 4 0x241424d82551eb2634c960902b2aca5b4cc9b908b1d6e0d7c6df8287223237f4b0c5565a8da559448252c191e251b496096d32a163d64c8092ef11ea174c48282550936557c977990111ea174c87e99791c6e5bbaaafd0db2a6e557cc4a814526cd5b4ea36950b1eb243f4b6988f6aa1723ec47b88f125de23d4bf2950b120243f434990cb29f65082a85d50b2fd65a8c47991151e995fae97785d311e94456478946d222a5fac87e92ef11ea1a4cbf2828532025ae442b97f528925204cae92572b564474859942d1eee100c1fd8ebf3162400c2b685691e22188c6f390c7266e3aca7a6c8f121fa4bbc47a86931e9a5facbf296a311e610248288285320258f442b97f529026574acd92572b565d04a5d911d216650b47bb8e0d2c1a55547ae9330aaab100c1fd98b120061454aaa90f51fde3ae4b0b86b122495a8eb5196f712015a8e47b88f1068243f497788f50d265f9414296a2a5df4bbc47b50fdb20251b487e890311ee4bbc47a96231c9623c4b1180a52195392e4808e4b2d4e3a4ca479991259e241466d959b2ce13a4ea3688f1120662641428e93120a02249bc91f52c1143f687e890519b66404478962331aa029486558d591e223dc97788f51bd6588c14280a50ba6566c195967131aa23cab38c8f128da322c48088f72ce2))) (q (q (ReplayFast.packedGroup 3 0x20e4ace994b04aa4464c4f990f0936634ca50915b027e53049e2589fa1fa241412a8901313e449a87ec8f111f643f497788f52fca64944808ebf21964e94a7d92e507fe6584952962111f93afe75f8deb2c4323ecc8090fd2a16240c97788f52c421b5ca1d59259bd6542c48188fb3202649497788f532a6495447b551da8da23eca8589032a3a43f497788f5316661f4bbe92572d4e556499a8f0f1db63afc92a93e31b7e24127e5c8f128da24147e58255093656a4b9290aeb1336264c59589fa8da2414c4f849b22ed542e47d946d2a163d6497788f521fa174cc808deb258254dc86d99791c6e5bba960d46d2a16) (ReplayFast.packedGroup 2 0x4bbc47a950b12064a0447d99013296174cbf2890521fa23f41a182c52b125674b2150fdaa16240c47d9281320243f4c4c88f6a1fb51b487e91191f96542c481928125de23d447d85d3320224146f588392b3a126c12a994b06563c8c1ff9158a23351b4a85890325024bbc47a88fb0ba6640487e89051bd6)) (q (ReplayFast.packedGroup 1 0x240c94097e521fa3fcc97788f5209651a4a7d88f321963ffca8e8900afcb4bbc47a97e5120a542c481928121fa23ecc80994b2b1240949c0558991e2) (ReplayFast.packedGroup 0 0x11fe51b4c8088faa8db23dca3688f12a16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004004000000400001000000000000000488400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004004000000400001000000000000000488400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004004000000400001000000000000000488400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 91, 94, 156, 178, 206, 218, 235] 0x80004004000000400001000000000000000488400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
