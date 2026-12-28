import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c69893)) (.fork (leaf 0x10216d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe25bd24e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd65a5348)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2b44888d) (leaf 0x139842))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e899) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d5254)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xcf597242)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1dd)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe75c7250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2d459833) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb2362)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x79072)) (.fork (leaf 0x1822844e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf5de4258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe45c1380)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c456831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10c15f) (leaf 0x12581a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbc5712e0)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x5702e)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf1ddc256)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x10f1ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13225c4a889) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd2d9e33a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc3d802fe)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12e8ac)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xde13c1780f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x120890)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe35bf37c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c63897)) (.fork (leaf 0x102175) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c4568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd85a9248)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb956b236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10d1fb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134838))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf85e925a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436831) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1be35c678c7)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da394718a5)) (.fork (leaf 0x11218f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11d80a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x6a054)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf3de0258)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45288d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd4da2246)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5563234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a8a4)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc59833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2744d88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe0dba24c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11f88e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d452825) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16a25449815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc8589310)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe2dbe37a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124898)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x122894)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe7dc8250)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdd5b3364)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x14e29451883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x10e195) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x121812)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1288a0)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda1ac32863)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xdb5af24a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbd5732e4)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x5b036)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x102169) (leaf 0x12c828)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x123896)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107151) (leaf 0xb4561234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe05b924c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4d82302)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba35469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xca58d240)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd95ab248)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x19e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x108153) (leaf 0xba56d236)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4748d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10f1fb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10d1ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d459893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b1360)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x73066)) (.fork (leaf 0x1422744c821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf4de2258)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6565234)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f478881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12781e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc6d8623e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe2dbe24e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10213d) (leaf 0x1422741081d)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1181ef)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x122814)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1121dd)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8d3)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17e2844f81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe75c738c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdd5b324a)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1171a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3946686d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x128820)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20238440861)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12589a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbcd722e2)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x5a034)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b45588d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x123816)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x11a804)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4581300)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfadee25c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc9d8c240)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe3dc024e)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd8daa248)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101153) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4e01c)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdedb624c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcdd94242)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a233c668cb)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdc5b124a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x72064)) (.fork (leaf 0x1c22844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf45e1258)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5d64234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xecdd2254)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe0dba372)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc658523e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec568ab)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe35bf24e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd7da8248)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8d6a236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe618c29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12681c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x15629451883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf7de825a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x108a0f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x121892)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394668c5)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1458da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdbdb024a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239471865)) (.fork (leaf 0x11018f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbdd742e6)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5d03a)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x10c169) (leaf 0x12c8a8)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4d62234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a824)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe05b9370)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f80e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea354698c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe45c124e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd9dac248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1111e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbbd702de)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x5602c)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf15db256)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3d479873)) (.fork (leaf 0x111197) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd259d338)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb2d5e2ba)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4781f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f2fc)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11620c05803)) (.fork (leaf 0x1c62ac51883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12e82c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xced96242)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4d88f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0x108177) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdcdb224a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbfd782ee)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7506a)) (.fork (leaf 0x14227448821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd5da4346)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2744888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xeddd4254)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021f43683d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12789e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202412d4093812614ac4ea420b8416275a24ac26108fe1d9c3e84493810a14444ec449193a2056c20682ce88330a1c20c41e79096079c428448f93aa261c352448d82b60ea2245c969129d12260cc89d0890b1b0423f448393c22554551895088ff1f6c3ea826088d316544e5446586da118e229842c88af115c4c689d488ab216c22a4461866a0c7c22fc2c3058a096222ec3d11066115642f8260885316644e5441985060962203c09103bd0fc622984550d550fb6087811104b90fa64bd896908650f6e3f687f104b50f66048898713a90f464ec882f042e20ca15bc2bb056e09621e7c07f01b90c1e1428306857f0b0415f8258877739cc74142fb85f633321dcc2fb19950ede17d8cc8876b0bec66343a585f6331213dc27b17c10e7e13d8bde873309ec5ee439784f62f6a1cac27b17b109f613e8bd2872709f45e8439184fa2f3a1c7c27d17990e3613e8bca84ff09fc5da438584fe2eca1c1c27f17610dfe13f8bae86fb09fc5d6436780162e921afc2d316990d5e1698b4a86ab0b4c5a4435385a62d1a1a7c29b16550aa61548b1a86770aa458c42ab85562c3216cc2ab16150a5657e82d9052a2bba197c2d915d50c5e4e4860a862b2714289430d9392134a133c9c704cd021e4e1808680a7271c0294307865e0c7a182c5d10ba627b217fc10713990bee660800119850b5e35986b50d6e1ae413087e70fd227b2167c19513a10a9e03f8078854b2c8c59282978a1e274a13fcba904d62eaa13ecbc7179205764e8815d13b909ee5ea826f17ad03362ad80cd13ad04ae5ca8b9316ce288c5b440eb96fa03ac5bf400b80162e3c5be8b7f04f2002c16882d3171e04ac59e8b4d16be002c169829b171e04ac5c88b7516ee2d9c5b48b5b16960bec59d427996a2287c5a9412b96fe2df45998a111669002e17f812b05a62d3c1688b41059e2cc41548b2104fa09ec13f8297054a09e40058e811cfe2ac2005c00b157d09e613c8acc854b0a9456b4297852e2b9213fc27f15e909ee13d8b0484fb0a9c589412b85a60b4414d82a905562d8c5b28b5116a62d3459e8b3f16662cd45968b1b161a0b5c14a827d15da2bbc5748add02562b6a16bcafd15ee2be407982d685ff0b4c168829b16f22dec5b38b6905c22d7c5a68b3f05f72cac5918a0d16490b865b48b6716a228645a942d985b22b641318ada85b309f456e42d78b4a2732169cb4304da2d12168c29b059e2cba14dc2d105a60a6c14a827d15fe2c0457c8aed15de2ba456e811d15b50b4e1558b0e85a30aa458e42cf859e0aac1538b10859f0aa458f42ab960e000c58442a9962a099458b42a784f60a6c581427b84fe09ec579427f852e09fc5714297854a0a5c56a42a5854a0a9c73f8e7d155d0a9e0058abc854b09e4565429b84f60a54578427b84fe09ec570427f852e09fc5694297852e0a6c73e8e7b15590a6e0058aba852f09e4564429584f609f456f427b84fe09ec568427f84fe0a5473d8e7915550a560058ab884ff09e4563427d84f62b3c13e827f1cee39d4553427f80162ad213ec279158509ee13d827d1cf239dc554427d80162ada13dcac504f3271c560400b93862aca004c00914c6002a13bc00914c2002a13ac00914be002a139c00914ba002a138c00914a6002a003c0091476002a002c00513fa001a137c00513f6001a136c00513f2001a001c00513ee001a000c00113ea000a135c00113e6000a132c00113e2000a131c00113de000a130c9c9138a27a212ec9c71386279a12dc9c51392279212cc9c3138e278a12bc99100150956496800a84a724a40054251924e002a127c9250015092e461800a84931e0400342478efe001a11bc77d000d08663bd8006842f1de400342118eee001a0f3c773000d07763a3800283af1ce400541d38c4e001a0e5c621000d072630f8006836f186c00341b38c32001a0cbc5ef0005064e2f68002830b17ac00141838bce000a0c0c543000d05ee2a0800682f314fc00341758a7a001a0b8c53b000d05ae29c800682d314dc00341678a6a001a0b2c533000d058e298800682c313e4001415f89d6001a0a6c4e7000d052e271800682931384003414589ba001a0a1c4db000d04f62588002826f12b400141358956000a099c4a9000504ae2538002823b1294001411b800e128c0024105800e12840024101800e127c00240fb800e127400240ed800e126c00240d9800e126400240d78006125400040d38006124400040c78006123c00040c38006123400040b98012122c00540ad8012122400540ab88fe0022054c4650011029e2318008814b106400440a386ae0022050c3550011027e13f8004813b09f4002409b84f6001204cc2790009020613b800480ef09d4002407584e20012039c24b001101c6124800880df05ac002406d82d20012035c163000901a60b0800480cb04dc000406381520012030c0a70009017e051800480bb0284002405b813a001202cc09b0009015e04c8004808f01dc000403d80ea000201ac073000100ce0388000805f01bc000402b80da0002014c0690001009e0328004804b017c002402380ba0012010c05b0009007e0028021000d0076002801f000d006e002801d000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16ee4a789e08207040c4e6442f885e2782104c20913ad16e62dc89cc89f7099427d45b78b7a27322d9c5b3139916d62dd89cc8a5f16d44e6449b8e0a275a1e2c5b713990efe37f89d687071bec4eb43558012121a155c3bf078a27aa020c041139d02de1c180b7173a2e7c5ca8b9302560d5405b8b9d02562e4c5ca8b9f0b9227345bf8b8316da0aac5a880cd16a50d564e5811716fa2e0c5b682ab04f32d440608b52816f18b41aa8b7f16fa09e41aa8b7d093618b405b82ab16de2d541a985dd054a0cec16c85fd065e2b9c5018ae889370d545be862d13962da45b680b7055509e65b38b6d04f20aaa05bcb51016e2d4a147cd810a5e360a0c3c187139d0a26144828f04b10d9606480c504b1009e1b282588047009c011849a821304244e64637939602d408a80de8c6b277c1f38a4907c917f62fe8afa86ab0d545c344418882391a319c4411c8918b61aa8b88854b0a9459345dd8bba2cda315c9d90eb62264417462793a6142c312c9d30d6e1a22311c9d9066e18863ad88368c3f31a435d8c6a8c3b36044308d828c37001412e4619994e08c4652461798ee31e46348c6b18ba28e462a46159a621f74699460f8d4a2752305c31d142e0c9a301c9cb01ba284c06d46018ac61bea207c40f13b917860ad83b089a3117c21b405180a213444e6459d93be0dc4282c40d06cd12ce3e8876d075d123e23f85e104c106760ce89d088c7258c4ae89ec87bf140c28284ff13b2272c19980dc86cf0f9c52183de86af217442c89ec869f1fbc3f982e188c62782121c32b06820c9a11cc9d50a4e123a118c2310472090c4e842398e622732118c9d7046208e44ea873313990b4e4eb821304090b460e381c504b10a8e29385b2853b0bd443089d88537098c259427f85460a7418e427d93a61a34542868884f727741d883a901021db413340eb93a6259c074c5f90d09002e300860304f609f41548bc504fe0d5c1a7800b05360b441698ba517262e9c5a882e101d22d4c5a88b9517262c8c59280d50ade272a074cb2b167e03ac5a98b51172a2e4c5998b3501d216744e640eb969a2cec5a58b6116ea03ac5c5434f869e2d6c1b3812b16e10d5e1b3812b06ae2dd45c6800b174d180e5f18bec8c032ffc5f8438597c62faa154c3850c020d545c682a906ae2dda300cba306aa2e1c5be8b7f17422e545128b9286ab0aa45b98b7105c20aae14a8b5685530a541a78b5c852b0d54300860305520aac2fe82948c070a9459446018bba2ce22fec5fd139a2bdc2688af88bfb2bdc0288af88bf732cc0038cb48bef33b40028cee8beb33ec3c58cfc8bdf17bc4e68db5069636da2f7cdb5117636da25ec4bd13b638644898e16897b385c1fb8e188883110472185971c8111064ed84bd1c86110472044bd897a27822f6ce6304ee39921afce6b001239b21abc34f16c20d7c2ee82d116790d3e1ab85ed054a0d3a2f6c5dd16750a9659189d3164a0a9424989ca8bd7337c3b68ce083bf077c4ea45e982a6068c0ce45e793a2069c02284888bbb2ccc0498b3483332e4c5ca85df0bba09820cacd2b1a7a34fc6988d331a4a292c68e406993a2065403481988bcb27844b3865f12a917863aa87b08bb7225444889ec8ba7110449784348ba31adc35a847e8b631a2c4e945ab8ff6140427d45478a8e152412d45a993aa273428d85b502f21aaa2d3c9d312d21a1a2d2cdfb078637f22d1c5990d8612922d0c82d13b1167e34189d28b331b14364847e888311042cb89da886310c44f0459792f2274a2cac9cd0b6e05942bfc5c304c115f62cb89ca8ae705640ef456d816a2732028c05113a10de61bd837904b1156e1f783f913d5150e45d89cc8a8327643ad88890fea259429f4165939a16dc0b285b28a7f20bc4ec453d91d2276a1fbc3f713bd14ee4ef83e7148e0f821d6c3b3145a0eb20f7cc6903de31aa29ccd571036356224bc80b092d14de4c389dd0922275229ac78d04b512f67208e43097a25ac4ec453393ae1cac33987008a63277420583e48a5f21b443482608a5b28ac0cd41fb8a96268c0fd87008a57307461940318062273a294c51b0d55146653585bc8a2f215453a884e8217042c4e6451393be0db420584f28a2320dc4ec44c986ba1322287c9df06da13f620684f289f3215453b8852840b08144eb44f793a2067c516848889eb277c1ef8a5507c513ce1ef89de84e738ac1398e2c89e326744dd44ed94660812275c9d7045a12aa274c3610869043608689cc820f2734507810689cf2544549895689cb0c84526831c8127024c29489cc89c7354c6b444e19b8209c46e144d39c9a134a26fc75b13b513761b6842c8867293c21944db8d5e275226cc361085d13563ff8807063912de25b8e5689a712dc72a44c9887e10d212fc25f0ebe276a262c54709f5130e44e888d063d13064e8841309110ef66fd83bd1bf912f672084451c8512ee3d48a9b0f4d12de72882751ca512b625689cc896319f433d825a8953201425444af8dfe2a4c38244ad8b6629e42da44a38946272a255c9d7037a080a254c80304b5067e0cf89d0894f05e40e48260894b1f5c3ec89ec8947164453c858e894305ec130439d92fa260c4f6439b873628fc1ce449f90a62a84426449d98d207a4635449b82b610340d044998f962a6c3e44207840e275a22ec45d13b1080e10189d6892f) (ReplayFast.packedGroup 6 0x165c22289da807300e4016476f8aba13ea19fc33f113227623b1c291052609623b0c8c71192096a3afc65f13a51d2e46387498ed219c23a3c9d9111214fa3a2c9cb01ca282c06f47439396049c3a0c08301c11cfe6ee8dee876b37446d683b48e6b361c6cc46bf8bd635da356cd5d1aed1aae6ae8d708d5334dc6a5433b86763482353cd0d1a4117ee6868d268beb17ec2fa46a598de321234fcc6f19151a6e28a8c588d2b310c62c46939886317a1cac39518650df61be8c0e8d232fd4607468d86fa3022345cbf51811186630986ad1b35184e2fb86ab1b1117de2f586a91ae517ae2f586a71abd17ae1d286a51a990e961c786191a710e3e19d85f71a450cee2f5833b071e0e9466b45eb8bd6343a19dc61306761a7c64e46138c221a6c64346118bda1a5463845ed8a2a1a4c62d45158a2a1a446224515872a1a3461a4395857e1a2c60f42bf86fa0e5460542a784ca004415f82a686fb0e341be8bf6869b22dc1a644c5900a13fc132866d0a46131226bc7350c2512f64c7861088fb26bc26b44499356241a20bc9ab0a2909164d588a083e709140f94097848a025a15ac4170569110623e8448880311f420043d588fa0f52111c47d0445022623e8088852b0a5435f42d9852a2e0c16c85ed17350e3614a838d097a2e12139c27308811ac613986b08bfb17f4358473d9bf2382239dcdf71c111ce66fc8e068e6f37dc70347339bae37a2398cdd71bcd1c8e6d283b88e3f35fc6ca471d9afa365238dcd7f1b251c5e6be8d928e2b354c6b5470d9aaa35a2382cd2d1a811c0e6978d408e0334b46a146ff9a5e350a37ec3991a310bee64882fa8df7324c17d46f198ce31ea364cc6518f51b166338c7c8d8730ec627400b801630aa360c00b18511afe5c1838c852b1afc14a8b588d7f2d545b7435f9cb60d7a1cfce5906bd0e4e72d8e5e870b396472f40b7816e304a197c0b71821002e05b800b18290aa61978bf8816f1afc1c2839f072602dc1548bc28d7f0cbc5fe46bd865e2fea1afce5d06bd12de72784b6888338fc22046b19c7a1102319ce3b0c651abe71c863284e7385413945fd9c2609ca2f7ce0f0bf9177670685dc877336cc1dc43b79b620eda270cdaf09c217bc6dd44e189c2371a356cd850d5735bc354cd5b0d4f3524352cd350c33347c2fbc5eb1a150e6666e8398872f336c1cb439199b20e422faccd5071d17ae1d285f50bee334c2f58ce28bef17dc67845f58bea33fa17dcca305f50dfe650837e86a7327c1a945fb99360cea1d2c69f074a17ec64c8619195117ee2fd8cb68d3f320c34dcc6d0d2b315c349cc410d2330c4346cc1b0d17301c1cac37d17e50e365cc82d886fb17b43458395071a2eec5cb837c8d172f8c5f245ed970212f65aa8b6a854b2ba415243bb95ce0a921afc3bb06be17b4734435f86be39c21ddc3bb097a17b473344bd86be39ba139c2731c5212f470f427384e638ca2fec5fd1c4e12f470e45fd84e638c22eec5dd1c4a12f470d45dd84e638ba1dcc3b90bde36fa1dcc4e11b950ede1db85ef1b790ede2708dc8876b0ed42f78db8876b13846e2439987320ed42f58cea876b17dc67c43998bea341a1cbc397073217ac67443998bee33da1cbc5f51a090e461c883970bd6339a1cbc5f719e90e462fa8d02871f0e3c1c885eb19c90e462fb8cf2871f17d468042fb85f60e3c30c8cb0871f17ec65f437f87720dfc30c8cae86ff17ec65e4353876e0d4c30c8cac86a717ec65d433b876a0cec30c8caa867717ec65c432f865e0e6405b8bbf07210cbe5f18be885b30b641cb838f06fe2ef216ccbe317cd0a961a985dd054a0cec16c832f0bf9181630289d286e70dcc4ee46239c42103c7114543919217e433585f083f708c40fd413984d6055409c434b8666188a057c0af0696150a057c871064501e613280af012201e2300c9d7134218022d5c2650b5513a64f0843f09d113c613581570271002600484f08d130994262448793ba261c4c4848d13a911964f08967118e253a208c46513c10d9e1b389de868b1044004834508da121a2c9c9cb0b2629bc214468793a61a34538868a820f041c085439b8736276a257c4af13ad10b621689e0886b10d44f043a987522772342c6ad13a91a0e35489d48d031a244e9467d8d0e274a33dc68d13a519e635589d48ceb1a9c4ea42e385c62762338c0010e9119be47589da84eb09d44c94481800a1e0a13bc2770901038607089ca8b2316444e5458f8b1e272a32dc5931395195e38089d68cab1bf44eb454584da1512329c83113b10c5e0ae8316812b024c4e380948ca320cc4ec44ef800613ba327c27111891936135813885cb0b944ec42e785ce2762175c2eb13b10d66138835885d30ba44ec462984de18a2325c26500f1036e06d89ca81cb03944e540dd81ba272a06fc0df1395038e07189ca805b098c016419b833627421d5c3ab13b90ece1d989dc87630ec44ee43af875e27720c7c18f139d06260c489ce80cf000c033418b8316273a0c6c18d139d0f9e1f389de87c30f844ef43e587ca277a1f1c3e313bd18260ae89c90c1117c613585f083c7078c4ea41e183c22752126c007049907960f289d48c9323b44ed464791de276a322c8f113b5190e13b89b48c8325444f0463f92aa278231ec94d13c118ee38189d68c731a144e9462d91ce276a2dec95313c1))) (q (q (ReplayFast.packedGroup 6 0x233c31185eb1ae10e3e31188cf054a0e3a19dc2a50c46233c19d469b8c460a9434d45ed8c460a942f645f7854a233c31185f6874b0a9431188cf074a352a346c2a50c461a324f4c2a50c46184464243958c460a941ca42bf8c460a9415f438d8c460a941c6412b8c460a9409545158c460a9428a8c5e8d87002c36146bf8c46233c15286be8bfb0eec2fe4273877609ca358c3bb0d6117be1dd85ee8e67236c399473191b61cc21dbc8d1076d0ee64688da70771279e46d8dd293cb236c6ea49e38aa2155412d475d9136190a12fc75d04be276211fc45908120d2411f846d06a905660ac864c8ff3056c0f2420b93ae0824510820a8e9f276412d87f90e9e14fa4e4c617187a311a363c6cb0d8e09824e3c9d30cb2271635b827c9387038c4ff80e08ca3194c54a86508ff31fe43fd825a938310340ab82ce8133026412e44938926274a4dfc9e10ce6261c31e49bd930e26ee28f884e8b932e542e48b9284f32d445a982790a9e272a183c477060d26e64eb89b7845a08224dace051bda37c24d9cdfb12e237f24d8c2a50c4630141ca49af87f626b61f08a5907c526ae45588849353277c1fd83e4934f274411689a582b606724d1c4b70d5e134c4c449938cea2a2430740bb916e02bc19380bb0ec526463c2878904b5198633089d292ff1adc28d86828d830f344ee432f916e22ac272400b8c461b041978c03120e25fc005432f865e002a483c8ed17dd236e4ef8dcd06e6373a311cbb70c462edc5dc8147139d188e4ed860517710eee31189de854b0a9448389cb098e0eea467c8cf11b62762468cdab1b5223444c7c89d13952626730835e92ff0aa405b48e593ae02cc11988e492f7016402b80e092f302fc44742d585b60b5406e497192062404130496f93a6275435b862502c619e23e5c7cb13b525b65ca8117172525ae4ed87570f62091c31649618ea214f2417c82f13a925764c3898d0869255e01b802c92ab16e40a285b292a7276c13087bd0eae091c3d84297852e143417449519396170c25f881514da196a419c9d50a3620ca4a7c5c50b8e27b240ac8151395253653785109297244c53683148b2b273413084cd0b29010e4e685c10a3616e2018c031008600b249fc9db13a603b408085ff0f7a074c2d84939881a0faa344c5210d110c564e986b50629244e4e986b50bfe16c21fbc91307ee276a108c7ab04221ea249ac4c7005924be4e8804d13a210540ad82ce925b1c84103492b8c7207243404929939a1334256c9cd0a4e12b2493c5cd0b9627b2492c9d70426081a48fc4cd13a208cc4e6488788fe221c130491988fe09843ab87b0922f113c4f548bd88a610da046c08d117924564eb822d040524460b381790a5d243e4c38527109505ae0b581630a5d06d660b81b5183114a60ae86848887301434542d9888609da14ac9d508fe1744294412b852a04ac16c425584aa27b2485c213139d241e1dd8041054923c66888d2491df37ec4818dfc804b038401280dc91db305c0d58c188b4f217c28e885082e3274c4ec81710a16169a475c385073d060661f8c4682e306040b88650836719e40d9860e82eb14440ba853e91d306e40dd825891bf237c31c47cf8f9a2a643e748e7899a1f32472c9d70426081a471cd591ac123864ee8ded077a1cdc6f98e0310d9236e667825f19a1235e22d89dc91a336a419f8daa919f333c3ae8cd0919b21540b4884a9183261c2938239036619e2359c6b31181232e249850d01b904b65ca8b93024e04b412e48c58be2096a461c1cb0b61230635c89ec917f35e46c748bd80f6192a3f4c9df05161fa245dc347139922ce4eb8233040522b60268780914f052c0a1852e91432284452c45510a112ae11784aa914711fc13087670fa5228653b851f1059223e199831e910f1d5c3d6487b9bc621de6f98e0290e70d1c305486f853a0972436c5fd0bde12dc357838509a60e7a432c6b704c1218e1918a45063d21666238c5c907b1eac54a87ac906f140c27d483593be103427944a1939a149c42881e7094216e2419c6b70cf120c62858838905f1adc28f8678905b1154130876710a920ae27f84fa905302fc1998322904b14f40e58644903f074c0db8684903316dc53a83c4902f1d6c0a6c7a9029a1ec240ac4bf0b8615f229dc9df07ea14ea409c9cd0b8214742dc480f93b21d6c4bb853e8fd31fa44ef480b8a4613ea3f4c41309e511164bd844513b1074631c81710b61073e0e781d1059d18ae4ec89770c5502f605d80bd04b11f9e0e181c10ec51f2e2ff89030c591d964e5803b025a037a0c4c25713d904c64e78189144e063a097c131025e27aa3a6c4b9053519c63a687650ce11f160ab864c8f7f276428189770f7d1f0e4ed89770eb619ba3dfc9d90eb61d1a3dec9db0c8a191c3ab85ff04c1086632382190a791ede2e8847f062b17fc33e408593b2021418a47b38ea219c23d2c9d90a161a040c086508f4702fc2cb479d86e60d6c1b689db12ce16ea3cbc9d10f061242042c0850f270a5c4e5452d846208b432b436393a214b4244402786c6009a3c1c229047a27aa3c0c037017a00b2264c4c913c11dfe0e181c104b11df6118822d07051dee39387090cad1de6109821f0cad1dde0aa864c86eb0ddc1ba82588eeb063c3b9c1a3034e09723b8c43f086d165e116821304190eb61d689dc888b) (ReplayFast.packedGroup 6 0x2aca13bc43d04ed2b964e5803b0e892b8e55c821903a6098250bc7ff142d2b864ef835b15bf0fd41f24add82ba288c4e84935809a24d256dc9e112d21fbc320487b851613d620984f48e1b344469581950dfe35443868d650e2e35e43918d8f0e6e29a443d88d0891727843fa848a830331dc30b861f03012b664e985d10d0d26164f08673133a26142de43cb87961b0412e437386e6277a56bc6c713a528564eb89b9142a245227cc76710b613e23f0cd310fc234ca56acc75187a1a52508cdd91bbd20863608a10903b208440e862c95a708c42d94ad18b4e20b222ec45d13b128461e58a10944b087c118820888bb289422e4a6193b2216c5304acf93ba056c5114acd8cd619b412d4acb93c2201c31e4ac9888a10fc31f4ac793a208b42484ac5992e087c64a40b7816e30146064ac393a6259c31c4ac18aaa1d32462c76111892afe2378abd8572223a55dc5cf0baa09824aac54b1399106e222841b0c7d19a63b484cf04b501de293895480eb01d403b82e88137027c04d82e8879f272c12c80bd079d137632c86670cd227544f08453057211bc26e448d93ba114c2464ab993b619bc54b8646956f19a44e94ab58aba157c12d4ab3835206944f54ab190962a744264aaf91021e2c18f4aad88ee0832555cd651c0635e46f98d8f14d228aa554cbf10d22273c6108c2311da300c3454aa793ae02fc10984ed93ae13b410344ab8956275a551c92b04c12a7e395854b0b712a6e118822d0cf12a5630e8d8a94c31d644364a39939614242e0857c94370dbc1b8872093cb273445a84ac910b275c1028a1b04111fa639583828de3277c23b87e88d8b1bc43628c6918d6318462a8a3918a51ede4ed89670a791cce44487f511091cc63db89d287730ee4399439187721cc21a9c353072102de05b8c268e672794399461993ca3792270c4e11b0e367a1ccc3b5119e0a943118618872f0e5c46783991a35279e1cb8d16931b0e5c68a44e189c2279a1dbcda3076d1c860678a608a9f03042a789cc88b7263422d89d48acf03042b389cc843f273c4e98721043e272a2b2c0c10aca27323d2c7a513a529d644b8a7494bb1fbc52e47138e1e1c4a330c4530cc125fe4bf89d4935f26bc4ef494b9296274a460c8c113a924b6387892c9477152c39385c50789255e27e89de8ef71dec4eb474b90061d2a3b7c6650a061dba01cc287007117864ee84530bc10a9e00682a6888f111422348098096255a3c6c8090f1916966fd8dfd0b4a28ea548c3710f89194632889d8810f124c04346918d7a1a423a0c741139504264e6808f0211264e4c989d4951b22d44e64a8992d216f2543c9870b792a0e1b7837104b12a0633385ba94eb14345384a73897e1eba538c75b12ee20e2537c36f13b929a66d083b694cb01340164a638fde261c4284a6181a20962070c9cb017e03824bac5f90be1190e4ba864294bf06f445e4a5d92d2167e32f8a1686d30da41b582588653274c2cf8638819b0d1c19440c1818203344e5410b939a0424502810a8e471c8c39849578162255a17cc2f90c3a276252ccd8b14af279c6ce84e094ab23e46fe4a538e561c1a527c40d13b90be66c082f91b05046600e801b172a2e4c0968119139617244e649899bb2377c6fa873d0bfa12dc4c484d30d5e26d64da85ee94970efc547865485430a8468e42b19a62292c69942af855e0ac44f547358e6a0ed23c7c2310cad14d63c78534945328a44e8470b93ae1c943858656888b11144e9482b8cba14944154a4d939a08bc0844a478aa613fc32e88009387270c4e5459f9512167a522c9d518a6187c62e8c729487033c3b14a4193be27444ee840d0ec2276c1b983f50c6927ce4e58b6913e521ee4f2887a947f380c2f745e98bd2274224ec98713a907be0f7849d13d50ea61d48081076112864ea895503661282400c8010a4a13ea51ec113022a0aac1f6461798f2185c6298c5c94770f244f54a3198d21b1c6354147828e273a516cd8f1c0636846f983b7145727946f14a2988260b3a513c711121a190a512c50904c1288e4ee840d075128864ee840d07610f2e1e589dc943f15ac2b4825a8c0b276c302862c943319cc50bc98712b1282e4ec82eb14160b9217fc04f05fd09c613889ec94271cac30747938e1e14342c8449389261e4a508c97100060972501ca0313a1283e022825c941b259c4ac478d918e1e32503c9d503ca283c0f147b393a2066c502819c8f1b1e343d9476b8ed60ea24b0c9db04b61d844b04a03808a280611d82ce8283274c0a0813f14011c4e4e58713139e00ec06f4a018c72259c4ed49fd85fe01640814147828e18144ed49fb8c2a34ea4fcc333057a218a11bc7b1029a08dc130466193c2235c3ff85bc837f19840df89d480bb037402e80de924b275c23b80bf124915fe2e0857e93ef27341e28a730b6927d6089811513d513664f0843f09b127ce095838d12da2df24f8c2b7111d25364e881530346066a470c893113627b2436c9d9129a194a1ddc3bb1bea1cf44da886c8553188c60289d1139e2fc447682a9181a308246dc3bb11c123461dd886c8e47234439143b591b623441da45dd87761772270c8d109c11af631186bc8beb233c2fa4391919e0e42308c623054a18446454397919e0e5a37ec8cf0df927be31182a886fb0a94311837c816f188c05b45eb854a)) (q (ReplayFast.packedGroup 6 0xccc4314a1393aa149c509457d897e15f25bac6990b6103a607489d2906f149441b4b73939a1cac59649e993d217d25b8cc7f167d0da6162836883cb077c02d81e486d3117c1b4859896df31cc34f466b8cd62ada58ecd6d05f518466b68d7486a718441a947938f26272a4ffcd79163921de09b825a8a571cdc43b438988aa29d21c0c52b0d2508be4eb822f037a080a0c6cc3d13d1062e4e78381071206344ff818a85530aa459b4aa995522cda5b6c9d30bfe18b40e9867c96d7152c3958b588f4b0fb424989c28cd7165463943d193a60f44335892b0f4923ae4e88c0511da0e92319ca571c06377c2f78df104e637fc25b88ea823f2e5408f8b9289a709cc2ee84b70c660e4c269835e96cb08cc10647e983ee0e0a091c659156a1fa2090cb930242048a2cac61f18a904c6098818f028e14f20f5cc6918d607ac2ca41ed98d231ac51881ed03d6186a5b1c02b01b92d4e30c8df2861b014418647e1841e083212acd311a661f8412a49f7899a27da467c8cf0b212cee5f889cf13a230144768b5293f727ec59d42d393ae02fc1694b619a4a2d525afcd8f1ac229a46ba83b916bb29641bf4b5b991a2bc21e5cdfb079637f25acc6590e1e195a5abcc21166d2d5669d8b3a96a71a2c29543b5931a0d4c1da4b51808200fc3d4466d912e19b25a7c71f163b363c3918a6916392d0e69e8717166a1c8c6b287371af22d0a5a6c52b18912d2e4e68b7d0b9214525a4c52b0d29010e28d804291d723ac2ee8b478c66134a5a2cd3b167635823a6c9650e992d0e51688d0968337c46b08ddf1aea296259fcc8906a52c7e2f789a28247048c4f547218e42083258ec737145621de43b88d08cdb11fc3364b15897e1eaa058cdfb165637f201cc04b016200e214dcab504b6133c14d459983822c52242c59909092c4e12d876f8a461dba353c6a70d512c0642f865095a3278415c8b008d7731a435d8c6a8f4b1e941304ac5939a22d429385b8942308bc065820291f723d447d89ec937722d456848b393ae032c45948db8eb616822a6c85f137512ae2ac854d09562732467c14b08d1203e4e9850d01d51d4e28680e992ee03a23a4c7530e911f7e286880e8e9f225c3ad87a88b2b1aec12e40fb81f61652344c5010d111d363ad853e8413087c104445d94c211722dbc7530e95010e08281010afe16dc53580428cdb20f425f848e8afb115441c44c78afa131c0c3466b8cd619b43a7433b86761aa2386c1450b1d1abe4bb894a8c47133c3a646138cba1a2212ac7df04c1092e12582548873278421c844b08690eee35784d2876b2c7458f870c86ff2c7c30c83bb11b62842060cb1d01822c4c1bf42a5963a03045898ac5076a233c15286230c26366217dcb1d163e0bea4c4cb1f13112cf658f83ba93632c4c06089b091a32c7c46846a9963a1aa2308c0c11626184238acb1d0e29138e58e84e286fb03041be45eb963a03045898ac50bd50e3e0608b13071d0cee0608b1306751a6e0608b130d3517b60608b130bd917de58e8b1301822b142fb468d81821a324f4c0c1162627a21cac0c116260e5215fc0c1057d04ae060812a8a572c4c29545159626030428a46c396261b0a005cb13001630ec62846bf963a2c4c0608ac50d7d12de58f84b689a72c7c2694b3b963a353a59ccb1318712cde5898c36966b2c746a8480f912e203a28cc5190b712cce45a84cd1145168e4f1882a890b168c24284a4946b278421a8a35085d28762a5857f0b350c9e18f8a1d064d2cc61a380cb0639219635a8864827f04fc3264b2f86ca0c72596c9cd0a9622d44098594874b2c4c58e80c1071e1aa415883a493472c7c35889a28f4723a43d14b2b879609b44b84b29800e27aa593c5f90f6d2c9658980c10d1a14ac483839496471a5434fc69f06a52a064f0896715012b2e2de8aa51595053e0a7813b0c992c864f087f515110ac61588d1c963f2774724845b1c952c766a28b1d1a8a1fcc6a34b1d93b20af46a34b1b98c6185a253c9d30faa1f6c23f8507094e2c5a58cc23103f2195a58bc46914ce10a245dc5650a9622ec27248c383a6230a35dc6bb03da2752253c639094e1a0258ac13f0eed2c4e61681bf185d2c464ef83fb07c127264ea8c5518c22722587c0bf066a0c7a26cc9e108de0ae426c4afb912e2bea586ca2b1be51a9635285f4961731a40f58c6a9613275c11780cb04052c1e1928a4906450c861a380b506412b561a380b5064927ce06089cd16fe25b415f497988e625e21c6c3f707c509e6060838d13e503065a88b5304f203044e64ab79892317456a41bf837e2adc4eb4b05931a34a2581c9d9112e14342d04b01887e0d8426c8a3508692bfe19980b506452bf63b2825c8ccb198c332825a871b0e3409585c916fd2bee25c87ae95f30fec1f14af793ea04bc1e246d1843e1b444424af586ea13c2579c341065a0c82576c9cb02222b92555c35318e63222036c06d04b92a8e3128aa2873327642868aec86a72b141a9437f958a0e6217dcac50d8a318c17d8c770dfa3234382837f09c6263438b8d290e4634f439b8d51155623422facac50be92bc6562837e8df72b1437d4aef958a0bea1c7cac5071d0cee562833a874b2b141d24aed93b225a429f495b92b6253a575c15d075513ee24984fb0cda274a574c9d7045a080a016c0c9009600b2573c43b087a) (ReplayFast.packedGroup 6 0x29d44e94c338c820dcc6164c318a7a19140e5848e985f277c4ee840d0eb6225c3c5828514e60dcc31a83f704ee123a616c95713b930ae4ef836f12ad30a64ed875b0fde272c44b8508984f0a441b24c259396225c60f89db0eb630744a285091286272c60f8c1d13a22f544ee8c2393b61d6c4ef850f081a0db43c582850c6a0fdc29e8645039619b2539c7db14e500364e789d117e227bc05b88ed180a30345ab8c4d13a630f46238c630c2e2d6c5468c7f174e291459d87a3025600340078037182e2df22cac5ed0b2930865d38a8c93d331544f44c1f93a2273c4ef8bd507ea263c4ee4857916a147442b4c1d92d2274a60dc34906862aca60bc2590ec600b260ac9cd16fe25b434649a38ec620d24c7c9df06b610341f347f79a122f123dfc6b113460eec5ea83848ebf27643fb87be866f0cdc4c741b586da288a0d7cc17183227440da81ae8b5b024c2d6810288c706fc574875f13a90ff60d3804906c50b661fe82d884eb118c13a48bb851622ea58fcded163e2772609c8b7068e204a452c1b311491f9635987e505ad30464f0896518212de63c38b7898231d842dd4c0f88de21ca605c9d50eda1232038c071059d2fce1188bf298130f640ef435589c61c5a120c24106a9301e22789f498071dcc0d04c0183a629dc40f4bff817a0c7a5fec72506ad2fee29389d480e301c40cd448b93c2199c4d0848a97f311dc1f14bf78b6a29f42974bf5930e14dc11d89d4950f27843398a86951327740ad8a20835f06bc12e44078476101a1e1c3c9078627aa22cc9e10cce2a220d6c1ad13d50d1622c823d06892c4e11d849084eb09d44f6406f87b62c4a035c06b00de1eca5f9c15d059d2fb64ea823b17c92fae2218be9920e2d5a08ac11506b12a3e70585ee8ceb19d43418a8f13a9295652a8dfa90e70a2c4394be780a2013c2d94be593aa114c5f1c15b03bd1fe64ea84530ff1110e34884430bad0a8e39582a2965f0d1c5974be19522117a5efc23103652f764e989cb0ea60d341ed4ba7987a311c5d389d297b72734087810897b3195453e863a97af31cc5464bd588f2277a5cfc12b04f22dfc2cc8b6881cb272c05a89f513d6086c07280df0e8a124c19b85a08c0f26345cf45f38c0e17cc462439f81da17fc1cf4753939615543a94bd38a4e19e2590c9e113422c82207c40f13bd2f464e889dd081a277a581c9cb16d227ca54eca9d16050b4e14982d2979f34f438a4b8b9aea2e2a5e6c6a50c3e274a5e5c9d30d36187c3524bc987ee0fec3d4c75b0f512f1e1b0853a978b347430a86a697870cd4193432d865a0d0c1914bc1912e12e425d4bbf988e291228dc9e10cbe2b6a26dcb5111950e6644b83988727146c26d435f87260d7a428c8511532213a5dec9d1081a27725ddc2d101650b4e14882d2955b0a4418c82d115592ee66bd8a2c8c67362c31949ff8e2e27fa13bc27713a52d06249850d138511866888b471a4a17745aa8b411bfd00e601c8460976f17fc31642d393ae0b441694bb58fbe272a290c5210b6504860908b94976725dc11b40d581aa0d625d8c9f505bd165634f859506a52c06387827c846f142c580417582ea08dc2884b659b160eda059c0b316c92c461428b10819b02d40664baf93ce34a25d6cd8d076d2eae62382fa80f3070c03c42778a1a1c3c495421d843a09da418c85f1061065e0cb853c94ef29dc26d45098a12217c41c4ba98cb221943434ba78d2619aa5d2c913062a087c249860297470704208439f8cb221943474385870a0e7a5c5cd8f1b1629a45c54a5b948a2cfa3c9cb9515762e4a3a9c9cb112e12e43c9454d95321532331cb5f0d3e34421a8ca5b085d0d364e986630e1e1d4a04bc34d012e0d425b2c21316c90b7621e82dc974304ac3454b9f9a522e7669e8af0973735b43554b998122192a39fcde11be238142f78273070a1cfc1cf49b7936e275a5cbcd6d1aae2d7e6948d3d0e2a1c5c5af4b91939a2aec43284cd0a5d04be5ca812f17252e3e4e9866301d12e361db83b896bf34945788b551af22d7a5c5ca5706fd2e266f08df11c0a17bc139839306be1cfe5a385dd1bfe38041de8dd90e7d18ae6848b5885bf039406f8745092618aa16ec9cb05ba0b7c21d89f513852e1e6bd8d8e970b1f3c0a1883c97071db41d64b598bf618545aa44d39bfe134a59cc12704b9214e42f8852966b37ec4108dfc963f18644c48df3077a380c39e8b1e95eb17fc31440438086273237dc1c500222bd2311c7890a92188a1cbc6fb072d2bbe57783968dfb1bec37e44b795de1bf21c9c4b707250e1625b83848e2b2cd438a4b37966a359a578cb351ac902de05b8b38951b323c57845d798462cda0c4c5d90b9e17542eb81890f79131e26389ca894f129c4e541238246275a3f6c889116e226444b8323139602d4546474d96b2275a3a4c74d13b1159e3f687488957159c25548bb8ab222ea565cacb13c1137e1fd83f707ea137c25d487b90f6277a54fca9f13992e061b9847b07cd2dae1ad83f51271088610f82208b332dac4eb436b86d61662309c4ff0c251f7e3ef89d88da306fc3684b17962e272a58cc565163127064e089d0947728ec4e6405380a2014a133c76d04cd17d601d8111034e0114033418d831a17d25bdc2b915fd2de644489aa876b31544e48ab7191a322457883b486830d041924b778572)))) (q (q (ReplayFast.packedGroup 6 0x2a4c4ef8e0b183a307c4ed8dd9005a058c4e8840d0c3a35b41458615050a342468e82930f16273c6cb899d132e2fc44f780b7001623b46028c0d16ae31343628ded01ca38d41658899112e01ec5b487ed04f2021c59d89c3189204440878c630c2e0f2c37e8c210e0a26346948d3d0e2a1c5c391873711a2380c6f98a2b14d2363c6bc8af11aae0adc0ab83710f6618d40bb817305a901ee71a8ded016a27444ef840d0c3a35b41458615050a342468e8293139e365c7058bf113de02dc00588ed180a30345ab8c4d0d8a226444b8b6904f22cec6248c630c2e1bf46108705131a34a469e87150e2e1c8c03d80871386044408783cb0e6e23447018df3145629a46c78d7915e2355c15b815706e21ecc2be863480f7225c44c8e351bda02d44e889df081a1fbc6b682850f161d6c6cb8b07065a0d241da8897113202d430e8e0b13be14e442e8af11af2363c5348a2b1be61cf44688e031bf637f452a88210792176c08780071386156c03d83ad0c690ed6224863507ee0fe41ec84930a7e19444e986810ec6020c1da848502ae21543d687b30eda01040d18173075e28f416f43d9938603bc078857d09ed0b2e4e78bd5133a268460e8c1f0ce200b43c589df05160a141498a931c16276c6ec816301ca27442068d6d0c0627444ef840d0fde0b2c31a837306e219043b1898717ea116c1ec804713aa28145f146038f2638d405a87ef0c3a0a2c30a82851a12347414882930f16365c5f889ef016e002c4e789d111da30146068b57189a1b141b98641130e275462a89c90f461bf463f800d0e0a26343018b6904f22cec55b8b3f1a222d7c6ab833308922bfa3c9c2cb0c69180e4e9875b14e609dc1c442cb93b61d6c3c5828507ee1ec423f808993b6274c4618bb6810f277c4e789d1016a10343f78291005e0b6c3b182c902ae0dc416587b30c6a02240bb817300ba021a2bec17702e6180a29fc49300fe1942224c9d106e60dc43208763130e2fd422d83d913aa2814077815b03be00ac4e143ad86e21d8a072c0b513a2277c20687ef13b61d6c4a1893d06da308c07483f707de0fe429e8645028e072c23f827f0f621eb40208509160e0cb4057834901ca20b4124885d02861f3412785db1236001c48e83c30891039642a80e50eda112c1e483ac88931124482450988be10ac548416393a210343f782851a120a2c14882931b2e040406c885f0a1214fc71a893d06da15f445b8a9916f6058a2bec8551142302a29fc7ef10be0d2c4e98ded10be041413680d90202274420687ef0c3a35b41458615050a342468e82910526273c6cb8bf113de02dc00588ed180a30345ab8c4d0d8a2ecc5188a7516d209e459d8c4918c6185c37e8c210e0a26346948d3d0e2a1c5c39183b513762dfc29f88a1153226f229fcbf112da273c4e888ed13de30146068b5704f22cec624851518e6185468e80b7189a318c30b8c21131a34a469e89d518aa1e8c0ad8a030d3631fc1e5869f0d4a1cdc6888bc516b223446b18b371771142642f810501b204043f7861d1ada185468e8bf113de02dc00589cf13a223b46028c0d16ae313436289cd16fa1e4c45a851d137604ac531893d1676275462a89c91c6a1e8c55b86fd18fe2a343828b3f131a34440ca8d250e2a2d5438b8b370e4635e46c78a6906fe295c6c58d751ac62f144e9818d14ea2da20b1c163109d101644b8508876b02d44e8840d0526261c5fa845b13aa2814022815b0bd209741d483710ec60adc03f8b0701de270a197c4cd12e10a7e39384ae82c7058c0b4865084ff2264199817481d3277c206836d0c6900d64ef840507de0f8a016c671183e30744d08a9317aa00b44ef89cf13a21fbc20984f306e6276c3ad83e307ee191429e81cb15f234246ec8bf113de02dc00588ed180a30345ab8c4d0d8a15f45b482791676312463186170dfa00d428789dc806b277c4e8841307c60fe41f784f306e62be468488ad0fde18746cb8e0b1c6a19044ee8ded130e116c615837113aa02f412c89f1068a056c3d18af31aae31fc01a860b04fe0a7c3cb83c9075500b63388c1f183a27444d08a9317aa00b428789dc805b185468e87ef13b61d6c4e789d113be382c5f889ef016e002c4768c05181a2d5c62686c51c6a2774206895718560dc457c83e306e602f468483f70c8214f432289870396275462a89c90dfa1c142be8b6904f22cec55b8a8d131a03a46888b3f18fe1e8c1318037005a274c4e685f9184903a64ed86151a3a18746cb832f1ada2d7c6ab89f1104e098c01b802d13a603a461289cc865f276c3ad83f70a7a19140e586151a3a365c26f8041065e0ed430e8823172d0ed628889f1005a274c4e685f9076a12d440b878500dd0ed6285880f12a50cbe020853f107227c4197884508aa00b4453814b0286273453e85b4806b27540ad8035008e35b40ef83b504521692612c76f00de2bee4c88566901f140c4c8457d912e137c2c4857c8ce3307460f8c2915261fbc61289d113be0a144ed875b1396225c3c58a7313ba10346178c3107ee18d41b8876304ca19c413b89ca8ce311fc1308afb0ce2203c12d4c258fde309460e8a9317aa27446198bd5183a307c4e889cf13be30a43f789cb13b61d6c49d8c351396225c4ef84bf09be0f8c20689dc986b30d44e8840d13b930d61f183f70a7a19140e582610492) (q (ReplayFast.packedGroup 6 0x14740bd85b48863147c42f89870fde1534531435193c20d44218460f82ba056c3074bb393be10341b683e69753199c387852c974b0cf44e748b193be0dc427940878572021a1dac8b107692e8e142833c8cb701444a6460388a6196a1f6c9cb07da180c12e49a593a210344d2499393261ec222dc45b13b92e5e4ec80d9020211543f7865282d305ec0b489109723087c3878204971302dc4f78bf085671f74159489f93962764199889e859327643f982c887ff0fdc1ff414d829a30c213fc33504fd018e03189ca8cb7196c4f045958b2a274a556c94b17490e561498aac86a70d4c0cac39503291e5e1ca8796873f046c1cf4b799752274a5b6cb6d13b515b6455856c87b30f644ef4b13962627420dac1b513b905460a889d096ef06dc6004b5f881a2b8256fcadf13bd2cc65fc89de95f31fac5bc42a38546273219ecaf913bd087619e821c906f1fc441b4b119746278211bc23713b10e661cc89d895432ecc4ec4a779622277a525cb8913b9246e207891a86ef0ddc0e0815888672784219842c89cf278431f8aa10b750efe1df89d68583139c4f04079858201e22bec57d13bd1a164ea8a770d0916b611885ac92232fdc4e648ad9496275a146c28d11591dbe3f8876e8df7003c37d40af866e02ba437c86f1b01242e4eb86670e1e2f623bac9cb028e242c4e7805d0ee91bb60b289110dae1bb434044c784621cac0ef446988d2087c2634af380ba1dca56ec04101b9009610f870f004928be1fa86348ba7274c4ed85ff159a1d844618ab888af115c2e944fd93be16ec4ee837309f9256e137828e91af257c4ad465b91ae1984552863c80db067449d806c89771e2c32d43b384be12ea1d7c9dd076628bc1d74ad5808a300a553c9d708ee2a9a564c763157d2ade0d5819c90ef1f6c2774331830a21da02fc33106562aca02bc05f00ae07822b6c8b7116a15b45834a998bee1cd2437cd8305f221ba426c24910992a2e4e6857f04c214742da4a878cce259c31f4a3593a6259c4a546258c4a274a506c5750f5512260248488937f1ad45c849bb95762fda30bc477137d17ce40288030be612a2173c0eb095102664e88259182e012c0bb84f680c72764199807f1376270c17380630131106e1358333088a2b2420d863f13b6274c1b68abf083a17e43b1861700fe0a9c12e8059138528160878740937f0a2c59849bd813601d41d749bb93b20ccc03f82e293532544130499394ce1eb24a9cb6b13b5189628386249277067401082ce877f0efc5458382921f1f3c08e883c920b0ccc56a48a19142278208bc5b3022e16fa460c9e113421ffc450ca87154a26fa435c66710cf259c320407980fe01e242ec259009a0682427cd7b0e3e1c8c39b85fd06be0eec2f7878d9c0637cc5158a690ed718446c8465b87ee0f822c9c44512ce28d2214c5930852196c249833705c519ae206836d143e19ac3b5878c8cd715ac24b85690ec229fc22b866b13a5203e4b389d28fcb219c43589ec8fc7115c4c3842c8f7f02fc5bb42a58bd61cd415287b58c3a35623cbc195167d1e4e24986388ce3363452b466b8cce283230bc5f102ba2b744e880811441182e4e8877304ba054c3d941a39396068c3b983ed0c07020c4e14151834605422bec413050226a20a8c151033914fe0bb87b28a73259c3b08958889301fc4e143e587ee0f92126c21b04990ff60cd815d06c62754395899287bb274420983fc87b310344d443b58f0e1cca1d6c1d11186098216bc7e50fc60b5a197c9cb01060ce409280da863b087c109859085ab1af44e88c05181a2faa0c0cc471392318c0c042cb863a182c2a789ca8397143444b883880e30144038419584f21af46068b571892145433589d282c70dc41b780bc8297380c066c5ef0f7d021e19980cc80f727440ce83a90ee500b64ee8c1f13b61d6c016878b13be2684145874b0fde18746b6829105260a143388dd9183a27446cb8e0b15262f54206816300f627345be88b5010e38d41658a93183e276c4e889cf13be3074016878b13420a2c1428bd51c163764338816300f6021c6f68e351a3a18546848bf113de02dc00588ed180a30345ab8c4d0d8a2df40958b3b1892318c30b86fd0e0a10343f7861d1ada0a441498d97112e2da40ca8a93183e276c4e889df183a00b43c589a105160a145ea8e0b1bb219c40b1807b010e27343f7875b07ee0f740e5893b0112273445a87ef0eb611fc41687ad099a052c25a8bf70a461d820e5c8b5081a276c320853d0c8a261c22d8487039627543b6847f02b61f441978a20832b18d41b98641130e275462a87a3156e31fc5468b3f131a34440ca8d250e2a2d5438b8b370e4635e46c78a6914560dfc6f98a570e7a362c4688d751c06358c6fd8dfd178a208408c818c85970b2c4c3890f0c820dcc4648635156a0fdc15187b50f610b2e6f68d1d0c2a34245f889ef016e002c4e789d111da30146068b57189a1b140958b3b1892318c30b86fd0e0a275462a87a3156e31fc5468b3f131a34440ca8d250e2a2d5438b8b370e4635e46c78a6914560dfc6f98a570e7a362c4688d751c06358c6fd8dfd13662f144108a7302322da40c640e593aa1cac4604087939a22d44ef840d0fde276c3ad8943127a0db407483f70a7a19140e5847f105a1eb4266814b17ee1f442938c0a80f719c44d080b517aa) (ReplayFast.packedGroup 6 0xc585825c83c31fbc4fc89d8833f27440ce8a09033d01864e68527115e1cac2b185b880b3016403081e0860f19cc52942c5837a0b0e4e98c3d177d08d64ef846f06f60a141f042258ece2ac20a9c28f000621ba036c06d02a6097210ac64507ee0f8a107c3f7081e0f9a0eec00113a1022e04589e083271d84540419188b6261c219418f91ba237a0c3c9d518a6187c59140e187b60e2204ac9e10fde3042045c76112ce139a000c9dd00020fd423b898e80fb0ccc1f6406780fa022c325400188ee03844ed806713aa1be445080e1012a27644ed806713aa277437786d90aca000416282c3030e27342a589cb042606443c5828b05261d8c168826b0df622d41068ab5028e13e43b48ad9031e2de20c8c50f13b9063e48f87d0830f05845da89d282c32eec044c293101100064ee80e1012a276c10a89dd06da02544ec89db00ce2754377875b01d2274c4bb80010bf214f40c9850f05220a4c168816080031bbc04a89d900ce275436c89db13a625dc31389dd0ac6152c4e581dd01d21d6c044821306da03842068565156a0004223847f04fe1eb4191831f00820a4c16f88cb05a2028431c820d028e1dd41128235030e063c2ad8191041d08564e689d30fbe272c05981c5038e1d8c287420f88960ea20b0c7e31425038604a89d90fde05844e6855f012a276407082c713ba0db423b89db00ce1bbc36c89d312ee083c23b81c5038e1d8c287420f885a116c50983db03262e3c2fc881101d214f20eec285161d05860b089cb012a276407082c713ba0db423b89db00ce275437786d90aca02cc4e981c5038e25dc20c89130c4e1d6c3f5876301d20c7c223847f066e1ec20b0c09513b2276c2aa834d07b5038604a89d90fde278204ac9db00ce2754070841b01c221fc10a845b13b6038423b816100ce27742b282bd060e0e54107845101d20fa422384411396084c4bc829105260b445dd89cd012a1d8c1358a91156a051c3a881dd0a79106e43f8571057a11dc03389d513ba0db420d87e3038a071c3b1850e883711dc15e89dd06da12ac2b2830707d2111c074820f02c2019c4ea86ef0dce1bd424b8441139625e44148291052622dc20d82d11776014421985a90fa217cc23f441b93ba10344a6820f06da0af403389d50dde159437a86f9139625e4148829305a22eec2198437139a252425489d30a4e0ff40d3841a8ae327844c3839512ce274a255c445126e10d224bc9dd0eda211c3078a228883275437786d90dce244c4b7847f0881111e3c5850e8883274c4c987510eae096c13085f9097e283419443e98f7e22ec4e540e987ee03a21cac565057a0c1c6848d9708ee019c62989d513ba103437786f913c238d431f87ef1006382c1b988c91ab22ad44f186f1139a2dfc4e58b691a3a08cc4b6812b0426185457689d3187a187c16a8c47148a0fa210ac9db01c2085415e8477088a277449b8351038a071c3b1850e842b27844b389d281c3276c03389d50df2038423888a081c303844f089db042a15644e58563139a084c11989dd072a143a20cc3fb083224e21f4c12b0d7a02dc62582d503022a344c686c30d920e5c3828d6d13ba30142f48b2510de1a5433142cb892609f210ac9dd13c2019c4ea856505720c1c10a89cb0a1e1b6404b89d313c21bbc3c5829105260b441a88445122611fc165875113260fdc5d942cb93c617e431c85710aea1eac133ca970f5d08564f082b913ba0db403389d50aca084c4bc87bf10520a4414988b705a22eec10689cd0fc6149c11a854b109602543b4825904d62ad2107c2b904cd03864ed80e1041e0ae410a826713b6019c4ea86f90ec2274c4b3859e84cf098c2af8555139a272c4bc8291177508562b282650aba15444e689cb01660714564420f80ce27544ee86ef0db21bd437c85690ad608543b089d312ce14e44ba85f9041d0856335815b13aa15ac24b85690ec2203c53f8a18841f1a5c2d840e193b6019c4ea86f91141019e4ee86ef0df2019c0ff81bd037206ec4f089d301c21d8c5b589db12ce083c03389d3037a27840ff89dd037606e437c86ef0ec62dac4ed89670fde13f2107c9d909fa06ec0dc8763037a27840ff86ef0aca1be40b08807111e272c2aa876111a103862b5856913a6278407089dd07ea263a070c9db0ec2259c27340a793b6028e1fa898e80cf11dc05189e10dde159437c859713a6272c2aa855100ce27741fa898e80cf276c4b3876109cd008e0d38045022200ec01180668147277437786d90aca11c41b684530b2e274c4e580a305720b144ec850d07d218e40a381390ec603844a940a393ba159423885971396152c4e684ab047e08b4106820f042a10341b6815b08a60ea42f08a230c2e297c05384470686028c1658b0701220a44149832b04ce009c22044478ab603a2220c447088209a2051c9cd06862c1c0518a4c827f0d0c1958b0681c30b1c15c87de812f274c28389c6812b0b140e389cb06660a9c03f882912f6038404a80a1012d009e12c8027027d23464f089d312ce139a436c0a714151bde3ed88e68b270ae423785928ca7277c145851281bb194c436849301b91bae37b86eb09cd078e049852703c51e366b08d7b0e3e1c8c39b878d11a1298e4e68231045a2fec2d949e584062ba411889e513a9285652b8857973636322a6c9d711d228520bdc9cd10ae))) (q (q (ReplayFast.packedGroup 6 0x1af613c86bc825704ac348415582aa2742376ca4913d102ee43880ba810302044ea405b80b627420cac1950de911260b586ec8027004c2244a5194a2143a2cac1950b290b4e52482d2837b06f44ea48db91b62762526ca4d13bd00460e38010898313044e8441b8836277a27acbc713bd035e27a89de8187035c06143398672275a036c06d139514c629889de944f2a1c4f0464b868e192a502ca05139525ce4b98a2683c31ffc0f0486b9746277a3fdc23314c5151643589e08a3314644e643c58a3e151207ec051046203f41e246778ff619da00fc01f13a12aa65bb89d4906f2d7c4ef465d8cba20da4d1c0ed13450b864f0836905c10b5663f82790d7a02dc16a8aa915de2d6c5808ad893571e1c4d54039850a11bc01c4b01980a27444e68b7f12da2c92220cb8905522aa463f8aef16b62c042208ad8961f131412d482b900a20aa585cb5b15dd2c0662689c895c704ac35e4ad9989a312458d493986da24e243fc9d518a6187c43f4ad78106039a554c00b189a1b1254ac9cd16fe25b41be4a8594ae292a18ec89709720c7230dc173134917b62f6861a93f7347469289fa950310344ee432185160c822bac0eb0aea247a386c1430e1927a63f388bc8c372f344f441998232047c30d819884cf11fc133891e94ff1ab454a4a738dae00b20dec9d1045a06f44e348db92ee236a19ec9df081a0cf2529c9e10fde261c16043b58ac626841da497992f22782526c3f50c69215e6ac86ad10ad11264e580bd0891151628586b710be1512522c9cf0b9b23b44e841d79bf637f447f8a55139a24442d981d7060a27b42e689b2947b20940ba4a318fb62e121edc3db0809106e206841a9453274455987b294331c3c2868a1c8e4311bc1b68436882b2744027841511c51a264f0880511410046009801108e61c8233bc6770d1128366f68d790e3e36443918a6906fe28ac52b852b1b1623bc1474337912e29ca05dc337112e02ec4e54a0992ce0d424c4c7e717d90bce6ec8ddf13122f5459e42ed85e60bb4559460b850a11bc1f544c1809e130200fc01f00360064206860a9403277c2378a768f87276c2fc87c2938f27444ea89dd081a02024d7c38508f60d7a468c9df050a23424d1c11b15ad25ee4f087ef08b125e61b68802829728ac0a5457393aa114c2b94975930e2f4a4b7c373185923964eb847711c9218e22d898718111f8619b88628df727544ee836d01010b863bf82e088132754342872d17f9089e11387e08807100c20489ea8393276c57181c90df6191220fc37308b6107c160495b964e276a4a9c95b10dd02064e889dd0bc21234040805a8d3f1a7c6c0470386662ffa37fc6ff0e060ac469446298d6a17fc41486288d1730f40c04187830e27722dfc2790d15061e0c389d28587149c45a85be830f061c4ef846f0a1e27420c3c18713aa1f9c4ef4187830e0b0c4e889df0a1e0aa449b42c388ea28dc5cf42878e1e14344bb839e830f2aa459d818685070a0c14382c2929b115c48948e78d6a1744473493785220a4c16143398ab21d32174c9d901060bbc19c82e883b7116c0ed491f88fe239e58a891889930ae426448e393a2056c50048df931a1c1469484e31685167e53987db097e167a161c2d116e21dfc1614899981a2d5a290c9cd156a148412d42c596b62a341628c7e8c9319244ed418793a630f45d38b3f030e06f463f40dd93b2144444c80dc8cc3259c33089dc91bb116c4038421159523464ef8477135d0e0e23c8477070504a610d812915c91e4e38987931385232e4ec87eb0a2121fe6308c76905323dc47e89ec8eef23bc0a941799bf637f441088d502f219f2332cd1d0c2a2d8231cc0d1019e0dd2061c0c313a61c3c33284ff0bfe18e238cc9df06f21bc207dc0d901f5166e286859a83f307e44e846ef93a6199c580466b8e32265c3ae40fb81da03ea263c57f105108064e683c50b6a024c26341f982ae06740b7864c82ab05543bb816f033905664ee86ef13a2277c33589d5040207f40fc8835081a290c1f38159134a05bc4e7406d93a627645ee87de80b727540ad893b0ff22f9402d806c90531c3c34b4247848e264a40ccd811b060bc459487e48cd727742b282010dde032c1ca80cf03f2277c33589a313a1076e0ae81db142520463ab8992901f277c205880e8a27277c1458512901f0a2c279480b8e1e025a0d9c9d50e56149c0d9467b892619ea404c61d11c5200e4f0845308651f264e986670b611efe0d589ce8eeb36041788d828ee301440ae8a288df71d5c13045c7939a171c45485b88c9319145428648895727844d087ff09551bd661e85948ddf277c50d89dc8db320644e6469f8fca360a34bc507162d1a4e28382608cd701444e041b1836227aa331c80510151226093808301b5110e4e881a709110d4e4d88c3d0d2a09e42218ba713a61a7c1a986bb146200140d7464b939a22dc2938a9e8c2f35b430e8d751b1e362c2f9ca6914ae173e1dc8b1e8b5328f41e083c713e9167e54b87aa8b2f2e0c3e8457182ca0f140af826085af0b5c3d5453188de2eca255c79d13b9125e61e89d318ba1a4c62a8441973e2cea1bdc6bb06f5106e1ad8634829737cc39c814a84a31f2412887d0883325946ac43e986e614c2025c9d100962c4a1f0c5cf0baa221a1cac9cd116a0a8a1c4c2b90ee10dee30f8a3113aa) (ReplayFast.packedGroup 6 0x1a6118849113aa1cac4e6840d00d213dc0d3886f0dc631fc6028ae3181a2d0c4d8887f16b6187c5808c5306da1b7c47686151ab2382c40789570a0a166c5268d1d1a1203146ec8705160a2fc42718b9d17421c5c6bc8b4d1b1e296c1c88d111a4a2d546b08d751b160edc5158ded1be61cf40708a87061238dc4fe83cb0a5503866cb8a570e7e1cd435587f70d4a30f45a440a1869a09dc070403d9bf637f452a88ff11c100ce4e7803313b22a744ed89df07ea263c4ee4033939e08c402883a313c20ae44ef89dd081a2704248836d09ee27540d2872b139a0904050823113be01444ee849113aa1cac4e6840d0746278401e80e9088e0db44e082b9111a0434142830906321d8c47385ad020619d401987e2821b27841b6895681430cac148876306ca0c8c019810d0206028457384350896156c1f3432b881a278412081a9034a0db415c8939064e0fe4195859115ce10d216cc28b144500f64e789df0746278415c823100a2276c26c8ad106c20fd427489d50e5627344ee840d17c613dc21c8451059e00f4019805f074e040c1cd8c1b02da0b62191c9e1057210cc217844b087a017c19143a3939e23b430a8d6d180a16bc5718c0d168626c4005823100a22d8c6cb8bfb13b637644b389df0a6e2f64230837313ba37b420689c109220db41b784f7059e2fcc03489d5142638d428d84e70a8a069c1d1861f139a356437488071c1621bc6fd886b18fe2fc46848ba1169a0bec68e828b165d2f6611885370aaa15443728bd888c308c40288bfb13b6277c4e78dd916c6365c47686151ada301400585af15c630345a189b10d8a27746f6840d092213dc5f9806913aa314c43f81a70a86187c415886f13222fc43a58ba104b62d34131811d099631740588bd7072e382c4078a7707ce2f4c68e8d0907ee05cc3828b050e9e2f3c6ac8717173a1c8c6bc87371b1e29a45158df30a56380c71a85ef002209cc63f838514b611825ecc53909522f644ee4bfb93be273c1fa898f13b9297e15c843f14bd2fe65aa89e692c71c3c4cb89630eb92fde44987d70f552fd6254853913ba09942cd4b638ab22a1e4d08b6285072c145d782831a110c8e60d83228693315462e8b8d150d0906228834904812fbe6888bdc97d7133c03741b19b02360c4a982f705e206c22e7cb4d0b9d2e962098ba48b5f2dfc2d78b7c831f063c4c94be396d627043b14bdd95b22bba5ecc543081a2fca5e9c9df13822a0c3b18956971b30f45a4478d9ab21e32282c9df06da14122cdc9df13822e3a0a2c1450286166a1a9c8ed16fe2b8c6068b57139a2d6c5eb8c7f18ba11c45dd8b4d16ce1a32172cd631af2052a14bc70f05ca0a5c2228680823f2dfc0958c3d188e31744e989cd06a62dbc08f81ec8c871c4432145ab8f0a1d2a280c5ab0a02211441c4b638ffe26aa53fcae3180a30324acc7ef12b128b66b6861d1aea363c6c58b8c93d72d8c6ef489d9af228b406645cf98ba026a2c8c451089627aa0a5c6ad14fe36441db83910295125e6c88d8b09c20edc2e7440798fe27444e788ed05522d3424b809a85d7101c4ea42e585d6282c17289cb0926227438785908327064c4f04bcd90fe30fc0c04a2393be104c279459b8e1e166a405c80b13a51fb60ab8a228a2f072c42a8517139622dc45587ed139a2f1e57f8510978b1d8c2874bc393ba273c4e8846f07ea2eca007c00f0efe04e2263c4c7139526ae44689aa977f1cb43a64bb982861eb25dac2310e56080a104c2090c4929fe53f885680ef1cac03b4ba7851a273a527c37306ce293c4ef4a09888a28223a5c7510e9523d647a82608e93225c3a44ba38cf22fcc3414b9f850a2f0a5cdc96d06fa2d0c5ad8bd7058a31fc62e80b317de1a42210ce37084238d25c7c46f0bad2e266fd88ff1bf9182e1fd860a970b2f3c15887148a5327442f381a7046214a43d94b839bda213a577cb9d15de0ac61588d2496cb21bc5b247e993a627642868969097e12e41e84021934e008456346758cf22fcc33a45d793be1d8c287409f837e08c43f4409d813e027213cc2790bae30142df4ab18a4e2ac25bbc9d7019608cc1014b1f9bb235e438f872313b637b46ba876b109e29a46fd8dfd11de2c7c3608b62813730f404d89d296e32e745068d751ac22d546928a451a222d245b7409b9556298c30f8c55169101d604d807507550abe1578992835f1a940d78b4896c7295c0a98d8a96bf27345be85c90d192d0e5ab8907025527265a489070d29214e28e8852931327543bf8bec8ae707042b942ab8126149429189d51312273208ac87113910276155809d02292cfe2d98137077d2ac645a8ab0967b16fc5a44b3b97660d9c1fb85d1166f1d6c44487b0965328ac52b82f2964f31745eb4b2588b6114c2a24afb95f6096a591c66708de2f540454b15807a2d8a095c12b0bae30145d04b0b953a27622e6c691169a17345f74a9d8eb625dc54e87de96031bd443886c510fe2c2a578c6f510e21b144e48b0a8f271e4c4e948e78d6e239a1becae306f92bbe69f8af093cf34fc59b47159a7e1c52354cd3d166d0e3e1c786a88dff279c37f4ad993ce34aa4c6c98d0dfd2a364c68d2a950f31d45464a6398ea2cfa4f4cb89189526c65c48c4c80172e2400540b7816e312a438c0b718991bd605b800a8d2b26c434a46919362312213cc2790d21)) (q (ReplayFast.packedGroup 6 0x2ca22d6c88b12e50526438868b0589050e0a481430f4d159e058895305f5147e05889b3034e10bc1c9443f9bf637f452a89b311fe249a1aecb3501b204a2088c9cb12a60a3c08885ff0d6a270c389867a844b0d7421f84c912ba089226dcd6d17ba35846bc8a2d17150e4e35b8392891337643c642818912272a112c3f1044a2192081c9df0502040a228cdd905f511365a68c050d190236046877280ef01dc4e641a1881a068221bc40d06da182a219c889119510b64ea86590a3e1adc33a43fd889a10da038c07113b90ec64e5833309e618d4148817302de05dc09c83ce867704dc09a8706861f30f419d42e58d7a2d5c6028c0c83b70fdc5d941918cb2259c4d08a16823b1494400867f174501c64e7807103221d6c4ef836d081a2ecc279886b149a0fdc3c582c70cd219640c8875b13be10344358bb307ee0db4279878b058e194c526807112ee272c028811d03221d6c4ef840d10d62ecc1fb836d09e61e2c1638a4d00e225dc0ed8453069e12345448aa10865076e6f681910c3a187c3ad89df081a21ac5d983f706da13cc3c582c70ca618545268dd91a12347447680711aae382c5b486bd1396314c0ed87ef0e96250c4648aa117d626cc4e68b7f152a25b40598b4318fe0b54438870510fe138c5cd8b05173a1c6c17288ab07610b966cb87230e6e0ff452d8d111a4a2d546b08d7b1b1e29a45158df31c0617bc1398385168e17746ff8df11bbe295c6c58d6d1ae9076e5b486bd0dea187c62986c91bda064430e875b13be10344358bb307ee0db4279878b058e194c30a8a4d1bb234241fc83ef1a3a23b40388d5712ee382c4e580511c6e35b40ed81470bfe17e446a85af08aa2fc46fe87e3085a18bc13c844b08a221c4097887f0dfa1c142718717061e27345bf80b30d222e6c63f8b050b5a296c5ce8d1316b21fdc17241db93be0db40c8875b081a21ac5d983f709e61e2c1638bf113be0db420684f30f162ecc1fb8a4d10d606443ad8977139601440ed821f02fa2de419485af10b61d9c4b587e3101a145a0edc0711aae194c30a8d1d16d21af437a861f18a61b244ef840d10d6342413c887110fe1bf438284e306da35b471b8a4d1bb213cc3c58bb307ee06443ad89771c16272c0ed89cd16fe02d44b680b317361a4463f8b0514b62e746888d2516aa35846ba8a0d1b2e22243f587470602136a08ec53d104a159c0a385f908aa2fac2d7862f139a1f8c57d811d107a2c4c3dc86308cd32754229836d081a0d3c550875b12ee123454484338eda25c43e5845504c211fc24043fd969a301434643b1943e1cca187c66915610b1e0a48bb883b70fdc4bb875b0c5a19641b680510e5629ac554843308aa1f8c16385af061e05fc06e4071939e01440ed89df06da103452683fd00e1076e0ed89d48323277c1b6840d032229344e741db93be0db420689cb176613cc28d829103b60d8a0c8c9d913be0db420689cb00a206444ec82b91412277c26e83b113b20ff44e743b193aa1b7c4e74191939e2ecc279851b00e20a4437189d480e3277c1b6840d139601445d984f30a360a4437189df05722ecc1fb840d06da064450484dd00e20ec434989cc8dc70d8c0edc9cb066605bc0bb817303b50ec63958527099a183c41983b08dbf277c4bc845306da10340288bb309e61a4c4e684cf0ec20d8c132816f15221d8a219c72b0a4e06cc41982610eae1d9c426862c87fb0ff4229807087fb277c206836d09e60a445d981910572282426e84331286231c34988c9139a01444e5851b09ba0ccc206872b0a4e2ad41fe877902de05dc0ed469393be0ae4390843b081a0db45d983f907de272c19980b5048227d44e1808300fe2f140ab864d029e0ea40a3879304b9076e54883ce80e3277c206836d17660fe41f7819109ba272c199844b08a201c44e680b513ea270c03f8bc502ae19340be817f0e8901c6028872b0a4e076c26681b300e2196c41983fd04c216440d3817702e60014197825c87630ec432ac9710f7918c6518897700a21154317825b023a243c44385d10a3e2e8a317c5030fe219422e7ca1f15f1125e6ba8ded0d56052c24b8dfb1bfa23bc36081528b5f146c5f045ad98a630145e540f1939602d419982b9160e103427b819b01e2055c0098ac88b37054c437803b155914de55c82190759146e14987808253272c05881290b4913a6028840f059d13660f28c02898f252c48f447d86ba297a230c9690fde20e221cc3790ec61e02186c46f061a0512217c05102ba066a1d3c38101350e8e387869314390e6e6068b42869b1bcc46243499b06060a195c105098d0c8e3598684861b199c4f0420d98aa173a0cbc691120e2d320c1c11515e22d6c46f414597aa11dc32b410d971a1a92081cba513bd038611681590419029e034861f17ad01a65a683488067014411880330cb227544ef849113b900ce019806913c2277c52480a70dbe04dc4e780e110562c8c4ed883713b90386118805113be275424889dc814f00cc5ea89df149211dc03489e10e1e19542aa85511646276c4e7883713b901a6019846f13bd00ce1188051139e00cc37086df026e277c03489e113ba12444ea882b0116029a034c9df139e00cc09b86df1ada16bc118805113ba1034248836d13aa1cac0348897028a0c3423e8631176629341fb89db0c5e1d6c4bb8183032d) (ReplayFast.packedGroup 6 0x149c41782610ece079c24f89410952085c12485f913ba01c433741118ec2294a086c03f099e27540088128807f275401f89cb139a02d400889e1130e07844ef82d901e30dcc2a2403f939e2774008803f021a277c08e8d5913aa27844c38d971a3a199c71a8051081a10b430a8ded13be10344358d0913960ccc4e680b5003e0444076800302a60fb4078801d166904464ef840d10d634244e58333139a02d44ea89b3022203c2094c9e10cce1a24045411d807e272c6b68d9711da34745b486bd152a027c4ea801113c2259c71a84310c3a294c4ef8e0b13ba37b41b9896f149e1d6c20680710f16342431a8dd90c2a0fdc16389b316d21af437a8c5313aa187c364887110fe1bf438289cb139a25b45bf8c05182a2d3462e8bd7160a2f3c38b87230a5628ac5348d8f1af21aa45aa8d251a222dbc5f8869a821b00fc6cb8d1d13aa00444f089671c6a01444ec8d5713be1d6c30e898714a627746f6837312de293c206878b1a1218d4216861507ee0b1c4d980f196d21af437a8c5313aa187c36489cb152a027c438887f0dfa1c1427180711bb2382c4768c05182a2d3462e8bd7160a2e7438d87230a5628ac5348d8f1ada35e2038c9df081a0d6c526403f93aa00444604039821a344a008c9dd13be004403881c103862e3a008c9df00220a2c28789dc8023277468e85051a1200e44ef8b690d7a00446028c0d013e01c428789371a2234944ea861f02920a0c30a8b5513ce21c434586f518a61b241cb86ff170a2ecc1b68a6b099a365c70581bf007e27646ac8d611af61dac38f8a69077235b46ba80f107ee2754293872b037e259c21180e50472261c0ae8833144209841c386551292079a078ce3706fe283452b8dd91b161324147845b036500fe6f68d1d0a0a342401c89df16d21af40088c05181a027c038850f126e344469289d50c3e0524141861516aa279c438868b0dea314c36483970dfe2e14293840d14d613346cb872b1c1606fc30e871b007e35b46bc8d8f14d20ee40788e3709b614ac6ab8a2b057208946ec40f193aa1fbc4c388a4807f00fc4e7409f97d209e201cc9dd0a26273c4ee8071037e00444ea872b13be1334206803f16d21af46028c0d11da2d5c30f81491a3a143c14180391ab2141430a8b9d10e21a2c37a8c530d920e5c38084e317660fd46ec8d090f0e133c2b18e0b139601446f68bf1030e16fc6888d2516aa35846bd82910a361c7c1688c3d18fe2d2435287f7029638dc11c809f0e96261c3008185023a096a01fc51f13a900e64ee89770022277c4ea872b00e206fc1b6840d176614143c38b3b07ee0fd4444875b0f621ee429387eb0d0a0fc4418815d16661f2c51040118022277c02889dd139a08ec2484011939a277c03889cb007e00442098c0f0516109c279401193ba273c03889cd007e004463f89df081a0db44e589d5007218545b486bd16fe2a545a1887110fe1bd436282c5072e34244c68d1d160a2f3c6cb861f18a623b44ab8a4d126e376461e8d111a4a2d544f380f11a3a272c03889cd13aa00fc01c8d0913be2dfc5b486bd152a2d0c1b68957126e3444692887110fe0b14582861516aa279c2068a4d1bb22ecc1f783f9088e076c12086f50d8a0e5c4c68bcf016a365c70581bf00a225dc3ad82c70c3a1c6c39181f516f60ae419982dd116e0d0c6b6895d1bda04a46bc842d1b1e29a4515852b1c6e1fbc4168315155a209c5a841f58c3a37646ab8d611af6363c5348a2b03ea18743ad82c712ee37643f7823713661ce46f68df31c0617bc1398385168e17746ff8df11bbe295c6c58d6d1ae907d671b82f314ae362c6b68d7481e335646b08d6d1af61dac6ba871f14d20e445158235139602d44ec8b7b06860ccc4ef836d081a29346ec807117660fe44ea8039088e076c1208d971c1606fc20e83c91396276419982b9016a014400182c7003e03c412f81f507d90f2609487391bda37cc09481110c6508d671b85af0d4a2d246028c1483eb0bb45054039816a277c01c859d13b900fe01f851313b90646684862b0bf6279a008c9df038a07d41198011171d018e35289b30fee052a01fc0511396273c4ef851b1a3a01c45bf8b690d7a2a545a1887110fe0b140c38baf007e18540318d59173a276437a86c5072e1bfc5e78bf113aa187c62989cd12da382c0df89dd1bda14142878bb3081a0904684829107ea0fe41f78d1105a230f46ec8d2518fe1a545aa86a51ac21fdc6bd876b10ae1c7c1c883b71ada1aac04f8e3706fe052c24b84e11bf637f452a8999133e0f2440c409f8f0e01444d081910e96261c4648a1f115a195c09b823117e9018e03889cb139e27544e6897711121fac3ad8831091e277201fcd1d00e22dfc5b489cb0d7a2a545a1887110fe0b140c38baf043e18544e689cf046a35645ce86f50d8a0e5c37f8bcf00a200fc6848d111a4a2d546b08d7b0e3e02d44ec8aed066628141e582b913be146c3c38bf113aa187c629896d1c1606fc4ee8ded0a1e2ecc206829107ea0b4461e8dd918fe1a5435287f7029638dc20e89a103221d2c4c388c9143e04743b08137013e007c0318bd2846b27544bb875b11121fac418848f13b900fe4ef89cb007e0fec19a823514022c5421c448f91121d6c3c381bf0a0a143c0ed8301058e2d44556848e8b5f277c705850517661fdc1fa88571bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc38284e31ada35e438f872312ce0ccc70588ed1bda196461e8c47016634443328d610ed635d45348a2b1be61cf42228d8b14ae1cfc39a86ab0fee1a945a48c050b7d094e387874b12ce196451a8097087211fc2c685870b16224c2bd888701d61a0441586b304b6132c3e7825309dd111600f859a8767004423c89d91ada0ae405a832d1ab2273c4ee836d12ae0a440b08c7f17660fe42068a4d1bb2382c03082410c2a342468e8d9713aa187c6298e37187a1b0c36484b70e0a138c5f889ef016e21fc5ad830905c61c3c6ac8c7f187a2fc44f780b710fe2d6c18486151a3a34244ea861f18a61b0c36484b70e0a138c04b835d0cca344452d82a9188d0d766bc871f0e4635646f68d610f1a1dac6ba8b3514d20be45ae42e397e2276405a8ded13ba2da400b8279188e02cc688866506ba1e32161cdd9169d089648989d480c32774008847913aa19645cf806113c2261c4b38807149e1902030c28514a100464ea88c108f227741b6880f13aa23044ee836d110221d443c84790cb2273c53b80e90022277420689d511820db423c89cf09e60c64180831101d229dc440887d10ea21e4441865900c20c0446080e90cb225dc3ad8b3710622d44556847e80c3276403085270e561414473843908ae19e2030c6151a3a275446089dd06da11e44e78a771a121034279829102c231fc30f8c5316fe2b8c37a86c9096e1c141208bb307f20c64180831100e237640748e0b134238dc44088750cb227646ac84e3187a02dc43f8b5b06122fc40958c47016634443328d611af61c7c165870f11ce10e413e8445092616241d982e280230b0c03080110b021c3c112450593aa1cac29388c1176600fc08b89c300fe175c0ab87b302e605dc3a242cb95c630f405b887f16b60c246bd896d1bda27744ea86590c3e314c5b48017003a1a943fb814b1bf62cd41e585a90d6e1c4c16589c2878327544a681b28647275432c832283170c144938494825b062c1e0812c872f34441cb450382ee05cc06d43978cca3582080cb690d7a30345ab887110fe16fc5a6805b1ab2314c62e89d50c3e2dfc34d8b6f0326347400586c9072e1c14271803902020c3e5b48d1d061d1366446891e8167296c0c380b318fd09c652a8b8904e2169226bc9870ffe14e212ec9e10cce022a080cd6110ae35ec3b5871f0be5023e4ea823b08a6056c20689890efe023c04884d90202283a035ca0300d609721bac9d91aae358430b42c3939a158c151408197aa139a03ac4cd0b860b0a02dc9d518a6187c593402993aa114c0ad877f17ca020402d8375005201d2264cc0511d606346348c6b013e1a9c3658254898f35846b68b1e807b272c4d9803d12a1125e44d8972891f25a413b411f83ce047a23ec1b7157111961fb83e6887f27643fa87de8873202c263442d82562d346028ba0884f12d43d640cd88de38d470580cc878f1e0c4d24131939e069410d8130831704b41e3812e811b08fc2068a890c6a0fe42d4402786b6273c0ad877f117a009c046818a87f71e0c55989a483d708ec35d8ad503d50fc64b386670f920eb424288f307db265c3cc89728793002c3628c3d13d10ec63918b5b0e6e0c2444e437f94aa0cae5c48305087d0c266848d1d0c2a181a179c72b0a960a1c021866c85a31c2413e42c78d9e00b2162c6d500590ac636a802c851f27344b68b7f182a2722141cd110cc90966143866c84af014424842498fba1f6c2fa8b2a846f26642d6421d87f2087211ac12b169a30145d0422591ce09f210bcbd510d507d60ae8a28827726745df41398eb21682080c25906f204ec09c407d9396152c080832a803b0afc4e4401b8d520ac44f34017803a006c00b89cb016a01f20f3cb950bbe2e4a0f0ca55171227b2022c04509ed064e68e8baf03c1053e11d895517510506239847c80732da413c85bf169a296c4ea861f18a600e44fd411d9396055c326814f0f4a0502078c2650a0609640a087c4813f31ac4d18c68807f273c4ee801113c203c43f789d9100e272c01f810713be103404f828b185622c4381409f8022277c206886b1a1201c46ec803f02b604744e589e101e21fbc0838d971c1635b471a8b690d7a014468e84cd0c2a3014563819b181a31fc0d3809f03da02c44a98b690d7a21c46ac86f51bda0bec61e8c46823b01444ef803f139a2c4c4ee40f1939e00444ef89dd081a272c01f810713c2014428d807103ce03c414582d912de22c41c68163150627c413289d90eb6256c2678afa81e3079c00889df13ba10344358d0900e2376402889cb0a3600fc0ad8ded020e365c7058d6d1c6a27845b486bd1a3a185426684cf14d630141b18ac7181a069c63f809f0162254c07889dd13c2199c3ad876f03261d844ce89970a8a2c9457d802d0e121b5408e40f193b23564078818283cf2734028803f13be2c4c4ee410d93ba27842de879d08b60ea2083c9df13c2259c33389a10ffe12ac33085bb08ca04344ee8a8911920c2418c840d143e18d44e789df13c2199c02883f9020e133c0c983630cc605dc0b983de820f2734083823f0b51078630a8b9c81e3073c4c380f1076104763e185f912b617c40db8b2b04ae24241c686a30c120eac252878b09ae1db43e98923123504364f089670cce13f201fc9cf13aa00fc395801113c2259c33384cd099e29ac08680e5130e) (q (ReplayFast.packedGroup 6 0xe203fcbf113ba01c46ec8e0b1ab22da435e887110fe2d6c18486151a3a2c0438284e31a1227544608241115602d44ec83331c6e30f462380b31a2219946b08d7b0e3e0b2c2828b7e80c727744ea840d04621cac4e785e70bd221bc01ccd5900220a4c4ea88c112da3014148861f16fe2b8c6068b4310e221fc62983530612185468e800b0d92342437e870509c61c6c0b08c7f11da27740028e0b00e2376403f89dd00e237644ea88c11c163564008829312da3014148861f16fe2b8c6068b4310e221fc62983530612185468e800b0d92342437e870509c61c6c0b08c7f13b20874476840d048237b40028bf11742018c5b1803880c727740388dd91c1623b43c38d09016a37b44ec83331ab2275430f8c531c6e30f46238a5b1a2219946b08d7b0596223404b8b490b3e018a03fcb7f1bda35644ec89d50c3e314c3878bf10073005c18780390796358c42b8d7b0ed60edc1c88a2b0e6e37cc70185ef04e60d7c5a385dd1bfe37c46ef84e11ada1aaa008c9dd13aa0a1428788c0800b004423c89d513ba0014145806113b225dc03f847913ba144c002407f92de294a030c28b081a1964030836d101d01864f0898712ce13cc0b1837313f21902002c9dd002211e44ea8005139a04e44ea8005139a2774206801108f201fc3c5878901ba1e2c19984790aca157455f8061155d03761ca84f3116201440b189f10f02273a03fc9dd000a03744ea89cd0e56149c45a865900fe1c3c2a58a9f102616042c2858704ce1ad413e407f93ba00144ea89cd0e56149c45a84790cb200fc1ca89110aba157c03f898712ce26744cb80e50e961d8441982950cf2148424a87cf0d7217e418289cf1212093c038864680ff00144ea8479007e0e5436b86f30aca273445a852712222774199872b002219644f0836d05720f044e7813108b6115c224849508fe17543e889c30eda01fc0da8157178904e64ec81390a961b5c01f81a3066a0a144e6876f12ee11e42b2855f063e08941428a50844b04444f041a3805a277423c89e1088e27844ec897713aa19640748225139a22d44ea85270e562764488815f12ee112424a415f82be068a10bc9d5139a149c45a8833052a12540d1c8a7107904e64ec8977139a1cac29388b5072a01dc28c803f0b0216142c382871432115409c4131939a27541ca855d0aca22d429389110e5619644198295092a1f4445385d50ed20a6c4e1826b00fe2b2206ec40d042e273a030c2bd13c2261c3b08544800b277420689d50cb2018409889e1130e0c8c56d8373000a11e43c584f2800b0014387802c800b11e401f83730eb6259c4ea8987016a103432c89cf00e2119406e8373081a11e44ea8967139e11943ad8659058e0f14218833306e6103423c846501121fbc3ad8987016a11fc41e87b1103621442928761096a20b4130856d000a0adc0d181570f65037606e85ff0c5a207c16340dd8fde2a8446488c70eb6265c4ce896713aa196423f8175107a1f3c448804101ba275425a825b14e6197206ec26108aa1d9c24080dd049e235410f86b30d0d0c8e09889e1132e26744b389d5130e018405a89dd081a11e44ec833306460b9c1d943c58bfe2aa431642e78e1e27844b389870cb2094c51a809708ca2a5c484847f06e61904173858b11261acc37742e78f5e12e42c482e687672da409889e113ba27544b389cf08f22fc413c861f18a61af437a86c900e2376447680111ada35647058e3500c218546848d1d1b2e196461e80b710fe1bf438284e3188e016c62e8309078619946888a5b16de31fc5a486db13e6244c45a83b2878735646b0835d1aea036450643b3802211e44ec8d6d1ab201845b486bd016e21fc13c8c4700b60c246bc8d1d1a122c146298c5d0c2a275430f86f50d921bf438284e313ba103405a813113c2261c4b383330646273c00b803f00e237647058e351b2e19641a880d9105e2dc439589f286a337b44ee8b35092a2d3c001801f10dd0c8e4f084790f162abc40382c106e613ca098c06113ba11e422380e913aa0ecc12c806107661d6c4bb89cf08f227745d983f907de10341b68a4d088e03a40448241016a004401f8351078a26744cb894512861edc55088250c9228f4163814708fe09fc4488509107a1f3c2b6832d0082093c3e8813106461db42c883c315d50f161a880610c2a347468489cf08f227741b689570522058463f89d50c3e314c5b486bd0dea1b2425b87050766382c0088d971c6e2fc413c887110fe2d6c21a8a5b187a311a12cc2590e9e16141e244358c3a355c27183090e363424688866509b50d4603086151a3a34244e7847913ba0db44ab829102c231fc4ea861f18a62da435e86f50d9212dc382803f076618743ad897717660fbc2068a4d088e03a412080b50022365c15c833305ba005c196856d1ada30f405b887f16b62c145e7821b133a265c4a28943086213e44128649029a0b1c130847f1042224451884b3049e0574191421b802e0ae44ee8bb307f20fbc206836d149a376470582411a1202d46f68e37086a0d442258591030e27d410d8d1115ca199400d83cb13fd0ece23c89dd00c2111c07489d5076626744cb825313ba10344e7836d149a37640088d971ab2018423c89570522058463f89d513b20ecc5f889ef16d209e4438887f16b60c2430a8d1d1a12187c62986f50d92) (ReplayFast.packedGroup 6 0x35e46c786150c3e314c37a86c9096e1c145e787171b2e29a41dc80171bda25dc32c865d010e087c57683cb0e6e01fc1df8e0b00e237645a78e3714ba10c43b08133107a1ea44138730810f005c4ee8c7f1bda195c313872b180a2cd45bf8e0b00e21cdc6ec8b0d00c501fe4ee8c3d16d2365c21b86151a1223b46f6896d1a3a187400289d50c3e314c3958c0516fe0e3c6b186bf1b16295c30c8df31c16018e6cb89dd086e185468488ed1bda25b468e8b69061e30f46b185eb054a1afc6c68a8480c30ccc4bb86590fd6222459b883116a22ab423f400b93ba27544ec800b00c2144c460403985160ccc1908087118100463c58787064d002e00289d50016273403189d50c3e314c0058b7d15c61bd436489cd116a1cac29389dd1a3a27641998d59000a0db44e788ed086e3424223861501d201fc2b185650a96157c0ee8d97007e31fc53f852f096e2d5c382887109c621fc5ad83090022087c36987650e860f2c01c89cd13aa19644c380e5026100e671b8c3d188e296c6888665007100464e688b513aa1cac293852f06da0ccc32c863b00221484135818515921a141c980130d6a175424a407f8572273445a89d50e5619641ca8077158a00fc2e085850e1e0f0444340638252133c2af8394807337b44ee8e0b00e21222008c2b9139a22d44ea872b0cb21da43e885d1078209f40b5847e801727744ec8333000a275432c80b50022025c3c582850522002c01f870f00660cec09480e901821d340b089ce8017275400289d9066602d40088097050a18546848d6d1b2e25b44ee8d1d1ab21964031800b01ba275400289d9066602d4008809700c60a143c589dd01d203044ee89cf00e2376470589d5000a276419980b50022025c03181dd18fe087415c832d081a090400582850c2a34246b68d971bda34746ac86590c3e314c5b480170d7a30f437a80b70d9221fc25b8b5b0e0a0c242718d790e3e1c8c03f8d5913aa00144ec8333016a004404b82850c2a34746848063139e077463f861f18a62da435e86f50d9212dc38284e313ba30f405b887f16b60c240388dd91c1623b4005878b1ada365c32c8c05003e30345ab8c4714b6344433283c31c6e259c3a5859b007208e40c28ab480ff18ec10f8aed17e20b8c1e582791c6e1cdc623896714b634443328d611aea1dac03f40dd93c238d409489871c1615542af882f139e2da45bf88ed03ba01c435e837d168631fc16a8dd910e21134382887f00b6296c27183091a2219941ae40c18cb21c3c060400b93aa00144ec8333016a004404b8063050a18546848d6d1b2e25b44ee840d1bda34746ac861f04621cac3738c0516fe31fc0058ae3181a2d0c43880dd13aa00144ec8333016a004404b828500c61cac36682310f1627742068659139e007c2f380e910de030401c40dd9c6a04a47058555139e2da400b801f0bce01c460a8197079621bc22840c18aee15ec473827c812f0c9c55e82bd1141018e031800513aa19644ec89dd0f160a144e78779081a0ccc70580711bb2025c4ee89d905260a141488063139e01c46ec8e0b000a275432c87790c2a34240088d6d1b2e02d42068ded1a3a0ccc6ac82b9048208745dd832d18fe1d345b4801715da2fc435e8279079630f44388181188e2c045ad80b30e0a0c2468884e31af21994171871f1ac238dc3918d750ed6259c39b807e812f278471a88a1130e259c4038a27105e2fc42b6837308ca03043878a35012e10e2060cd590c2a34744ea861f18a627bc37a86c91a1230f405b887f0dfa1c1427189d9002235b46cb80b51bda0ccc32c8b69002e2bb413c83cb188e016c1848d79169e0d44137859a812f11fc2c5818e80ff29a45158df31c0617bc139835f168e17746ff8df11bbe295c2228d8a80c727744ea89cf003e0014118840d0bce21bc4768d59050a185468e861f18a6301400586c91a121cac5bf8ae3181a2d0c438887f0dfa1c14271878b13b200446b68d971bda382c0388dd900c627744e780711bb2382c0088d6d1ab20a1430a8d1d13aa187c6298c0500161b24684872b16fe2b8c6068b4310e221fc37e870509c6007c0028231081a179c43788ed0e5a0a44149878b1b2e25b4074835317760c2463f8039092e2fc411a8a5b1a2219941e182531c6d018e4f08e35130e289c5f88373085a119402d83091af22d3c6fd8dfd079609244698993002d00e60088d6d1ab20a1430a8d1d13aa187c6298c0500161b246848b7f15c630345a1887110fe1bf438284e30e2e365c4ee80711bb21c8c149896d05220d4c1848d791b1e29a45158ded1be61cf45dd8c7f1c1623b40028b69182a065c61e8a5b051e34443528bf10cca1fdc2fb80c11ac2215c2708a4a80232774206800513aa1964460836d00221e1c01c803f0ab21c3c523888d135600cc383846511ce1ff41988684807300e44ee89d50a1e230201ccd5900220a444ea88c1139e058463f8063000a0ce45b486bd11da0b94438887f16b60c2430a8d1d16021c1427189d9043a34244ee840d048202d44b683330cb2382c0388dd90072158c2b5856916fe135c2268e3714b634443328d611af61c7c1658bf0807327744e789d511822ecc148816111da018c002833916d20b944ec8c7f043a004445580b5081a0ccc32c877915da01fc4c380390a4e045c307853f01bd00e64ee801f10de))) (q (q (ReplayFast.packedGroup 6 0x27744e780870112276400a8371056e002c26e84ab10e6185468e800506de1e8c63f8aff1b2e01c46ec8e0b1c6a3424476840d007235b46ac8c0511c60f2407f84b716fe1c145f882a9001a138c5d08309078608341414015939e002c0388dd91c1638d40438d09000a008c04489d9047e103401c8d6d0666356411d80b5101e255c1f38d1d052218543d180150622365c6f68c7f07f2269400f817702e621bc5f882a913de060c6fd83cb0b522b5a00ac00513b2273c0058957187a1b0c04482910f4631fc40780870c2a10341f383f907de34740388dd91c1638d468484dd047e056c01c8c551ada356405a800f1b2e0cb40f786c917e20aa425b89ef022a311c3828b5b18ba138c1848aab05060f0a007c9e1134219845b18a890752005c035400b93b20db40028079139e056c01c823b1766175c0058015001e15cc5bd816f01ee0682043c285067902166bc8ded07862d3c3328d811b06344414e886906f62dba01cc9dd139e02244ec807f118202d420680af000a273c01189d900fe01c46ec840d011200e404286151a1223046cb8e0b13c2259c4c38e351a3a196430f8d6d066635643c58291010e1e8c15e8acb18fe26144cb8c3d1bda0b9c3618b69002e111435e83cb055202dc5d540878f16001420689cf01122764042807f13c2259c4c388c1007219641998aff010e0dcc1b88a830c7e26744cb82e7002603bc471408793b201fc4608aff016a0cb419980390ada00144e7808500e237642068d091b2e382c71a861f07ce2fc44f786f5187a02dc1548c47012e022414887a318fe1e2c68e8d6d1ab237b404383f9047e056c206823b0fa212cc3b685a9159e113c0e68c1b049a156a057c8b113e1008e11d8022812f014447140878c2a1f6c3ee85f50acd021603f89e1130e23045cf82bd149e151203fc9dd06660ae400280b5081a0db4120815b139e087403f800b139d01fe196831f0dda10ec514400b843a1034120836d0572001403c80b512ae2ecc2eb86ed05220fbc0078b11087605f40bf87ff16c62ec2002c9d50cb20014005846f149211dc4f088c1025201844c389dd018e034c513840d06e6021c005846f000a27544f08987144e0dcc03089d90666277420688a1100e04a44608d971c1611dc63f86891c6a292432c896d016a24141928d6d116e01fc1b983d9139d01fe4e786150f1223b457083e500fe23b44ea846f025223046cb8e0b08ee31fc0308e350cb204d42678137180a0e0c5f88033020101fe5f8807f105e1cb43958c050202258c129407f97e237643c486151ab2201c6f68e0b12ce27544c38c7f0cb2021412f88d31bfa025c3ec87d70ba21e6c23f879901ca25cc60281010aaa1c2c09d807f052d025e30a8d1d1a1231fc4ea861f18a62fc44f786f50d9212dc38284e30fa220ec1548d8310e21c5c43f83b0810b1e240088bb713aa1ad432c8aa911fa23dc0db872d0e4a1a0c42384990fa2246c252891d0e221d7420b8085073d021e4e685270e56166407282390abe048c1868679062e2cfc31a813d0266273c388860d115222e41fb83d9048a227c16b407f8fca09d2008c789092a11fc213400b93ba2754005801105160014287806080c7217c2858aa111b61fcc3f0401193aa001400580610022273445a872b0a4e25dc32c89dd081a0db44e7875b086e119422382f3007e14bc0af806313aa273439586590bfe2aa4051862c80c7125410b85cb0726116c4c5898102ba06d43b687d104a212942ed864280c327844c3897a80233474005861d12ee275430f8c5313ba37b40088d57139e02243ad84371a122c2c30a844701d22da401f86bd0dea1b245f8827910e221fc37e870509c601846cb806300fe1f6c3ee85f5010e02c4550885f0a162e5c3f988db1c6e0cfc1938d6d05222eec63f8b5b061235e470580710585021e4ee89cf13aa196400589770eb6004458580e9007e018c388807f0fae1c241b6840d08fe17fc0438a4d0c59021e4ea8aa90e5a20a203fc21f13ba10dc22380b5107a1ec4020833f0c6e037c5d9811313ba111c044840d04820db405a83ef07f216a42c88597144202bc0ab845e80c7002c4bb89d50cb2018c00589d512ee196448940638c4e001400589dd0022273c3ad8437088e03a40308d9713aa2c2c01f865913ba10dc22380e90eb611fc3d8833f0c2a34744ea861f18a62c2c5b486bd0dea1b246848bf104f221c443f86fd0e0a02241b6840d016a382c4ab8291177631fc5ad8c3d188e02cc21a8e3714ba018c057845f084210ac0ab83a90239018e14889dd086e03a423f883d06da12543e884b50eda1d8413280f10ec6108c3f6406192ee275432c87eb111208dc2198747166e05d43ec85d10bfe10240db80711039004619982b9002201fc00589dd139e2754002875b086e03a40308d6d01120ccc05a809705222eec63f8bf104b234245b48279187a311c0598d110cca365c30e8d1d13de21c40c08b5b160a006c6bc8d8f14d2185430f8c530dea1b2425b8705179e1c5c1dc82b9065a1034120836d1bda25dc32c8e0b00e22ecc6ec83ef14560b746f9895d04361cf44ac85b711922ad45bf8c0500c501fe005861d13aa00144ee89cf0eb610dc07480611ada34746848089066602d404b8291177631fc5f889ef04b22da413c8871187a06045ad8b05188e02cc68886650036) (ReplayFast.packedGroup 6 0x273445a825113c21c44384800b0fae0e744ec84dd0e96001414982910f460aa463f861500e2376468e8e0b1c6a021c6848ded1ab22df457188c9156a0e5401d88ef01120af41888acb1ada365c4ce80288113009c387803f000a273c4ee801512ae0a4c14887a3081a0f9c1f780711bb21e2c16c8e0b13c2259c71a846513b2137404388ed000e35b4044802b1b2e00e2044c26f13ba056c2068a89075209ec48187cb04d2097c1ea83d3015221b203fc4e71572267436b882900f100a634f8182804f009c00289cf13ba00544ab829305221e8c4f0878b0e96276426e8007139a17e42ff82a9156a008c03c803f099e2c3a013c005139e277400a895705260a443d18007139a0b6445a80711bb21e2c2068e0b13c2259c71a846513b2137404388ed0052009c3b683af159e35b40158d970072139c55c8b25133a265c47c890311fe211c0c58910804f27343c589dd00e227844b389d909ba002c3ed85370e9627344ec89dd09ba232455a8023004d01e600289cf13ba00544ab829305221e8c63f8007139a0b6445a861500e237643c58d1d1c1627844b38e35010e34244ec84dd1bda35644768b7d15c60e5401d876d159e35b40158d970072139c59289971076211c023c1d7069100ee4e688b5001611fc28e8169093d00e63a589cd16fa232455a839518fe185468e8d091ab22b8c5f882a9022a2bc45ad87050612138c1e186651a2208346028ba080571ffc4d08602805300144e789dd002a255c14982910f4631fc16c8007139a22d430a840d07ce0fe41f780711bb234747058e35010e34244ec8ded1ab223b45be8ae30dea0144083803f099a095c6cb80330a9630141b1823d17e20aa44098ba1034e06c443889b3169a07b458e40278faa1f6c4b385b1075a12141f6862c804726743978656802b27744ec89cf000a114c00a803916d500564ee850f13ba1034002848d0eda276422985e10b26273c23284dd02b6001c4e6878b05161f9c1498291100622d43a58023002a087c38487110e1e00fc00582510fb61f5c1ce802b004e157c100803b000e0a2c4ee800502b6276426e89cf081a11942c98453091a1db43c587e710061d2c01180150e1e00fc4e685e105260a4410f800b0fb61c4445a82510e121f5c1ce802b004e157c1ca82b90dda10ec1d4821d066625245d9817b07de11fc4b880290f0609bc3e5823104520f4c12f85b307ae0ba40f181f3134607c201dcab90caa23fc125872f02c900e63f38388805f22d424c402b939a22d44ee840d091a1db415588051095009e19989610ec209ac55c83cf00762caa011c9cd116a0a4414980050fce276415c89dd081a0ccc0a385f906ee2ad43b180bd04ca0a9c12d8093099e16cc1ca8231005100564e68023007e133c26684c50029008e2d8874b139a22d400587db0faa174429b86c71192078c3fc8ab515a500563b08536801b356437a88710d8a342425b811516b62634271830907861994522820d1a21002e45a87d0800f001405a823b001625dc4e780890eb600544f086670fde2774206815b010e01c400689cf001600544f0866713ba021c038800502b61fbc3ad808912ee1e2c145800706e60dc42558a830f3a107c56d8a5305d6011c0158079004601445894023800a265c4ce89dd0fde1d6c4bb80b5004625f400289dd0fde1d6c4bb80b5004e1fbc4bb87db090a12943cf870910621f242ff8494804f1f44421834b160e29d44e180ef1625008e4ad882504fe00e458389c301de2c4a003c00513ba001c0288b12800f00140058977139e005471a89e10cce2774043828b01120a443d182a917e227bc4388d1d0c2a31fc68486f50d8a12dc3828007002e2774206846501120a443d18c7f0516185468e878b00e2376468480231bda382c3ad861d047602d445b88ab116a365c5ed810b079635b4048876304d630f40c08b5b160a2f3c38b87230a5628ac5348d8f1af20c246ab833315fe0b6c4e182770071001e017876d000a273c00a800b13c2199c00b89dd081a1194145878b00e21fbc3ad8977016a1f4412887db000e0bf403f80b505b6270c286802680ff2c2c55089c3092a124c5b640078516273c005801513c2199c4ee878b0fa21f6c1288005002e1034232863500e208fc3f7875b12ee02d4003875b016a0ccc5a08026800f2a8424a87cb1512116c2278b2112f6145c196899d132e001c1ab402f800a273c00a800b13c2199c00b89dd081a18d41fc83ef010e119414582910f1601c4011823f0fde1d6c4bb80b5075e2b3c24387cb089e2c94590827f119201fc05c8343065a027401c89c309260b6c0178651059221841668359056a0aca03fc3f907de0fea006c00d12de255c458838d15b62a0c4f8895b104a218c1328b0b1542011c01f807910e6004457d4079916e02ec4208bc680732f041ed866c800f001c2ad40278fae1f6c3f7866712ee2db423f84551062233424f8895073a059c168401793ba103431a83f907de08fc603808c802b00541b689dc802b00544ab89dc802b0a2c14880050fce1e2c00a800b139e1d6c0448977016a2774206815b08a603a41a7848d0bc20ea43b6808f00fe0964550803f002e08ec12488210fa2043c45b88b50211005e00b87cb0c0a05d423f83770fa2117c05d401786d2009a00aca77139d00364f087ef0cce25dc4d084fc8017)) (q (ReplayFast.packedGroup 6 0x2c6cb8b1f1ac219946888c3d074e30145d0400d833a05dc0b980e680170014003846f139a2784333847912ce139c1b989d913ba056c206800e800f001400389cd002a0dcc0058977002600341458413174e273c3ad8215071a007400a836d13b900764f0848b0cce040c56d84e713ba25f44c1836f06e2058c3d189f100c625dc29e85f9104a1dbc57d899108fe157c0a6883d058a007425a88f50bb5004e1ad89dc801b002c4bb801506e600344f0866709ce004c01f870f0059004e00a800b001a27844ee816306e210343f783730916001c4e688b50ede25dc009875b139e021c1c6882512b62bec131801113e22a82009c015001600344f0866713ba0dc41b9897709ce265c56d898312fa1fbc00389cd0f161d8c3ad89cf00261c240164013894a004c3e78909049e1912009c75b12ee0d5c1a588b506ae176c4f684a50396144432785d90025009e37b88a2803b1c2414f400d802a0db44ee400b93b200544ee836d06e2058c26e84ab00160a2c4f8828d139d002e00a89dd06da27841b989d909ba259c2738997133a12ac6cb8e0b1c6a058c1ad837106de00140ad840d0666001c4e688b5139e021c00689dd002a0db44f0896713b213741ad837106e6001c4e6878b0ec61d2c1328079001600fc26784cd0e1e096c2fc8536801701e4002801513ba0dbc4e782930f4631fc1b689e1010e1e2c3a583710ec618546848d1d06e6276426e896709ce265c4ce84ab1b2e382c1ad8dd91bda0ccc6ac8007139a002c00e85f905522ad4023401d8ece31fc13289e10e96185468489cd116a34744b384e7132e26746ec8ded157214f400e81b7004e093c3b388ed139a22d47058ded16fa2b8c0db8c05123630344908b57097a011c2a58a7d00fe004a013c7cd0dee228c3cd87990a3a0e8c48883e10025007663f861513c2259c2738997133a382c4e682a9008e157c1a6400b802a27741b689e1139e1e2c3a583710ec6001c4e688b513b20ccc00587db0faa00742fc85ff156a11fc545851d1376004a00ec9d913ba137400a836d13c21e2c00389cd06e60d6c03c800b12ce139c4ce87d50fb62ae401c86d707e1003638189f1071a26b46b682bd04c600c43c08037164a0b04028897d011200a43c280910bf22ae40138967133a265c4e688b500a225f404489871bb22df45718ab90a7a093c3ca8791011e007437c854b18fe2da45f882a9057e003200ec97d130e014447689cd116a2df400e89cd1476253c4f6808d0b69007600e8051139a02c419584ef01fa2ada00ecb69187a2fc46ac8d1d0c2a2b8c37a80b70d8a342409581150dfa1c142718c55188e317415f801d00d20c240424027805e1db442483ab122223e40134091939a096c55a85230cc616cc1ef82310c3500a64be89cd116a259c3a5800b00521d9c4248ab9122217e42ff8abb04b62ad42bf84fb01c5023e5ca818917250236422864e811327343ed87d5094a1c24393893f0892098203cc005002a27741b789cf05261e8c63f89d909ba0db425580870c2a34244768d1d1b2e382c1ad8dd91c6a10346f68d59000e2df457186f5139a2fc4154887100f201442668363180a069c5d08953016207b45a68d6d05f501e64ec89dd09ba00541b689e1139e021c3c5874b000a0dbc14987a30552242463f83710ec618546848007139a22d468e837312ce139c4cb899d0956365c705835b1bb237b41998d59011227644ee84dd002a0db44f0878b0e960dc43b18265000e273445a837312ce139c4cb899d06b61f543d0848500f22ae401c86d70f91022600587cf0ece011c2a58a7d156a1bcc00985431236248425e807f0bf211f203fc9cd157614bc3508608808f273445a8e3516fa2b8c1ca807f16fa2b8c41d8847008d01fe16088431092011e6b6804680f327342fc85ff156a0a6c3708570807326744cb84850fae259c01c88290e121f2201cc7d5139a22d42b8847f0d9e0742014c9cd116a002c3e7876d1092093c1d58911004f0c14595401585b227744ab8015004e1fbc00389cd116a273c4ee80871a121034232875b0ede25dc002878b05260a442db87a300520a4c3c589dd081a119404384530bc21f9c03c836b07161342014c07100721dbc267802917d500e601c876d075e2b3c24385a70f962c940088760807327343b7875b13ba103423285b7007237647058e3518fe0ed46cb87ef0cce22d430a8d1d1bda18744bb8b7d15c600ec1ca82510bfe23bc3e5862d1512074c22d8d6d055225ec42a8183133a265c1ab8d570e12208c3474079891a1db42f087ef0eb625dc3e5803b007e101433640398abe2ad4014c76112b5009e00389cd139e27742068015000a278424685e112ae1db44f08447116a1034232875b12ee0a4c14887e705c20d3c40187cb10a62c2c23f803f001500564ec8007139a277426e801513c2259c16c89570f1622d43a580270e1e0aa401f80290bf217fc55a80790076267439789830b7a211c2d94029804e1c3c01f89d913ba137400a89e1139e255c3c582d9000a0a4c14887a3055201c46ec840d1c16259c71a808711da001c014876d075e2b3c6b6802b1b2e00e42738ab9133a1b5c48180788053009c387803f13b2277426e801513c2273c4ab878b05b20aa4388870900e2259c00389cd00161f5c03f89cf13ba00544ab878b05b2009c387803f000e) (ReplayFast.packedGroup 6 0x29a404bc03f161a024e1af80919c060212047c717117e02363918a690e6e2c34044c03f1c06021e1c280858bde00e2041cd8b09c101fe30c873880f318646fa406f94561ce2035cd7b1b21018e6bc871c80b335e46c840578dea1b22023c6f50d8900fe71a85fc807738d435840399c6a0eea01bce370bf900c671b86b0805f38dc1dd402b94ce1fa2014cb8f13bd008e01189d6804b04ec4eb401d88d6090200bc74913b1005650889d68023004428a4013935a277a008c2790d21003e395854b00e900362748494800b00144ef400b86fa2d5a003cd0905050016002800708f211bc23b89e10cce259c27383731192231c4ee840d02b6002c4e7857d00e218d41fb800d156a1dec007806f00c225ec3ad845b12fa260c54487cb0022199c296877d0e2204cc09e84a5107900460cf807b002205dc0b9805700b20c0c06d890b112e12e409e821114310046003847908de003c4bd845b13c2199c4b384e7000a0dcc00589cf0fde01844ee840d0c6a056c008819f00f62c2c0bb817300b20b7a007c00708de2784333847912ce139c00283730016273c00689dd081a18d41f7857d1a1201c44768d6d1c1611dc63f8e3508ce11b44ec8d59001e2df45718a7f0dea2d0c43886c5096e004c18d830b0626365c6028017029e2da45f885bf169a2c6c5ad898d09c6007422781d9025e3154106818d17de344400a401d9a1223b46b689dd02b6103454483a9025a1e5c61e8bef1a2217b400a40179a1231fc57186f510e21b1425b89d9066635641fb88ed13ba056c20689e112ce139c46483731c6a30140cf81a502ee05cc5f88ba1169a2c6c5ad898d09c6005c22d844f0b7a2acc254801d13b20cbc09282e905de242c12f8359027a0aba00ec773137a0bb415680d4802f27742488acf05320a846988b05080e2e746888b61098d005658f862b1ac1004e005800708de2784333847912ce139c1b989cf0afa342423b8c7f13b2003c5be8ae30dea00140068a7f168621c436284b70666356446488c7156a2774206863507de01c46ec88ed1c162924233846d002208c40a7877917e2004c227802b11ba0d043c14013846a2c6c5ad898d09c60f746028b6916fa23b46b689dd02b610346f68e35159e2a241d4812d0f2e2fbc6888d790e3e004c1b1805105320a8436c8d311a4a1d0c5aa83cb1ac2052c42786a71b2e06344608c54802705dc579401186660014003846f13c2199c23c896709ce0dcc00589cf001a2774206863502b611dc524846708da067c0bb81730022113c01588dd06822aca008c07b01060174073859900b1003e002800708de2784333847912ce139c1b9800b139e003c006c9cd016a08ec00b834705fd002e002800708de2784333847912ce139c4ee815b081a231c46483731492002c4bd87ef08b6121c0868a890eda00345f588b50ede01bc31a83f7070e273c3ad83d90f9600444c8826d00d600ea006c00708de2784333847912ce139c1b98005001625ec22d8a8913ba056c20687ef021a018462a861d1a3a231c4648e0b08ee31fc71a8a4908ce11b44e68b7f047616a45718d6d0dea273c47683d903d618d468486c90c2a12dc38285cf1b2e003405a89dd081a0ccc3d9807b02ee05cc56b400d9aae2c2c2718b690e2e2a545a1811516b60c246bc83750cca34441068b0317e1002e002800708de2784333847912ce139c4ee815b081a231c46483731c1638d423b8a4913b23564199800b156a22d431a89cf07b201c4684800f001a0c6c6cb8013100a131429186890b7a043427d845b005205dc0b985030ee60a04017801c8027347430a8c7f16fa2b8c37a8a7f168621c436284b70e0a138c4768ab51646133c6028bf1072a2e8408a820d00d2064c68886651ac235b458f400d93b2002c4e7800f000e11e423789e10cce259c27388c9118e2ad445a8333000a27740ad840d06e6003440284c50a461a242de810d09f6116c4e1801d046214b42d985b9004a196c59c400d9ab2347430a8007149211bc4f0866708f2259c27389dd06e6273c1ec8d0908ee31fc4ec800b001e2df457186f514fe2d0c43886c5096e1c1427180711bb2103446488c7156a18d41f788ed07ca22d4199800502b6382c71a846708da2c8c4c884cf180a2fc41ca8ba1022a083403481931a2219946b0800d002608c40a7877d0db21de457b8133024e0f84227826f07522bf2009c9dd02b6067400981a500b2049448b400d93b2002c4e7800f16fa2b8c003846f13c2199c23b847914fe2d0c4b384e71192231c55a8b23099e0e5408a88ed17e230145d080691ab231fc10681931a3a185452489dd06e60f6468486f510e21b1425b870509c634443328d611af61c7c62a80711bb2103431a8333000a056c6f68e0b1c6a2e4c0068493010630f40098231029e1b645b481790029003633389c3001a1c3c0fd402f846216e2014c19d046216cc0288362803b016403d40158992052a009c9dd127601ec1e5802b1b2e2e0a007c00708de2784333847912ce139c4ee840d06e618d4199800502b6292405a823b002e2774333800d1626020c07f807b00562374192400b93ba002c03889ce8017356468e8615000e292423789e10cce11e44b384e713ba0dcc4e783d91a1211dc63f8b7f15c61bd415488710d8a12dc38284e317e235b44768e0b1c6a10b458d8b5b0612)))) (q (q (ReplayFast.packedGroup 6 0x2744074844702b610340828b6302f208ec11f8a290a62143c09f81f9184d019e033836d13a2272c2a58ba9138d019e4e68b13047e2fb451480f3027d009e03889da801b277408e89d3020a27444ea89cb0cce1c3c03889db12ce244c4ef89cb13a604744e88169020a01c44ed8017057205ec237850f052214c41fc83ef07ee3764705836d088e103468e86151a122d9c35e8c05017a21c4023887f0dfa1c144ea898716c6365c47686670e1e05e400f801d0242054c03389cb0b3201f439588b50a4e003c01382330c1e0032033cb7f0d1a2d3402d8b05179e061463f8a5b1a22001c00d81891ab235840358a6900ce08ac58c818280cf179c0fc85d706ca019c1e58d6d1aea37b406f4189912e1fbc53a881708a906160ac8227030704fc2ad417993961c3c4e68b730a9605e4408417f93be272c00b89db177a28ba0bdc43b08961c82082c9d708e604740b489d313a204144ef88b3137224544e6817f02f627720bfc9cb13b6005c03989dc82fb087c4ec850d112e1fbc4b4831d07a105ee4eb8473139605044ec850d112e1fbc4db821f0056128a0bcc9cb0faa11fc2bf869680e70ae406880cf06f227441168473081a26945638021117a01cc029843d00aa088c110817302da24e45488a42820b274408e89d3139604144ee817900e2273a0bcc9d50cbe28d44ed410593a204144ee8071139d04164e5811d13a2277c4ea89d3130e197c4ed89dd01b3275c23988b3139a275429388b5081a111c074817901b20414417897f176a2fcc2a78051151505e64e688b508fe247c4c98a670eae221c2bf8175899a16d42a789e4802f27642868016823b047423789de823b27744ef811d02bf274405189ce823b27440af816913be3014705808396ce1af405e8871008e274c4e589db0e1e2c2c15c8dd90c2a347468489dd088e25e426e8a0901d22754629887f0c4a252c61e861f0dfa1364336891f188e1c146cb8d5914ce016c62e84e3110e0c240f3800f02c22dfc391868d0106272408e415f939e057c4ef89d113ba275c23880a282bf273c4eb847302ea27644ef815f12f227720afc1751ab205a4017c9d708e6057c4eb8473187a35b47058c8113a6272c2e4802f116627420afc9cd11662742017cd1d0c2a34244ea861f16ce1af46298057096e1c1427180b710fe2d6c18481611bb2276c0af89d1180a296c0ab80070d4a35843fb806b005d05d64eb847313b6274c4e589df02ea2c2c4bc89dc82eb272c4ed89d313ba00fe4ea89d713be1d6c4bb88970a1a11cc1b6803f17a213cc232878b0e9e1ec45e088e70faa05d4194867d043e15e42c186d1041608c456241758eb625dc2fc85ff07b609820b7c75508c105ae21d83fc82d3277c145846f13a2143c4ee4167939a149c1188a9b0b8e1aca0b2cd610bda2d620b1c6ad142901ae308806a82c335b403140498092274200bc9d90fde005a024c1a70092066a0afc9cb139a17245be8b67188e002c4e8415796ce2df409189c8829f2a34577414d919e11520a5c0a313bd04f64ba89d4800736046c1877500060bdc1e340a98152016209dc78b1069010e2a58042826f170c09b41398b8627da021c72b008504de2668876826b0a2c23b84e482672054130413193be11bc27a412f816e011a096c28b0257032c1a384e481273564049412580360492093c34706ca1392092c063011a040c40488be822f2d9c4e589cd16fa045a091cb6716be272a047cbcf011d04464b28110818335840608bd50139042e17c83ca807f234444b84bf0b3e137c3c580128073377c03c810b007e0e144da8038823b2dbc0544115917e29a41dc86ab0e6a35d452c8114822f17241d241159bc201e46f6810b1495044e52c8086821f29640438b531bb2042404440879bbe01e408580d3010d04365b78309000e024e6b0810280ff01fc04940e381c62772085cded0e75038e6f680e282130ef44ee41079ab2040c6b0861516a9040e6b680631aea01ac04640fd93c2261c07e410193c2261c56d409793ba37b42d2809681fb1fbc2de40f7881e009a022c1a704660112078c47716d503be5be8ae3180a0e6a013c8b5004d039e01c89ae81231c6c5aa87230e6e358401f8b870121023e5ce808e81230d7c5348090810b00fc04240e38e761cfa06fcb0d1c0617bc38d8a590e46377c03f8df109a503763468b48817b02f413c40db800a275c4ef847113ba143c16989ce817329545c4837f13da1ca428c402f872200ba018c031017102ce6f6873b13ba020c01b8dd901660e1206ac8b50ac2133c3fd40b58c2a1aa2059c3bd016900be6ba86ab005d020e6b68ded1aea01ac5348b0d0e76034c059402f9bda27745d68b0d0e7600dc1c2802f0bde380c7028dfb1bfa23bc6f883cd1bbe054c04140d39bda27747018e051bf637f44778df1079a27aa066cd5913b229643388d811b060be435582f5035e1fda02ccd6d00b1027638d8b870722027204bc737012d024e01f8092810b02141af40c78e6e2c3470180cc81831c6c5c3808c817b241c44c40bb805e0d7a001c1b1000602ba059c037016502e60178384801704ac483800a816702cc1c240898e760222043c03f010d02465868090816b28fc01740b38bde00ba002c00513b6277403889ce815f36046c1886f05ee0bc40d640a99a120e5a02cc0631aea1c8c02c809d8e6e) (q (ReplayFast.packedGroup 6 0x277c4ee8373148225bc4ca899b081a119425c85570f561f645bb831902ce080a019c9d5136e00cc4ee405393c216ac3ff89ab0aae154c566808a8067277c4e88b7715d2275c03c8052802b275c00a847713bd00766ec8ded013a35b41e581150d7623aa00ac9dd003a005401989d713a208b4574820b00a703444e886f1045a277c563840d134a18d401080670156029402983ff08020152033c40d02e605b41f584f1148500766408d0913aa187c5b386bd18a6015c25b800d13c2197c0198d971bb2276c4eb89cb13a2301405e887110fe2d6c4c680911a3a18545828bcf130e16ac03388c913be382c4ee8ded08ee22cc09d840d139a2df409184650b92131445a85470b9a1d8400e80c314b612e44d980070e9e1aa40494067801a27844ea898713b6272c04886151902342430f8b670d7a314c02b84b713a2301405e887110fe2d6c4c68d1d160a2f3c32f8d9712ce3764273810117aa35647058b77061227345be81230b9222d42e68a5b000e3584033854f003a030c4d98ded0205030e09c89cc8123275c4e886f10067275c019847713bd021e5ce8090810737ec1e583a103c901e64eb8a1b122900ce01989df13ae274448a8a1b13b901ce6ec89db1ac601ac6ba8a69010e29643da81628067277c1b989d7006601cc50d89dc80e700344ea89e10cbe04046ac8067139a22cc4e84067939617246408d0918a62d9c35e89d50c3e015c25b86151a3a1c14271800d13c2261c4ed865f1c16365c6ec89d1180a22cc077812316fa27945da88710b9a1334417887f00b6296c4d98309000e05846b08ded00d60232019c00d13c2275432f837313b6259c4c3864113962c2c4ef89d7025a00cc50d89dc8067277c14584d5116e27444e689d50cbe277c2098205176a0f8c11c84ad085e05cc4e7402f9a4a041a00ec9cb0a0e17044178a25162d005e4e5870f0059003600b800d08ea27744ef815e802f274460289d31396276c00b870f13be382c58582b9003a003423a89dd0a26137450480e90106250c49f40278a1a225c467401d93a200744ee8071139d00764e9800d08ea005c4ef801d005e24cc4d089431396276c013803313a2019c4ee89d104762c2c15c816b117a2ecc206850f047e269421e8291139e306c02f81f906ca2c1a033c9d31396005c0068475139a277403e88b508a6056c0ed844700ce170c266820080670db44ee40278b562a4c4d0893316160ae438784750a9e152c37989e3139a277413585430bf204fc1b68453117a05ec0ae87c9158610f434c8493140e2e64013402f93a6003423a89df003a276c4e58b0b057210444ee402b80fa26a200ec9dd13aa003423a802f0572277c1b687e313a6276c504817b00e600ac70580170cb2272c3878b670d7a27446028bb303b6103405e850f088e0a440bc801d018626844a1882b139e06242d58d9711da0fbc1fc801f030a3564090815318fe00cc6ec86151a3a34246298b670d7a274c4ea861f00ae21c443f86fd0e0a138c5ad830902c21c8c00b8659001a11d44e586e1105e2fc403385bf001e2d345bf8a5b1796001c3fb8d6102c601ac6ef8a6900f2038c39a8d6d0d5500ce24d8231006607e4560836504b604fc0fa8542818700ac00b800d08ea277c4e88c051c16020a039c9dd0056274c00b89d50cb200343728475005e0ae44ef836d0fc620bc23f817b139615642a7854b139a04fc4ed86f3139e382c4e88c051766076c206844707f200744c98a290ea205744f18543010500be4e989db1616272a015c00d08ea144c4ee4017801a274c01780c3002e277c4e789cb1266251c4a1802b13ae01cc0a089dc80e7272c4998947128600ac1b0817e8057276c2ff8ab903a6230c536867c802f273c4ef80c3001a00bc4e9801708ea24cc4a289470056033c03940179396274c01789db002e030c006847513be036403940cf86c211d429d402b87ea275c4e589d90a1a225c07989d913960e643aa88970a1a00ac2bf80cf08d2051c0b840f3939a08bc442854f043e233c0be40739612275c4e889b9122a01cc4ee40d98186003423a89d113ae00fc48a40c3801a00bc4a389cb0186273c06c89db13a201c44ee40d9946a2752061c0c3001a11d445989d08187277c006802f08ea274c06c878b01860d844e88a8109e5030e4ea89cd0a4e25144e58613127a250c4a3893308ea276c06188b5132227442fc80f30b8605d206cc9cd1396277c4e9800d005e24f44a3893308ea03644e7836107ea04c406180f70c6903664e5800d005e277c49e894713a6276c4e880d913b903ce130821913ba0db425d40df8a1a11540b740cf939627641cc850d112e1d54099402b9396276444b850d0a9e29e45c8802b0b1d030e4ea883304620822033c9db0f7a09843ab8246805f00bc4e7403f81a2033c38c402f805e274403889dc805f27444ee800d08ea276c4e989cb0ca62c2c033803f1ab200ba033c9d7100618e4275400d801a273a013c1e90ec6100c279400d93ba00344ef811d08de274c08286671396114c1b6802700ce0db44e8840d08a611bc333870f12ce005c2d58389146a030c2e981bd0df615543c7406793b60e2424789d8804f274401389df06da2744006815b081a047423789cb020a274c5b18017057205ac45e843d00ce272c4e9811d002e00344ef846f06da0ae445e843d02d6) (ReplayFast.packedGroup 6 0x8ec00f804b11c61ecc501886f034a06a445f89d3187a29a41dc8e0b00e2010c6ec805f1bda025c5bf8021015a358c09084c8804f34244768b6704f216fc1068d110d7a21c45a68b1b16b62b6402386fd131a2e1400380b518aa2f5400689cb139a2df42e4818d0fee358c6f680219ada365c70580711bb20222000c9dd001a00544f089cb004215442aa80271c1604444ec88bb0b56278c6848b670d7a2fc413c8871139e27444768c050b7e2d3458d800118fe2d6c68e8b05008e1bf44c68d5909c60c2453d8d970092274c52d80711bb237b400c404993c216ac33989d312ce04a42fc86f316ea2312013c9cb002a00842aa8551001a27842d584b1004e27744e58015004222ec00689e1139e27442a7854b139a27542d589e304d615542588b7f14f6365c5b3840d00960adc07584930ade01c45cc8b950ec60132013c9d914e60252010c01500da27746f689cf13a2003400a8bf116ce30142df88ed04f22d3435e88711636012468e8d09008e1bf430a8705004e01c46ec8e0b13c2261c6cb89d30c3e01d45828bcf00ee3564184807f1ada012430a8d1d1a122d9c35e8bf104f221c402389cf13a223b460285bf169a2c6c37e87050042274c013861f00ea2c145e7801f081a056c501886f0e2e272c00680151b2e382c0388dd900d22dfc1848019117e023405881e7187a165203fc01918a631745b78c3d169101de4f087ef002e116203acbd7187a0e02034c9e1130e19cc4e88d6d139e1cac293800f0c1e1ecc0d3886f01621c5c04688bf061235644b28677022203f41588622804f277402486151a3a34245b386bd17e209e44388047139e27444768c050b7e2d3458d86fd0e0a01a45828bcf0042275411d8d6d1b2e005400689cb081a007c02588e3134a179c437871713a61c3c70580711bb2010c02f80751a22001c69280b51bda35b44e5812500a6009c058407596fe31545b385bf187a2d244ea89cb023e1652021c9d1081a0aec15b8a8302aa18d2010c9dd1396003400a8021139a0e5426789e100861d8426289d28087273c4e8840d0092273400a8021072a196c028800d13c219cc4c385270e56183c0cd81a710de272c0388dd91c16010c00789b316ce2fc44768279180a16fc5a68b4b1b2e37b468e8d090d7a2fc413c8871008e273c4e888ed180a16fc5a68b1b0dfa18543828d6d13a604040538d59160a023a010c9dd13aa27440ad840d0092185468e8d0916ce1af45f8827910e2011c4e788ed180a16fc5a68b1b0dfa1c140348b05179e35b44e589cd0b922df462a8195000e02d40318d97002a003470580711bb21c8c03987f7031a31fc070822d134e00842f4817310de0f9c45f80831bda0232026c6151a3a342435e8bf104f221c402389cf13a223b460285bf169a2c6c37e870500d22c145e78d6d13aa31540ca8007016a018c6ec87231c160f8c03987f7031a31fc0708173134d01264e789d1002a00344f089cb0516104c1c6896f009a00544e580490e1e274a026c9d9112e25943ad87ef14c2294c03f82c113aa210442289dd16d6105441289cd08ba15fc0a185b48093277404989cf13a20a2c5b58dd90092104c6848b670d7a2fc413c8871008e23b460285bf169a2c6c37e8d6d1b2e005400689e1139627345be85c9009a27344e8828b16d627844b78413071a056409a88b700ea27543398987060e149c395864b00ee03944ce89970b8e128433c8c130b8a15fc49888fb0391013663f84af16b61e5c118872b131a344456c84430bd2275462a8b8510de0d140c689a509221c5c3158191035201343918e0b07c622c403983f9056e090c0f78c3d022d01d64e8841301c2269c0b9801280932744145841300920d1c04289dc809327440068015013a0a2c2098d97014a27744e889cd001a278400a86730e56149c4c3860f139e01244e889cd001a278400a867301ae37645b38bf116fa23b463f8c05139617243cb86bd04f221c42df8b4d16362d6c6848d1115b2011c37e898d170a14cc0168d5917de058439585270b8e265c70580231ada01d405c8953117e02aa052cbf1014a273a029cd591ada014c08340ab9bda0232052c9dd13a225bc5b580a516ce2df44e888ed18fe30144e589cd0b921e5c35e827910e216fc5a68b1b16b634246888ad9008e1bf44c68b8518aa06346ec862b1ada003445a881301f626cc7058ded0249029600a800d13c21b8436e84e712ce274a04ec9e1051625bc375896713a5024e1a3828b0816021627284f3018a0324541406780d6058453483b900ce043c0848bd51bb2021202fc9d5047e056c11d80ff01ea03e458381df089e017a048c28b081a22c409340539bf637f447783cb0d8209b4029401982c21c8c6b68d091a22001c6b0806b1aea02440448a6900322f540928777021d02460358a691ada35d40b0872301122f54092810b021d022e55285bc802b00544e940899aea02160b0806b0e4629a4586873b01a6021203fc9d912ca188203cc4771436255a033cb5301122f5403f4015802a273c02ac9d100e22772017cd591a222fbc017405384aa054c5aa8d61117e35d453483b9021d00ce32f859f12ce087c3128a3504ce246425c88d90ec213fc56140159396005400689db00a62f544e7801513b6272c00689d100661e1c4f087ff13ae27444468967148e197c4c384830b7a))) (q (q (ReplayFast.packedGroup 6 0x1362006c9d70016032c4f089d31ab2000c30a8d1d190234246298b670d7a275430f8057096e1c142718987000206fc4e589d1180a08cc05e8207187a21c45e68c4716b6296c1848d111a4a00344f08967111a1e1c0198482801b365c0b089d11c1627746f6804500e23764029400b93be273c000800b13ae06e40dd8763146627444ee89d7002601e410381731349002e4e789d1002e35b470589cb13aa27444e989cd000206fc0068d97001601c44ee400b800635646408b670d7a2df44e589cd0b9227544e8800b10e22f345ad830913a6301409185cd14b6001c6b0806b0c2a34746848c530c3e015c25b870509c6058453483b91aea376401c8c3d0199005e4ed807113b900364f0896713ae27444c384c5111a1e1c2418a41006625bc06a8319040d000e4e78017000611bc4ef4003802e13d400189d3001a1d4c4e5870f0a1a225c00081bf13b62c2c4ef88bb119e25dc05040178006274c0068753139600040df801717aa012c4ed89dd00e2274200bc01710f6274200bc00313c2274c0068753139600040df89db0096005a006c9df13ae003400089dd13a206ec0dc828908ee30ac027400d803a275c006847b13aa274400189d3000206fc145896f0201003600081bf13a6000c4ea800d003b000c4eb847113a2104c00081c7038a0a244e58897007e1c641f1893509bd00364f0896901f9000e00189de801308ec4aa852c8007000c23780030a262772001c9cf000627744ed807113a1000e4e58003001a000c4ee89d713c2274c4b3800113c206fc4e886f106e629bc241804f0939000e4e88b670d7a30f409780b71b2e27844e989670516356400081bf1a12272c20980590e1e382c0018bd503fe119c2738c0518fe0dcc46488c7017a12dc4ee89e30302311c013830d16b6275462a8231131a273c20a83dd18ba01a42f484e311da2b7c4e68b7d1ada298c4378bf10b921c5c6888bef02ca0072001c9dd0826272c4e980590516000443d84f31bb227641f18e0b187a365c1b780910006104c14584f306de02444f08967037e0dcc273806507c622ec0fe81f70dd204d44e788b70012056c0dd88e910ba05dc5324009939a275411c87710545000e63f800913aa31544e7834511da00d41fc8d6d1ab234245b386bd025e02dc4e589cd0b922df400581810dfa2d6c4c684e3188e31744ec8c05000601a45318d1117de058439188bf14d2044c6ba8d610c5617b45f8405993ba0a2c4eb89cf01e211dc4768b670d7a30f464080b71396276409589cd0b922df4005818116b6311c7058c2b1ada37646ac8b670d7a30f40978d09096e263427189cb139a17245be8d9713a6000460281230702026c6888bef02c21c8c02789d518a6187c03486a516b201cc4758bf0809f28cc49788e8804f272c4e989cf11da31fc70589e10e1e01242098d971ab200040df8d0916ce1af40388dd900122f5423681290b3230146f68555139a2dfc5f88441055216fc012830d0e16013c20a801f10e22d341188bf309ee314c5e6805b14b606940d5898d17de344413884e300b235843158bcb172a2e4c0cc85e30c5100264e584130002009c0044037881a1d8c6158099166100c601b85ef00622f5405d4069980a27444e589cd0b92055a033c8ed1679017e035816114d20ee46f6816316a602ca004c9d113c2261c0df89cd13be152c3958527116a0a2c1ca8ac517ce073c3dd87c10f8e06cc0048b730eae264c1fb8909071a0fa446b8080809b0c2400c404b93c2225c3f789650eb6025400a85510a0100564f0808b0c79000600089de801b2d8c4f0400193960054000800d16c62782000c9dd13a2273c000807113b501264af890d0cd5010e4b389cb0e1e225c3f7850d14e209dc0a6403d8fee3584356816300cd008e00380b513c2006420c8022804f2784145840b012613cc4ec837312ca294a011c007016a34246888d6d13c2049400c8dfb1bfa23bc6ac89010eb61fbc202833704c100065b386bd17e209e44388047139e365c00a800d13c234244e589d1180a23b42df8b4d16361bf40008bd508ee11b42338c7f16b62634011898711421fbc7058d5909c6009c68e8309160a274c38781290b3217942aa89cd16fe27746f68373061a103403882310c6a37641f7801914b61e5c0ad81190242113c03d40279a122d9c35e8bf104f221c402389cf13a223b460285bf169a2c6c37e800108ee31fc5ad898d001a278400a8bd5004622843f78d5909c6261c339846708da29246b68d971396104c4e9870f025216642f28555139a27746f683730e160c340128415003e01c41f2823114b6009c6ec896309822fbc38b88bf0e4606945348271018d009e6c1886f02a620fc5ef8442804700540368001002a00344f089cb004e008c2a885551646274a011c9d5004610544ee402393ba34244e789d111da2d9c5f88279180a16fc000847718fe083468886bd10e22d3458d8b5b15b231544ea8b7d139627342e4818d032218ac1ee8413008e1bf44c68b85002a2f546cb800d13c2274c3878667098a09745d4877b00fa008c70580710ea6054401e8dd91ab221bc6f680c0804f277468489cf13a223b45b38bf104f230142df800108ee31fc1068d110d7a21c45a68b1b16b62b6402386fd131a2e146b68007016a018c68e8c5513aa119c2368bd51b2e0034206815b004e) (ReplayFast.packedGroup 6 0x273c00388ef1bb2382c5b386bd180a02f443880471bda2d8c6cb809f0c2a34740df8d09187a28d4623818118aa1bf462e8bf10e0a2f5c00684e30219001e4e88001001e001c4ef87e713ba0db4237840d09e5001e4e589dd13a627440088007139d004658589db00e2273a003cb670d7a274460280bd10e2011c4ee89cb0016000c4f08b631b2e382c6f689d30c2a347400081bf1a1201c447689db1bb2259c00881ff17aa31fc27384b711921c145f885bf169a2c6c5ad8b05179e001c3c48013009608346ac804c800f000c30a8d1d16ce1af44e88c05017a21c40238d090016000400881ff18fe12dc38288ed13be272c4f089dd081a274c03889db12ce06fc5ea84e706e6003c3878009134a2fc42df8b4d16362d6c5828bcf02b624ec0d4846d08ce02bc0d582cf00a216ac46489e314920f942f48b631b2e382c6f680070016000c4e989cb00fa22d448f849514ce04da003c9cd16fe06643cb8d11000e006c61e80430bda356401e401193c2274c4e889cb0006002c4ee807113b6259c6ec89df11da2d9c35e8c05017a21c4023840d001e056c5b18d971c1637b438786151a3a00040df8d09002e1e2c1f1838d12de0fe42738bf1005a16fc6ac8b4d16361bf438284e3004227345bf823f003e1ecc0cc8085002230f40d285950686029c2d2802e802f272c00589e113a2000c4ee807113b6274c6ec89df11da2d9c35e8c05017a21c4023840d001e2d8c6cb8e0b1bda1c3c30a8d1d0002342400b8bf1005a16fc6ac8b4d16361bf438284e3003a0dbc00c838d052623a463f8c3d16b60e9c58280228033277400e800100ca278400b89cb13a6002c3878003005a356430a8d1d1a122d9c35e89d1180a02f4438804711da2fc42df8b4d16361bf438284e300e2276c4b38dd916c6365c7058ded003231fc5ad8b05187a0e9c011402193a6276c4b3800b1396152c26289910bf2256c10c8791005500664e889dd00e2276c4ef800f1396274c005870f000206fc0ee8019094e204200ec9e1002e272c4e9800b0e1e0004001800f13ba00b46ac86151a3a34245b386bd13a2301405e8871008e23b45f885bf169a2c6c37e870509c601c44ed8dd913be2d8c6cb8e0b1bda255c149829111d231fc61e8b5b074e2c14011401993a2277c0fb81bb0dd200dc596401793c2274c4e889cb0006002c4ee807113b6259c2d589df11da2d9c35e8c05017a21c40078b631bda185468e8001037e342427388c912de278c149829117e223a42df8441080e30f40218b4d07021c14688800703023564053814f1ac2138c010400f93ba272c00c89df08de274c0078b0b13b6274405189ce801f277c00c846f001d004e3c284a90b462642007c9cf13ba003c05189d0801f273c4ee801913a2272c4e9800b0e1e276c00089d5088e076c0df8013001e00cc6ac400f8006185468489d313aa187c5b386bd18a6015c4e88c05017a21c45e686fd000200640a4898d1a3a2c145e789dd1396002c38789db004a009c2878937000e344400d8161037e004c61e8e0b18fe3764206836d1bda0ae46b0806b0722003c13786b511de244c39b8457006206cc7018d6d139a2c346ba852916c9003e4e888ed0032000c4ee89cb13a6002c22381db004a185468489d50c3e2d9c35e8c5300ae301405e8871179a1bf40008149131a34745828bcf002e05e448f8d97003e299c02f8199110e1fdc007801c80671abc336402793a227740e381c50bad009600c8bc313a227744e5800b0002006421289d513a61c3c0df89db0b56076c223802513c628d40098574804b272c00089d30006002c4ea80190572276c4ee84250e1e27440ed8447004a31fc4e788ed12ce37646f68b631b2e107430a8d090c3e2d9c35e8c5300ae301405e8871179a1bf40a4898d1a3a2c145e781bf17e2061c7058d11000e006c61e8043146a004c2538161001a35640bc891f13261c8c3528d61003e0664533825f0eae1fdc03581530852058c534857f16a6038c5bf8a98804b109438781bf03fa071c0e28a3500261d8c013401993be00644e889cf00e2277200cc9cb0006002c4f0801914922d9c35e89d1180a02f44388bcd000207fc63f8b5b13aa274c5ea80611ab20c2430a8d1d1a12187c62980570dfa1c142718b631b2e261c0df89db1bb2273c0248129144e382c47689dd1bda2fc425c87890aaa0dcc20685bf004a1c2c1f28b4d17ee296c0f080a88033277c4ee89d1139e028c00589d313aa27844c380771ab2274c00589db1c16272c00189d11bb22d9c35e8c05017a21c45e68bf10b7e273c4768b4d00b60c2430a8d1d1a12275430f8c5300ae1bf43828b05179e31744f08b631b2e37b461e800d16de0062013c4c3123d002e4eb8001001607140e38a3713a2175c4ee40138a0e2712006c9d1180a019a005c9d7001611dc4ef400b939e275c0008013001627844e98001037e04044e8896f0f160dcc4eb89d312d2272c2868897000600040df800d13a625a44e5850d112e00040df84c500aa29044ed84b90a920c5451c8266801b273411980cb125a24ac34086270ba219b410787cf0e1a0032009c9d5146606e40dd89df13a2275c3b189dd134a004c03c817309d9003606f8aa28017273c4eb8001001a06ec0dc8a33001627444ef803713b900763528b7f01b9003600689db13a201c44ee40178f0e)) (q (ReplayFast.packedGroup 5 0x2742001c9d113be000c4ea8005154e273a001c0db13c2197c00189d913be11dc0038a4f0201001e4ee800313b2277c23b80db13c2197c20680070f1613cc1b98100800f000c4ec80db13c21fbc0048dd9000e365c4ef840d00062764007875b1a1202fc23b8c3d01b6278432f89691aae001464087df1bda2da435e80b7025e12dc6b680fd0c3a04045508b8106e60fdc37888351a3a0a4414986150e0a15341aa887f0e462d6c18488bf14d200344778b3508fe09fc41e89cf0082084c02e400993be11dc0a589ce800f277c206800313b2003c3ad80bf08ee036c4f087f5001610fc2a088890ebe124c4e78213002200241b980068013277c20684770c6a20d45e48301001100463c58535071a25bc4ad400f93b6002e4e7807113b9000e4ef80050016277c00a82850005002e4ea8aa7139d000e00189df002a0a2c68e8d09000a320423b8291052615340078b7d15c630f405b887f16b62c144e78925046227740388dd90426185430f8c5300ae12dc382801701b6278405f84630666365c6f689cd130e149c09e88b5106630140088859155623c45fc800b0e4635b40098a69001a37ec6fe89b3166a240449489bf0e81005600b8003017e277c23b89dd081a036c44784f3057a005200bc9db13be277423b814b139d000e4ee800f139a277c06d89e1000a11dc05f8463139e2a9c038892513aa276c11887ff115e261c293800311061282001c9e10ffe000a00ac373000d003e4ef89cf000a2392003c9e1130e001a006cb0d00de003400780e6802722fc035861d1ab22d12005cd6d001500464e88ae30735003e701803a801b380c547400b8e2a018a004cadd139500064e889df13ba1034000800906da0d9c4ef846f0013274c4ee800113a200244ed89df07e6106a004c9e100162f54004866713ba00044b389df09ce0dcc14283d9139d002e4ee800113a2273c4ef840d10d500264e7800113ae23444ee400793c2197c433400393c2261c32f801480030034000846f13bd00064ef800d13a227745248001106e273a000c9dd13a210344e58003001600345ea86151a3a00040ff8c7f1a122d9c35e8c05017a21c402384b70e0a06fc00789d30e1e00240ad89e116c6365c6f6800701da276c6ec88ef0b56259c70584e7134a24ec1b988c90f7e254c4f18c1917e205142df8b4d16362d6c5828bcf002227740ad811b01da0754432869d1442240c57a4011841a344469280871ab21d4c025400d8002003c00689d113ba07040e18028801b277c00689dd13a2028c4e7400d93c2272c4e9800b0e1e00040df89db001a35643a9802d009500364e5800b13a2276c000800313c2) (ReplayFast.packedGroup 0 0x13a6000400189d7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400080a000000050000000000000000000084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400080a000000050000000000000000000084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400080a000000050000000000000000000084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 172, 174, 205, 207, 215, 230, 234] 0x4400080a000000050000000000000000000084000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
