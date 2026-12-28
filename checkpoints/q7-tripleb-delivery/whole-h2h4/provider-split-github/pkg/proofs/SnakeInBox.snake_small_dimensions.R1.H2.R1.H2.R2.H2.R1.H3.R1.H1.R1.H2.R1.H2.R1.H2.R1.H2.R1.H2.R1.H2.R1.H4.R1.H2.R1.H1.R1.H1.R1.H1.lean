import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762d459833) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3ac728e3)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x14624c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xce595242)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbf57723a)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x19631461883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x10e1bd) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4246)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1722d454839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc6d8623e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c54869)) (.fork (leaf 0x16626c49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0xe2dbe24e)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722d4598a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1922a444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd1d9c336)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc357f23c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1da2f45682d) (leaf 0x143856))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 9 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xba56d236)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xca58d240)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac678cb)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x128820)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc59893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc758e3)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x122894)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a632c61883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b3364)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d432855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5702e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb8569236)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x141852))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x124898)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021f43d875) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2f45d83b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc8589310)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c668cb)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822c456831) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45a8ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x123896)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61cc3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc4d82302)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10c177) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x79072)) (.fork (leaf 0x16e29c4b837) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbd5732e4)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x2023045e8b9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0xe65c5388)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(prev h 15 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c6a899)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de3ac738e3)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xcf597242)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e42c839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc05792f0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14224447889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x19631c61883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2b4558a5) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xdcdb2362)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b826))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x4f01e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11b806)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd65a5348)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1722d44c839) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc758730c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c678c7)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622b454831) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c16f) (leaf 0xe35bf24e)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 6 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 14 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2cc52895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea39462865)) (.fork (leaf 0x13623445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd2d9e33a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 9 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x72064)) (.fork (leaf 0x17e2dc53897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1101bf) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12581a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x111195) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1b235c6a8d3)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d459893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xe5dc4250)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb155b2b4)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a472865)) (.fork (leaf 0x15226444809) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd159b244)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11e88c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2944682d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xdedb624c)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5b036)) (.fork (leaf 0x17e2e45b897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb956b236)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44680d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238440861)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x120890)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a25449815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1da3ac668cb)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x148689510))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xe45c124e)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21d439855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x85)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5563234)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2d45683d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11f88e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba354668c5)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12789e)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43b859) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11219b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11d80a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2023045c8b1) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb035e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d459893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe6dc638a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc728e3)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xced96242)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4d81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x10c15f) (leaf 0xbfd782ee)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1a631461883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb224a)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4e01c)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd5da4346)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x420740c815)) (.fork (leaf 0x1f22e45a899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc758723e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x146685286))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe2dbe37a)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb2d5e2ba)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x11e23445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x140850))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xd259d338)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x19a31461845) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 102, 34] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6b056)) (.fork (leaf 0x1722dc4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x37c3f8600bf1742d85703e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd9dac248)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x10d1fb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1288a0)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 95 [96, 93, 91, 87, 127, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb0d5a2b2)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd0d9a244)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11e80c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394568a5)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2b45288d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12689c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb8d6a236)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xd7da8248)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x120810)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba36c668cb)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456891) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xe3dc037e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xa213c2684b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd45a1246)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45a899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x11f80e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12781e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d19b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbdd742e6)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c638a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (.fork (leaf 0x2023045e8a1) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x142854))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x12622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x121892)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1161fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x1458da))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe6dc6250)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31853) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc738e3)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x122814)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc0d7a2f2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c631c61883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x112a23)) (.fork (leaf 0x17a2b45588d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xdd5b324a)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5602c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb7d68236)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba16c2a853)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124818)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x202384688a1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45a839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc7d8830e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456891) (leaf 0x144858))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2e45a895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a804)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623445883) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19426845)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x123816)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45b899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc4581300)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xe05b9370)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10a177) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c718a7)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045f8a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f821) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10f1fb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xe65c5250)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62ec59893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb1d5c2b6)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3a472865)) (.fork (leaf 0x19226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c244)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a839) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xdf5b724c)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x6604c)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c236)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc9d8c240)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c678cb)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e22c456831) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb5d64234)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15626c45883) (leaf 0x132834))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc658523e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x13625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da394668c5)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xe25bd24e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668ad)) (.fork (leaf 0x11519b) (leaf 0x13b846))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11d88a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1d239c728e3)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125e0f08a8d03b512563fc8ae70fed124e51989b30f421fc2248c1811451123e3b88ae50ee912364c8899505c1122e51c898115fa25f2244c883110a0c5a0aec45b035205740eb44878e66253c3b6448594660b1416087f1136628e2218c431138a28b223ec80108f9120e41b88311489120618e830b08ff0b2c166830688fb2014193426184c20c1a038c0710c410d5e51b834906ae28d44cf847488f703f407f832288f3268c4c8841488ef26cc51944758db6233c44d44738f3e1e8c18b4471863a288a237c33b146620043fd446d88d20afe16182bf060d11a613183c688cb288c192807501a9115616482c7060d114e15682b3064511467658eda875b0eb4696444b875a34aa222c3ad1a51110e1d68d2688830eb469240ef81de30fa21fc0ef187910f60778c3a887703bc61c442981de30da1b1c3631861102e1b18c2e880f0d8c616440586c630aa201c36318510d9e1b38c1288030d9c60843ff86ce303a1fec36718190fee1b38c0a87ef0e245d843ed87122eba1f5c38917590fa61c48baa87cf0da45c7437386e62dfa1f2c37316f90df61be8b70872f0df45b7436596c20e5c1b28b5287c70e5c5a743e1944212fa1efca1d095d021650f8084848309043718a3487b328dc4d983d38dfa22f21e3c31906150ede2b885731489018e031830687670cc427587ab09c90ebe07a8a24875b34840008d22873b30542c88c16873305f4514439180de01a21c0c88711120c5a1b8ca270bba09fc01f8a2282c305842ee402b945e0a04015828886db142c5194367980e0ce46044363984a309c096ca29025a28b42ce8a3686c3305453d8c1686bb3104621835982b228a2077cc33068630d2072cbdb01ca2f72005c00b17da2f6c5ee835900160e1c1c48bed01de2e845d88bc300162fbc5e58bd486b32ed45398bb681df2f745ed8b9714d22e62005c39901de0e245d98387174a0e045ca8373170a0d841ae836306ce0db41ac800b1db23b5c58a400b80162c8a1acc35916610db61b68b3a86cf0d9c5a4436386c62d621aec35d16d10d861b88b7681df0e241c3836906e60df45e38bc9176a2edc5d88ba117462e5c5cc8b9116fe2dc4077836506c22d445a98b4d168205e459f40ef96c22d6c5ae80ef07210e665e58bd8872f0e5c59e832b167d0e5e1b08b408723152c5124389974e0cfc5d4438786d20e045c94369870e0e241b4836506c22d8c5b28b5d16a22d4c5a68b4102ea2cfa1c4c37d16e50e1e1b98b8087030e041be837116e90e061b98b8286fb2dac0018b6c86e72de41988b7a86e30d741b48b6686bb0d8c1ae8b5686c70d9c1b18b4686cf0db41b38b3886db0db41b88ed71daa2c4a1b8c00b16410db61ac8b2e86d30d741b28b5486bb0d8c1ae8b4486c70d9c1b18b3686cf0d9c1b48ed51da62c421b4c00b163d0d9e1ac8b2c86cb0d741b08b4286bb0d8c1ae8b3486c70d8c1b28ed31da22c3a1b2c00b16390d8e1ac8b2a86c30d74599836106c63b3c7668b0a86c7002c58c436186b22c9a1aec35d06c23b447678b0c86c3002c58d435d96520d6650f8b248017286c58b400980122ae4005434d80122adc005434b80122ad4005434780122acc005434580122ab4005400780122a4c0054005800a29540034343800a294c003433f800a29440034003800a293c00340018002293400143398002292c001433180022924001432b8002291c0014327944228745204323943e286c51f4317943a288451e43079436287c51d42f39426002a16ec95d00150b6e388800685b31c3c00342d58e1a001a169c70b000d0b46384800685571c1400342a98e06001a153c701000d0a96364800285471b0c001429b8d82000a13ec6bd001509ee35b800a84ab16c400342538b5e001a128c5ad000d093e2d58006849b169c003424b8b4a001a124c5a3000d090e2d08006844f15e400142258a3a001a111c51b000d088628b8006843f1454003421d8a26001a10dc511000d085e2718002842b1374001420b89aa001a100c4d1000d07fe267800683f7133400341ed8996001a0e8c4c9000d06e62638006836f131400341b58986001a0d9c4a1000506c624e8002835f126c00141ad892e000a0bcc495000505d6249800282bf001c2488004827b001c24780048277001c24680048273001c2458004826f001c2448004826b001c24380048267000c24280008263000c2418000825f000c2408000822b000c23f80008227000c23e80008223000c23d8000821f11c4004410d88da0022085c46900110426220800881db10f400440eb868a0022074c2550009038e129800481a3094400240cb849e0012063c24d000902d61138000812f0894000409584460002049c21d0011024609d8004811f04e4002408d826e0012045c1350009020e099800480cf04c40024065822a0002031c11300010186086800080bf042c000405d812e001202dc09500090166049800480af023c0024055811a0012029c06500010116031800080830174002403d80b60012017c059000900ae02b8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x260451c400980122852336c979147119ae3108a2a8cb7225c51a4567930628e22b2c97f1471158e4bd8a3881e703cc51240f181e22892207c40f147115862b18a24892b125451944e5866213922afc567144915762ae8a2487ff159451243eb8abe28921bec561144900fe01f8a2e81430ffc0508bfb17fa2fcc5f88bcb144604145ed8be1179e0df4057cbb5015e2eda050c3eb17b6196c5118bcb179e0df45da80a1176d09ce6f3851d1bd105960b28a2684db09b413983068cd302dc0598306892728cc37e84928ccf28a40a9812b073103de07b8a24807b00f419145e78bce2d7a1f5c3eb17c910962128e9e8cc7109474e465b87d62f9a2e7c5cf171506060c08b9a8caf251c48e4655945613bc515864b0c49194e73f89511d0119466c982b51b291916665864f199918ee51586490b1218a231ccde7100e37a2063ca2f0502031c1414637857e0c6c1884635800a0c8a317cd07040e3412316ccd919b6332c6668cbf151e32da30fc63b145918761848a6f06250a161428a2e8c2f288c06a8a6b01a518564ab8a368c1f28bc306c28914b20a12304c23d05c112f611e8a3080a3014425e8a248bdf24b42d345eb817211740f14185830a28a22f4c98b130e29122e0c30f153a0c22251c8030ffe2912250ca35047a108c1bb43ed945a142425043e787ba05141d8420d8b6e16f418b4207840e083451686b114490e260f381d8870f079c0ec8369835606a41834337866a0cdc51283678a1215721b1c2f1100e28c21b0c5bf0b820c5a077ca3506920ee41bb40e58656128a070ca2b0c522b3431240c1945a1664324863e80170d842f480ef06c60dcc611836707da0f9c0058369070e0e246018bf1180a2ed45e580e1176a2fc45c380c1144503865c78ba301ca2edc5da8bf317e22e5c5cc80e10a822892072cbb1173e2ebc5e28bd501ca2fa21f3c3e7177e2f2c5e943ed97960fb45ea8beb001630122f4c35d18990d866308c5f0bd2313c1b08c508bd30dcc60f840b087e10061ae8c4a86e710042f483eb17d60dcc1f68bd68bd330041f58be517b62f745ff8bf314ee2fc21f5c37317962f4a1bec36517750dce1b283e717810d961f585e90bd60dcc1be85e706c917ae2e78b8c8bd306045ce45e78bce28945ad84bd16b9179e5ad805116b9176668980071a29175e6a680051a9d13665178d5b04ce357219dc4d9144a385c19d8e1889b3385c26c8e18899b28bc2eb84cd146a39dc4a18e788baf289c73b83d11cf1133673b83cf1cf110962128e9b0aaa3a62212ca35099a3a6c2128e98899b133451c45d19d760d3475e43f79d86002476243ed87ce2f141fb8181070e2e821f3c3ed0ba2173c1f345d183022e7a2e7cb8714562e2403a8a228b9b28cc69f86ff1a8106f60de8a2c8b9728ac4c785c98b1e1882256c4ad12f106065cb8081173105f66c68da11b46364c6ca8d87154a35fa033ca2902fa019c0c045c7864e171619f83228b8728e44c785f7130116ce2128963082d16a6000825f0b5116c63c78a448b5f1db43bb84b90b420c9c3c38a448b431e142d045ad93a224c448b45ab9292249c48d45a9846608a22d3c91d15e2245a2d2c6271455168e2c78626870b39741c28e5e8b431e2c193459f90e21676496891a8b2b156c2bd4585825a020431c81bc85770aec517457b8e5a1ccc1854579946a2274570889e8aef187c5154573857a0adc1914571999633343338a2a8adb28e44bc8af7130107160e28a2c884b10942aa8a348827104c51c456b947226cc43d89788ad321cc43a83168ab70c745174555934228aa2a8ca2f051200ac51a837f06ee038c2a8455388f600e406b4551811e0c8a2a7c3b5077a290a2a5c6930d2e288c513803b01ad150e3958731062d14fe04f8a2480a30144514453d8146029c183453b86aa0d4c183421b944a158410d855c8a73226451a42db94661fec16d87f08a6f24b449b8a35047a0a0229ace5d11a6397a1e7c3cf145d14be1048141092d147e2f585e7148912b63e084ac899b3a6474d84cd132628c228ec813101a0c9a28dca7d0305146646a88d91489145e25889788a2b1fd4519451390fe21f418b451198fa324a287c7fb15861fd207cc0f9144914363fd8ac50ff10e2e1c58a428a17230457288c481f7289410480fa89ef3a1c1a38e8889eb2a240ec42db843e0b6a279c203097d13c672e8e5f11be238419344d194661bf44d984d089db289410780fa89d303ec51244e39466213c24a40f5944a299c07a436d861a2a9c184408181020db451244e19b6e37321a2ce23068a389226dcea509b5137e512820901e913763228a2c898f131c75744db898e3ab2172c2e51461136642e8a3289af230c51b44d5936a166445e44cb9366132a269c58b064d134625887f085cf1bc43fc42e585ca2a6417344cf92362c2448c44cd9d3210ac74d44cb8dfa1fc2264c80f1489131e754834b1d5512c63dd84b0842f085c18b44c5946e21ec1ec44c39466212c3fc44bf8342075a258c7b9062d061e0c38a28895f089419342db85b60c9a256c7bf062d12ae22e8467147221ec48e4081810228b42868a32810b28b4519850d010912a612e8257060d01d603a84f1146109861348260894f1fc415487f6894328b44db863a893f28b409481c4893b17842f3847c89370ce42c185b70af9126651986fb0fe1)) (q (ReplayFast.packedGroup 6 0x188a3a8c6930b761a3a27ec4fd0c96137626e8acf0c81084643682108e9f02ac2aa474d919e2344193451b9452146c248474b8856158a3a4c5bb125a248225ec26301521b72108c6d5097907f60fe821114851d1e01880a902861a2a3a2c68f03421aa45164743834e06941834741846a08a239fc12b0d411cf60b18a7f02c906360c4818d06451cee517823d079a0a0239cc3510e67108c20c4609946210ac4c78a3514620afc18c86088aab080c0f3814103c510ae2aa842b146917be2dd85ee8e4f28e44c688710ac51b76019815b0d151b6629184e484eb09d413b83068daf21dc43c83168da717dc51546cb8dee1b22120c241145d037651180dd14ca1a5235acdc11bb918be6e08dd68bcf36646d743e587ca360a2eccd6f1b05175e6b78d888b9b17642e645d199a233922e7ccd119d5171e6528cba8b63329466044038806324a2a9cc5518dd13de62a8c6889b3136436e8dc289b3110436c8db0888310143178d9a880b0f942eb8d8487cb13641f28405088234da26cc4d91ae10f9626683e50dae33f2266c4c10da6339a260c4350d96334a21ac4290bce32f2214c4290ba2329a214c4030b9e3252201c35d085231fa1aec35d080631aa1c8c331002611541c8435d87f60d7462b4397803a006c511809f0aa500b6007800d0656012c254802c80d30cc4051806f033e01a215ec2bd0f121e4c15b85c6868327e435a421993f21302044c2190111021e1a0808680f310d403c436586ca2f841cb85b117f10fee1b283fb09ee2f8a212c4cd08491b8626686e08dbf1b7c37047259cb639aa391ce591cd51c8672d8e688e3f3964734471d9c72392a38dce391c911c6670384428e2f37946fc47159bc637e2389cde51bed1c466f18df68e1f36dc6e7470d9b1e3692385cd911b491c266c88da68e0f10f46bd43ad99e20eb2382ccf307591c0e6648cdc8e03332466f46ed993632c2374cc9d1965002e0058c8a8dcb002c64443658dca0d945de46e597722f421fbceb307ed10fe75883f688173acc75b44019d623ada050c0a118e50f8e0508c70801702840058c7486e70f8c62c40a18dca100421f840b01420dcc61046e587c63172371c3e318b50fde75a83f6898f3a9c26344259d2e1092370ce950849198e7498662899b39d426646df9ce61332225ce7108951116737844a8887385422243459c26110a19dce11068a0cec70e4345868a38a236ecdad0db3365c317cd810baf13646b6443d9a7a10f221dcd3b0875101e69c84068b9b34d420244d9888213642eb8d330b9a350a2ebc5d71aa1136626c8d5e875b340c1d643fd9a020ff21f4ccff07d1176667d83e488831b5c22085d919f218bc68445d98bb2345a36bcce30da7333c365ccb90bcf328c2e8cc910b9f31ec214cc6708070d7462943fb97ee0e5a1aec5b106ba10a42018c1917ea0fea1aec35d188916c65ef84f797722f320c0cb4d030111465a5818087ef11441fb85d11d810fde1fb8ec888a3114427b85d11d7d13de1fb8ec6899b13dc74284cd1cf913de27b8e8c8897112c74184cd1cf5112e27b8e8a888b111419d8e20888b0d14716444388860cec70f4443868a38aa21ec43d088617346a544438bae356221ec4d91acd10ee21d843d0b9a352221ec5d71aad10ee26c8d64880f101c21d85cd1a8d10ee2eb8d54880f13646b14405880a101c2e68d44880f175c6a9440589b235821d6c3ad080a18bc68844058bb2347a1fec44b07fa18bc68743fd8bb234721f4c44507d218bc68643e98bb2346a1f2c44307ca18bc68543e58bb234621f1c3e3087a028460e840687c70d746244397872e10ec20283fd18350e5e1ae8c4683030fa40c085cf07ca0e5c1f185e68b27164c51545af807e288a18fce0d063e382a13fc8591465035e323864b0c9a19242d786f3064e12e43b885a10b6103565178a230076035c06a827f14c615ca08bc33902a604ac08b44bd80021ca437c86ca86ff263c51a8995132212f41bf46b38662026403f80688c53212c42c88570a7e0c42255c4610955189e49389471235105e10386b2876714c42fe83b283b3076454181dc882328ac3148abf0c4d03e651c8417151a104207ac0f501f1129e2538a32882b105451c440d881a28e2368c4171471190e3218a2c8c7f18fc51646258c4a28aa311c62314551b3e3148a2a8c831904516463d8c7a28b235fc0070d7d17762ee8a2685c30b8451846c980021b2a363c89b14691b1645f8a368d87231c51b46c1918228da1a5c34b139d1af600287128d7722f451b446b918a28da1a6c34d08d5036606c8a228a430cfc29046b98fba28c235bc7f914651ac63f98a328d5f1fec5194229800208a21bbc37714691a8619c811685bf0b7c51842e385c628c2174c2e914611a7e198806881a7034c51140dd81ba288a34bc0d514451a5606b8a2281b7036c5114281850228ba345c32b0059060e0c18a288d0f09fc51743ef86fe28d21bac37514690dee1bd8a3486f30de451a4347868e0fba0bfc17f145105b60b68a2682cf059c513416382c6289a0b4c169144d05ae0b58a268afb0ce42be41c1838228b20dfc1bf1459070e0e18a2c85130a245174287850e28ba141c283145d1a0e44e8a348cff227c51a45d38ba6289a2edc5db144d17562ea8a268cfb228451a46798fee28ca33bc7f1146519d64be8a388ce7) (q (ReplayFast.packedGroup 6 0xc5a481ca3104760b8a079c0f114d603ca47fc0810ced23ee23e8a3291eb212c33b423f847e28ba171ca3105d2299417147e5946223d411e87e5146923d6518832505d1187e354861e91db23b451a407580ea288a477c5ff13222612476c6c7159619f2475c60b136a2612306c003064d032e06580d10c1923a65178a35047a1542473c6fb0d9123960608326842f085c51545cb90d6164e4d98984842f17fc2e54055875e015407841238246164c51a41b383660a9410b47679afe367c6b585d88bf30c6c162878a8a4b14943b341a38bf2068c51646978d2e016434a448d931e123411e8a3481170594045816691c704040818a4281d303a419148dd944e163c49685d487f70d941fd886717b520b615f87c08f2b28bc3438a9f050d1c661a183268ca708fc517439d8ca620b21b9c39d18ca28a45138c5103220dcc6368c808dc7194c3ca431f863e1c6219dc31f067517361ce86e289831f5c2e644078fae101a0c0c39d03021304675443b8fae10ea383c7d70e0d0f8e1ce83e2911f0e741b940a1873a028226cc1810fae0e7426c8dd6880b0e743eb818108090f960c0839d0fae0f9221ac39d030210d2220c181073a1f5c2208dae899b0e740c084cc88070e740c0840286bb0e740c0835c87f70e740c083fa86cb0e740c0836488530e740c0842919811bb600586ec8dd3002c37446df8ca61b7a212c65308491b8632986e08897194c22544458ca6111238ec88f0e391c6e447871a868b0c7c1a24443863e382422148d9911e38d246bc88f1c6d133e1cd83cf099d23560a88155060d234e0ef8a7503c123262ff85f7145a080c44d8a7503bd19963168c9f195119863328661064d231e51b83270e9a1bcc26b40d981b6295c06c48c5936a20e64c6883882ff05fc54281869187364c15e8d94918328bc0198754917f28bc1598039050d01d603a8a2a917b119c4f381d89173097c1328306916f28e430589b70cd922a62808514914f28c418d82e4815f02bc511488988c211a236bc6d711120c5a452c1571143080c0ef489f83020e746328402913b0abc1588a428ff31fe451944a5896a1294072489b8bee17fc51681a30406078244cc6531cae209c39286e1088a2236263866309b6223244bc63d15ae187a44ac361122917e62fc8a2a8adb119c22e856c91271a4c5154889946a263436a85388dcb09fc425836c80170e74372889318c62244444800a91270f8c00548918322313a447ce2f0eae38c21cecc15111e305460b8891073a28aa448c123144d223e51a8593182d194e3298a368303060451147d78fae28ba18fc31f145d223675c83f691130dcc05048858a4a140c2724883813a08243f7488183d61144335487981561f020a6c14d10990a9e15382d50d6d21de0ab8159122d14be04e852e90eb26d443d898490cf2fcc0828bf090cb01244298a2490c70c6c18a4861944a14a62928529062d217e18b85130b36126a42ec0cd018a0b823c0c781145921664f28871130921465138317041a160c3df484d80621a2a423c1b904020faa0bcc17902ea1572422c561036e1572421ca39136e1f9a3a9ca2b0c921d4a420ca2b0c9216342d2483f879e28d216eca37128e0b74361483d81d20bdc191483b8df20c5a20cc41b083120e64358674906b01fc034406b80f601aa3e9c2030fa51f0e33b87c30d5e087c19348338a1219da416ce570e4a1e54413ce671c9a3942411c26504be1fc2366c6cd0d91066663b819918f1208663284f6903f05dc0b6481b9456192c2778816903328ac34c86470821205e5158623159218921b2cbcb06c91f964c78a2a88a3079c3f28a2a8303114401f8180902b31dc2f28c78832331dc0c88c789027289c191818d006e05b2407c1d10ed9201e519847d0a1e125437a84ff064d1fee28283168a1f143c51947f9900a13fc33c47f7880210fa3facca119511fce32082490c3d09ae138826b060d1fc60ce819f060d1dc63b88ae30ee51fbe0f3814103b51fb651586490fc11fae11a83068fd31abc10f86768aff15fc2be47e78aca2c2433a47db8c8e1f6a3afca2d0c921d7a3f2c58f144d168e0f38a2703d6168c51547e1945607ac0f385a50b12289a3efc24f0b491f76512820901e11f6e3268a448fb3377c6f9406b80d61a7a3ebcd2f047e34c23eac2090fa7055c0eb47cd809a1d1a123c247045107b60f681b507d51f2e055831d0616099412f83688f8728cc37886af05aa1dda3e0c31b06151efe2ea81fb0bb51ebe493893114891eb610689168f37395473247998dfa253c3bb479786c60c8a3cac6df088a131c331840109b610fa297c1e70a5d1e4632583268f1f09c413583688f170c3c550830a8f0b32a465f478389d61392257ca33144a142433c84a7095e15823c0c64b0a0219023bfca3308fa0c9c37886ae8efb02ac18d830e8ef7075c54081dc8eeb0eec1f347678a0a13920fbc1e503ee077235cca31064e11f427786b88ecb289405c820901ed10ae4d1842b1461088633582210b491d8e51a83c1144e163c4a1867e89fb13f45164241814a02a4183423f848208fc51846158c2a0f743b64761945e0f0401d82808ebf1664321475d92a600223adc1a10e9d1d2e211874a82db289c0b38a7902d9142e2858a368eb316e42da83168eaf220451b475585062a5c14342d38cfe0b4c29c47538b1a) (ReplayFast.packedGroup 6 0x79c44d477b840a02e43bd4a1b86222a8c1874a1988c21f4a50bc335013e0c3250ac335013e0c421aec0af144a2f74433835c9427117443c4a119466145457c86b08d930c5c49d86c892a71ef43d987a112a60c42507c0af07f527a66558cbf13d128361a28d8a94170c6c04f830e8d0b1a146704a09955e104a503c5fb0bfa0c5a502c5090ff9280e48e8af3123515f61898a75062111ae2df857c82b7135c573846a82a7054c0ad847e806f288c07f80369403364c2b98d9493fb0fa466a8ce88ca327f433645d78bae194214cc05105321db24ffc11d06ed016e170805b05d10fa64e383e88983271c26043fd938e0ff2382c9c70e090eb64e383ac880b271c20243e5938e0f92220c9c7088127f656c85669393272451749fb856a0a0a4fcc32514611c967268a37087a39541ce87251c821b8c71e85351cc915ee51782c1063215ea4fbc20303ad02de05b80490d1527d6519843107a5108620e8421031527ce210834c81bb116c3e94037944600dc06e49f1947226443d08674911728e44f587b30cd91fd666c862d0c8a1fd21e7c3cf11161d5c1bb46618cc228aa452ca33137e141c49747d3914a29b43e945ed98ee17b463c49ef9b261e4c6ca49e999ae327c2e349638f7e258c2ed43c3878628ba27cce5d1cbe238427c4123824628aa4eeca2b09d6181433549d9946611f43e28501092903be51a80ef0772023e04783ee92eb01f44ba49d38c06181418b49cf8b3615f243ac5f710e927364e283931239272e51c87bd0cd927261e783d1146a24b4513404b944a0cd4025868b01920eba4e3ccf703e233d2050c0a118ca31b227cce5d09f2397a4e2c94f146d26ee22c89b185821f022bac65b15fe14e22b7c56f0aea0c9a4d7c509108926b6513869311b925fe51183250076185a04cc0990721063e2918527062d062e0c7818b148524be519867715ea1ac2415c82b04ce0c2a482c91f15a6245246cca2f063208f401548d786d21ce4350488798a2154c5138c811906064463184f690c302ac0f384f589ea076a3d6c2590f5920264dd80088faf081c10186408993202426446ff8dfe28ca3dec7bd14651f16519847d064e1bd435747ad86320c4a3a2c7c50a7119466ce86510ecd1c0e49687ac8e031c0c3808ccb199a330c65b8a8f196903e639c842301f11c7639b89168e3728ac4c78220823f047c39f469d92fe28d2221c4430d39101e221871a87d30fa420343e387c63212050c0a1190d1a7646b871c887b235c723433b867637ac700443b88761f5c21e8d7c8a5b10ec6bc4345887635da19dc33b11b102fe7028344817b02f405f41618b5e05820f8c52d03e2288a296ca270d3a28aa05dc0bb0a5a2892056c905015a076c10488608c0318042dd86930e89163609b858c8ca704cc44385430ca61b2236bc6d7146918264c886088a4b1e7427585248df704c437d43d387a628da3f2c42b0fc91146215892e83d7079c0f584510bb523160f381eb08a2175242fc8c514711f2e54687ca8ec70ee41e683cf144e16ec2d3475b88ba1d6a36ec3b90ec51b662fe84eb0db109a613486dc88eb11d451a4391801a0e42426c13310bd1c66024884c8197032c517460d8f1215cc3c9871889f30e3c306417f82fe28a20a6c0a70299139e2fa84e709f213923d3c5fb0b0616d42be47558eaa28ba108c7a7042101de03a8a1b00ed1b9e11f8a1d0dcd154e2e685529357081c354849681ef289403e80f6926f17d449b4897912e28b24d4c7370e6a0c5a4d2c9b30acd0f2613f88571096289405c830e878b0f241e28a42931b28d44c682d2934726442b249a1936e15924cdc5ff0ac502c6058869e8a1b1434519483994721e844d98838932f380c1a249958eae21ec207458d8b1a28d24c9c04d0d15210e51c87a113221b1e2fb8842817f02fc18340df8156037a2c6c74d0b1a1b1a4c3c5870af9260e158828892c328dc46786f50d811bee08a879f0df625823f3c7e7147126064df8a3692ff0de41f78123079e17524bec85f062d1ce61a78351060d1cce3998739069e0c1a4a2ca2b128a19aa4a5c94b146924de275893692f70cd418a4979817a1a7a42fc12f022617cc42f431f863e1c6a4bbcd6b1ae5213604d814310990ae615c82bb14850bde17b8a330c7228c24baca2501ee297c274497390d2253c3a4496b9bde25a646c8dff0675066e63b819b18f1259e512804f09bd259603e84e892c7094c19342f79bce0bdc6f442bb9b260aec6ca49618ad21b5436442b99b2a364c15c8a2e92bf364c5528d9492bb081c27447b78f6e28ca4adc73506c125660278a28921328a40ab89088a6714cc298851292af16fc43f8914890f1bf42434953863228c24a8c105144510ae2158a2a87a7253c1e940d981b2288a4a5c58f125a14e24a2cad70aed099e1338a2e92830344191493f945a32d43228cbf19a90fee5118bcb07f524ee3d887b5062d24de3da850709c924d6019838a9267032406680c708f518b666d862d196a32fa46fca2b132213bc2bb41df83be29b40eb438b860e14f434543859cba397c1c2838a8b27332c3308ccc8b23289c0f38166850b28bc1428a950505122624485928247048c2c88a268133026404d83068c1b0e3451b832311be1832497c9910fc924ae6f98e65124b380c72a83451223235c722490987ba0e62482c5330a62)))) (q (q (ReplayFast.packedGroup 6 0x1a4c51b8a2907ba28cc37e811f10961cb44f68aa314460e7c1c983a3074227142958a6d0db2198c300882f091e12cc124858908f210442bb85fb0fa21b22247c135091d05fe512809f041e05fc09d83430c1a11ec4b2417f944a28d43c98a33057a11f407784c3083e106c040817e84d3012404d826891c3063c18b84bb01c9198e37e8a6d0db2144a2c0c71908fd12ce51b86fd13ea10c454f446f8b02165c23543f5834a293210cc21909650e9651b859911c21b120bfc8e309d9047e3f683a31446110451385bb07262a942d78a2f063a2a8c1cf83a1145626b408f817f023e0e8c5118393154628dc1d08a4b145a02ac0d288ee82ff289404f866911de0fd44ce411f946e1fb45198a2b0746288c2208a2707261a4c51483dd0dfa28bc18e860f0742271423787ed0746288c2208a270b760e4c55285af145626b451a8693146e28a451986fd1546198c1d18441144e0e4c55285af145e0c7430783dd073e0e941d089c5041e027c477830d02561cfc08f827f023617540b088f90eee0a640bf82bc8cc728943f683a31446110451385bb07262a942d78a2b135a28d43498a3714520f7451986fd0c1e28bc551839f074a0e844e286d9015623bc19c873f023e150c08d85d502c2295415e88f1151511be51685f1109a198c4df8a25013e0c3413f846f114a150c3bb879313b20c242f2c589082105fe2f2817e9517094c121815a933b017c1bb4875932221d2016c033005926664ce8999148923be5178aa500661202429c3170db3141436c481b90f6279c4d988ee8fdb2a8c51b8a2307421fb45138a291036220c5168a4b1449203e2ec85e68fdb2a8c51b8a23074a0e844e287ed14520f74429881b145a2a2c0ef81a314562afc5198a4b137e1bf451288a9013a203c24b81f10c75214e5148aa3146e288c1c983a307422aa2247c853091d206e0d087d28fdb2a8c51b8a2307260e8c1d283a1138a28a41ee8aad0e5a1fb45148a8b146d1fb60ef81a3034228b440d8ab303be068451681a310a6123c3f680ab092d2ace512809d092e1fb4407c72d146626fc42586fd0f32203c3e24aad94522a8c51b8a2307260e8c1d08aa9815628bc552803315160574240448f87ba2aa425c848f0f26183a554c3270de6183c3bfc78914a918561ee8a37138a28cc53f86fd137e212c2cc86150eee07443bf4a8b84122a2a553c5f30bea0c5a09ac135146611f427f84e295172a2c5124aa5945e0c7414048a38db6228a551caa3146503ce0798a24933728e44c8899a954728dc51c887b13662a8c4f388ef14552a8e5528a39146e26cc43d8aa314460e843e98a28954b28b44218a2a94e309fc5384aa3834627c45154aa18a8629b22e4ca2b133e1722327cccb0c9e3332545c2031515112e5198dd10c72112a54fc24b0d851bbe51b89b514dd1b3637786cc953b02044974a998de61e243b7465d8cba2912454ca33100a22a254ac9a7148913ee27d84949527081c0ef4a91952228aa3a4c8690e912a464cf858f12892a3e388831e950b2b3c5424a7f94fe28da365c6d50d95112e388844b063e1c7a545ca4b14592a26327832290b7216c0044a85827204f4285444b9afe35d40be8d8714e61d9c6e4844a947b28d436d8a3c85570aac52a4a81909e20ba285ca370e9a1b0c28586f30b320c9a225cddf14f637cc6e2844a94ff26fc1e94a7d8bee26d43f34419885a10621f2c3e50bcd29be51b8a6f062d29563b98abd0eed292e5258a3294a71e2419341f983f2076a525c6fd0cc51fde32586490fb61e1c19346639466215c28489bf125d112e6ed89971bde24444b48e551c82399472886e11cc2131c22587f709b7198c26d49c79472106c216841487f7106c20f8a42815f02bc1fd472594aa1c921ceca550739226652a8898913f292c057889e8dc7295437145e794a6179a0c0c0af14960602387ca530e1d138652984e089b3294c0578a4b138e13621f2c0af14960f9221ac0af149610d2266c0af14961332201c0af1496100a1b2c0af06c9144652585108853292c05784288ddb292c376400b9496002c64d8cb2898f295426344db94aa136a53dca531b6529de5258c9894eb292c64b4a7394a636d2538c05101e929be289859b0d7529b642b84bb0ed929ae51b89bf10d229a637e86c28f2328e43688a8b081d1a864e0892e8cd30c2c5388312861319243c84035806a02da093c1270d41095633483088493092412a84d6888328bc18e8760880b292c52980af080a179c52c8440911b2954370888c8e9f1fc43a74a678b9e0fa20b2ca2700760592532ca9b0d0d08ae517832308a608ac1434165944e04741e6816494c724b45014a618d5217c43a84a5f945e095c3aa4a5d945e0f343434a5992be35fa52aca33146e3a844e08ea294a736a45298da914661e946d54a5394620b146d546e994963264374462d998a18b2528ca3913ce21ec339474b884628e4215874b160e15923efc2550fbd193e32781cd1459293e0a38a28949b047439f4a4b991a068c6474665945a32dc6618664949328e421182c1081d291e055831d0615282651c8a09081900be0178322947f0c7450a43d187a228fa520c46708ba159a397c9111ca91ca6394872f062d28fe1e68a3d946a233c33e4a3b8ba21302510ca35047a108c1f74a1f847a0a2250ecccb0396333244dc0ab0282) (ReplayFast.packedGroup 6 0x17ec23743ad875a10ea263c7050e0d102e263840a8803131c200456794e61c3a288ca731b9513365398dc887c70f8c53b40a1814229da1feccef07f913066418a7487970f2c34e444b8ba228e2223caa9147103e607c8a3887eb159c51c43e994fa28e21cbc79f0d9504ee09d858c826304c43294393834623220f9c1f103e50c863d588e282ff0d441fa409b888e0c82016c86f02fd009e04d802c804b009413f802710ca0db21bdc9c913990586091816086e71ce41c9428d86f628d2122c2c1141505f6251865f11b60d2a06ac59b01a9058e14682910c390536160831b0f15035651685090c3d02be1228228806f28cc0a68a2906e6288c5178a27146e21a451a83cd0f3621ec51c8c9f14563a443ab89c50eb635ac628888f01421ba453b8cad0e0202bc4438a75195218b43828707179628d45178a2700760c7452e8d7f079a221451b86fd1c7a06447268a2d196a24fc4df85f10c8a33bc37d83fd144a2f741ae80ab068a219c2888d8b0b8e1c242e783e91ae605f4539870f03ce1a5c01b839701aa36ec2a48799109631946fd84cd0982117422540d5944e297451782b7079a1a5c06a818d0242058a1b9c373029a266c5154373829a0dcc3468a27029a288c517803b06e628dc18e868914ad175e529803584ca00d21b9ca27145205345118a2b06e617c43ad8a2c86e7288c5138a2906e61d6c51644b7834a069c45c43a184fe1e621b9cd6b18a2223c05086e914ee0dcc53a8caf0e02327c654862d0e0a1c1c519814d146e28ac40d8e91145e288c18e8a27074235fc01d86fd18ca28a40c88639138a39b44df8a7f0c8a166455786e313921a1c25b8e3d0bce27b422f8bcb015e1d242d88cd519de0ff41a28d8b0e121d6c2eb45e7938a28cc0a68a23145e289c01d83a1145612dc51a8aaf0dc62724552825f04ca245422e80ab144e079c1b48a5a8baf37ec3228d7f1ad628dc65a85c70b9e0fa46b9817d14e61c3c37d8a2517ba219c2668dd111521304388895f0bae176418f85e714f6180237dca550d521dfc3c9881e896f28bc18e8aaf0dc627243438a37137e1bf437d87831152142c3c984b70ee12abe51b86fd0e621cac3c1ca37137e29bc2c2c5070f05056e51b815b0d8627042c2413f828604fc1834a3f84b20c7451f8aab142d1b2637d8360806b050c01a45498d9239722a3c5490d5a151c251849494f327b4396891487430a7414b83a10ab5294e1668a52838717c43474057837a015c0e14a5388fe1ce41fa4a0394a605aa4f4ccd514cd164653c89e88adb37446ed416b88fa1d340b5832687db0b041e3418183020fa2102c1a1040a17aa1c9c42308aa1e421c5c59b07d9073e3a686c282f71ce4207414d944e28a40a08a371466053451c89b310f6288c0f3817b145a080c43088d3034615b20bdc843145505de6f98392829b28bc5138a29028228dc51989c508ba288c0f3875b015600ec2978a4d092e28b451281a9035628ac103817702f6073c4df85091172225c2c88a35029a0e2c2cd89c910d212040008a03109e14a44718aae9567212c3cc4aa18dfa2a8252bca2f138a245452b826705012abe51688970aba166c0d783168cbb0c6c15f878a8c03372c6e386008ae3332c66685710cb92ab64348a35084611544ca46c584a61b121c6c71f0719262639c87908c03377c6ed8df30c0104d609d81348f5b0b043d6456793a226242b34aa993a627c252bc9c9079a273435ec869146905ae37a86db0d7905a60b58a5702d12a8e6cf8a7a870328e41c0899a8293289c0f3814902c929e65448cd482170c74145410982160424521441f86320c421e5ca3507de29e41bc43218796107c1904a9f8412078a190c32103de0d32545c03b079a0c7445c828a933728e44f3899a903f13f43af8326839f289c0a081cf103d2a263228cb68de721a450140e381c61302155ca370de60aac361477f8de61dfa536cccb199a072e0e58a8887eb04fc1fa48c7841e03c209eca3903421174504413982be04e409e88c6839b332c6668593039a072c31a4a5b944e293c514816d02ee078a1f0c05107c117ce6c9878d1b29174639c8a4881c712cc2e84037945e00ec1e68037064a12845108a5d0d2e0484071832282ff17cc0bf437b86f62abc1ba45a98e7216a24afcd931b2a27bc52945d79ad6175c517474998a2289c5148c6503221d223b3ca7b12be1d9a526c0ab07110aae16c82aa933b0d0c191496599da0ff248fca2f00762a92020c0411281242e6408a7491df2464580891491c713ac392488584ce2a923f6cd9d14f51f4601d8590876f0edc3a6479b852e0a74307474989ee1442392c5f511091b8e48d8ad5123d1b261278e5e8c03265c6f786008cc71c5c6f9831f0727265c1c946158a2232aa0c3c18d030d18064b48724896714442e3448f99d20fa21d0c3a1145d11e605e81e287430a2452d8286873f133426043938e3e24441c6c79b0dc5093e1c6838f064505fe2cd8986823f05fc5168a2307260e8c3078a2f14520f7408f872d0fda28dc4e28a331496212c37e8799137e28943b688a50f2622a44ec860d0c2a166407e88f11216144c362831d02ea093c5158441013e152c2ea417f94460e4c1d1860f145e28a41ee811f1466212c51b872d0f320adc4e286fd05321fb44f683db07aa2a8c1cf8441144e1d240bf87ed1456)) (q (ReplayFast.packedGroup 6 0x15aa29eca391366222a29cc1a313ee1b4c51640bd817a1fc44fb447194661bf4350446f8dfa215c3b6444f879a28ba218c2c11395054e1378153147228ac2388a3710de0df2204c7af0a86253c49043838be228b4227842f0ee10dde3ce8a8086af0a3c307408f811e0dda0a9c15307ba0d2422c815707620ee45174313894e0c2212ac2070705085e2188a3282a728d44968a351456054c51c85ff0d26085c4cf858f08e221c43a2856282a716ec51a8313125a28dc1aa835315621d5c0a98a25146a28ac4cf858f0a721b541ab8a07065609544658a3486af28d4515899f0eae163c51b8a2f06a62ac40a98a250d2608840ca8a2304d21dfa12ac47f04a90c4e1898a3510d228da189ca35125a28d4515899f0b1e14e451786d505a615e40a98a25009e1a4c1ee845907ce1a044b18a2d0442083c503832b1446199c4d14153945611c41898153146a21bc2ff8726862728ac3498a35133e163c0a989dd062616e42da892d0dad0c4e5158a350d26054c10b8a2309de267c2c7847108b624b443783130eae0d4c1aa840906ae15e451b853d12c623ac2aa8a2c862728d4438898d0af228bc1f3896283871aa40e142cf8a5629820cac7bf09a5054e51c8a23059e28cc517846f088228ac51b858b145a28d418e899f0b1e1a4c2dd892d0cb617543df85db0daa16bc3ca82b5127e11645198a2b07ba0cfc09a822109fe13bc2298a3f140e15dc09481950a4e05d411183130abe054c1038184927f0ed40b5458b945628cc36c847114561a4c51a85bb125a1a0435485f1127d0b3e51c845914660b3c3ce8a47145d0ed651a892d10d2162a158c3b50562183a4d1c31d08fe1c3a4d0c9b910b512be42284ae920f04a419148a984820c2a2e4c4eb0b9121b6349858f0bb5162e51a858b11a215e2365c86d0d951a0651a8a2b1522163c4cf84ef0af20b4c4b1447188e2279c51c447193da288c2388a25147e28ba337ca33137e22a2238c66f14450c4e519880509fe11c4189466f8cde0d541a98865048228bc13788a1090119be511826f10ca28bc1ee866f0772055c1d8466f94561a4c5178a3f146609bc43283e70b7628d4496858f120e17545158a35133e15e429c82d30daa258c27f822109de19bc3408a070aee05d4111855e933728ac2c485db04a210422b2c5890dd1134e51a874d0cfe28f4269454f913a153c14443b792c619fa1beca390bfe26442b2421b86fa086c1db43eb87fe2b1c1f5460b9472182c4d0497b82ae11841d84975832a0c8a3e2c8150bda1f124b9ca3512bb24b44388538928b28e42ff89a2892b2534522446f892a28e423785ff145511be2378495147228cc3d0856b146d11be24a89e71471049608d812508dd12561378494926f249c49041c7838e227232dca35125a267c2c78574892b28ac11f865b0eae0d2451a899f12950c4e189827f0929196e22c865a8a6314c449b469d8822176c3df869c8cb70f7432d8a2f152e055c1d8485388e6214a32dca35047e24b4515858f133e196c29c8aff146d24fe34785270ad10e0e0968398868f0e0c1a3491f904218fe448890a8c7b18f431f8adb1459232e4f688ca91c70ccc18645c58b8a258a46dc459012a221e1aa888691af129418b48cd8a0a19da465c72d12e523263a686dc876f232c46683b687cf0f041f348218aa6208426043678d520d9a2cbca2501fa25d22bfc5970afd095619a82549143013425e488784821202437c7a11465219622f89e7147115962b28b070ac503de51280fd01ed216666a83fc90831ce451a46fb93920f3435e86e289af1d5c48a43e18d862b3c26b4037806e28b44208a2a806f28cc43280370df61e741678a23145e099c52340d5945a26fc06a4037944e00dc4e2886f139221643718a3710d228d41e68a2e843308641f0487f86c200b418b43a1946e21a409c4037806e288a085c3a1146500de4328037059e289c517887f02161e74519487f944e28bc01d888510fe271442c8a2d10ca28ac2f88037059e28dc5198a4b0f3a26fc37e891f013e0c742e0868704fe0a643cc8487125e07443c480810a02183419380fd12ba1d7a26ec4dd145921fe5168a25149628da437ca2702c521965168a2b108628ca1aeca2317960d7242cc85908ba28dc5138a29144628b44418a4b14490fee1fd834c90b328e401b87a11465047e6d08566806f047c01b484188ba210c51947ef81561fba3e8c7d1144d0f3e02f83ce82c71104511410b84b200ec0b1810a8f570c74334479b995224fa205c07512890fde20583f68a2b19e457185148f0711ec274477f86d2194a3b8c1a30bfe10323aec42b13221e423a9c26909011d261b48a4c8303299c5448180817f37bc05f4653813a194a387c09f12f5053e0a788608e0f14b46c547059be202fa359c1a70d6507be0f789f28df7047c01b46e98be20c24208461790821d4c0f880750c2d1b2e36a88e6888328bc13184408d3b094423e443f946e26cc5344401880210fa09cca37150a04e2346c93f091d1a2627785010a41197e12c897a872f21cc1cb465383ce050454f462d820a152a30fc36509ed18766d084cc8c030b0418c86688bcf05044504581813e160418545d98fda2a8c4f785d90b2628ea2e8c9bd0eb9173e40286b68b1b26dc42c404b815209c4025446f802e004c46b40998026005404c443b90fe) (q (ReplayFast.packedGroup 6 0x1e6c1fe45df8bbe28d255bc6ab0fb51a56037869e807b1a54063803c956b0a5414145e78342179a34bc9b30f4226122bac575146900be34a8697005d27764ee8a2e9563108c51c8a2b0bee21ec5434aaf90961bdc33b4aa999863362347c6a30d1d2a8e4f3836114f11d86118876095431d341f04a9f929e1cb43714a65864200b44d4421b84362892464ca65146d16ce09185b28e3721ac515871b131e2322466c0ab144507d60fa89c9119a28ba300c6011471256649687be921325644844a9783a21dda253c509109e129a549c84f10651fce51686a90a121fca532c599146e234443486c0919b299414045a58f6a2332116ca2b0bfe1692057c22d015d2a4612c8a2e8d070d8431a467d89fe1d3211bc2ad046d0a064e481f50501177e33e8acd0d0516fe2c785de8303327c0c0402d8b7e00b236ec6dd145d216e4dc86ad129a216a1edc3db147115b66e284e10ad929e62a189f28c6b253c53c4593943a18d42c94a8993920ee448e4a878856108c2b1473b945e0c9401d873a895f0ee41ee83b0845f08bc05741278b3212ba08dc11b024d2a1651483e70b76289a2e4ca2b0d26172215bc2b7145d2a06088811314fb1ca4425876c94f70934128862a94cf07a40f1453d8a7a28da2eccd870fda17646ca47218c9e299a2d7ce550e4216ba11bc237050d29de512885706cd29d640d89b3141129ce3d08a3294cf19142c98a2d0006287419147fd8f4217e451846d78dae2a4c44b4689861211f434483268d43140440287fc814f029c01986a094c716ec4f686d28e8b28cc28489bf0e89296e0d087cb145a0b045258a3094af0a14289891a8ac32894284884f0d5214ac2b048e384b2238a4bdc5bb06b227dc51443e187c228da48dc94f0a86246a01ec697007a1d523cdc1a11456327c3cd434d83d20d321edc87107b51f4651381410fa11bc651986f1125d145628a8a328e3309cc00187968c63289c51a858f125a287c10683b687b7263c2b143d58f4e160c318841084ef09dc38c418984c625ea0b7c3d507b6290a090c189024205ba529ca2f078200ec06343f188560fc4339436384760d8c16f4a3d858211644374a1f946a163c49682d2943724b40f54a0b91aa13ca35ec9c90da624841dc86bc887f28dc4a7843e93ff054c1f38a26812f025c46149f390f627be4a7891493870964243489590f6253c44a478984960c9a336c03f0ea918064d9860115b219b22ecc7ed0bb21e246c94909825a24222c5c50109921ff21ffc7f10fa50896512858b09fe08941ff49c1947221c42e143978e560e5a4d2ca270eb2175221ac2c10869009602880250ed9268e517826311b1266e5138121031205a240dca37138228ca2a7c23f0501087e112821f07d50f8e1f18c770142223c6288c4f150e31e2219ca37145a270c21943df944600fc1ef4195832a289a2a3c25b0a9d09ee13d8546808f011c5144181830228aa2c8c259134510a61b085908807100c21446a180221a823d1c99b144d1ba63748a2a8df70444550458d8f66163229fc84b0a7d0a16088828489ab135451b42b184b60ac2092c00f02490d9e1b38a2487cf096c1f3432987821bea0f7c32903dd16163d185848f9b1e8440d4563947219cc57d85628d670b2435943eb87d62892138c2710f991b663d186d88f2f1e5c6f34601934a28e228bc45904c61802099c115026628e44d985168e7b007400c808a812f008c00f808a80c706340b44029812e00a403145b38e7a289a10bc2170b6527761dc802a923f247c518496f8346085c4b7840c906728cc4df8832939b0d0c13949bd915a19da269c92d09a511de23b86ae93771efc36a414f88c2053a13ac2751375224e13788928eeb0d243ba4943928628ba29fc27f10ae14fc50d4993847e0b823cbcde905ee1e5a4c6c145144d25d6230887892871ecc73682630f7a11845238a22927f17fc4c78672923f08c41704055944a0cd40278054922f2224517490794620c6c03782e091d714043584285929e2a820c2c3c10509011e28d8185008e241a470c94f10d22412463c0390d0d222e43d888a8a67253c2998a788da71b4c48c48b7946626fc280892e91270c6c50a460b825a0e620fac92d144e00ec517404180b6010417441f3947227ac3d9860b160622da03cc1f300f207d2446c5ff131e19d238dca2b0bfe28ac2c786930e351ace03786b285ab28bc1dc8a1e85530aa416a876e8e2f28b43ed85f109b915b66f08717063e1c7c36f83f709b611147328e551222265c2b68df48b931724515488b93ca253c3968904907f250c41f486f8856263c3c8486588be279420747f59016204452247df81560532245ca390bee26d4245477191fe13a2335c075112619aa077ca35047a03ba3a2c84f09311c9e028876c8dc327fc51a455180b615422e5c98f0f66172a36bca2d0d52225a36ac2210fbe0c9a369cb05122d1a8646a89928d0317345148c6518da247a333cca90cca33143fa465b90961cb437e876c8b730d6453145b584fe213c18745918a862382214ca0f0b9a31b44858cab0852164451545af9cca05b6222816c886b0c6c3874181886a06022c5c85709fe1ff20ccca2500fe231a0b4c169144d05b6370888d09b62194200409194c20504513408b98ee31e4514819912e9020e0488083037d00be0b6808b005d157e51c89e50f66) (ReplayFast.packedGroup 6 0x29646c34079814e0c1a03bca2f055a2b8202cc059012601e403b42558c82095431e448f84b228ba1fdc5470982319427b438d84fe18a4555830c817302e410481d685fb327c17e8a2a85ff28ac2f886550c5a148217ec9fd091e191465b84b285b32b640c642bb83e216ca0e6ca3700ff28a422e826300fe28d44a784b704be09041328267022a1d3c513415b8856263c209411592f6167203fc25904be0904132847f117212dc18e8af500fe28a422e81d9040611744a7833104ce28cc37e83c914ea1d9c2438051125e020434f80c501f60a1427f851302b61aec155878880ff22e4132825904be0c7416c807f05b20454131825911720cc40898aa31d22253c1338af7144e16ec2ce8e3d189e223c6b5868104ca11fc57a84b704be09040358e6d1afe0c7413f82ff05fa37ec5048a331ba210b421784710dfa18e414284871c9a02043b38a2517ba014434f839110ce0cbc1b28a291456327c6dd86070cce32a427680c501fe04045e58549039a0f142d88859068a28342708711063e0e3448889971be6377c30e82bb07f60ae203fca33129e099c120847f0dfa0a14512807f1296117418742d984c62bdc51385bb1172099423f8af504b2253c198825f048212dc1338513120a18d423389e714d21704504827f1466206c23889f50dfa1e64125876705b21f0c1938a2b0f3e11cc10e8a070d26160c2084af990961f0a57bc75b1451252e425894b14512bd6518823d0846241a578c81b0d8529a64a7846713ce2824519881b14d12bb6216842f11392bae3d1822111470c9c3a688a295d300e43aa40679452013c104806695cf12c43004891896622442e34ae5938a0f7448e45cf946613fc2e7486d90da289a566c6070cc92b0e5198857125d288651987b511e903a6510808f01d1283e65f88588e7b099c2ad872d0cd10d961b284c118ca187a376c6ed0e7926862e686070e0217b456644cd9b461332288cda30a21159e6d185668e133684288452d8a5a1c2244fc52d1b190d161a2870887fb335c1fe448f99ae123a1f1c3e3195921d61f18cae80170f8c00540a1814232b2303c0a1195d1736050800a8b63227c2d845c7913e171a2a9c89f1955151e5078552895f283c2e6436586ca154a1eac60707a912b62a38a2e84f709ec519440393ca12b20c0c40303010d8e22e89a084b7096c257404d86c628c2012c04d004921ce43e887288f306ac23c47a98f5221d24fcc25913f11bce4a786f2955f1ec45574a939586289249fc93f1471129e2538a328ffb2a4c519425d8f661ff2053c25d014d19463288a388a43140429045a59466213c2d2485b93c2216a142c11305090ac61588a2e8d971e7c365412582a204922c2c5f50b09198609b866095c702dc22e86530efe0b2c3e5475384c611643a944cb899628ca56fc6811ad52b5e636859312151cf6380873c875b2b5c6708adf195e0eb44b28c9f0ccd2b364b283ac8e7b2b341d646818d02028450785cc8d03002c64f8cad0e02131c3408666816f00cc0aa8265016d1a0650786808c9f0d942e645ed945a32d43228aa88b27193c39e85ed0b250b3e4f682ce95c308e43074adf801632bc3804add879a048254bc2850a86253c289891494e728cc37e847694e309645174921935224824c6c1531319261e3d08a3292f335fc6c3824c85cf0b9c519494b944a083c3ed48f184de285a473c57314b921ce39588e690bf093c21f4821863a098c18647c38ece1f0a3bdca35145e28c411e82c10aa11dc61d7827f0ee11bee22e87de84a328ac51386930b12104412885dc8d230f14307465794620c9424682e1047e08f44a54169924e195a08ec11d02d10f861c789c507c11a3e02184ec80f728d44c38587116619fa036c06d00f60b0c0cf89788a9728945ee877b06ca313c410440b847e110214bc03f007617520b1c5f10d221a3a0a5c14b04c628ba0a5ca2b133e0474091885f0672052c091811d1456267c51783c115aa046437e88f911e2058c1cb823f0276233414b89c510a61bec1ee8a28852f289420582971445102e5168a23159e0c7423d854b0816036242fc575047e058a14bca25138a28bc1e08acf00760c7423d8283052e0af43b98a710eed1d9e54b876c8a4313bc32588050a41094e51685f10d5213f2126c7670fd905ce12682530af105c60b9817101e10f1e009800d057e0f1a2e4ca390bee29cc42f456990e628ac2b48a070b9127e618e870e923f01d427589f9123d11e600a801308ba11e22cec8690b3928164df8a04911b26cc4464adb8a3a28ca56cc2ef05d6062a56bc0a1141e173243ac9e510e92b56131845907612b4e359853a93c707c434981dc93430cd405c82c1062925465f9895117e10c461338825062119860af8660928b28e43d0894492ab08e419146ad92aa1ab44f189a08b5f24442d74ad1863a096450b4acf945e00ec1e0831d04c6031a566c66712c92b2e46a89f6959308fc5524aa1954228da341c11502221a0a261c08109851f6e5128ac30e4e03ca2e8c7db156e1742256c9b50bee21ec42684ac939b27343cb4a8182ea2a0247aca330dfa23d2563ccb7197d27be18d88a88e1728e42078a370eae0d244f747098e121c2c52c8d8a958b327c33344f7941e13da561c04f066a03ca560c0d512751e6e670879b091d2afe636890a957722e418e88a89573))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf442588690d062a7c49d89290b15042e01d899b047a239a00eca2f145a28dc5258a23003a2b8c512401d946e288c5178a2d005a253c434801d145a06bc25d8138803b28b44a7872d065200ec18e8a25003a07445598a32804f050c013407b8216267c0db8a3710d2061c51386930b1e24b42dd87bf157a28cc1cb86fd0bf610ec23e88a309fe1adc35887a514ea01ea0b5c9a3133e28bc40f816b0db60f444fd4187946e21a40db8a23145e061c18e810b133e014425c8abd129e0e8451683a314660e5c37e83390bf6161c21d846b00fe1d1c23f81e3050228cc37e84710cfa2bc2140c40d1412025423a8281064e22cc27f8ac28747042c51b87cd14650e8651b81b71496042a190c9e1101104e609c83090d5217c412984dd1542140c41d41b98d2606e437441e3863a11fc4f841b987aa1bc20dbca23144a194c0b341b5863a01fc2c04167944e1a4c2c7892d0b761efc0b341af896a0c8453286cb1465061e0f181b9036a0e8c5138a23030e078c0dc81b50746289c0db8a33035e15820c3c1871459078e1d08a2303c6194c51243a1944e232c51b41e383c628ca190c32110fd078e0858a370f3a288c1d0852b13da02444df81e3149d0e860c38a2c84ab256c36441af8ca6288a0b3c1670ba900764cf85f10c2e0e84184832709de0072085ca3107be0b040d781b50372074451b8a23145e0c941d18a27007612e44a78a2504aa091439e810a87bf06bc0e88a371462288c51784b9144a28cc396821915650e8e49685be835f28c41d182c1035e289c51b8a2307be28c41d182c1144628bc055846887bf21a449680ab0f82099c4a786e2874706bc51b88cb144d06be511875b035d0956517876b0f5a09641948ab4835f288c0d78a33146e094c3a68501145906be3298a24830f23342aa4107945e00ec192823d0e762a6c52e40d3945a26fc2f88869145e28c41928145129e29fc285812d067e09543c083a3040e294c0c34005945a26fc01685f113da21a4511803b04a60b3c42787f30e9a0c9c00286f501a627241e083cd020e06ba10cc2c113f106be2ef893b05a228120b3c17504320f7a083c1af0e39034e513852b13da288c192809103ce059c0c6807312fe034c08385608a0328dc4a78a6a84ab28b42f885010c960952527ca2d0be21aa4253881e949326fc2838a208b7f1a4c2dd85be9403289c349858f04420eda1cbc3971231159e0a2856693e3073445443b7946a289c2dd892d0b1e287c1db44b7944e313c40a84b68e1b28e44d989f083c7080c0f388cd0342078a0bbca3304e637443038ac5098e2ae43868a0d09c218743888ddf063e05da4d1ca2d137e1d7a4c6c9e707b51b160d185ff1491090e12186c482ef393451b827309e205da361c1a1119a15521e9c5ff1471002642a8008849728dc37e894f0d86092c1e9414b8296045a210ca2f04b20acc260425b931a096a0ccc17f03320c1a0c5c421031610b420944d3946a21a4269499384d22b4a36eca3504421b7249fc5ff13d6172a459ca35103622cc3bac15b0cfd1b763a686dc85e709bc22c877485b30bcc54a42d59462108c16a426b868624fa078ca25013e0382059ca3106320b62022ca25066a09ac059804501e126262ef842b1325261e120814c930b28e4211898885cb0174172495793461a3c46c46699472279c2b5887b02661ef43dd83610cd224de131868e908316ec49b43fd996e32fc42083fc8b1b263c2c64949847a108c02d49418fea1ac249fc2f1064524ae03c892794620c9403782e085fb32dc17e8a2c812f35ac04b42ad9ae60ab2259c5a10f31025e04b85d9102a12ca04bcd6b145e361c2ec87ed012e12ca48cc4bb10a521ce0e684808ef728d41a48a2f07721dea3cfc79f10e51dee131877a85b328c411e842305d2016c16c42d5946228bc11e82e905aa277402d8940839f28dc3f481ce913f06e40da85d28f0b0e5c429439988760c9a14ec29d0731051e0a3814513e50ab644f82ac85fb327c3c282fc8b2732dc65f8a2d10b20ff42c98841993e12ca17ec2fd0b2627f240bc949124e2462407c94f12ad05b638f861d02d91b861a886e08d9f28e4435893e85d328c411e842305d10b86518823d08460b82116c6cf045a01d4246475d90aa212438b468f84ce253c48a4623933e21043ae42bb8d561a8c4cc40e1944a01f407e84e8803b28ac4cf80e1102e0aec311401b803a006c512847b013e1a3a0c2c185145d0eae3ab8a4f075624521cac757072a27242d344058b8e28ec6b58a2f101e025c20248fb930e2612389ca2b193e17dc6548ac68cbf0b0418c865e898723ec261416d9bbe24ac0b645af9bbe1c4c6f9831f132e16ba4fac23d05150ad615a87548a7b1d5c29e49b98df21d9a4d7ca270776266a32dc94f0cb5252e211879084b70d2412d4009929a26e400444498892299a419c45d01710c2e05d830a8f132544202477b945e28d4518842306321dea340c6f914661ee42f4400f801e1d0c08b45e99466215c4194007800e17a232aca330c7a0e343e141d7840e1aa40eb462d84c60c74316463d95f228ca316c459115108de11b8a2e8c532894427852b0d5226ba2d9c15304e2289a2d8c2630f55159e1e08ad48a8f28045174521945e098c39d411f823e024c2b344cd945e0c8c22984c1863a2ba225bc61f09650ab630e84cd0127) (ReplayFast.packedGroup 6 0x65408c80a90bf629f20a1c9f10f4a173c1db41218f26280a08bc03f1591011e519807b02420f741378a3714620c6c05280bb144a009c519800506a60d541608987048216d418a8117127e0cb41998143028a09c40e3853b0e86062c035839101021574103804714a5050e05d8a33144a02941a98355048228c418d82c10b6a28dc00281430242261c513858f0d261d5c0138a2f114214ec3a1833100de0e4404083eb125a0f5446788d10ade036c01f85d3134a08043d8874d043e138a0a1c0a514660d2403d412181a628cc03d8a33146e28c41608a2f014a0d541a9865b0c59046637e8a2510ae22ac112874c822f14ac18540a5817628945198a2f063a098c052899f13fe215c08b8145081600ec1e08283146e034c142894f0dfa1e14237876f0b0e10ec47c82bd0aea079c0904117945e02944ff80bb144a28cc51b81170bf60a143c24117814a28dc513892d0b1e1a4c4cf88690b760b72054ca2509de13fc315822307d502965178263063a02ec5128027146628c408c844100760f9c290823f0462061451b80d300f621a432d89c50dfa215c1608a3d027626c43b788a9014a02a415e81a5022d0466519807b01a628bc513858f004e28c451e81190582098c4968693063a28dc2ba823f02860f7454282b1052e1efc4368aa50f2a08dc38d83bd055e1e4420e81fd02960e0c2568197073621a41db833f008d052e5188a2f004e28f45138a370b1e04641944143946228bc0138a3d144e24b451b858f023215d434981430536052c2fe81f28297009c5188a3d145e289c51b858f02320ca20a1ca33017628944a7846e823328c4160831d0d8a19ac17040bb946601ec05d8143081609dc4cf809f004e28cc5178441063a098c01d83c106320a0c51b80d30dfa0464434894f06b61dbc54c876d0f26052c1a488db02761e7440e86b88297052c39681b486b7212c1c6414382860d6a110c7bf04421e8c193435b80f628ca0a1ca2f04d2098c18e80bb144e054c04f8a33146e001437e835b08fe253c19c81430bfa29f41c685430ed9050e5138263125a02ec0a9894f14661bf4002831d0b1e1a4c4cf809f02860e343b6891310d20b721adca2f146e289c46585b083e7281c0d689a48287232c51340bb946628c451b80d3145e02ec517809f0cbe196c28b40bb9472050c3de893f0b61009e519802708b201ea013c463145a28cc01381f301760d6c5178a251466131c06983de86b7009c05d8a33145a118c0f98a2f063316cc4ff83550b2102ee5198a2d08c6009c0f980bb096a28da0f9ca39136e251205dc027145a28dc05d800514661bf44df8a2f063a098c434803b07821244141894f0f3a212c1ad8793039d02ee51b8a2d144e009c51788cb0921009e5168a331462009c05d8a2508d6213c0698366817709bc18d88f1086a07ca013ca310636118c5168a33146e009c00282c10a7e11d4512836714ee02ec18c8a2e88eb28bc51b8a2d146628c423180270582001432d85b088c728b451b84750a0228cc5168a3708ea289428489ed08c61bf442b848501a629dc05d8469145d140625a8a30898f16cc13789ff06a6221a25aca4b144911d64f6846308ea2b44517447588c628dc516847513da28bc248ca330dfa17c441c8005013e0c74131826909020e3419c88a5129e150c3b6447588ea01ec519447593da118c518831b11e2027c5198a37058226c4002853f090d11ae51987df00f5107e22d86c28307060c248812d040e225a1efc84f06cd0956298825487ab262433f4119945e09a44c98119029706940a54367944a14ac1b3420b8416174a1e8cdd104990efe12c841e87471b8451a43a1945a32d43228a0e86330c6416083ed0b6a270a1cecd7f17ba28942ec89510b8d0e5e51c82c112950d7e30587a686b71dbc5778772865321a450042dd8f7e2baa126ce3d098e0d1450684e1151e0932156c8590c8a164a126ce3d146a151c2a4816c82bf057c126418987720622005c00b0e02327c1f141ef916a1d9a0e3c3bf03dd0466359832504c21d841834117860e14ec08c8116818f071c229406386be0d6c03140938e12024c288402f9446289c517803b079a00bc12c831d018d0a0643485ee84a714b409c84e10b5d06e62dd893113ae1b4a0dbc89908be0e720bac25f035d057e5128bdd02e904de349813702be15920d7c03b079a08cc552418784ce1cea085ca27145e0c94085417592a20e7a0b5cd751b0e09320b3c1e700762b720b2c59513e501fe0bf807e805f289c511831d00760f340b28241005d008e66686611995008601180210a8d050e51c886b111904e66b582ac81a70014519807b947217fc4c64027947226d4367401d8c7e0fea002c07b034228cc5168005003a01ec0698a270b7624b45118693135a05d42c787bf145e009c51882c10f95034e0028166804f142455e858f072e15a40dc401d800a289c1678166800b01ec0d08a2f144600740138a3700f6034c51881391446007403d8a37004e034c5188219145a28cc3148004827302ac0a640d38346296c18e8259145a1aa4129803b10d206bc51989bf02d5009e00e807b1446289401381a90b21007603d81a1145e288c00e8a3101a60b043e5807a81a7007451b807b00a2288c4a7872d145a00b443481a31466212c37e89bf15661d9c55082dd0f021aac35180d3137e)) (q (ReplayFast.packedGroup 6 0x35fc3328ca912ca32fc506834504a613844fe87110046287418f88c302d9029651689bf0be2035435486d9050a215c4a786fd0a86144c23988530ece1b3440f4071803628dc0168a4b1459006e038875b0035010e4a787630d7a1cc4289402b944a03fc0218770803711745ee8c4f06ca327c654864f0c0e199c0168a33146e1f342e68701144e01c456f80051c9a029465b8cbf00360d74156401b946a2894517809f016e21cc1a881a1138e083c0a88449040a079400d809f1042045c0c4401b9cda004c2258dbb1ad60d142708d6b144a28bc51f8d7f141a027c05b887302a208140f281a1146a004c2258dbb06a21cfc1078449138e04940958dd11d220c7431c8dfb1c7a04643d2802b085e03d415c80810c3a006c6ef824d0cc602ec07b40f59ba218e440d842f08e2145415c827f100a187407b8ddf09f2198a015ce91144a083c517831d1ad6027c6fd8a35082a015c1b7836b049a03fc021802b05f203d208ccdd11d221bf44a78a25041e35fc31c8dfb146a1cf41e4813d0eda11c4028808101e2006c1264117865e05ba05dc32f070902965128071145e28cc51b86fd144e16ec349831d013e00b40028a350be226fc0d080b710e60d440a8873f02461044319892f10aa21241e487a5144e2064208864d0c661ebc34e851480e328945178ae308ba28dc5128a2717ba193c62783650c0e17b44338bcb0aa60e8465a8cbf06ba2894517831d1ba228cc516802d013e28fc42680d30f9a3a444df86fd129e35ac6bf8a0d15be0d142dd85f10c8a32d44338bdd0c7237ec0028e3d193e04dc44889e91ae6047c6c38711063e01c46dd81391bbe37cc4cb8911017639b40db8e4112d237bc6ed8dc50fda02942f9895f102e0bfc15d878081770c7451f809f04c616c43d28654814b28b42f887ed12be19ec3c04071826e027c51f884d01a626fc37e894f0d2617c4160846900e206e43cc87c3116e1d9c2d087c70f920c9c3128787156e0c843fb402d800a28d45198a310582108c0168a2f0ef62bd403d8a270b7602ec0528a2d034228dc22e8a13132a1a3a052c5bb1462108c160831b0a12117453080ab07da011c2da85950a4e148c3e5898106720c5c38587b9014902ee5178a25013e001451882c1146a2bd403d8a270b761dec0168a3708ba1f2c05b8165089501ee51a8a2f047a108c39d83cd00f5018e11d8062814b1bdc33b402d800a28d45188423058200b4517873b079a2bd411e807b874622e2016ca3713ce3a442338005146a28c421182c1063636f46fd8e3d1466289c6278693111e1734055814d136220ac1878d7f04fe253c37e8a2f1ad61dec3b38af505d20b8445c82651cda112c39c8c9f00ea069402f81a30da2028451684a107f6206c380863b04f214746c988eb02ed009e517817f035e0c1a002c0a5146601ec3ad800480130a7c3a04005946e28cc516802d0176002436c8543145a17c45198509146e1aa426e86470c9a009c42d802d00f61b2c08c8117031e117400280ab066e28bc18e8259061a27b42418376801302ec51b8a2d005a28cc03d8a25013e034c05d8027146e28b44348a330012048412a863482432894519807b147e28ba004c0bb004e28dc519800913da28cc51780a5144a2b8c03d411d8a6226a2069c2670dfa156c2a1835b11490026434894f0dc624a408c86cb145a26fc2f888ef06c216142838671018200243c087170eba12ca05dca37145a00b40528a310176034c08e88251352079c5178725007602ac232411d946628c4069826700f60b0450940d3946602ec518807b08ba02ac51b8a33004e01ec0028a2d0be2142435484dd022e0b0418d814d0b6a034c1b3411990d2248c4a386e2822f216c434894f10ae1b8c49480d6817728cc05d807b14620b04133872d142502ee5188a25146601ec05d845d01a502ee5188a25146601ec22e80ba81a701ec160831b0e1e2a4205dca33146e1bf44a7807b000a01c43b640b3879a27d2054ca2f14620b0439d83cd124e02cc12f88b9027e0472052ca27004e24b4349858f0b761efc4d68a33146e0a04434894f08ce16740d6872b140e029403d80ab0af50296518899f014a10ec45184ef0c4102964cf8a270b76253c2ce872b135a06b45038267145e0c74434892d10da1a4c2c787bf00f6246c3c2847309d6289453d809f08fa228c1ad84fa812b063c0e1407184fe212c122404794620b0412f89271575009e519802708b201ea013c04714660294054807102a6289c2d98027088202543a740a9869228e451b85ff107101c6038807b146501c651980bb144a011c4cf80a50eae009c1a98355146e034c038840b027602a451b8a3301a6196a054c0a904c628ba054c6fd10ae28bc18e803b078227c4141894f0f4a1dbc2e7812080e328cc0528a370dfa0d4c1aa80bb144a215c023899f0eae009c5138693145e0c740a18a270b1e1a4c51980a5146e1bf406980bb144a215c02386d9133e1d5c3ce82110a561d640a58a330176289402386d9014a28dc10887590a561e745178263063a163c34980d306a60d541208857133e1d5c01383c3127224f40388759144a14ac37e85fb140e29f439484a50232039408b88ec80e302a40c282cd034e01c4512869f01020fac13d855c830b28bc51b86fd0eae14ec1958033129e0c5c141876f0afe04820a5c5790f7e) (q (ReplayFast.packedGroup 6 0x1a1a0b2ca37147200143bd800b13da16ec51882c10636001451a8423145e08f406a892702ca28bc4a7872d0d7a135c474416584ce0c1449b88b90da60f3c4ca413f9c82059209ec13f1cca04f4200418990ae1fec26841778e4605da09ec445027906160a1818482cb38f40b28827088a04f40c2c401084a3934391418392d61114720882682df35ac1a2414b829a376c18f814b0e3e265c0a3872f07ee39940b741818e3e1cbc0bbc1471cca10040b7c445028505b66f7833a82cf10f472b41659222395a0b0cde11be905366ef87148297377c6fa41479d1e1b7a0a1ce8f09b504fe74886de827b3a4426d413780ea1392099c6dd145501fe2cb807e824715e41ea41218a36060a08ccae7147103d62018a388037006c51940e18282059a06ac9491461032e2fb858c81771aac19040a785fa28aa04ac3490a7901b62608a2e80b3031402c4061826e28aa021caaf146500b600680a6801f119c415400b800a28d4519800f147217fc4f38a370f9a21ec2b5813314621eec1b0800b10f6279c517804312ad009e518805b00da1faa005c00f147228cc51b87cd1462001451a800b020e002c0078a39146628dc3e68a310636279c2ff856b10f6001451a8a871366272c0168a27119a0974230848f145e15f411e89071472279c43d8a330bfe15ac3dd813306c21f345188005146a28bc11e802700c2001451a8a3914661f344f3887b0bfe28bc518823d0ad61eec09983610d26233412e81d504061cc457383390b060d7c03c829314be00743074061938a2452013c29106f6183a00ec9c9052d002e2578a33001e28e44f385ff146e15ac3dd887b0266250c3e68a31000a28d44d980271d1e35fc1428857129e1bf4573843b1c9a1bbc632800b18da00743038665012a289c6288191030e13dc30a83fd112a051c09089af1ad60cfc0304095801e28e451b887b13ce28cc013828515ce253c01683d9044e04b42ff81330ad61eec37e86ef10ae26cc528898b0f9a28c418d8361000a28d454389cb10b61a4c10188cd145e010c11e888908a208b402d89f302d20594347885f110a074c0658375039605840e2827d01022502030cdbd1bf61e5c1e84027801e28e44f385ff1466289404f8a370f9a26cc43d856b026628c44e587bb06360d84013833511260c444a78914804f003c5198a39146e21ec2ff89e7026615ac3dd87cd1462001451a8bdd005a28940138061030e22542904061996e35fc51c887b0bfe279c099856b0f760d843e68a310636250c4d989cb146a2a1c5288dbd0c9e219c7478dfb1c7a313c1b28a2f1ad62b3456f8043047a11444ab805b120e327c2a4885f19520dfc1ba8cbf00c222e40658a6d011631945e588591c9a06041cf8345027205ac2b6407f81ee038413f872680e30b0c41a402d801e28e44f385ff146628b44db802d0d5214243208a3714a221ec2b5813301aa18643dd8361012900b65168a25146e009e0078a33147217fc4218a310636001451c887b13ce04cc2b587bb06c226dc4e58a3514622ac45178669047a1d8c02d895710be0fbc1ba83a70246273c53c400f88ba003a011c87d004d006e42b8470801f01c4007875b144d003e0078a2f00460b34165801b067201e200dca33000a28d4016801b146e003c0a98a2f063a09642dd86d9129e1bf4013887d0f3e246c11f89c90c1e0a54466830c804f1b642a18857145e10a448c803f056a1de2011c00f145e0964523400f805a28cc51b807100361b640028a3510ae1bf4517831d001e0d441a781cd0482078c4f8800d006623043d285cf01ea2354345400f9466001451a802d003601c451b8a2f063a1bf452588571ba21f3436c83971b7604643d282cd0b9e01fc007803b004e1d1c07a8754801f374400d802d146e292c0388005146a28cc3e683971b7604643d288570dfa173c03f8a2f063a1b6401183b9017628bc0028a3507720b2c18e894f14660a142dd8693121e23dc2378051097a11fc19c800f10a6048c3cf82970a9d02ee09d833908fe230407a84bc8047374400d802d146e292c0388005146a28cc3e683971b7604643d288570dfa173c03f82cb059a28bc18e85bb0db204f47368c4f111e374400d802d146e292c0388005146a28cc3e683971b7604643d288570dfa173c03f8a2f15be35ac36c82850a26253c2dd8e4d1d2218e46fd8e3d027e0ce44298543017631944dc86cd007e31b42788327102a327c128890b07c6008a09fcdd1003600b451b8a4b00e2001451a8a330f9a0e5c6dd81190f4a215c37e85cf00fe0b2c1668a2f063a1b64120847f0066230407a88d50d1504f654b88cd11aa0ce44398033118203d4345413b8db20a14289894f10ae16ec349885b10a6150c3cf89b90d9a1e6411f8327154a183c2c4824b007e1e344d385dd0bc2102203fca33000a28d4016801b00e228dc5178adf1ad61b6414285130dfa253c42b85bb0d2639343e68e910c7237ec71e826704c601fc34781cd0ece39b4627833918ca13c442983fb0d9a21d419385890492327c20880238d0a008a08cc005146a00b45198a370f9a046400d8a2f0db20a1428986fd129e215c5048a7508e2092c27f812104ce291a090c76705560c9a08cc1a100e102ee14286d90175045e3ad8a2681eb253c02882990ede2a642a18793073102ee4298a570f3e27245644023996e) (ReplayFast.packedGroup 6 0x154087804d034221940c74037892e2174274808100c207c4011884b146e253c39686fd0ece196c0288a31047a0c942118005144a14bc5138209013a21344df803714422844021893b0a3a08341958a8111920e9439c83ca80c328b422e84f280ab206c5128209013a137c07980ff01021ac4135851c809b03b411e8423144a02742198437010e02143ee80fb01d603fc080803d878a03a201bc6fd109628944df850d0ee200ac31e80fd018a0d0c0268322806b1c7c09e4023946228940118a35145e00be002852f144e24b42c7809d08ba26c418d82c1061e08243e5825f1066278c0ac88d5052e026403780e701b5008e5128005001628ba00fce3d027d002e04e8a3108ba26c416080470f960544419400580c628cc005879d006a007c22c8a2f000a28d400f802300c628dc01b802f022d00de12d80a5146500d651c89eb06fa28da017ca2f0046002c5198a370d5a001451a801f07721cb4031802f02a61b64427852b0f3a098c4f6865b050a253c2898377097221044188837026a00d420f800b13da007c0318153004614ac519879d0ea217ec09d40358d4a0b6402a8806805f0b3c5164023803e008c5198063146e001451a800b0306289404f820f0f3a1cb437e894f00fe00bc512809f00161cb4011820f146e28cc37e894f00fe007c031879d000a28d44df802b006e28dc51989bf144a027c005872d0046083c37e894f00fe060c00f80630f3a001451a81530b762acc32d8051145e00d41dc831d011d00de51381450776266c1918ace805f00dc512809f0e5a083c37e894f00fe212c3ce8a3502a62acc3b38a2f077209a4131831d005e15cc03689550c1d00de51382f31566196c0288034805f083c51a834302521954261881b037a06fc0418743011a08cc1464021944a00844af847b0ebe081c3b84023945e007c519800b146e060c0028a350692008c513872d05e62acc32d81d100a2212c1dd81451336289404f8a2d137e17c4031879d0ace276447a80370ebe020411c82070f05008e51b8a33145a26fc00f800b00c61e740a9809b1566196c42581d100c2276200fc063001628cc00f8a2f000a28d4011817500760f34017831d0db21e7405581e70eb603841c0832b007a0c143a74055933205f4522402380c6002c519801f145e01540028a35063a289c2dd8259146e27b439686fd129e203c011863480ab289c2dd80631466007c36c800b13da1cb451b880f152d00be031800b1466007c517852b13da001451a8a2d059e024451381e702ea00bc0528a36803f007c5128095013e082402a401f944a002c519809f012a03f400f807d09da014432d8a36803f01ec512800b0e5a28cc031879d013e025407e801f145a17c44218a370cb61bf455989bf00a21dc405d8a2f040e268c15e407b80161cb4519884b012a28944f68a270b76205c51b865b0dfa253c0dc853300a21d9c104807b01e228b204ac063001628cc3ce89ed012a0df451b409581b21d6c04a4035945e00ec1e686fd109605fc51281cd006a175c0ba831d03321d0c14183010c1a29d43f440d9944a025451b80d9000a28d45178421079a096403b80e1064503665198a2d137e002c031879d10961cb437e8ab30d4228bc30680bb801628bc01d8005146a05d401a831d0eaa0c143bf409b8e6e1cd4298897c812b025405d8a25041e002c5178063152602041d9809b13520ce422e80b70b21026e5138a37012a002c5128005146a10845388a2f14c620fc03b832308ba026a05dca2d144e002c51b8a3300c6213408e8a63107e28bc5128095000a28d4538842100ee0c8c22e809b816e04942c84095944e16ec512800b13da28cc0028a3510961cb440b809f146e06e432d86fd129e14cc5598a2f00a21d9c26b86bd04120c7403d8a2d034202dc22e808f14ea0bec16682cb060611fc1d788d5023624cc2f5408f801628cc4258a270d26018c3ce8005146a00ac3f4863d0c1a0d0c2c48243064608e41b8407b80c6002c519879d109627b4396882f106216ec5128209129e1bf404f89bf0ba202ec0b187710906266425181050696018428c868880c7002c0028a35146601ec031809506920f4a031c063000a28d403d8a33001628dc0c18351069e023c5138a3106360b0412080d880c7002c5198005146a28c451b818300f6023c513809b0582018c0478141144d018e0318a31084609c44838738813727b43ab8a270136253c54f8ab307562724085406380c6289a0c1ca390bfe157a054c719030501ee0478a271462001451a807b020d026e133873a80f728dc519800b011e289c03d809b0bfe157c3ad80a8813701ec054800b011e289c5188005146a0e5c182873a80f7002c51b8a330e5a253c37e807b0f6626cc43d824b0c7901ee51c8a250136023c5138a31000a05040f3847900f502a651b8a33050a002c51685f10a1226fc56088f48137001451a808f144e026c10980a882cb371435a818081b328c403982e501b1023e5198165146e002c00287b3146227ac51a85ff0e9628bc11e83251096222c04a83b907de023c13189dd11d201cc16f883d14e506d645c8550835f00b45188455125506060a6862f080e1c140c041a78dfa17a20d2ca31064a0b820c8c12500f1063e51a8a2f047a0c9421186fd129e1cb4425877709ae1af404780e90ae6231a0c5c0390566)))) (q (q (ReplayFast.packedGroup 6 0x22651884231466007c516850908be002c00286fb109e28dc1b481af03be075c1a8820910ca0b140234085805e1472023c7450a52011a03ec2470b49011e5198a2d137e049c44b400b945e007c002800b146e292c5168203034202240058a33000a007c51b8a4b145a006c39681a101ba253c142815902a205540468a4b028228b400d8203034203745138085146a05540a8845f08fe1cb44a78a330dfa0a1453a807d0b4a011a046c91509ae144c28285251442117423f896e811311740ef40478a26092a00dc20308ba02ac00d84f300ce0554240400b808e28b4005875b144d002e0028047145a068406e8203001628dc4458085146a1174043c1a1040628c40ef806702aa11544938984810b253c396886911c216e422f81de808f002c519801f146e0a1437e894f034e26fc52487b114dd00d642381ed0ba5008618987d6801728c41928dbd00162f6c3278a33003e215c6e8800519c237ec22e80ab058215ec4d88469193e1f2c73680a103b2079c5138c4f06ca199c3768ca912ca05bc270801b145a1a342848139146e39340a682850dfa253c0d3884d137e1d9c25886b1004228c416080ab08ba11a44d8815902a216740238a3480431b5c2cc82730a3a1f641748997146a38ec221872f0a6a00d200dc45d0406019c0e6400b9466007c42b8005013a08242978a27146e1bf44a7800b149628b40d080dd010a1cb432d879d11161d9c2ac81350042006c19383b508ba0222042c209013a117405b806710e5002e00f8a33146e0a14002852f144e0274518800b010a28b40d086b301ba222c396894f08ba021a044c0050342019c2798a0902aa11fa043c1a109e6282c08a8155058e261451a40859466069c426893a810720f403982de807b0bb401e407b8f6a1c92017c52911ad002e5188005001600bc51a406782a206a40ef401f88ba007a011ca270b1e21a43df891d02d21a6434d8494803f28bc002801f144a02741048023003e00b451281510b21008e24b802303bd012e4c8887b13a61a5a022ca2709461a6424e85da804706a4512804f0412027419a804b08fe01144b380cd0e1d007e22e801e804328cc40082e6803f28dc0028a25013a0824011852f144e007c0ae81570faa125c25f81a303e228b40338a2f146626fc37e87530f3a253c396863c803f28dc51986fd00460014512852f013a0824513894f004228dc4a78023000a28942978a27013a05640a88155003e05540a88a33144a0274104852f144e222c4d9847f145e1f2c3d581dd00f622e200fc08302aa054423f801e810728d4434859d145e16e413384808043125c25f81df03e228b40d189bf109a034c033807d004228ba03ec07d1465019e32485e4804306a43e580b708fd007e0418a37000a28942978159004628bc51981a1145a26fc3228dd10c722f746278365144a0eb4670864f0c0e027464f866712ca05bc6bf879b0e0e00dc3888cb50346289c4a785950b3a38f473686fd10ce1f2c32d879d10960144337863d0f8a0d0c6328021096e28ec5e58d7512f20f940338dc70fb2376c20380bf003e05b426c8d6a810728bc0028a25013a08240ee8a37141214bc0118083000a289404e820903ba079451b8a3314ea14bc2ca8151129e1bf401184230836016432d8ab30f3a18f402888f506861dc4040847b0206031406480cd0fba08e415b869f021e23541e2825f0515020e5198a75144a02742ca815502a2253c37e840f132a1ce4125807b00fb1e7431e407b94661bf4512809d0b82016413f8a9d013101660f48a330dfa289404e85c10f5609fc24388b9125e014404080b100b203ea033c977012500de08f89768047008c0028a25013a08240ae845b0faa06ac519807b0046001422d8157006e28942978a27125a163c04e87d5035608240ae826d097e28b451b890907ba125c0f88a31137e28bc134832500f208c422a853b015e22fc12388690d761b0403389611202171201bc0050046289404e845b0faa06ac104815d006e01ee51a83491462108c5178269064a0984077845505a9013651689bf144a082404e8de904e6273402680c080db07fc1054037946e008c5128a3114661bf4002809d0412057422d87d5035609d40ab84bf145a29240d184970a5e289c4a7892d145e09a41b484550a76000401b897d15022312030c2f505bd00de519884b0e5a116c2de85b71202083449d87770ece141c15386770612085c2d14023800a01840d08a25106600dc51a8a37144a0014297802302b2289c49686f280c726a4381406188ba28940308a31043228ba030c037146a28dc4348005144a14bc5168a27125a008c104809d129e1bcc2dc85bd092e07c44a78a27109a21a4496858f146626fc32d86fd109624ec44f81ce806f28cc5128a37000a14bc5138023111600da01ec23d08462b6c17a80030079015617582ef148500de01b8a2e809b1f8c0154037806e0014512804d013a11742794037800a2894104809d009a125c01b802d009e28c41608a31047a0c942118a25013a0ba449380d501f2217407683af09d20cf40428433011210e2026ca25006e28c41928151035e095c1b14043925a20fc2a8403794620b0451b80230cb60144518823d064a108c0028a250a5e289c104809d05d2249c06a80371096253c39686fd0ece196c028842302b205542ce80f90e72) (ReplayFast.packedGroup 6 0x108401e883f00ee0c8c03585a911a901d6513881b136629d4209840d146a10ac3ab858f125a0652031c1c9018d015e4d4802e808f0f5c0c98346803b28bc12c831d06860ed422984cd0eaa007403b40458282289c0ac862311aa16a451a84d30b1e256201eca270b121b4c2ed89d513be178c022402394661e7437e87fc8013001c51b801f149628b2003c005000e05040118007145e28c40048a8d01560242004ca310582001c3ad8005000e0504004802388ba2932004c007003e28dc519800b145a26fc2848a31063600140d58a8d028228c4055878f04e21d2443180230e720022011c00503562a345188423028202ac3c782710e92218c39c8235015e08a4150805b031a0482003ca31001600145138047040606840318023146a108c517802d064a08f4003883f00ea01f416382c908aa23540c8873900ce04ac1fc805701d2114c16f803d0d0d01f65188a35047a0c94211892701aa0b8c39c80e8800f11740034075831628ba01ec0c3019e125a003ca31004628d4517823d064a0014005802d0846011c0d080dd0406289c044801f14661bec4278a3700ce077c0438aad08aa06bc0ac87b31366249c06a82e30002095c1a78169123a1c7403a8733048e25344e9812f085e11dc2bf84891016001c01e402388ba008a03dccb70119008e03d8a27125a163c51b8869000a011c0d080dd0406022400f8a33001628c437d884f00ce077c0ac81550b72024c22a8267145e0c9403e8023001628dc0028a310df6022402381a10406077c513892d104a024a011c085010213fc03488d5046222fc0478a31145e0c94513892d0b1e28cc01188cf12c602ac4f1408f811e28bc1928231117e289c37a88bb115a126c33f81230c2601cc3df8297064e0d0c115408f8d5e206c4558774811b2b3456b8aa8810b28c45178325144e24b44348a33109e138c04285df047e22fc0114085915626f203eca3102b228bc1928a27125a024c13388690e3a16e451989a912760cc428288d509c608c445f8023115622b42d24023944e24b42c78869146219fc091842b00e60b8c178899d004501ee0238a27125a117451b8869000a068406e82030112002c51886fb1466077c0ac80930e3a1cd4517807b010d008e513892d1022202c011851c80f7274c2e54063808e289c042800b000a28c437d801f146e289c426807b0a5228cc4df8509008e068406e808910d224b4065806306621ed42fa85a5026e11742c7800503420374101806703be05542dc837308aa22b403e4085946a117400281a101ba080c0058a310df628dc03381df02aa222c22a83730146023203eca2f064a048a023c45d008d01ee51987b10e8901d6518823d005a1bec0a8887708aa06bc13389a9069e01f2023c0ab000a002c517802d146e289c516884d14621bec519801f008e28bc51b8a27145a213451989bf003e1424044800b000a28c437d88690b1e24b4042892d0b1e28dc434800b005a28b44268a33137e007c284808914621bec0d181a903560da406084a908aa0004118807b13520834017870310ee01d4572853b0762023c12389ab142207c456d813308560b8a042c1d9010a07c40ab815910ee1c743df8735135224ec2948aa709ce129c4724047946a108c04a809903be075c10480470f661edc493817a813328c4211800b005a1bec51b815702a2222c22a81af069e103a04aca31047a28b44268a33137e142437d81a3035206ac1b480c108aa12a4000807500f626a2049c15702b21b4a044c00b1462117c0448a2f020e02ac048ca37146a21a41928005001600b451981e70bce28b44df801f0a12050429786fb109e0e244d583870346225c00082310b3602b40fa8845011f28d45198a2d137e142427e881f0e9a1bd42ef82d114210226055808880eb28c411a84a900ea01ec1064089944e002c0028a310df62bcc4f2845f003e28cc4278a370112080c0d080dd12f613cc0fb806703b2278c0aa845503d22ab45178087146a04542c7892d0f7e0a5c04788ab115a234441482da811f28bc1928a350cfe177c091886f02b608fc037802915da0a1a046c985141206ec1c84089801602240168a2e811328dc5138a2d109a28cc4df801f0a12002c0028a310df62bcc22f8a2f011228c45178325146e289c516884d146626fc00586fb15e6007c0ab815902a21154046823104ae22fc0478a31144e1bec49686f2811f28d406a834f045e267403a408d946200140a88455150605640ab8a2f064a28cc51b8a2d137e007c2848a2700161bec57989df13aa117c1b481af11aa076455689e3146a01bc50d862711ba163c49685b9024607ec456874d115e284404688968113022451a8869010a068c0d481ab06d2030422a84a9000208c403d820d005e023c0f881db13561f5c40f8619143d01ee519807b0b4a247c1f98246811f28bc0d481ab095228c41b4823108aa289c51a892d0b1e1bec3df8829146614243fe84e3048e2b6c1f982e2810b24b4516884d14661424427800503b2077c0eb8209008e1ed43d8893b041a05e4462407584ae28c41188001064a28cc28482e9034a0d3c03a824700f60214508408d8d4e1322023ca33145a14244278046811328c42118a37145a213451989bf003e142400586fb15e60c9411e808900020b1c1a7825705d2219412381a30b4a2844060820d0109)) (q (ReplayFast.packedGroup 6 0x28cc51b89b3008600140558019144e119c29c870d14620c6c00b89f709ea00d40f88a2f0022208c3f8807915760c341958033016e0b1413f85370d1628944a786fd099629cc02880250fd21414154872b121a150c428804e805b19443d087bd0f761ee4518820d063628c402a83390c0628bc01188b9111200b202aca79122d013e2bf8326805f02ac00888230fe200cc012868a802f28dc5138a2d109a28cc00080050156006451c84670a721c34518831b1b7a010c6fd894f0dfa013451282090172327c21f84c5025a013c5178023002202dc183805f002e0b144a187bb0f72222400783c9041a1d9c2ce8e3d005d005e512820914661bf4518831b000228e44d980ab07d200ac215898f06f2093c1f0801701fa015202bc72302ee051c72e8e5f08020e3c0548142809f285c027829c80ab29cc28a827f01021d92026ca330dfa1a042f481890bf20a12023c1e503f100d60ce89f6802f28c4041885e8023004400b825f105900865198a250a1228e42fb89b70fae081c00e80210c36186401a40398b7a12c2011c23f047a28d42c7898f12b900660008a39003228d443880231466001c0d1870d146d001e54180011472289c51a892d02ae056443885a708ce28cc05589910b1e0b4c33f87a1117a278c0f580070f7e258c0b9896d08fa237c10e8514803300045198019008628da00cc0011472006443d8a36803300645178259063a02ac51980011472008c3d08991150605640ab8a27146e1c344d98601129e1bf40d186050c0629044ed8ad113c60c3451282951586143c3aa803f0a8600de51c87a1144e16b42d584cf0c1e128c098849d088e177425d80e50c2215042a686be8033000451c801910f628da00cca2f063a02ac51980011472008c3d08a8302b228dc38689b3129e1bf430286030a86133c01b8019007200ac42b87f9050a295430689d302621a1a01bc00502a228bc0118a371466000438681a314721e844d983f51322290430089db015622f430186050a862a0c4218a2d144e278c0ab81590b560554023804b1b76253c08a8e3d193e1bf46bf831d196e18e46e88adf1ad639b4627888f19c2393412587c304fe215c424830d01ee28945ee854b0ae222e42a48867159a1c4c029896513fa05c40b78a0d1ae600dc09c8c7718ca361c3ec8bcb02be10140b2404b94661bf44a78001147226cc18e87a1144e01641e4850f08de2b0c2ab85450f86128c32c849d0d7d011e18e80ab14660afc41683c911720116249808100d1010e51c87b313ca21ec30040238046055c51380011472222c51b40239462000451c815702aa05440ac8a270156008c32e84670086008c51780ab146205440aa82bf077e19742338259000228e40ac823d008a28dc43d803c808b28c4055815102aa1974233815902ae000451c89f3146d010e51a8871125a169a01eca2f0ed20a54544860e804705440aa8a31057e02ac0ac8157144e28dc4a7803d000228e451b887b02a2055451882bf015628bc1928a3302b2055c513823d0046099c007872b0e62274c016402382aa28bc0a88c9f146208f45198a370dfa000451c89b3129e21ec15f80ab1bf60c940ab8e6d02b2289c2cf89050b5a16ac2678e3d08ce008c1e48a47085622e400f81a312e223fc34a403d946a24b42ce84ab0b29007e518806f114e0cc451986fd129e28bc192846707921d9c0008a3913b626cc0558dbd0fce1ee4017882300d222f4040801e805f313c44780a114661bf46bf8dd100022b7c6b58a27000a33845168cb50bda25f44b2828502de2f740268c6509c20d9430f871119520c7c3468d730272025c3ec8dc5132e376c4b58e4102ce209c2228184805b28c42d38a870085008e5178a31064a241c0da401f94661d9c35887f515b619643f0401d8d8e28e200dcc7718f2066c045819700a9002e39080e2801322e449a400783e2079c110400383e2079c4dd400188ba001400481a10406077c0a08a2702b2019c0038a33145e006c3ce801f146e04d4427800b005a02ac18e825908fe07dc0ec89e3062a07a4199802300ea000c000873509322b2c365808100d61a7c51a80cf0eaa2bb444e845303920702001c003001628bc18e8259000a02ac01680090406019c23f8315065a0ccc0d081df0282289c4f181f702b2001c519801b0f3a007c51b8135076a162400e806b11aa011439c8233051e10643484003803e002c51b8007145e002400281a10036080c0ef8141144e0964016806708fe02ac4f181d903d20c7418a833300460564519879d109e000c40380810a0a015c0898851125a20fc51a8077005e01ac34f84cd019e127c0318754805f001400481a10406077c0a08a27125a28d441f8a2f063a002c12c80ab005a019c23f831513c6001c519801b0f3a007c51b813511aa011411983568007002c517831d04b20014055802d0012080c033847f062a0cb419981a103b207a40ef8141144e278c0fb8159000e28cc00d879d003e28dc09a884f09c624bc40187ff0dfe0114198806b005e044c2c1801d100e000c3df892d107e28d403b8323007a289c3df892d146a24c451789e513be282428f8aed0cda177201ec04b141210b45768047148500be003801f1466001451780090036213c49786ff0f3a28dc271800b04b202ac0a08a2702b2068406e802d135200bc4038343076a) (q (ReplayFast.packedGroup 6 0x150c51c8a3313661e840218a2f15a2289418e830d04fe1fe451387570e1a068c4f186051322002c5198a2f1086010c56887570e1a0c741868a25145a289c0d1897b13c609fc5198a2f063a28e43d0860113b61c344d9894f0dfa0a542658a730eaa00fc01b400b946a1b2c3184007800a000451c8003146e00245198043108628b43ab899113661e84520870d0346080c0ef815102aa002c6dd8c4f111e02ac64f80a10c02276c513897b13c61f4c45e83f50c06181431c8dd119c2253c37e8543000e133c08a85ab1c7a00545178d6b12ca012c05a88d500a6003451986fd129e1e844d98991050a215c0c4850f0f861e7c3e784a30b12003a006ca2500fe00ac2a4800d04fe0be43b687c300a20d0c4998770801b000451c8adf02de138437e80050156068c64f8a2d0fa639b410181df196e33845128bdd0fb6152c0b888490e2631dc2b88c6513fa2f2c3c481391ae60e746e386b51c9a0032007c6590aed00363ec8180801702ac519831b105a0afc01483c90089002600b8267146228dc0018757144e000451c80051466010c4d980ab0636002400586010f7a0a943dd8311142a25d4106827f001a005c13380091462000451b8a33063628e451380ab00061d5c0058601145e008c3de8311054a1eec106803c801b28d42c7898f125a0f6c2e1867f05a625cc48e860313a61b9c4a681b3035a06c437588dd06821a6434d84170435002e0048a310636001405580170006119c0078021016a0b0c46a803500f228ba004ca31000228dc5198043063600140558dfb147226cc00b82671b7a000c3ab8c4f111e289c670872b0e6228bc4e98adf0046002c00b872b000228e439889d3145e28cc51b86fd129e28c4021831b000a02ac4d9826700061d5c5138467001e23cc48683c700221b94162800d11aa19d43f481df131e019451a8009105a014402488c10ede2a645128793009e0622005c601086204641ed85631286254c43c884d0b6e28d471e842b08a204342268c9f145a0e54632805b0036028446c807b1c9a152455f896509ee05bc270800a802f005c5188a3700061d5c5138001000a253c48283a70752006451687d3034628cc51c80431366272c4ba401987520e9c3ab8a390bee26d44e58879008628ca00bca310006000451c800508ce2794055831b002e1e2c05a82c311aa008401a8079145d005e00b8a37129e00140008a3913ca02ac2338a31146628bc008801d144a11bc0288019097a0ffa00cc001147227946fd8dbd000a338400b80ab08ce327c627888f014228c45178011003a2f6c1b2866712ca289c51b8a33144a319430f8019109a013200cc0a7027235fc65b8d6b1ae6025c6e28dd11bb605844cb8adf02de13840a686fd1366253c00187571cda006451a8e3d063e3934125801e8043000451880051472279405584670bf228dc18d878b146626cc0018757058602d446a85390cea10ac0238a27145a28bc0118ad104b2238c03c8021144a0db4032883f0a6e142413f88bd05120d34067867900c22272010c005063602ac3c582c3000602d446a85f900022b4412c807906da019413f802103bd007e3978056803b02ac03880b70fe22b2a00cc0ab000228e42cf811506b200ba00bca37144e28b44268005000228e44f280ab08ce28c4001804d144a28bc05b80170faa019423640179ba236f40028ce1189e223c0008a39146e27940558a3108ce289c516884d009a2f741b289a10c0e17b44b2816f09c2327c654868d027205346b58d7314661bf465a894f1afe37ec00187571cda005c51a8e3d063e393426a8c650c3e025c6e28ddb02c2249402b4017909a28e44c7859f00720fa2005ccb7193e029c0054015945a313c4478a2718ca01ea006c209144a080c5168a3310ae0082001c005144e00640068a35000228e4438892d131e163c33f82d312e628dc00f8a2d0156000c00b81a30c0a0e4c29c8a19002a22ac32882a3003a274a00ac01509560a6c1064017947221c42b18a328007289c00c800d146a000451c8871125a263c2c7867f05a625cc51b801f145a001410180ab08ce14e40ed800303e2243447e86d5113e01b400b8a33136609743f340178ee61be445880170fcd007e0008a3910e2263c2c780050bee0fa44da848b0b921ef415189c11462119c4ed89d101560c6c3be85f9002e003c13f8207040608244a78a2501ae207c0f78642803b083438181ad1189005e49681db0006220410a820c8007000c0ed401588c2119c48240139472279407a884d129e04442de89208017199c4b28dbd027228c46bf8dd1029a28cc0a5831f1b8a1c7c0b5814707ee050c2228e650e5e265c3ec8de71bd20bdc178880d0116002a004c009060d00360008a39001a21ec51b400d800a02ac5198019144e000451c8017001a004c00a8331003a28bc18e801f145a080c0cf80bd03c2286422b81e5146e010c30087a10f7a1ee4518820d00de008c41a89370c12195c4538a250c6e158c21380eb0c0604241e28983152d007e51c85f7108626dc2b189cb146201bc246401d802e0cc400a8013001a00140558a330032289c0008a3908ce27944e88539017a37ec64f8a2d108628c418d82c300de27bc32e800f145e22243048e6d003a1ee410685ab146e253c00f859d1c79005e0558a33144e000451c8a37008626cc01680011472) (ReplayFast.packedGroup 4 0x28ac5118a29000228e40028a3510e2263c00480031136158c5194005800228e451b887b000a001c101800303ce0504469819d113621840048a3313661c344e583f114620c6c0068073001500360008a39146e21ec001889b14661c340038005028200240a78a31030e253c482844f1336079c43089b307e2272c10188d3033e0674409823b120603445458a2e8017079c453802700ba00c406f4009800a001c101800308ce1fba003ca37000e000451c8a2d0bee28cc0558009145a000400380031466210c5188106801328d44c783db07d2119c12e4007945a002451b8a2f000228e443d800b13221ea400383e908ce1ef4523400b800600ec4a78001147226d443d85f714620c9400586730b86272c21587e5091a28d416b844f01c2061c05980410fa2241429b801312e9002e00180011472001423389e5110621e45198a250f7a069a004c001147228dc0048a2d10f626d42e18a350bee19cc0038a311396253c517831b04ce098c246890500de052445c4009800228e451685f7000a000c2338883144a1fbc1038a37145a28cc1c58a33034e0a142584007932217dc4da88fa8007000451c8009132228dc0018757000a28cc42189b30e1a1e8451681a30c0a180c520820301561f4c0ef80070016001c12c8a2e8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000009000000040001000000000000040084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000009000000040001000000000000040084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000009000000040001000000000000040084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 102, 156, 174, 204, 207, 235] 0x80000009000000040001000000000000040084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
