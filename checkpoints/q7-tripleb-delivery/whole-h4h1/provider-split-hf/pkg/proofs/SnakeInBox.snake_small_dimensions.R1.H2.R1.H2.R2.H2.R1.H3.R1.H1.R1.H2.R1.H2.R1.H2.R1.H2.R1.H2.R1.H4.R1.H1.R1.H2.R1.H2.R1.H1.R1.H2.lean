import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb7d68236)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12363f272)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12b826)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x15aeae292)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x124818)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13de744e6)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10a60d264)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x13224444809) (leaf 0x181efc2a8)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xc7d8830e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14e86c)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xe2dbe37a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x114e2226a)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16228448889) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 32 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13c848)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1626bd296)) (leaf 0x1f63ac5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x144681286)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1348b8)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x2b5)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x122814)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13866927e)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x103e003fe)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1518f2)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14785e)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x11b62f26e)) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(start h 2 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbcd722e2)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x126e46274)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12c8a8)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x15e6b5568)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x12589a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ce12422)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1887092ac)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xcbd9031e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13f84e)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x16fed829e)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1288a0)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14d69328a)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11762744c)) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16a2744a893) (leaf 0x1be35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 54 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xc4581300)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13d8ca)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfb5ef25c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x165ec4298)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xdfdb836e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x146685508)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x111e1c268)) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x123816)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13ae6e4da)) (leaf 0x1f63b4758cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x10760740c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x17aeee2a4)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xeb5cf252)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1566a5290)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f637270)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb9d6c236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x125643274)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf15db256)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x15d6b3294)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd8daa248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x142854)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x133836)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1857032aa)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xc9d8c240)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13466127c)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xff5f73ec)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x16ced229c)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe3dc037e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14be9028a)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x13683c)) (leaf 0x1b235c4b857)) (.fork (leaf 0x1a626c49883) (leaf 0x1da3ac568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xc2d7e23c)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12ce52278)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf95eb25a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x164ec2298)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x145683504)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x110e1a268)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x2bd)) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xd1d9c244)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x139e6c280)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x105e04406)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1776e75cc)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x1388c0)) (leaf 0x1f23646a859)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(start h 6 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11d88a)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x128e4a276)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf55e3258)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x160eba296)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xdc5b124a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14267d4f8)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x10de14426)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x18bf102ae)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xcdd94242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13766727e)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x102dfe260)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x172ede2a0)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xe6dc6250)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x104169) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13783e)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x1ea3cc6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 50 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xc658523e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x130e5a27a)) (leaf 0x1ca31452865))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xfc5f13e0)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x168eca29a)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe0dba372)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x148689510)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224447889) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd55a3246)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13be704de)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x10960b264)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x17e6f52a6)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xed5d3254)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x149862)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12163b272)) (leaf 0x1c237c6789f)) (.fork (leaf 0x1762744d893) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 43 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb8d6a236)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13a8c4)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf05d9256)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14a864)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd7da8248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13ee76282)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1558fa)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x120810)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x16bed029c)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xe35bf37c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x149e8c516)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11562326a)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 14 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11e80c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12be50278)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf85e925a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x14c868)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12681c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x144e82502)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x110619268)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x10f18d) (leaf 0x2b9)) (leaf 0xea1cc32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd0d9a244)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x140850)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x105603262)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x176ee65ca)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x129822)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x152e9e28e)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x11c63126e)) (leaf 0x1c23646a859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xbdd742e6)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13b8c6)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xf45e1258)) (leaf 0x1161b9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14b866)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xdbdb024a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10d613424)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15787e)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x121892)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1025fd260)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x150870)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xe65c5250)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14685c)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11862926c)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1de3ac678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 50 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11f80e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12fe5827a)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfbdf025c)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14d86a)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe05b9370)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1448d8)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13583a)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11018f) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd45a1246)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b66f4dc)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1328b4)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1538f6)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12a8a4)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1576a7290)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x139842)) (leaf 0x1141dd)) (.fork (leaf 0x13e2744d893) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x125e44274)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf25dd256)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x15deb4566)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd9dac248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x140e7a284)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x10c611266)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15687c)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xcad8e240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1005f93f0)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14f8ee)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe45c1380)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x14ce9228a)) (leaf 0x1ee3cc69873))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x116e2626c)) (leaf 0x1ee37c6b857)) (.fork (leaf 0x16a2644a893) (leaf 0x1f63ac5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xc357f2fc)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12de54278)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12e8ac)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1656c3298)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x145e84506)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11161b268)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x63e)) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xd259d338)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13a66d4d8)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x106e06262)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x102a03) (leaf 0x1528f4)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x148860)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11e635270)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1722644a889) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(finish h)⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xbfd782ee)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x129e4c276)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12d82a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x161ebc296)) (leaf 0x1f63cc758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdcdb224a)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142e7e4fa)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10e615428)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x18ff1862e)) (leaf 0xf61ac2d84b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0xced96242)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x137e6827e)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1035ff260)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x173ee02a0)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe75c7250)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x15069928c)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a62d26e)) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1da3ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0xc758723e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e8cc)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12f82e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1696cb29a)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe25bd24e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x148e8a512)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16224446889) (leaf 0x17e2ec4f89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xd5da4346)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13d673282)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x109e0c264)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1548f8)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee5d53a8)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x159eac292)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12263d272)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d81b) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb8569236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x13a844)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12b8a6)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15b6af292)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x124898)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13e675282)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15587a)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xc8589310)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfedf625e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14e8ec)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe35bf24e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x149e8c288)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x114e22442)) (leaf 0x1be3646b857)) (.fork (leaf 0x1a228448889) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xc157b2f4)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13c8c8)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1626bd578)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x144e82286)) (leaf 0x1e23bc678af))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x10fe18268)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x10e18d) (leaf 0x2b7)) (leaf 0xd219c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x122894)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1386694d0)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1318b2)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x176ee62a2)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xe7dc838e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1478de)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x11be3026e)) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2644b893) (leaf 0x1f63cc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xbd5732e4)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13b846)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf3de0258)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x10716f) (leaf 0x15eeb6294)) (leaf 0x2023e47b8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xdb5af24a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d613266)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x188f0a2ac)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x121812)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13666527e)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x101dfc260)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1706d929e)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xe5dc4250)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14d693524)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x117e2826c)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1de39c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 19 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 54 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xc4d82302)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12f65727a)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xfb5ef3dc)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x165ec4586)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xe05b924c)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x144858)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x123896)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b66f280)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x132834)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153876)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12a824)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x156ea6290)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11fe38270)) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xba56d236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x125643484)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf1ddc256)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x15deb4294)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xd95ab248)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1338b6)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x185703604)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xca58d240)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1346614c0)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xffdf83ee)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14f86e)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe45c124e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14c69128a)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x1368bc)) (leaf 0x1be35c69857)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17e2ec578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xc357f23c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12d653278)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12e82c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x164ec2582)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xdf5b724c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x145e84286)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x110e1a432)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x2bf)) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xd1d9c336)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13a66d280)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x106605262)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x152874)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe9dcc252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1546a128e)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x11de34270)) (leaf 0x1b23544c859)) (.fork (leaf 0x115197) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(start h 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xbf57723a)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12964b276)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf5de4258)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1616bb296)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdc5b1360)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x142e7e284)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x10e615266)) (leaf 0x1e234467851)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x18c7112ae)) (leaf 0xba16c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0xce595242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1376674cc)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x102dfe3fa)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x1736df2a0)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xe6dc638a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14fe9828c)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1378be)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1ee3cc6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 23 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0xc6d8623e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xfcdf225c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x168eca592)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12789e)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x148e8a288)) (leaf 0x2023c4768b1))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x113e2043e)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0x17a2ec4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd5da4246)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619431823) (leaf 0x141852)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10960b414)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x154878)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xeddd4254)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1498e2)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121e3c272)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1762744d88b) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb956b236)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x124e42274)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf0dda256)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14a8e4)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd85a9248)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10ae0e41a)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x19226444809) (leaf 0x184f022aa)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x120890)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e604be)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xff5f725e)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x16c6d129c)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xe3dc024e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1458da)) (leaf 0x1ea3cc71873))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0x115623444)) (leaf 0x1ee3646b857)) (.fork (leaf 0x13625449883) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11e88c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c651278)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14c8e8)) (leaf 0x2023f4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12689c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x145683286)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x110619430)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x2bb)) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd159b244)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1408d0)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x105e04262)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x1776e72a2)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x15369f28e)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x138840)) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11d80a)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x128649276)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xf4de2258)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14b8e6)) (leaf 0x1fa3ec798eb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xdbdb035e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14267d284)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x10de14266)) (leaf 0x1c234467851)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1578fe)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xcd593242)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1025fd3f8)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1508f0)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xe65c5388)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1468dc)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16a2744c895) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11f88e)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13065927a)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xfbdf03de)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1686c929a)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe0dba24c)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x148689288)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x11361f26a)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd4da2246)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be70280)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x108e0a264)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x17def42a6)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xecdd2254)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x157ea8290)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1398c2)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xbc5712e0)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x126645274)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x12c828)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x15e6b5294)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12581a)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ce12266)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1568fc)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xcb58f240)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x134e624c2)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x130830)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x16f6d729e)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x128820)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14ce92522)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11762726c)) (leaf 0x1ee35c63857)) (.fork (leaf 0x1aa2644a893) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 54 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xc3d802fe)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13d84a)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfadee25c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1656c3584)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xdfdb824c)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x146685286)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11161b434)) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xd2d9e33a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13ae6e280)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x107607262)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x104a07) (leaf 0x17a6ed2a4)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xeadce252)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x1488e0)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722844c889) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc05792f0)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a64d276)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x161ebc576)) (leaf 0x1f63cc7587b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdcdb2362)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1438d6)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x134838)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x2b3)) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xcf597242)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x137e684ce)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1035ff3fc)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x151872)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe75c738c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x150e9a28c)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x11ae2e26e)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1de3ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(start h 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xc758730c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x132e5e27c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12f8ae)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1696cb594)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe2dbe24e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14968b288)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x114621440)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a224446889) (leaf 0x17a2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd65a5348)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de74282)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x109e0c416)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1816fb2a8)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xeedd63aa)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x15a6ad292)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122e3e272)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17627c4d893) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa046afc34b064d356e2ea8d5a9abb321c2dc8d5b8bb232a26acc4130e69355e02a84e29aab1cf41a580670281354e05a80b7194d354637b86e7065d353e1a683269a9b167c2d18ca4990f1d042da8c870b7134063a181b91a01352e0ef81e5194d35265ce8bac99f333e45004d4799f227fa6a2ccf913f9350e67c89fa9a8333e44fc4ccb9996246a69fcccb123134f666589169a77332c48a4d399996244a669ccd3121934de669890a9a6b334c4844d3399a6241a698ccd31209335e66b88f09a5f335c4774d2d99ae23b2695ccd711d534a666b88e89a4f33ac4704d2599aa222a691ccd51111348666a88869a3f33544424d1d99c221a266dccdb10b1346e66d885699bb33744254cd199ba2122672c83b19ca33444164d1999ca20a268bc72f0ab5345639983b29a271cbc1d04d118e5e0e7a687c72d01c53436396805a9a171cc401d4d0984921d0a683c18b0ab21d12682c5690c95340e036825f014d340611f822e99ff11442624cfd898e11042544cfb942615ac50a4cf993ea32c44fb4cf791e6112447a4cf582321ce2679c0a7178e02b2678c6250c4e32925e7c1d1179e0762677c73709521ec42534ccd8d4e1952663c86110c633261ef873a99af239465788e699a724044818ccf999e117422f873d01fa1d1a667c73901f203ec39e84610e8d332e4878cb7122133661fe873e99d3234446788a50f06229a676c0a1117533ae67588cb1176337c6758ce319aa232c676887b111622746758cd519c2232c67688cd116622d445288a711322224674887899bf223c3c0889099db22ec438877710e533ae6758ced19aa2234671887f19be21bc66d885f19b2332c6678cd319ae33246638bab17521fba663ccc70ff93326664880a99af335c40a4cd399a6208a667cccf1065332e665884299b333644284ced99aa338c6708cdb19ba2284451888f1122222c43d887d10e221ac42c884b19da3344666882b105a209c40d8c47103133b641d80a5106933ae66a8ce319c222dc45c88a5114e339c44e888b10fa33a643488610ee2218a673c8a7114a223c3be889099cb339440b8cab10313396666881a99ab220465a888299c7338466f886c99c333846718cd519a2333441e883f106e20ac41688271036311440c4ce399ba2132670ccdb10b5337e66f8cdd19b2213a66fccdb10b933764228cb3108d336e4298cad10a933666658cd51081332e6678ccb1061333e6698ccf1041334e66b8cd31025335e66b8cd917522e9c3f64cd9998e1fea66bccc9101133566658cd1105d332e6678ccb103d333e6698ccf1021334e6698cd5174e2e943f54cd5998e1fe2669ccc9100d33466658ccd1039332e6678ccb101d333e6678cd1174a2e8c3f44cd1998e1fda667ccc910093336665880d199a333c5d08b9f0fc9333e66387f2999b33244004ccb999633345d18ba10fcd333666387f49997200c664c7310ffd331e39687f0998b00243d7800a998700243d6800a998300243d5800a997f00243d4800a997b00243d0800a997700243c8800a997300143b28006996f00143b18006996b00143b08006996700143af8006996300043ae8002995f00043ad8002995b00043ac8002995700043ab800299531ccc3978750994f1cc4396874e994b1cbc399874c99471cb4398874a9943002c3958008993f1c9c0054c9d8e26002a64dc6bf0015326635e800a992f1aec0054c958d72002a649c6b700153246303800a991f18140054c8d8c06002a645c577000d32262ba8006990f15cc0034c858ae2001a641c56f000d32062b6800698ff153c0014c7d8a9a000a63dc54b000531e62a4800a98ef11cc0034c7588e2001a639c46f000d31c6236800698df11ac0034c6d88d2001a635c467000d31a6219800298cf0fc40034c6587de001a631c3ed000d31861e4800298bf0f1c0014c5d878a001a62dc3c3000d31661e0800698af0efc0034c55877a001a629c3bb000d31461dc8006989f0edc0034c4d8726000a625c391000531261c78002988f0e340014c458716000a621c00707120012620c007070e001261fc007070a001261ec0070706001261dc0070702001261cc00306fe000261bc00306fa000261ac00306f60002619c00306f20002618c00306ee0002617c00306ea0002616c371001130ae1ae800898530d6c0044c2786b20022612c3570011308e18b8008984309ac0044c1f84d2002260ec2670011306e0d58004983306a40024c17834e001260ac1a50009304e0d18004982306840024c0f833e0012606c1790001302e0bb8000981305d40004c0782e60002602c1710001300e0b68008980305ac0044bff82d200225fec10900092fee083800497f304140024bf7820600125fac10100092fce07f800497e303740004bef81b600025f6c0d900012fae06b800097d303540004be781a600025f2c0d100012f8e067800097c301f40024bdf80f600125eec07900092f6e03b800497b301d40024bd780e600125eac07100092f4e026800497a3012c0024bcf809200125e6c04700092f2e02280049793010c0024bc7808200125e2c03f00092f0e0028021000d2f06002801f000d2efe002801d000d2ef6002801b000d2eee0028019000d2ee60028017000d2ede000801500052ed6000801300052ece000801100052ec6000800f00052ebe000800d0005) (q (ReplayFast.packedGroup 6 0x328a67fc739098e33fa765cbd3194d39f673e883899b7336c4614dab9b562dc2764cdab16dd3b1e66d88c4998f331c4324e6b9cd621d2762c69f0d1d3b0e0dc81bd0d5e1a1a760c73d00da057c7374ebf8e760f6c75ec73b0a02139a75dc6a10d2232542c34da78d2e1a6c6d34eb996961aac5a64eb7996a0f6c2f583f29d6b267c28289a09d671cec27f844109d53ac655985db15693abe6798ca69d5b32e46534eab93b6338c4ec4ea9935a26bc4cf89a113261e3c4c54ea78bca1d52752c743045a1dec11b4ea38a86146a750c19b05693a7e07b82b297c707643b381d497cb2f945f18cf49d3b061c3a04e9b8e7a052473782b317ae385a74cc275050a0a343a28e978d32394274ac741047e07f2749c1210e713a46671853d0e720c2c01b8cf49d1f03d4079873d0a7a1ce2746c7450dce1bac3a0818705313a2e119879b04593a263578e1b0d0d3a1e2eb85d30ea93a162d08d5f9abe1d22741c74503060aec14e4d278e8a061c19d829899db1cf403683511cdd339e23f84871949335639183a299c71cfc0b385470e7133862498495194933ae15787469c5b0c2c7164d2399560e52692c4910916329266bc73b09d61f0c2734cd3887e138a606cbf1181a328a665c0ab0eea02c2672c21b042e1d4a73fce7f19ca332c6698d2f11fe335c6928d2319d633846718cd511c2233c471888f19ce33b4448888f11a2233c4308863011e100c39a4ced90d221f4676888f119e027c4384ced911621e4444889f116633b44634d239a4622646938ce9115d34966938ce91a4a22cc4648ceb11c5339673889289cff24ac49d4cdd9ce2249a697cd2f19ba336c4648e7f1a4a22d266ec8df19b6230c45d88dd11a21e144674cdb9cfe22c44578ce71d03348444a4e7f9a42348c44d4d219a4239fc7408cdb19ba39f46724e81998e219a73fce6b10ed39f641a8e19106d39ee4f38cbb13d139e65108cb9144539de5178a31037a1d0a73acae304c62b8268ec7371a3a1d145a0869d168534765a082fb168536ae6d58b6d1c462daa6d5c7451b562db47198b6a9b5736ac3a44cc3971a330c5c74e73972a33145cb4d259a46227c6928e6b19c621ea691cd231ce6331c68e4e739cd621e2663c8610e76218c6638d7f0e6939c648e873f092e247a67dca1519f61d1c0ce8a129cdf050439e4e6d888e138a735c87100de21ca734c8cf11a210b42138ca89ccf297c5398a7514ca299c52c879f14a139961cc840a9cc732a4730ccb5194d397e0c981c102f539761cd84aa9cb711442614e599c661b0c1984e53996206dc7294e578e2e1a6c3444e558d421a5c3464e5382fe05ea728c68f0faa1a22727c3d709d93936274873a9c97111c2744e498cd219526f4c735049208fc6f48d629c8f16546544e458d321a32721ce1b0b0139063a2863f0f9e190271fc5b30e8138f6270873a9c771ce47018c6b098138e60f881eb194d38de5598ab51bae17a43a04e358e921b4c3ec86da9c670cf471187449c630cb43a44e2f8e921c1430c86d29823082c608820e9c5b066c1554e2b8c2618546524e29894a1cda713c2470e853896242873e9c471bd439d4e2183b22f3c3a282a1053230645fc8ca69c3f14ac39b4e1d88221cd270dc5790af6329270cc3b100721ce270bc2bb057a329a70ac291051e328a709c5b50e81384631e87449c1f10a421587549c1b197c32d86590cba32a42118e0b884a1d52704cb250cc22c9a703c5e70bd632a2702c5e70bca17ac65484d10ea9380e25f87389c031d1c0c882bb1bff0ad43c482ae9bfb1cf4077814f028537ee4cf8153134137e621784310ea937de26b84d50ea937d639f847d0a3937ce1b587429be32dcc1aa8b749b572dac5b68dab0dd21d026f7c52f0a3937b66ce86d29bd7187430d8ca49bd30f643a04de792aa259a6e0c41d083e37026b3c74708b2359a6f2c73f08ee14926f1c5bd0e8136fe1388dbe9bc309643a14da78dfa369a6b6c7391b361e246b64d678e8e1c1c6b38ddf8c9e1f4c3294ddd887a10d26edc4570c9537665aa8cbf16ad375e559821f156937565928b270cd219ac6544dd382be02c26e8c52f0e7d373e3b980aa9b9b08b43a14dcb950e2a6a6e4caed197a2bba6e2cb771b89371e11687429b5336a45c04dc59b522dfa6d8cdb10e81370e32d86590ea935e623a84571af1370637f86f90ea936fe19d83309b7b19443a34dbb89061c743474db987ea0f2a6dbc33b065536d62218ca89b6708bc3a14db183f21e540fd4daf8d1a1f8c3454dad964a0afc5934dab96d60cfc5b64da996f633045be4d9d8b5636726d3c7030ea9369623d873f0a5e150c1fb87210a3d368e241868e9b4331846524d9f86d61a2c241873e9b3b16a46524d9b82461ce26cccc6518de32a26cbc22d0e8536562b587469b2708c43a14d918e6e128c3e384a09b1f1bec38087549b1b0a743ca829e9b17267c0a689a09b131cfc38e84830a4535766ae87409b0f0ac43cc82b29b0b33041af4d8386561d226c0c1b5035e328a6bfc05907c21d026bec74505320a845fc82bb194d35ee39c80f7060633d26bcccaf087610d26bbc0f7055535d63a486e70da935ce39c8457097d35c6657843b08fe10d26b7c21d0432329a6b6c11d0e7135ae2c287d30b1135a637386eb03e9359e3108623194935962be86a70b01358e20787349ac3) (ReplayFast.packedGroup 6 0x290a6a1cf931a863e544e84f939f223e4c4dd4f919f1e3e444d34f8f9f163e3c4c84f8b9f163e344bd4f8b9a523e2c4b44d299a6234a44ab4d319ce234c44a24e719a7239c44994e6383e2164c2ce81eb1cc53f5e244860f195e115c21f84349b7316ac1e88cad07ca36e26b3cc351862359a7eac60107d53f4e35a855c9b571c941da4cc3862a0c4a68ec36f05b134861b681569a5b34b46904e6b9a5a22fc7358d1d11ad34e66968d39198623026eccdd91b553e8e6ec8fa29f3f3e7c7d14fd196462cca7e7cb2116653f365918b309f972c845984fc996062c4a7e3cad119a13f165588ac49f872abc5624fc195622b0a7dfcaaf15853ef65438a9c9f77298453b4fb994c629da7dbca6114f13ed65318a789f6734ac5264cf9938a33e27d8c9c719f13ebe4ce89b09f5b266c4d84fab933a26ca7d4c96f130934be4b889869cff39fc4b04d21917e34e2696cd2d1a42225a696c893115935265c28d489a6f2e0c6a44d3f970a2e2266ecb8317113e9e7d3894a9cff3e9c73f894c9a7734ec49a4fa79f4e337469f8d371a5a34bc47e4fa79a7624e27d2cd3b126d35265c38d489b532de46d44dab96d236aa7d1cb671b553b265b28ec89f432d8c7644dd9967e37627cfcb3d1bb139f659d8e7c9ceb2ce473e4d19966e3462668cadf19a1346e56e8d1a9b932b6c6e48e7515cd37266e48af29f3b2a847cdca8d1f3329f47cbca691d57294c67dce77147d34ae5088d2a9a67283c6994d35941a34d273cca091a7939de6a08e771cf2281c67d8a169cf339e45124e779cee28ca67cc9d719f1351e4ea8d469a8b274c6a24e7b939e350a6a0cf951a8239ec4e68eab13b939ee73d89ea9f2b26dc7c9c9a31f2326347c7c9771f1b25947c5c9531a532504698ce71125d34e646a8e6a9ce334747388d391a6223dc4698d289ce339c44904d1d917a330e44988a89a3f209c68f4e73904a347a6a4cd491ce6330c5c94e739ce62e6a6a4cd491a3a330c5c84d1d9ce62e626eccdd916a634745a44dd99bb22d7273ece7d16a234745a34e7d9bb22d6a68ccd19169e34745a24d199bb22d62668ccd11cea2baa668cdc915ed346e68d8e7515d1346e6e48af4998f331c73a8ae4998f37245784d2b9a56331c67d8a1e998f39e45164d2b9cee28ea699cd331a5633ec50e4d2b9cf228aa699ce77147134d669a8d3319f6286a699ce79145134d673b8a369a7b34f469a8cfb143134d673c8a269a7b39dc51a4cf999f234f475589e49a7b39ec4f94d479a8e34f475589e29a7b39ec4f84d459a8a34f475589e09a7b39ec4f74d439a8634f475589de9a7b39ec4f64d3b9a7634f469688fb1a6934ee73889249cd739ac69d8d331a5623e2735ce711245347e68f8e6b198e346c6688d191cf93e261ce80290e693e1e30b843f1e093a9e56b8d0915a938162f48e049c6f2acc55a8e371d4d39263a385631c913e1665683cf0795396e39c84c71cb53e0e3a182591d153e063a1823f04653a7637287450dd61b9c74e82a09d431d1c1a48ea09cbf32c472f4de9848e37a272ec737099639727bfccad00fe019c0274e8d8dca3a326dbcdb70e9137766578ddc9c1b32b4035804e9c1f196432d8e0f1c193df6658817f04e605ea7bdccad00a6013a6cfc3691b3d3de634b869f0d1933360cb87470332333267eccfd0e6d35866b087489eef083c3cc82109eeb084c3ba820c9ee71cd420687b71ab13dc639d84eb0f7213a27b7c32b0e91373e6e780ae9b1b36343a24d798c4635e27b6c5250e7d3dae26087389ed30c9c3a44f6786621d227b2c2ab0e8d3d8e273873a9ec3139439d4f5f89d61cea7aec4c30e713d6e26287389eb307d43a04f579962154265fccbf0d813d5632687469ea719543a34f518c9e1d1a660ccc10e293d3e32587469e9b194c3a34f4b813a1cd27a4c2370e853d1e11a87429e8b08cc3a14f4388161cd27a0c4090e693cfe290873e9e7b147439f4f3b996a0fca79cc5bb0e813cde2db87409e6b32c40bd4f3380de1ccc1f44f318b721d02797c2990e893cb665780de9e5707dc3a04f2983fa1d0265eccbd04d93c9e0fd87409e4b32b40274f2381361cd2655ccab00453c8608f87389e3f32e40d64f1d85421d1278dc2970e893c6614e87449e2f0a6c3a24f15853e1d12789c2ad0e8d3c4615a87469e1f0acc3a34f0d85621d1a785ccbf06313c2608d87389e0f333c39984629e0b32bc21a4f03828a1cf2780c1470e793bfe0a1873c997732ec0b74efd82921cf277dc6410e893be625487369def128c39b4ef58c861d12779c6d70e913bc636d8748998b33143944eef8da61d22776c5230e7d3bae271873a9dd318ec3a24ee78db21d22772c6d50e913b8e19487489dbf32b41e54ee18a4a1cfa740c51b0e7d337e66283729d8f0b0416287529a5b34b476388d911a2233c66f8ec711b233a446788d111b6108445d88bf11563a044478cd91121337e05e873499b702243a14ec79d8e336c45d8cdf1dc23b1c76f8e81115a224c68f8e6b198e346c6688e7d1a3220943b488269dc33b1c39a88a711563b7c7404cdf914a22ac66f8e809dbf223c04188909dbb1cfc28e87cb0a4137d639f852f1be93b6e3a487071c693b663a383510e8e03dc7164ed7811a022c6514ed58e6a14b41ee8d629da7057c01880a69da3253c26789509d9f35bc0ff4ecd84f6))) (q (ReplayFast.packedGroup 6 0x41147538cc69a333ae468c4dc99d4e37227d2ccf71f4939ee8298e7a9a6b414c69a4f9199ee347c7c889be9a67414c6994fb3a0a63eca69dccf71a753e9e67b8fa699f733dc8298d1f19f539de68f8cf720a639da7caccf71a3e3e527c7ccf71a3e3e3a7cdcd1f20a633dc7cd4eab9a3e33dc8298eab14fd39c668f8cf71ce13e4e67b8d1f1f25440668f8cf71f2226e2694ccf71a3e34a2698ccf71a3e34c269cccf71a3e34e2696ccf71a3e34b27c5ccf71a3e3e2c4ca4fa9a1763ea2697d0bb1a5d3e5e67b90531a3e3e5a7cfceb91f3d376675c8dd89f473ae47d14e7d9d7239f273aceb91ce93f268228fc89a373a9c68d4cd19d4e2b4c66850ffa08a2bfa87ed045160143ee1fc83fb194943e61a7830104ba058c1b38cdea1ef0fe41fd8cf0a1eb328c0cb820aa1db14b48764ea39d461cfa879c745194e385c0c18f16a1cb3aa44b9897c9cbb1cdc72e839b09964392878c50f0a1a32a2877c73b0a02335a876c543091e149a6cac19d1b2943ae2d285a7194943a618180f319e9439e04080aca1cb1f0471450e394ca398c53350e18cfa19fc79e4d7f9afe1cea86fc1b70376328a86ec7490e123bba86dc743048608ca86cc71d20153a2e7458742a1af234421088ce99d31d045458dd719d1435639e835101ee3bfa869cb2d165e382458b8b1aa1a31cdc1cc85331ded433e59290b5164d433668f8cf71a62379c6948ed1127d432e0f081e30ea5432607b8e92a11f3ae458f908f1fa23e8c73a90c79b523e846e290bca18b338434350c386d61d2438e873ea183198416587469ce71d0c0dc8247045d39fe2aa8e10a17733dc49590bb1cfd411657c900d15f533de39b8cf70e753ae675c8747169a41148534d1f8e6e347c7c48e72a17f426c39a50bd9716352285dcd3b1f4d42e62f58e3e9c5b38b43a350b78e920d246df50b58cde19b465450b3861a0c0c34550b19b62406465350af8e0e186436e4c47832208647ba4f4d91a202f44674c8399063d3262fcc5f188e3292856c19b04ae084a855cca51bd611646b8505b8e921c2482d50018e120d4c1094de38f6e378a852d0a50f6a4002854c30305e1429e3578738a0031cec27f9000a14b1cec27f84451c99428e2b48656a1430bec3a2509f8d5e0ebc2c04c6f9dd631bc7b150338e7614cc819509d832a3cd284dc24f0be21d0284ccc5b18ae3d02641cc831e9d425e2828f60a12b1d0c0e1909384ae3a92826ca8315322aac8264f2580be3c92848cb1f1fa2410c847cb2d165e36b458a8b1aa11b154c7ab508b96362ca2844c94f02622542843c74701da0af46c35085933e141c4d050839da224fc7cc4e6b8e7614c427e8f7099d32a4c5538aba9ec31cec7b087bf1ec534b66968ce91cd5326664c8754a1031b9439d507f948a296283ec94f09a625426d8c74100ae08746d8507b9566088c55a5079a09e38a283bcc591c5133ae3a38ceb0f2e3c3a83acb0b163541ce03680a6a0e3337469b506f86a60d2482d506d92ea25f2835cce720b941a64cf85091341381e5598e071569419e1868738a0cb07140df8ca2a0c716143e88586a0c310ec652505f8e8e2c5c6d68fcb163a2cb482150418572410282ec4371e09416e77387e31de541367e28feb1f8e2b347e48d1b2099415e27e9056a0b33c146524c7198e2393282bc5030ea941565558abe9e4b014479250539406341c50250519dee315477c504f8d2e1a6c3aa504d9f962c04821904b961e412658e8b2ca08f096c752504596960c345a650439f3e39d46d48fa119ba371469b5041856e1d4a81fc501195140c68188746a07b11d423c8ca4a07725f44c95037a06e1f4481cc3a90d5e161a81bc3a90d5e161281ac3d51dbd40ce2208eeaa0630adc17f8f0ea05f0f4476f502d8e6a0f742998f42a0573b048148ccf1e9d40a639e835101ee3b02813cca9191632147744e238dee388c3a04c639dd6318c72650258b36165c3aa50238e8a1cdc223869d1df540862958de4a03f02140438ca29a0f341c0c487409c8f391c286850f203d391e285850f0a2214347238754a03f1664654501d9e061e1c780501b8d5a3312649cc93192a1a2a80cc741030a08647945017891a122465250158e6a383c7fc839b1ee5404e12c80810471377e6ef8746a023120423e8ca4a01f09d41398ca2a01b18a43a4828b0c3e1d1a805c48f0d5e1a1a804c1d30f26075a803c47d1bb940162228ca8a0073bec6448e10a00311147b04fff8a563ff6241852698cf1d041ed8f6318ce3cc27fdc125025635ba7fcc65d0cbe32a2664ccc90e693b3613c8ecc9fef05640b087529feb065c79a4dbf9b7e1d227f9c749069a3da47f8c137026a328a7f7c289050e328a6ffcdff0e8d388e711833f0e893a5e2418e969fdb15947ab4feb957e2b046eb8aa715122a4a7f4c73f08ee14ac7764fe78e8e0ae41a18f109fcb2c2458c4cc795fa2b646634fe3956e2b227cbcf9715513f865478aa89fbf2a3c5514fdd94d629fa73bce7714a93f6e5208a549cf3290452d4e7b9cf639e27ecc9a513713e364d289be9f2b3e2c4c74d4192f2263a69ec979132934a669489669a8724c44a44e719ce2250a7ccc93112853e767cd8f9d15713e6e7cb8f9b15493e5e7cb8f9915213e5e7558f9715013aae67d8eab14d933ee73b8cfb14ad39de73b8d431a7a35045054e779cee) (q (ReplayFast.packedGroup 6 0x3bce3a486e70b423bca90ac3f70a5a149a85eca93155a3f147e38fcb1f3e36a485e8dc51f4239d45968b1d228e465c909cabf1fd648467588a9ea0db26b47548eb520d9483e30a8e96a41b45a438e8f66a18300dc665513fa27e4304653520b85f618b48068f2ea41343c439d5207929e13644a84e3b8e720ebc2a18e3aa40b29942ce8a66a40726ac4b98d40a16b430485a4c75a0a231d477c4fe596522cac7048b071fc947965928b270cd64792900cf2f2297452c39d51ff8752132c7b55145a28a1d028feccb9195142d689f90b4a3f72fd478851f997f23c728a2d1451ab9378e3a085d51bc5377630b8ddc9aef419c3538d76a2ff01848bf4f8587c63e128fbc5290a723bb28fac4591e0947ce3a3830b1aed47c6711833b1de147be17d87450d321cda8f6c73f0e3a45828f5c06d04b2082a8f4c423085237527d3c9cb23522722695cd2b1f4e479c4a34fa79f4e25728f3c94f12a224fc3c5893ca3cb2c945f18b26a0cf419c3538746a3c71cec37383dd229614b477551e18a7a1cfa8efc73f0e3a47762479160a20b1cdc29591049aef1d1c1a58d76a3b71a8c2cc8582a3b30ffc2008ca4a3af0f4c76f51d58eaa140c3778f62a3a71a443e48686a3a31cec3738f60a39f09646794e2d8e8e38b4185819b0f463c4a8e6c23f030e2f3a8e5c73b0dce14cc8cc4bc7978e2f4478451c9957e465c8a351c78e86095c8db51c59a123cc28dbc743036246da8e1cebf238331bc6544ffd8e3a14fc1fb8ffca37f0fdc2934fdf95762af47588a9f1fbd46f639b84c708863be28ddc74708b61aa47a74de38aae378a8a7ce1b229d46e61228752a36f08fc7a451b5824e04bc6b751b38dc63b927d5c53f1d013ebe7d78fab133e26844cb898b0f1e26228d8c19304ae082a69ac3ff080233c27e4ccdb1e793abe12c8c111d5d46268c487449d373a6c3a34cd199a23f226a2cd451a6934ae7d3895ea1fb43f45884d339a66414c6958a4ea35f34cc52551ad9a66292268dcacf1a3546ae7c484aaa0cf1acc83351a98e6e14d439d5175986e45d28accc3522b13d5e61c86251c36341c7ab50ed87ee43b2633cc670e7542062d090809a0b34143a351379c4644da822c73f0a8641128d3c74304ae06c47a350e9821643a2852d0a50e75469617982fb0e6e120c728502385e6408a810d0210e7d3a7e3a3834b1d3d42ae61c90aaa347164c71c859d21212f8e16a8be2a34309cc0cb8e52a33f10ec23e8f049c6745a471986c51c6134366bf8d0c9a2f341c68b4d439f4a350a8cec0610159466e3738ee6a33310ec7755197959a346a6bac7490c4e35d28cac3af1c05464e80686191dc5416e3a485a10dce416a8c5c5a1231546467c481d0a31f1cdc1cc9104a31b10fc78250cba19607628c5ccf121014176225905ca3133c5c78e914b05f63bda840c6e72101461e8558ca4a30b09f413f8ca29c2338443a24cd9872e348a855cc35186242aa66dccdb19b21cd28c1c0ad0ed602ba7e3cfc71f91460651e8a44a2ff02b43b680b09b932aec87fd0ff159637228bec94f0266254280ed01d0e79387639a8d630f62387263acc75195145ee46880c3119d45e66d68dd50e8d45de53281ef14cd45d671585551ead45ce53381ed14c945c6532879f14cd3f8e7f18cc6a2df097c01b80aea2db41f4871516b8e7e11dc29e8eeca2d30dac3a151678926187434351658ad235928b1c23f0e81458639f8e810f763bb28afc0bd084e1cd2711ce230e7545763a382bd01de33aa8adc3e7205d34163538d049c23111c34c8e10a2b3353481a5157982e329a8aac73d13123ad46c5c9931351410e39a88a72085412e73a90fd209537ee6fd8d8b0ea53ace39d85331d65454e01281d09d8f02e405d8ec71aa53aa64d78ea91312264a8a8c2831fe9453e1d6847920d30e646915085a10a41a4654514d933e43c44d0514b88921cda5f1c2bf05a61d1c653866917c544de3739136a2932afc5968acd163a346c8a3d0fd161d45161ec8ca8a2871d1c1818f64a2831d1c1818f0ea27f0b243308746a27b029c3bc80a8a27714ac77550818e121b727bacd951ee93cae3a08f290ede3caa89bc741226e061c8408744a2731cfc8088deea26f1d041268f28a26330cc61791310e7d44d6036820ea26700b46e74cc98a5a0f747a14d7f9afe332285ad0b51966329a898c52b20223cf2897c6e70db944868908738a25b1c1c36e512b99660884653512981e63d92893c6e71dd52f8e6598ca8982b305460b8be2a24b159c7ab4e938dca1b72781c73d1dfa1dcc7814f218e723c843b58e92a247338c29e91230e79447688e873ea24701b473751218056447e0af8cf4a23b14f47f4511b80da02a26d0c0ab17aa029a63ed11519e630446534c4d989a31f46d0511994a229c451e8fdaa22f1c1c7775115816a018c056511384be4446036820aa21f1b946b481870e89443605c80bb0ea5442e0748f2ca213306c65351078e6e0bcc3a284470d3a3bda882c737088e1a6477b4f7b80d63dea826cb171f963e7c6d4905f163a2cb473a8fa11b8a1c7c85e50439e9a34e2848ccb7195137ce6f98eec9d73020439a8cd91dc1378e3a08de31e6d434e8698eb92121434e3a28eb9163e3f448699042a08b0fdc7704ea79d723a9c8228a75150a29bc826505f9d72417a881ceb920853f1e7538fc6998f) (ReplayFast.packedGroup 6 0x414a945c73709061cfa94ac30705b60b8417282e705c642a43a1873b07ba4a3c39b9067250e1cfc94a90e12516388c2418c791dd63cf48a584470e3219cc38d8f191f123d0c12c8ea49f131d1c1ee91911f12126412381d52546499433485630b26392465f858b193a48e267bc74305ca0b8c67b909b1b6533de17182e11dc61d2439b873b07ba3da41a6873d258233dc3a387111c463bac6b5845b08f6419c8e19201212a40b424c91e11eb5480683b92010e7d453e617914e9ad733dc3a3874305c20b9417187391ad63b8c7118f690e22470c84d8db2a3871cdc39d83dd2582470c241873ea3870c1c3a390770e7e48063a392010ac6470a900c2e105b63bac8a58f190e8e419c90091c30cd239247aa867d09de149a6b5c74905c20b8c6a7873ca0ef1cdc17282e3073641dc7a184150cea3a9462d8c5104c635aa67bc73b07ba1d2439b82e105b60b8c9608cf71dd6452c78c82a31ed1414e7e58d451cf6414a83bc737073641dc20a52c18e761bcc95fc4471dd54af639b84cb1c530e6c71452bb98a6358a95cc3dd19a71bcc66952aba5561d1a8ddc56923753fb670d8feca56f0f9c8eb52b5a136364a7f6c5550c263fb2959c5551fd94ac69348ca6a55f1cfc38e9226a0a729445238e6714b24a6488c8a9720a544ae5598ab520f644ac7034ef58e8a155c77a50b987b242e2956c5551c2533661d38ce119b23292829caab253e2afc5499052a5571c3c68252a984b241ca953ccb519514a96373873aa5473dcc928927da4fa358a73bce771fb94a8633286670ea94a4e3a3929319493e762c387b30b1533de7118d5105463c7268fc593195132666488c98a0e3375c5444ccd9b2a1d1c6de87c519993e8628084ff20ae16446544e7d9cfa3e8c7d08da91b8a41c281ccc5b20713f963a38b1516363f92829caa7232e2aec8a390ff163a2c2c5968b1b1f462ca46d48e7d20e2331e7d08dc49f4f0ccc19b8752a17b388c3798f2e9d573aac3a14d0b9c32342a6f8cdf1217943f66f890fca47f29ec91f89631f4e331c8298d1f19ee3e74564504d9be24132869cdf121a5423e6f8908e9d4f29ec6f88ea6a19b258c91f90cca0bf37c482f51039be2440a7eeca7b1fb93e4691f89631f213ef653d8fbc9b9729ec6e54e77a47e258c73b4f95a47e258c7ca4f8fa47e258c7c74f9b94f6258c91f8fa71f3539c691f8e709f2748fc4b18f92a20348fc4b191009a5348fc4b18d289a6348fc6984d2da47e34b26f3c9631bcd3e2e4b1923f1f153ea64b18fa8a177258c85d896f130d3e5e53d8963247e3e9c7cb4da99be236a26e2cdf11b894a7e53d8a82a53b258c4b6529b92c625aa94cca7b15094a5e0308efea52b3b843418f3ea52737ac22c8f4ea52317f41d58580a51f335c900528d8e920ccc1a08f66a5171a1434092671e79426684c8d5b1952321479c52898ad23d4a943c7491ece1e34771528584b6365a941cc8724c136ce6d9877f1e914a066439264a19746e486551db8752476a81fc4ff207d49fe03080a8a4fb426c0e851bb8e1e46ea93dccdb1e7d48067b18f711c46480293cd14b1dd549de0ad80bf233949d62fe909e9e5b039c79652738e86497412c813524e33b5c6cb4eab84b2371a612c7450e920ccc7b38c251e3933ee4b18a7b247e33ec7ee8c711d55431e6f88fa3218d49be7479122a4db258c91f892b1a513dae39c83af0d5e3daa7c6cf8d1a8949ae30c8edaa2af2f7c5e9915698e345c45284df19be231c43a38b730e222dd26f8cdf10e7931c65b9835316e934be4b1896d1a5d3aa64cc8ea8a36b1d2438e86191de13fee7fd91b519c931de63b8c70a4d314140a8873ca4cf1d0c0de8cdb04b2365a932c4dd1daa3d0c6298d98a4c745a479e506187324182930ceeb1b323d8a872c73d1316265c872525f8e920cec771525d8e920d34918523b8e823a947a487351a1248ea918c74924623da292dc0c901512f465e88ca6a4b31d0c1239246a0972afc8255257a28e2c7292ac749069a36da8a9c24d22a53bd63a2865d1de9494e7ec8e7aa49f1d140c3924ea4a33e2439b524f86763c72926c1871e35492e4cf814f134149263a18f470f3a3d12923c74304b649160408f46a48748fc45d8f4d1a61490670d9062a0870d3476051638b42458c7a34d39a47e34e4821523f911e336c448520392fe264c901523da35a297291dc3dd1c7d412e8cb904aa473323c3aa523781023d1291acca3246701ac10552318f4a38c286bc74306d2471a69ccd391a5a435c45d51298e8e3fbc0cd9128a45f124c7824bcb97962f4c0ea522d97922f140ea51b9847646e2848c2210bce4242888c351222148ae0cd8351222548a610e80631eed489e39f852d1db938e65328e3914cd48966a289a91379488e53291a314cd2fb65f68e6ea4431d141388d26a43f35bc623820f00c6329a8e0cebd23812f6e7ac8bdb1e5135167d38d449cf73e9c73d4d479f4e351a7d8cfa71f6133e67d38cf899f73e9c67d4e779f4e39da755cfa71d5548763a2833b04e23c72793c741194e35bc0c08f26a1234244653521b8e8a403c70b8d8ca433063479a4e098c321a9c3484ecd9d9a0bcc17850fd962a1d1c87e8b1d21a63f445859103160e382459651cb8e760f748e54cab811a00c4655514388b2333c22a91430e712f661098bd90415485e1a483531de1)))) (q (q (ReplayFast.packedGroup 6 0x37566ea8b2499d34b4c3a150f5a1ea1cf27d5cfab0e7d3e267c4873ea50b336c9424ccd832e3332974d2e90e8540de81b873ea6534ca439f5237a46e1d0a988d3110e7d4ace2cf92b2a29f30c48a75043a0861cf28bacc3322e9456661791589eaf30dc7ab5349a6921d0a975d2eb0e7d3a963078ea4a61f4c3c39f4db39b661d0a82ec47520b946ae8a591aa9b0f361c3a350e9a1d21ce2838d07119d14cde99b8e7a9a1f44346878752a6ab443487353538a7a4c3a899c0b722654d462fb8754a5434a84593534f9da63fc2669ccd30e754d363a3845925554d2e09a813721bd40d61f39034a203440473d5349836249629a3c2d1059e329a9a2cce322c14b5696a8b24a4ff030c93f5343888a138a9a0c9b524014cfe29e85269dfb39bc5eb8efca67b342411a4d45a46e1d0a8ddd1bb0e8d40de29e8e809c1726a47c6531ba6361d0a8f4cb25164e199c6eacb271baa47a43328e0aa63f4c7c901522da45a2f2c6e75039a07240dc62b8d589f233e446a24cc999921cd2948c569252141267e59048a677461494353399bce34f299bc97322014cd61318e8a9d93451c5858b1d16362cb45948e751d914cce3048744a66337cc3de9262a53f29c494f52eb87ee14fc975532f9c3e3bb2996cce31dd94cae6a99182a6530fdc75150f5869247ac0cb825900da410c09a81371dae3b4c87a53278c6e18c496c53258e9233c49855323a01a09c49855321948a4bea98fd307135130b66168c270ea54c763a1931b847e3d1a978cfbf15564bc298cc191194d371646880c9119d3b266ec8d191b523b2469f8dc51a914b6e12f92daa62f388c19d8e12a62b14b487d92629f5747647d55239919e032c91c53139c460cec941530fa61e3cfa641d03f09e213bc64153118a5a4bac987c7cd1dc14c368eb8ca4a6171d2438e8c66a6131c7489651d5a3aa1cea983ceb5131539865928b271baa0b541698e609c8f267c72389a09c83267c4d092b1829e4ac2802d0051c81491612c92449fb3057c0534c0d8e9249747f98137181937ee73d8dfb1fb14c16036815f22794c0e4cf89a1229a05440a78eaca603465c8a3908ea46f096491b52ff805602aa97eccdb04b23a2a68ace191a294466532859714cd497e8c2925e9a3f299453392051a3d4aee95d8f42a2e34a7c8b89118a5f7296497152f999b63a0297bce231edd4bce67c897d25e54bd667c92f39f664b12978cabf1f8e465c8a3904ca5df1d0c76b8eaaa5db27046a3513f964a44fc59352eb8a5a3cfa974c2591e8d4b9e4ac929aa5cb1a2c3ee86869a4b38ac692868e9feb437c7fa51b38e9218448d952dfa5ba4b7a971ca6f253d4b860af8d02a5bf39f43a15093a1261d0a96ec1bd0e854b6e034820aa5b31a343e68690a5af03c476052d5a0a62c9a969c25925a33b5c74552cf953e438c895914994e63efc94c8fc7152e3f2c5559148a59b379c4bf520ba4161a2a8cac543232942466f38d40a0f72acc55a907b212149ae93587489bbf114c3358ddea5973b246e250918bd64242964ca6f253e2a4a963c52d1db94b1654f899720da27046a391ad132626a47dc8a5d137a29cc6a29299148a3ef452c8ea6a293452488152c38e7e477629e91dc9eb732e47344d6ba28e2d846b55201937a35128e1cde712fe264a6b5cb1d165a39d48635239819a1d4a64ec06d1da53cd60c98f3498570d046158212a19706c48654f939f2639ea951c08b00d2029a824d0492205414e16982d5194d46463a180811ce547fe8ff8738a0e32a545538fdf20e22aea752c459231938fe03191829a3b476465283ab1a45343e0ae80aa97f310e4227922e9b5736ac1d24d2f88823dc2857c6e7215d41de036913ca51714ac39d4c2588ae467a960c6f10dde1d527c4d1d91d45397e30c871d0e0a44ba8a8cfdb1fb93c6677b8c5f1dd532066448c811b7939f612381d09fc7155c3224c678e921b9c77252919c364a426e8c2e505c6374466d8eaa9cdb1cec3798e6c9e83267c93489a09ae3115c6b84c5998b23d02819c73b0a6640cc6338ca89ba31cdc6e8873b0a663e6e39f871d09063cf291fd23f1f362a7c7588fe29fcb2c545868fe5163639f267bca65204a299a846c55f2119404e1239012a3c31cfc38e8edca52b11547824dd18e6e374494a4e7d965e39f294ac74305ca0b8c94a909b1b654a5639b929523c21cdc94a87490e860b6c170873b07ba33dc94782e505c6419c09a8edd250e1cfc81090e10d021c64339871b1c4614e47758eab2296111c0408ed71e3240b48a88e5f1f11478639e873b23c2408293ccf1d1e32388c93c52958e860b941719295213636ca94ac2db05c20b9417382e30e7242a43a3830705fa1cec1ee8cf7251e1cdc94a873d258230949459077207e32e46978e23217a137c78e8be717f219a468782d71a3a0392697c2db05c20b9417382e30e7242a43a383070e760f7494792950e7a1d243a1928b20ee40fc2b185010e6e4b043a291791d66381c4958b0721562c5449f8ac716c2419c775914b1e5e0cec5448d2f190e35346ad85cb0af638fc642858a9a5f2a7c4da8d2f1e8609647524d2f9a7634ac697929d12e626047d78989132e1cec39e8eb5135a3ec44e08d471a6629444a39191093228f41238951235a22944ac8a5d1a724a6c7da8f9912fa372c6f391551f7e35044de8fc71fb2) (q (ReplayFast.packedGroup 6 0x424c923836306ce08f40cd92f91fce07740f38d0ea2df426c6d94fe5a28e43fc58e8fe4a3f347e47975047a12a1d0c1b48483208e1cd4297916f0e8549c601b932da65a02aa68ac73b0a561d1473683dd26921cd280ac53f0a4d42766e58fbea08f1d0c1b49092a71f0f547364ef98a56111c77c5095a12a1d0a9b8c60d26e1425684a871d0e91425638e825b006e070c9d88df5060e42546e38db30e6a336c045808d0a5e38549c79047276a3fcc38c867d0cf21c6c178873d213a1d1c39a909b202a072c68a81dca13b0bcc3a25047a762411c39a81c304b6365c0458cdb1bea427493893b51ac203cc39e8e9126221cea603c73b08823be46398f70a10b11049ba4db587ba39b277dc7451ff23bec77a8db498eb31d477d4df59bea070c3a14df58e8637d401b9085180e40349de87490e7614ac8df93bd0e3a1d228dfcedb18ce38d43a285a70b4a111c8088fc91ee23bb497084f10e793b6e01b900d04de09ec3a38ed71db64b8439e4df5a77a1d2439d852b210a40346fa8c670b4e16948df4df5a77a1c743a451bfa0224eaa9e8c257006e01b40af8ed701653b9e3a486e71dcd42168428ed927a24ef43a491bf1d9200dc39a92e119b637d439d86e7226243ac773527fa4fe4e8a8dfc48327a24ecc39d508589064ef43a4873d27a242148df91b30c323b6a607c52f279d46ce9de93d123661d143a3819b060e3f9c843803704be077460793d11d9600dc183825f0e8e066c0ee8c0f273d3b2e39a852f22c23cf46718cdb1d9546fe9e893b30e7542169de87490e7a4f4418387d90e86095c84291bf006e303c97c870723694be601b874304ae0c1c3a3908703363f9c0ee939f0e6a14bc7e4916119c63b2a8b7d2851e793b2e6d08ecb01554e7e01b874304ae424c0408d5306ce0d8c9cf916f1a1e018c0f48ca6a37f1d0c12b873d27a214fc8df873525f2091c7a351bf8a5e46fa842d3bd0e9216942d387d927a21d1484287470336377492c873521f644e26eecddd0c2e485c8a153d1a77a1c743a451418e8e03dc8a053cfa1f63cf29e6c129194d4f2e76b8f46a337466c3a453c9a65a029a9ded3bd03861d0a9e3cca71a9600bc0ee53bd8e860da49de8c0705224b4a845c747162e36b484553b5821a4ed2803cf05200e452c78a53c58a5637ca9e1c73d02be39ba9e0c92b21053b2601b815f1d91383e29b8eec997b02ec65e5015a02a383c1ec8e1ca77f49c43a153bd806e0c1c3a18db304b607340e48d9703ba0bc4046808b180a4ed2823c7430386411a737c73d069603dc73753bb8a563cf29dcc97d1b17362c90050839a864b9c841929a98270d346c151298e8e0d248944c0f981e304c0ee517f816a45fa9dbc74701da0af46754ec984be41da68dca9f20e23fac87f8d1b1d9146c601b834d25c201b48d88ed6a4e3096c93853b58216328a9d9c52b27554ec68b4871d0e913b9e77387e11dc94ebe379843f07ba14b4271519d816a46729d6c08102be01b412c8c7ca7573cf43de8eeca6e74dcc39d50858e92182c76d4fb794a23eec7db8a6514ce481452e8593235a42149d4c9a91a8d4e9e8c28744a68f234446780c9268d3fd67fa8ca29c9f140472753a5a01a1a1a975cd2d1a7222ec97588a6a68f45ec9a392389a2b36546decf530f8a36f26d5cdab1a2934de61e84451a6d4e8e0648ca6a7430fdc98853998b4e16946709398a3933ac454991c8a3171c748c5539f847a0944924539d8e921c1c8da52438e6a229c921539ba32e3ac455f53998da21b3c343539794e64a629cad2531d6a1cea9c9c74904e20d246c153918e763e5475a9252a417482c343538f837e3cd27d0c58f1f414e263a1934904b61cd49c48e8aa71b091c6d9538ba1f64c429c4c52d1d71469e12391a6a2ab25f48aa51c9960e1d147e08aad239142760df909ca70f0afc90e51c99f8e47229c2c6911b5e1244678538384b202049245381a1f6489a6a4ca59259136a66d48d48a0bf2a4c55651c9a392417a7c8c063015d416682c873aa60f388c3739286a47348e44684f8d9f1a4c1c7c8537f9b2a15a48f5537d84b244d29bdd1af14b94de609b8f7ea0b30f742968c6ea02f405c82c537791a237e44675135869a44d296bc73d069a04d496b5375a07e3dc29b9c3dd0a5a3baa6b0c1351ac14dc62aa91249a6f40fc27652898e8e1c149444cdd99ba34da9b7c73f0a7a3b82919c34d24654db68aa92009dc71e9c77152b98e7614b495c52b38c264aca822c52d20894dae6968f98a6d329cc94e5367847e36ca9b2d0fb244d4d8e1a48f68a6c34b8c94f92051fb64534929535f955a2afa93ac7390a8649d41d785651c0631a47c4535d8056385a9adc06d23053b4e76b8ed2a52f43dc9575359826e4d62934d269252e1cf280dc70d20353fb62498fed19c14d6639e815f1aa9478e8f18f2e9f7b334c98a5145987e30ec8a252b787f24ada85acb25216a2c9a6e3c74304ae371a699cca91ab63cea940c74109b64a0266cc3fb185e336299ed33d0e8544a65d98baf22513ff62978ffc97f318745fc4fb19f6234ca67cccf91a653ece7d88fb29a7f33e47d94da99b5234fa66ecda919b94a6694c8fbca6af4a6454c529da5322a5a695cd2b2539351e4e18d46a537256c94d4e7b86a61d1c38883550e7940ce6439032a13342643a0526589b6499292fd25f0e91) (ReplayFast.packedGroup 6 0x506c804529589061cda9c7c73b0a564e3a763cec705860b1c8864def8e7e120c6f750b18e820cec858503da07a4a52a25c73f09064ecaa24ca5926c34b8c9b08a66a88f03ac77f5093a1261cfa863cb1d1f9a431a681c54319c614f4681873c994746146518f3582fe3cd2a22c73f0a5a498aa21cb1505522c5aa20c74504e2410478a4d159a2a1cfaa1fc0f31b0d345668a86110e3a3a5aa1ec14f1ee1345668a87350e7e14ac22386e507ba138a79dc3db1e752f465fd8bd097bb1cfc241853f27894a2e39f928b27552f565ea8bdd1dfd4a9e83e92a7211136f66de8746a8771a9c70d868ca2ab1cec4b99154a8671844a1954398e86096498e53cf8e7e1c749e754378e761b9c1ee8f62a86b0d2462354338dca5022a18c02b199550be39d83d721dd50b63a181c31b8d50ae3a284470d32400aa14c749067609c46c1515d8e8e0d2c138915ca66747bc9d1869305e64cca944c7470d4e4a22a13d0950e6d440e5df90e2a7bf2a4c5568fc51f8e3f2c9ef9102a84b18643538686a84706c48b24c2f986630bc862c6190d4e43129b0d2e326c2164c532542195264f82a0fcdd71575412e7e28fc71f962a243a08df11f3e4b8c6d49205198e381c82552b38af24aca771c7491dc638c26f2c53d1bc948d61a8923497db14b41ee8bed1da935ce39c83af0d6235caa0ec1b92399432639c83032191506e9288d58a83309649f754178e9243ac63354158e92367471750cda19a1cdaa09d1c51a0e0742a08cd2b125634ea98fc7350e86091c2f94d11a4a23442689c7350052344a93ad2750e7d401e23e9006a503137c9404f8d9f1a1cea80bcc31202d49fe210927ea4fb49f439a4d1d99c23472835cc3520d534a6694931ea5f34be439f4c07980e1cda607cc0f0e7d4e2e9c5873e9827304c3a44d37988634da9bad3750e754e069c0873ea5a74b4c3a14cd998663362948cc2f25214fb69f687429beb1c146fa53b3a7661cfa822d0450e7d40d62d19034a6c74d8c3a4540fa6ce1d0a94bd2970e7d503629f9214a3bb477439f51459882451272fc5a11cbd502e8338310a8131d2477887db1dc93df60d78f7c9797338c5e55407a7623f229d5d3ab0e7d4ade2d192b6a107420c39b54058e860da40dc93669bdb30cc61c87490e0a37b2a01cbbd177242225dfcbc3177e422284bcd7f0dce425a926c47b1c893a3671186e71d1a1d043d1924ca803057c9fe53ff8e8e0d447004fd59faa14528fbd1f70e7d4ff603691ce97db4aec9414e599cf639625f8cbf117d94eee39f848327753bee34c8efaa1db1c748764fe784b63f9a9fdc1c327d9376e6ed8746a2c71d146bf80571c2e49e275ecebd0e753e1e39d86e51f0e10fc2778e4ca7ef1cfc9fb87350e3a16a42d587372272336c3a18b35037209648b153f984b600dc6d053f78b421d0c3a08081166a090c12c9248a7eb1d1413790411b194fce3a0824300a63d62835c44d20d54fc60968cee9d7b0f5c75e52918d4e4a429d0d3a10e7d4f2e3a1825b27954e8e9d1868aa7df336c7a353ed8486491a9f5c6990e6d4f069e087369cbb1cdc29784771cb946f639b847723794de60299378a7d34d9c3a153e7a22e1cf29f2c6a71b3d3df60ca8f7ca7c74ec439f53e1955a3f147e38fcb1f3e36a46638e7527bf2cb458e9147232e4f766eb8abea71f4e3c39d53db869a082a850c69d21413d9671186e5250d47ee8fd8f649bb718743548ddaa7b317742f18754a7af02ec12a80aca7ab0da43a14f118e8e3c4465353d38e8a329c0c18d7c9e471cd401380b71e453f4654f8feb232e2c5c3a38b07228e2c743a28fd11b5a346a8a1cfcb1a3545fe0af917ea24f449c39d4ddd81ee057c0a5539f9c3216027c8c0b51f212fce5f98f009d972f6c71051b38a7215147434c7d8e7a01b40af8ec118f9405e22b901698ef318c63b8ca89b07360c3a45113869a444a9d1c7df0d1146fe5ef8bd5041d4ef64be90e5133241b2748cbbf1772018c6b7820ea57f1cec29992be9ac3336c6cb4d0f86a208527f3cca31dae00cc6d04d1d9c3634725ecc25703362f6298fcd391f4a251c973897f1f164c7c39d5111832e444268ac7430102091c68a50c7965a39d486352f98e3a338479e4f8d9f1e3e3271fc0b51c7d3b6e4c59100a5434a845924fd980ce3f629e6c8bb1e9a39c2863cfa3218e331c9d88cdca17f092c85f5089929e254439b8ed10e7242249e64bcb80de10640534bf597fa2fd477f4ec18e7a03ac7605117a22e1d226fac7071cf61cf40368c109e5735bc79550479c2e4104015815d018a02aa68ac74304b2492284ad09503861d0a6c1c34b1b05425684a8d15208e1d2439d8df5201a319c3a18bcb1db537d682387490e7614ac84a8df51dce16942d390111e7a411c3a4873b212a37d477385a70b4a4044373852b19b64ecc7768ce3006e340c9ce873c9beb411c3a4873b0a5637d47cd4f119c2e063c7884bcb8b4a169c849d011276537d63a3873b0a56345484a8df519b6424c39a83f707ba1d0c01b825b05e6120c93893c917962f5470b8e6d24f1424e3a18cdb0e8e411c3a4873b0a56345484a9093208e1d2439d852b212a0ffc3de92f90b4a404477652f99a6a319a849d093006e096c8cd8353276e38046a980ab19c6362276dc2791db5424e82387490b4a169c808874704b600dc68a9095060e))) (q (ReplayFast.packedGroup 6 0x29643a28dad160e2a7c87193d325c600ac6e2935701562aac05b9143114a3f72791ce8928b6386c6078fab0e721d1c70093990e6a528483382470102096484393d31aa63c8c01591a926593f767ee93911fb540f68b5849d20792fce2d285a70b421d0c36786d10e6e431479787470e7e4f5474b8745234a404418e831f06460c945f9873f19da333c80382a723d533b639f8ced19c63624295873a97e73a2481487389e5f1cfc76090930e75431639f87370e76424c66d8f82a72b3e3c9ca51398e8644e404091a6a2731cdc2d2873522721cfc8e590faa2731cd439b86cf0b4e169489c4e0994a229648b85309a0ce0b946d750938a563e6a896d3b122c152160af9484a54b096c95252898af24492829ce1720a64a2267fc53d23d94c6e3a181b1263547fe39c86b123fe33fc6544edb8e8a1d040c38ecaa8c705941329462a72b4e5476d5153830e454a952c0371fb138463a0824d221e3d6468381871c213b1634b8ec4a34f469c3a14cdf82ca0d141b28cdea39f1d0c1b082411e892f863a181b128713ab68bd8dc51d5a39a2760c71d0c323b045f08741239e1694952912ca39f336c76091cf0c321c7484987390e862f843a091cf0d4e1864760930904b22f843a091cf0d4e1c7430c8ec11c12336c8d290f30e6a0fdc1fc83fb205643ec8628ce106460c7c18e836506c2116491792dd0d1e452c31b933d27de3cbc78a823b1a0e2fcc2d086c928f2411c6b392931bbe2f8c85c8f7497e7186438e912f0e754c263a286e326124e646268ea50e75424e29e848f2126458439a50f3848e43cc96e92e8a1e71c749cc912f0e752f868e7871d0c321a9c66d8d0f23a61cda687d2dd2871473e9ea902ba5fa1d0a7efcfe11fbd3b0676093d519b61d0c0dc8eaaa14f090c91b4dd38056374a760cec10e72429c3a086a70e3a186439e834d1c12336c3a1825926fe40ac192926721b6459c39a83f721f632746588ff09d831a9c38e86190e7a01b41a68e0919b6123ca2c868f25ba15e43a190931d5609649bf8735064a0c8c18e83f707f21eec8f690fb1d82338c891901708ae376c78091cf2296195c1548d0f17c218cc87950a78d4e1c7430c873d069a38243a1937f20560c9439d9267273244ba970c03725c138263a18e0927aa4bf2704ce09214e1cd43838e7b0f760fe436587e10d4e3b048e987369d831cf403692670af20c946708ec11dda1ce46718bf32245382638290a70e6a0fdc383873d1cf61d0c8f58d9500da0964608937d0f760fe436686cb0fc2336c97e93d5064a0c8c18e8e090e8650e46b792dd280239ca704c7411c1215e46708eed19c633cc5eb8ca69c13431470491751eae47bc8f14e73a8b21ce2853ccdb214e4f5473950a78e0a1c1c39e90a70d961f8473d8cdb29560c94036874321263aac12c91eb0e7230249a754aba14e1c1436587e10e0e39ec66d8743212631f439c50938e86516496e824725d1429e1ff86cb214e1cdc849873aa14f336c85393d51ce5429e3f085790d4e1b2c8e9873698fb096463e4d779aee429aa54c4830e3a4eca795cf2b0e8139fe3a286f31cfd507e54587411fc2507a8b8d17125c52f4e3a483691ecd2f265e48bd31b9d51e603191bf2305505e39d87492396505a5d9cbb7175e2ecc3a48e1528f1314e9c78e2aa53f4b8c94f8c711fb5321e76a8cc9190e14b462992609a1b2f6c6868f58a3e71d1c0ca91f2a94f182472254a583720da41785045a08a1cea8afc8d1119e45ec8af9222a947096405654a184b2020471f549fa5ba3d1aa4ecab30bca2ad2725c73b0a66392aa4dd06706064b928cdc7490b42466aa4cd2dd281d525e14882eb25dd431e8a390c6a92b1ce449e8ed129014e7e9de92eca32b465439c5485a90a4e7c89e535d85760af46a98259199644549ae4d5f9fe2357a5ebc73d00ca2f5c78053d9a7b22acaa49c60b1d253ee624187369f6b3ed47dc8c7114b952461a4921ea91f25cc9de53db84be01b40c993daa91b34e47cc50bda17a3ce269bc52d07ba1bcc69b548b812a332a85ecd07217952261b083650ea5521e5d78bb72681521601b825b22793b1e6a98ec7032237fa88fc73901ee447a8a4d1ad1f7629746e59148a9072f0c5de8f2b0e814ee64c58973136a4ee29c6d38d0e854556913873aa6834d047f89154a903251c973547f936a4bb29fdd3fb0e85442e13a910aa8fb150482b53eda0ca4fb2a3dcec7230539fe3a2860d1cfd4e0e9c18742a8f31d241b48d4f9fe2353a7aac33b0e92186493e4f518e8e3d443ef8f54a8ef1cfc29f930ea2531d1c1859128a8eb265c4d64bd797ae2f8410754738e3a51ca953d207254d51ce670945aa8e30f7420a4da38d32368a778ce7b069a3bc2a37c52d285d51b639c803728d71ce4079830b19e951a66bf8f5ea8cf1d241a58f68a8cb4adc9495463861e337aa30c4470959517e4b98f8c9d4b124c7525433a8661d229ecd3d9156951765498dcb27c1516e70d9424a29b492c756914ca8b3123c3548686a8af12e42c3525b8056496aa2ad1ab03a1442e070910a9eb745ec83e8f5b211142a617990a8a8a7413c6dd5451a3de0bcc347527d9c460ceca04541ba83649f274ac1871d2937461798dd105e135c630e8d70a333466439d544f84ae3d2290cc17d24315136711906e9d371cf407b8e9a9e5b03847964de99bd2) (q (ReplayFast.packedGroup 6 0x1cec9e287369d471ce424786af195a150c75191951c7649d47b58d35080231a49198c97272650a4652806b1c1a36547118c7f18f63ddc6bf909f1e6e4c5c2ff8c9f1c0948064b992010e753afe39d8e1f1d7d480691292011d6a262c8484e45a4623da43a2900d1c8951ce0dc8fab0e8a182435392dd28e6430c8e98736a8e706dc6744e319c461b9471850b9a1e2142c288858f0ea93eae39f90df03763dd40d881b90d4e4d2c0db901f1e4a32b459a8a5125ba091c51e8fab0e6e24ac2418d3b294e2c1c85c8c31186651cc5b08f7b217230cc0dc90df195a30c4a39934b045649727bdcf7b186632b4618947316c21a9c96e8483294e2c1c69d8a3d203e3c9459a8a510ad24a447ce88bb26f23d347bf80671a5a2a2439d89731afe517c9de852b158e3d149d88d9f0d0e324c4da869b201a4bb48d68dcb290a17ec2fb8c131fb2460c015809325aa229c73993c50a6e4752739cd2d12fa433469d945f277a4bb491e898b1e42350458a9201148a29649b0929d1be1304e2fb8c3318621ce42e585c3182639cc7118c851e62345c7e985f51c064c7aa42d2910ad21a9c96e948517da45927bdca9f24663dec1a6806b1c1a30346ca8a89182225cc6bf8ac72762367c4da90891a561a1c999900d1826388c5eb898b28861cec2958c331862120c63e901d0756100468e8d651eda127c2fc85ff0a7638f4288904ea8871ce449e94951f120eb49de897d1176510c72d92ed13264dac8d6923d2122372c6c592011556291452c904b164a4b5414a80271792073a5ebc73b278a13cc7b04e03a1f6453a85cc1b90e6e437c3538cad26964b746f590b923a53e767ce85871c320eb47ec8738a8872c54a2186491c0539ce2e58c130b86388c79b4f758e82061c19d93f2a173430c38e925c9b474ec41b48da297c7301c6318fe399523fe47f14ddf925634b2949c25703624c726b3c92b1a81446e0af911aa00f29448449223266e4542676c7410de63cda790c73d1fe24f0a7fdc7391ff63c8296dc34903364b6a7edd0bf1ab944ee7b3873b1c46111c89d4e65a1f614bc7324ef99df21cda996d45f21c9365e66085e10bbe32a29dac74306d24ed40458d9697db0eb439c4fa19f4240fa701d1231c05404e39d874320263aaca028db30e6a336c3a090bf17d94afe39d83dd0de64afa78acf150f263c5a8d4d1ef0d323c52884d24f23f244227eec993275143ce96e8e271b65450e12c91109b1728f49b4929d21c629645df924b148a4b346c54e67953e3a9a696cd2d25ce4a6c8f3936aa40730844a3929b292a24b49b5506d98423e94835c8bb2742229a7d4cfa920d54e7e69e945f1f5e4e7a841cd3d28be3ebca3a9082a4db34f4a2f8faf21ca420a74dce9b0e8d4a7653a929ca6af29d49ab529994ea4a627daca7326ad46be8d78fb4a07b46bc52f51ada35a3ed267cd1ad14bd351e4d58d46a40326ac9005411a822260280bd411130542eea0890ba9a5734ac4c0545f9a56260a69ecd2b217543368668d3c9a8343346a04d43a19a25fa69ccd391a853e9669c8fa49a5b34b46a14d299a52517a940c4dd2501357e6af8748a92f0ba4a4b4ca3869a4dfa9f6d3ed0e8542a613790a8a78b4f1439f4d819b02328a746ce8d0e893e366948f8c987330e480b52eba5d61cfa6dacdb50e754a2630d928899ff123c67f4cdf84c2337a79ac1af1e6933666188cd8a6134b749845093a1261cfa7c2c5a31f0952a6a54873ea52330c494853718b3e4dc2a20c247246d2fce51e8faaa78326d469c8fa51a5622ec7a693c117e6510467c92ed207a49b4866911d12593e2e45d8f4d1f1537466838dd0a8832fcca2052eb87f644c2936c93f11763d349364f23936a504439e89891e464bac67c93c120d9379e12c9304a2b716ac8ad4f99947a3eaa835cfaf20d5510667c944125d94e7e67c8973273d420e9768cf8a0d74e7c67c506da0da4bb29ccd4390e8151064c190e49f5750447d54cab837632aa610cd2d1f494d6e7158e96a07b260c4bf8ea8a29b1c743088e969f5726d47d58d3ea8eb1cf44c48eb528e9500e7a09403240e45327d5d0bb1f5e25cc4c04bf3a176260c7d750dd9b3a4372836c983132e41b2797c73f274314fc9d04f2393121cf485d8fad1f5e3ad44ba8980a02337ac3434d738e72122439c85431ae5431639d83dd224d44e636686d10d9e2b1c3a185a10b4e169439b892b22724314191831f063a4f5439f8e9720221d148d28f230e86431439f87370d9e1b449ea8e970e8a46942d385a5202239441b08365063a0c7c19285a11e5e1d1c5f98fab207a1ce49ad873f0a561cea9add407275601b49be825902be4d6ca3c8ddd1d5e300c6108bf728813eae5f985a50b4e16843a186cf0da21cdc8628f2f0e7e4f5474b874520220c7c1918e891c36303c7d5873927321cd4833908727593c8e39e89891e461cfc9ea90111ca241ac81e8739127e420c295873aa1074f54728869b0d2e1cfc74b8745234a2c1c51e8b35136a0c7418f832314a234ec69590bb153e3cf4a038eed27563b0467185410a6e22ec3a38b171c0238dc12c8d2d28f2420c7cc90891306379c7d7899712fe480c69f906d132648049768fb7235e291473392991f7e3f1c8a190872396419c8798734a28722ec69690831f32379c90192011a7634ac4c1899720da4bb48d78a451cce) (ReplayFast.packedGroup 6 0x3994724892b26d539266288dd507ba3acc4b98eb5160e2c5456386a719ee392433e8e671bd62cd452c8e79206a294492991b721222a245df92ce9ed728f485d90171f5e26d469f8973277a4bb48d683dd0a5a3dac2798f629ed73dac495936a9ed7262498b8def0e32314475a89b5162a28f41ee8ac70a5a25cc7598f6b1ec63af44be8cb923ca347c9b69089148a424481e8ddd24a639e47a88e651cce1a9c6414e4987ba3acc628874519063d7c8a58499093e3c547248ca9084a47543328dbd0afe32fa733c67d1bd62cd481a8e669ea317b42b18f50988b3ad43a182591d1602344da8b61262e28f485d90171f5e0f74563852d1daa3dcc84d85ed0bde31146d58db32542120c96e81b1037206dc5288b351fe626244b991d512fa32847bc8cf71bd640d497a525b8e86096495187491d1602348c2948b07ba1cf41a6806d22364974983934b1fe636cc7b192192136358c92d927f2562511a83bc52d1f361cda874c52d21d236d439b50e98e864c5c51e84bd127e22ec6108ddf202e327c5638ce30a5a38643a28b0721d2468459a90770e922d8485b948b069209c49698a8924624a344528f671d1e4b5c5f7946b290e26d409a89731c460cdc67a8eb514a229149cf898928ea3af482c830905fe2964a3f8d1f24724b8c91e91ad213e2a4c9cb8aad1f8a484c7e39197228e434c58590ff1fbe24ac68550778e86096425e8ce30a5a386438e86e70c32485c71a87070e7a3c8483b806d223650dc6d58dfd1ee637d493f51c980c6030c0544c9f993e14b46da87369b5731146d54c9f9c3212f43a3874521d22cd43a191a11b5a2c1c51e8b1707ba2b1c49f90bb19c614b439b892b193e3ad429f88bb1a5a405c7d79317136a424c6f78d3f0e922d8485b948b069209c49698a89114a48c49069129290e523c09a947f1c4625cc75e8eb314a246bc522898912fa347c6e5909f14b24bd4a3891c8993f1cdc70c87470e8a1d0c8d08ce308363c8298bccdb1f053c8639e825900da41cc66d808d21263c843a450e98e86468467190e919d1427e81e8bc4a07725cc81d92329dcf1d248758ee6a917522c6a24c7b8e860da47555367a6ce1d0a63fc5a71dcd38364c589930e7a4ea46a39403272725cc8485233a402500c91253df8e822a2c9ef4c698d421a5c34553218a5a25cca17897d1a3e4db49905471947a22ec495873725c64d845328a6722be3e540f58593254d2f4651e88bb1a5a2f149b48a4522be350c9b650198e82061c19d8d1117b64064100820717a202a2627cc51189e51c27a8c747207e13c4277947d0cc63d426d5cc4f1b55522e048948a9ab3313c6ac4d3580c6030412a80a89a231d040c3833b1e5136ae6d58d109ed73144930527587a2335a71dc741030e0cec7ac4e839ebe39346bf910e9bc3336c6f093c8a4134b743538686a3af475c67053a78de64e9c9834c5d8a8214dc9604d21887630e26e9c73b0a0a3dc25efc06126fa2f7ca514bbd977a2eec6a980811ba54f4e80682dd23de3942685cd4124a628f48a8910319f53ee617990a11f721a22732cc311866399271ace3522721b727a0d15124963d0471c4ea397ee3a8a601c9932401431e58b8fb51be22aac6eb8fc1157e3f1c8cb90c6a0ef096483b5301960e1d147ef8fe121fe2b0458593009aab35bc10a513d8e8e09c4700517ba2f64222780c71d0e920d249064cf9948a33e2a38c52d28e13a9e19d9286a0bf4b8c82f8ea6a32b04f409f80a6a8df51bc39d542d8e860da4a164cc58d4a1c2c6624ec79d8e1d1a6abd10b1c02329a995c259265540dea46909124a629448a8915f19f53a8e15e943d088e3c5284bc5ed1e613b6e3a28741067608fc76d4c29a4a6500c99b4e13a17e08fc7094f0d948e39e2809c7430e7e50143a0913903724f5439d86e720253f7e7ef941e9e271d1c78987a71e1937769cb8c712531525669c94951259460e94987429c3f4dac84853799b9637c2901c93d24053c9658b93e11be12f169b4929d18e331c452c513384b644ca5e6cbcd178a3c229cdca890b622a2a679c06d19e53a9e7e38ea720922a7c9cd9146a23f33c486c4e2588ee389488f529b986a30dc6075431816e50c2973ce1b23a534e669c92e72536479ca46501fa69606e486f81b7203e51cc39f944121860d941b0822b1e4a4de439d8e1f0e7e120c39b4e1f9c3e4cc26f8ca890e822c5c6f853798e761d1c9bc8f7f00ce1d048c1947b1bba403413887451d2e1cda6eec74727860d2c6ee8e9f05fe44346148d83212e1cda792c73b288208ac0dc90c30e7e51cc3a3834b21be4d2c0db901f1e4a06c496e87390d5e402c24792e50d1640343a291ef1eea3a8c7bf80671afe40dc6ab903728820c748ca4d579aae360a81bd0df25ba4d2c0d881b9037606dc80f94730e8e1cfca2090c304561ce4805848f0d5e1a2c97287451eea3a8c03391ef201a0d2c79290371d02338c7808cf3015a44f46aa8c031c32342c66780ef007a3d746a98eaf27a6348465c90630666055462e92089aaf1b1c6ab8ce30a7a145c7808cf31ec6053c9e94d579fd21cda8cac1b10e724d2c0dc90df036e407ca39874706961cfca2090c325ba402c24786af25ca1d14115873b0d163dd47518f7f1afe019c8f7900d1ede388c8ca8ce30a7a145c78080ad1ec6355c0a7914b1d06354a8cac739091e))))) (q (q (q (ReplayFast.packedGroup 6 0x5134a414bc197862f0471c4bbb987630f468f4c419882310c68f4bb997722eec71c4dd581c2437a72ccce31b113dae51e8bc49f071d0c7c18734a86750cc3a44f8381023e0a5f1c737088e1bcc8288be29d6724ac69c51fda3fa422276fc3e3079a3b7aa47d45f291e51fa8e4c64520ce0afc74f4c45933e4c0c09c8bbc9df751043a14cc9a8821d0a627d2cd1a8639c4496911d127d446ea2087429897312c624852698eb1cdc295844718c650aaa17c7431c3250bc66d83f71a0950be64f93109c9f14b439b942b088e393a718c34b0a5a519c718900d285e50aaa52c30305e65292a15c7450e6e120c34c8447285631d270fc737125641f470f4e3d8a1a110471e539da056327c296930e9de71d243828ef2a64b1d24373852d264a4e7438e85a50e7a338478b525b83724d9a83bd3392401341612c9072a1d343a439e4ee580c202ca636d29f152550ce38e94329b5736ac3a08747193e14b470c8c6d0e921c7430c86e7215e31fc772873d0b4a338490a8f1698db327c2968c6d1be6120c39b507382be41ca874c15f21d1412e5228aab14b2412a601c98b180531b68158c9f0a5a4c3a7a9c7470ad21a9c7a98c6d1a0937a64958d429cc306c4730517998424cb439b892b1a863832730ce6122f247a40f28de8a2934cb493692ed229136ae3a1823f0e8e14b46d58c9f0a5a41dc6f984830e6d36ae3a48dab25fa509424187369b57327c98850778e864bf464f93109a6b503c96b81b719d14fa69c98eb527514e4e9669392976b0fec1fc8e2aa82b124ca0a4c798e7a31e49588512976f2edc5da90df27d147369719356a6771d2419d933aa413336c79e4d7b85de35eaa0ed41d241247329efc7490e3a38bc30c8ded0b5633846d98c2383724822788ccf121b94ede9db8f10a7e325cc9de532189e63dc298dc25b263533d68a592209adb3a5c9078def0c2643ea852ca451b41357e39e806117aa02c26a3cd4727c13d0e4b9897ca71b4e347a152858e864a147a14f69a5ba4d2c7224d479b422a4a9c9c98b13264e4c6a34f21830e0cec5ed521b8e8209340298e3a978f4894a01920097cb1d142798f631ee24e66711914b1e2940ee4c5903b0e7931762418f3d181e0fe430d92e69b4328f46d04bc5948a427a6c5c98b0e7a28f491e8d8b178a41f49008a449e8745bc7a152e78d4e4b9a7add2cd1eb6350a902ca6514ce446490285930b3631748e04da1a206512483e9090a20728f452c944925c6440c8484d598e8a09dc1798d589d1f167c9444d5983723b6a601d2cd180531466288d58993f327c7478da10e9214b439b86112762120c74b8d15280e0bb49cc4da19b42120c39b4ec781023b1c6654d9b8bda47526d0ce8f0a5a327c3a1926307f60fe471593b106d23a5c39b4de1a41250e2951cec124c53a3e20d87431c32338c64f84bd1d1e1d249518737276214b42418de11e2e1cf26f0c6a706d24ec424190ab262a186c2bc91d2a5471d0c3a48369166a0d941b08b6104b24a8c51e8745158e24fc2968747069209c439b8de1090608fc19d8db7280e4ba46658da121be49ac5f38f149bc32a243a28e010e8e36b458b90bb1176377c80b8faf136a34fc12c8b07276214b439b892b090637bc9b594071e2e37846658da128ea422497692cd235a4db46e58a45213e37c49358dff033608245288a9f14b22aac971904b196e38e2935ce17018e411a747cc9f27621d0c2968e8f193e4ec42968e191e2e120c39b4e8f8e7a3a3c3a390af0e8208fca1284830e6d50963a182592762501c6879249284942be857926a9d1f386464f84bd1d1e327c39b8d9b21253a3e39b87410e8608fc671825925464ec42968483280e332c6878da1287249240dd90df1d1e2f9487b909297cb1d148d2868720ce2f945e3921a9b371b9c1ee93b121ee38d42788f60a033358479e4f1780da378479e4f4f89ee328c7a750e984b21cf496b8ed720e5327e20d8c9f0e82471c5288743147a2b1c25e8ce31c3209649b392a325ba06e40db81bb21be2cd487486a71e2e182496c86990e6d3c5e64f87411c3212f43a193670376338c12c92a321be1cdc3a08745030e0964951823f25fa37bc849874924be0cec8c28bef17d62f9c78b920d2032366a874cce30e8e2c5c747852d0e824bf48748737151626d485d88bb1bbe405c7d78d3f12e64ef497691ad1b96096495187410a5a111c241869921263c843a48b61216e50bc1a48fef160a3d9c7b48d5f1c460ce419a8bef268242946b68cf5148a4c849f88c230612427c3a993df1a6a42d2874c745216e3e6c39b4c9f8836327a857c71d227242baa45c34904e23d9a64fc4bd1c32338c64f83dd0a5a522c87490771a6e36ac6288fe30e6d36ae98b852d1ee636d46d55077a1d21bcc64f86091c32338c98b90770e92522c3a1825925460f7425e852d0e7a4b5c92d911b21be36cc84d8c4f1ac633242138efb1b553f8e3798609088e1a6427685011fc543a639b8a3d097a24fc85d88bb1bbe405c7d78c9f262e41dc3a489b51a7e386467190e9162a522c3a28b070e8609649518e8b011a4614296925b0a6e15046228973277a4bb48d6897d239231445b083dd1bde1c647598e071ed6388c98386ef1cb226249b68dd5148a40f46ee8e65207a2b1c3a1909b273636cc84f81b103723f045288b3519ee296482f4e659992) (q (ReplayFast.packedGroup 6 0x14ac78b83510056487c9148e1720162b1c45d8c2112e634ac49f8ddf277a25f469e8faf188e41345458187047e42246eb8a9f1e8e40f465691cf234a28f490e8fb316be26d497692f120ee24ac9b54f779f161cdc8a68745030e1d0c12c87471b4e01b47bb821706a2311c91490892222120c29588bb1842057c6eb871d153e1cd44538f99214e2ef46f38081275a439c7598e171c82343c05c945f20164f4c3a380ed0e8a0d24191836506c240c46728d84a7a724fc4b98b5f279a25f49de933927522b1c4da8bc725e22a2c0f9948327a64c8c78d85af2296449aa41c7450e8e421ca418f1c9f93526c96e8d0f280e4d9a805c117210e50fc8068ed71a1e402a7c5c71d0e821cdc2418f8b276641327c5c7371f161cd439b84830a561c743a087431f92369c0af806d294602e412c8ffd0e8e3ddc9eb914d0e8a4d741a893ad01ee3e64745932b201a40c48438309216630b48d48ea3229643547b884f31b114cae4538fa50e6a22ec6ef945f0e824cac3a18737090614ac38e8fc904b23ff46d3874706a24eb49258bbf22722d7c563914d0dce2a2454f8e35201624fc9e692cd1d5225cc99c93e9196e262c75790911ec2382c2d68ab525e14136665904d2272169c8e784830a561c7479e83fb282d41363a384830a5641343138625279d41363a18da701ee1c74633904d21e9473e24190f7239d3e2e38e8483276532de27d8d88a6571cdc241871d2766229c7d288bb0e6a377ca2f8f4d1b4e01b439b914d0e8a1d043a3932327fe36b458384830a562a2458b8a510e3a2cd454f8a3d1f3224ac9218d431d521d0c8d08fc91bce4cac12c8031196e2efc8438117022624fc7c593e9235a372c563904b048e3d1c7f8910b203d412e5af8d291ed6412a7fece27293d3abe3a3815f00da43540a8814f06a23aba6d3c73d1b4e1cdc7fe927b0e6e369c8498cdb23053ff638e90af0e82097c241852b0e8606c480c9407230550fe3a38275287d49ee39b852b1b4e1cf43a086e724f61d0c7fe9092a4f71cd48498cdb234d3ff638e874709063ff401b927b0e8a095c0cd830b21ee336c0d88e35242e49c40ee90011c5a03b48ab533f891e4cfa750c74704e23a826d3c73d0e3a369c39b852b21563d0c62e87349e871d0c353871d0c32474c85787410102343a6d3c71d1b4e1cdc2418f430c4e189460751cf8c4e33c470d90689e871cdc38e914d0e8a1cf43a38da7090639448268741030e375c5458eb5131242ec7d68ffd117630846ef945f28ea28f47d990a1153e26d484992ed0e862b1c66d92fd04b208fc9148f4326da4bc45af91cf243a0d946888217208d413682683dd23a1413638e86e71c6a120c27891eca5e31d1c3a28dad160e2cd48d78f6b1b964bc298ed09124a645c26d3c71d1b4e1cdc24193b2a2e3291c52c91709b4f1d0c7cc88a71f4a22ec6ef945f28ea2a7c4da92ed1b4e1d045458dd7263a453439b531d960e25cc4be936d235e3dac6e58aab1f7e2afc66887470e8a36b4583873501021d0412c871d166a1cdc29584831cb250c49ae8ac7263a465c8a3904d16be52447ba903c9b4f1b9c4538fa50e6a22ec6ef945f28ea26d497687430102096471f8f991e9a1d1c528873d0e3a2cd454f8da7229a1cda6d3c745160e36b439b852b0906396488e8d891c1e50c449f85411bd24db48d7937b158e369c806939114a2229c7d287351176377ca2f947525da3d346f4936d26f63e648d78b070e7a3ad44c48b35153e32dc51e8a451bba2964495947126ae2aac7e18fc71a363f429c8cca71c7238049cb834916be431c9718a59147a291268dc9731a15369e56384830e8e1d146d68b070e6a3d3445d88a7162e29444c4873d0e3a2cd454f8e35242e394437e8da7147a1a6c67b949d148a4e5c52c8fbf25c63f1c9ab90c71f962aac5af8d1b227a4544844892b2721383e2948e0ea43f096490f52fb94a22a7c7db923d1b96291497d90c69997332c38e873709064eca665ce190e3a332c7c886190e6e14ac24194250e6a327c7ff8c4b18c2336c76093251bc21d02a12c4830a561c743a182591bce020439e90af0e82090ca1290da9f231c7439b84831f22327c8b04f918e3a38643a387430e6e120c93d87450a560964665873501023e449e48e5900d250c49ae80810e8a120c29582590e8e1c741238f270a5609647a390df195e43ac6248f9a9e4f1d040c38f47207a437c6538f271ade3a640c89163038e3c7a93dc6990c223942665ce190e3a332c30c87370a56120c3a1825924f61cd47c1930525464f9a93dc2590c32386438e8c9f0a5a49ec839873d222e3b049884ccb8e3a1cdc2418ccb193e4582665c737090614ac3a38e190e3a1cd47c194070e8609649e480691cb2332c8a6874526ba51342958e190e6a379c72c8483280e1d1c38e8259279201a48a6874526ba2c1c66580bb01721b9c83793231c0237fc6a98205033603b48439031048e36145af8ac71e8e437c98480e12142363454487351f3228f45288e19090614aca03873d1cb2332c6a98cb70e8e36b475a88bb1842229c6ef945f28ea26247a6871d166a24ac9218d4313264ea47db923d136a4db45e889731b9629148818df0a89b1d04121944d1aa63d1c81ed2dd0e8a1d1c86f8e9901c2421c6c69483a14242ca6c2c745063a522478a8bf71b0951363a08185188e) (ReplayFast.packedGroup 6 0x43d2707c7371c1e3a543a2852b1b693a5670783dd19961d248158dbb0e6e120c295834d1d2a1a9c3a18f69261e3fac70e94410e853fae6dd8ccb0e920d3439b8e0f20563a543538743246214ac6da8b0709063cf438c871b261e04dc09a8f69158e0f744da8a5116c22cd454f88bb1fd633a46d99367271a308451e88a51762468485f8a8907364e9c58a8ed523d231bc7b08c651c0e13cc68f892b229138763a18db3082e42fc70e51499a72452274acccb0e9236ec1a687470e8648c48d0934b026a4bba707cefb0e693faea208742a8e74b5ca398c42a893262c5288a9f18064244522944914b24d5c5558feaa4cf123c35792e49da701b412c8ed297cb09c470b8be4a747120c34d8719274536ee6dd873d0e6e120c66587490e861a9c9338ccb0e92383c19d873d1b761cdc29590ab09061d0c353823f030e3a54707873d1b761cdc2958ac713123ad48368d3d1f5a26d4855848319961d243a186a714a22d8459a91090e6a229462e93a107ba1c6c38c9169117642dc97e939d04b24d9c58a931126de37a47c092dd036e06ec29b893f160e28f404592d324be46144958ddf17ce48149b58f5b28be349c97a90a1164e4a8496c86471aca32342c34e959d2a486c39a8c5d22d242dc97e825926ce4dbc7c092dd036e06ec04594a725a6461492f8bef241a2fac5f38d0d068a349c02e82f705f2330ca058ffaa4cf1d1430494a71b464b7493390f326ce1cd46f48740a437061c11f833b0e7a120c3538081243648dc8b493c517ba338ca188f8b188642c46ea920aa213061c11f833b0e7a14ac24186a7010248dc8b4836506c24f145ee94a119c650c412c8f8b294e1a1c999920b201a3c748fc914b2212329c7678dd31ee232e41668c19059e40fc8868cbd039e52248d5809709b232ea707c73d1b761a9c66587490e6e14ac3a08e0f215631748b493a1205637a45838a89136a262475a906d1a7a3eb451e8d3f1176120c6ef945f28ea4bb48d68dcb14a248f498885370e321c6c1ee8ac716c22cd454f8973187a48144be936926da2aac5228fc314b23f1c9718a9321fa3fac553948b232e388c8a38f61211e140c58590ff15765274703904f1bee38a26f4c3dd090614aca538d371fc64b741cd938c9c1f2a243a0873d1b761cdc2958ac720da26d42418ccb0e921d0c353898914a22d8459a8a9f0e6a229c123808117e648dc8b493c517ba45ac7078541117624fc51e92e91e9a377c73892dd28be37a4a5393e518d251d44c9936d160e1a6c9768fb7148a3dac71b8dcb15563efc55f8fc7232e451c8478b0b21fe2aec5538a9312e63682847d08f22d2434a87ecb15153e2a4c7f58aa7232e451c87e904921fe2c945938abb0cd60b548954c43848e491261ec52b187a310c8424dbb8e7a41b439b84830a56332c3a48747069229445b08b351b761d1413887432342313c11f8dbf030e0cec6db916917ba498c45d8f2304b23a446ef948f28322b1c0dd9341235e4dec8638a651772071c6be50c78e8e1d146d68b07153e4e5c86392e314b228f45224c4f8e7a313c9d0873709062b1c45d874107ba2a243a38dbb0e8a332c3a48dad160e262475a906d1a7a3eb44da852b16c22cd44b98d2b28ea4bb47d892f322d24f149028ddf12fa264c9b68a3d25f54bce39e906d12e634ac3a18c4f04b21cdc563874107ba332c3a38dbb0e8a36b458389891d6a34f47d689b50a562c5c5288b61166a4bf4745930f010248144528a3d1d664bca627cdbb0e8a1d0c6658b070e6e2cd439a88a7158e2fcc1238a890e921d1c6d68349227a1cf483689b51d6a26245288b611e9a35148b48bdd223a528445d893f21123acc4b993cd28be313c9f893392122480497693789b771cf483689b50e6e332c3a4874706922c5c75a898914a22d8459a8743158e42bc3a08dbb1ada45a46d390b7114a09647488b0512e651bc7598d2b1f5225f491190b5147a4b126ddc73d0e6e1d0c66590af0e822a2c563906d136a120c29587490e8e0d2458b8eb5131229445b08b350e6a229c0408bf31b7645a49e28bdd1d2e4474a508ce31176403449f9431286a487c7e48f4d1d664f3489f9089210e517c6f48b0528ea4db497691af1ed6372c9f08973263936ee39a87370e86332c8578741047e48da98ed31d152542be2958db50d32120c2958749215e45a49318e97241e184c37984471e3142be39a8743048e35126d3c24722d248daa25cce32862329a9bcd253235e3dac8b8937899971c74665944b0e6d332e6658da725c2336c849873699971c7466586190d4e1cdc8e9874325ba42bc39b84830a561c746d38ccb0c321a9c8e985791b761a6c96e8ec50dce38d437f86f91de2186438e86a723a64b7471392449de31cd41ee8ef107ee48546e0853b1c3a17b4a294ef18e3a3c5c0158ef0a15f1d0411f941921253b6e9a58eda9de31c7430c86e71de21d0c857852d02be01b412c8bc318fe33846089019280e51e465380eb1dfe4ac4a1b4bc38e860964036815f0c321c743738e350df23bc41ee90af0a5a3b0489c8f3d1786304479f8ca723ae50dc82c8cb51e663f5463c4bc3978603ac77f92b11ec5491692287429f171d0c0408d0ea7671d0c04092e89997332c38e873709064eca665c7371996336c8494ccb9996369c3a38f8b0e6e45343a2874304b23ddc38e91110906))) (q (ReplayFast.packedGroup 6 0x37ee3a391a728660d247c1d1910e86430c39b914d0906441489d84071f0546463a19191234e0da4a19542fa85e3e0a603d05118c6301c65450b19c5650aa9acc73d01ee4d62685ca51147a342a86aca5112e636828b6ca3d25c645b49b04f8f93162a2c3a08a51147a25cc81d8a45178a351a685d03720fb41f46854fdd8e7a262475a8fdca2bf0fe48ac536194a222ec971936122be3e3a6bbd15f1a61365683185891b2a35daa31c365068e518a753cea70e9131de1cd8c76a0b31b9c82c54318e7a50c403690d4a0d31204834541182be4d7285dd0bb1f5e25cca0851a7a34e42c43a181b9188545de7a688bb1acd45ce8b991771bf5496e92d8742a16342c438e8737234e1d0c858873525d6401466d81b9287231ec3a090f7282d401639b90932161391e72392529ff31d143798ef51ff24012858c73521621d0c8d3874906d20a041a48259280a06e43a0873707ba44ec3a291a1276a5292858c7351b561d1c3a18259234e1d241b4852d21623a2c81594050372023404587411b6638541ee942721364aec6b18fe30e6a1d0c3a491a706d240ac0dc852d280a1d041ee8db321364aec3a387371b761cd42968743234e1d241b4902b280a1d040dc8db321360f7495d938d24a21cdc6f2893f1ac642c46d58747114a26d433c90e126221c6c38c868128ee47a445d8d37190613ec7a74c8399061d0c3a491a705e628f41b482591d1602340458e15280a1d04a1381b90e8e2c1c759817f1ca6333493c81d51b2a0b543358e630b0d3ace3a491a7280a2a247d28d3d1d66517c7d78d3f28ea4bb48d68dcb0e860da412c8e8b011a022c70a8741284e294491e8989251a3ad40dc90f5162a2d845638a9f276a3b344b992051ee230f417e830512fa4da424c8e0724724db4555892b12a23efc880923f1cee2afc7e3917120e2465c7e58fe49b7734dc3a24fe38e7a44d49838ca324c2179c91d8c850cf21a042c34d3787ba14b469b8fe2a1631d0c8d3874906d21cd439b902b1bdd4c0e9128e711b8a383c98150d5a56243528d3d1a70e6a42c439b8dbb19961d243a193890e7a46c42a183f720414e2624191dd0a7a45a49c450b1a34e332c3a490b10e8e0d246dd819b061644a439a92db0e7a3b6407b82871e261d0c12b8bd9215a06c491a8c2b183643d49e3803505862fec78481dd183e3fda8d3cdbb0e8602048d352db99961d243a383491b76066c18591290e6e120c2958743006e097c96d8bd9215a41940ee8c1725264f1c3a091fb201a09c43a286f31c9d42c66dd93492161481e83e920723f942c685887370a5636ec66587490e6a1d0c12b93a123620fdc97091690362471c7a487411a120f746b187492362105c98752e1a1621cdc241873519961d246dd874327424a2c8d8d2d723614e866658749069a1cdc241852b1b764e8497091b1006e501c75c81351e2e48c42798e331c961d12836c92b291942c66dd8743216202048d350b18e7a1cdc241852b0e6a42c43a083dd20da111c34c8d3720a23f8a836ca9f136a1cf4836893f114a3acca2f947525da332c3a4873721621d0451e8a890e6a36ec49593a1117652347ad936d178a2aac84191ad1b9631c43a181b107ba095c56384830a562d8459a8745160e3f1ca50871b0e3245a47459389250a4c5c046808b19c60e6c8c28d811cc230f47038abf232e451c8248b1528da2fbc9b154a198ba1cda858c737090614ac6dd92938e864a4ca0391c6a1eb1d0c12283611e9131c654f8fc31f7e2aac6eb8a8917893ed67da8c7126ad3a863a3830b04be49ac7504e0f91a210b44674dbb8e6e120c2958dbb19961d24707874121ea45a485886a72942120c29593aaa9435284353874922d21d04241815f1f16529c99986870e8a403419d818723f23caca039430a9431cd4a508cdb07f60fe46879010a16342c46dd874719961d2487a91691c1e1d0439b84830a563cf466d874328724d2ca148d6d0e89526e3048e96a16336ec665874921ea45a47078737090614ac39a93ab0e8e45a43a0848302be01b47c58f3d19b650c48588e972936403474f874306ca0d8412c947aa1631d0412687470e8a0cec0c38f2104e242c470b9482a1eb332c3a48e0f0e821cdc2418dbb069a43d43538743047e3da46d950f59b76332c70787410e921d1c77d87350e8643d49d08d34a1eb1d0c66590b70e8a03dc3a490f526ce4d2c7184e0f8e6e332c3a48e0f1d2a42bc5ef83f729412f7e39b8ccb0e9245a462e852b1b760d340af806d0e86096460894a119b60fec1fc940117be37ac65392e701d610eca1e50af99961d2470791690e6e120c9458ccb0e9236ec39b8e0f22d23a543a3874301ee0f74241852b21ea057c79e90af278a336c3a2940117be2f92a1ed43d1dfd5286241852b24c5317629590ab18b93a5666587371d2a42bc3a24e958e6a332c3a48dbb1d2a1d0ca398e0f19961d243a183650d4e45a439b84831b760d3404093c517ba52846828ce309f213cc9d68e1900da09649be8c4326fe03ac87393d725ba3eac9a58587017a02e4999827f1e5a3dbc0a58eb7021e044c7d38bfd23463c2a74ac73519961d2470791690e6e120c6dd874701ee1d0c74a8ccb0e92383c1b083651b760d343a380f704e240c439b84830a5642bc04093c517ba4c84671914b26ba01b412c937d1e2a309c9aa4e95a516) (q (ReplayFast.packedGroup 6 0x48f45f991ad06d22cd48b4897d1cbe2d8435384830a563d347588ac7160e30f49e28c5d22d613cc27b88a72486389c49f8f71255643345e393e52666452c24d900d148a349c4a88ddd14b22a249b09395253a2a4c7e08aad1f8e4c048a88d1f24094ba651e892b0e8651045f191a718861cdc861824701024644974874504e24d2452888bb184234b4a2f8973277a1d0c4da92ed247a2fcc8d68369166a45a44be8e5f16c21a9c241852b1e9a3ac45638b07187a4f1462e916b2642229c9218e27127e452c8668bc727ca4ccc9108a4509362a246ee8a59213e25447e09361272a3f1c5498aad260245445dd8d1f87b6347aa20d4410e8533162fd871b0a8a3312621d0c30e6e1d0c3a3834b23221d141388483010209646f394011886421c71f901f2696044c6ab53cf892a4f3a861c73d0e86091c39b90c32102351462ed16906d23172840d1910e8a1d1c6d6827117c64d2439e8737218642045b083dd117630844958d2d28be51d4241852b131229445f98a3d0e8602045638b0712e630f44be8fdd235a48f45dd939721c645a41b492631be64b0c59a89b5080a338c49f936d26d629148818fb51be20cec0c3935d2311438e3a182471a892eee3a28bbb1882438c9ba91c1057a4e62840d1a7256e14ac38e90812316473c64f8c4aa18722ec610892b1a5a517ca3a87370a561cf475a8989269229445f98743147a3d348d38be31d622b1c8c88b07114e350c7ee91ad247a430c72f8b61289645a41b489b522d64db449f8a451bba2964a388fb51f823f1c88489731a15442659a8ac70e8646443a28a95155a4c048848a88a8971d0c1238d44a18728f49a48a51117624ac6968f4d114e350c39b84830a561cf44c48be32186512c4da916b26da24fc5228a5928e22c5c8c887450e8e36b45838ac717e628f445d8c211a5a517ca3a8f4d1a863f748d6934914a248f43a189b526da29146ee91a71d623ed47e08fc71f961cf4295916b127e37cc6718369166a0d941b082711d6a26244b98c3d1a162a545568f25157e2d848cb86e7063e451c75f8b1d1a3e2cb473a8dd91b524b2c68c908b161643fc55d8f97129e2efc7638111210d512e3a182471a89430e3a182472186351289ed29721b14ede3a3830b276d421e3a38743048e020412c8d451c7e0d2484393c5227a512a5f1cbe324364eac39b521b8e86486c9ee91910e8a1d04121833b17c635640c38e3b1afe1cdc04094730d4e120c2958eed09e63d7c8a58d0f2415486e9ee91910e8a1d0c3a080810e6e120c1218e3b1afe2f8c3a392e923221d143a1874704e20204295833b1dda13cc7af914b28223c529eed3dd23221d143a187410e6e356490d53dda3221d143a3827126921d0c3a089731ab22cd45f1833b0e6e24ac2418a8b17e628f445d8c211a5651d4696897d1fba46b46e5852b23221d143a38dad162e1cf475a898914a21d0c0408f4d0e82061c5638b07136a447479e8eed26da24fc6718f6b148a4dac6d08a93155a4f747e2919719a2451c7e58b1d165a39d46ec8da9259634648458b0b21fe507c68588a7080a4d748c44be38e86430c3a082431a89526e354848f0d1d4eae29584832755389e96e8e272765332630486950d3e4b628a6cdcb1f8147ce3a3828723e54ba6814934b25d141ae9b5906b291946469a491910e6e45348068e970e86430c664514d8e6e464434c852b09061d0c8a6949b0c121a9c86194a717c64b74a074be397c61d028a6d14d1bf61cdc8c8920f1d2e469c9598483220a14ac7368c5318be44c26fdd1a70e8646446fd914d218650bc73587370d32120c77c8447271e30c430a922f18d612c4783846519aa1cdc34c852b088e120c82891051b6a344a9c7d1a70e8646443a38dfb229a50cc861942f1cd61c6c38c834b01ee4e3c33b867b20c61cdc34c84831df2326c3799105005214ac223905128663dc460390b9048e155c2c98c8b1dd240249a58f02a71f1bcc3a3873709061a64223852b234e50cc9c78c0718ea386c2ab91c90d1939ae38d87190e6e120c34c852b088e414473584470cee19ec8318fa11ee139ae735922f09ea3dc2735c7370a561a64223848320a24e3c7b88e6b1c36140c8028e5526a145368d3919128661d1c6fd8b170e6e453424191050e861d045458f831d4e3a5c907861323b2469c8c89433136a1cdc74b8613241e262c4b9914d16c21a642418ef9220a111c295892b166a4cc493193151be622ec9218c5f114e12d45638f4d1a5a359c8bc903b1dd64f0449f8c29235e3dac317862b148e372c5828b271c1250828ecc52b23b13a9e8d387370d32120c77c852b088e4144861942f1d4e3d9463a8c631c9a19dc33d8c73204e418a7c1c7470e6e46448a68dfb234e50cc1a58483220a14ac7c18e97241e184c8ec92631be6317c2798cd6a3b30d2c89d8c5f1e7937ee39b852b2322120c39e8dfb241e3a5c30991d9294a1bcc8c887371d2e184c907852b0d32111c2418c531e3244c28ecd1d920295296545892b1a7622ec696945f28ea469c8c89433294a26d497687370a5637ec39e8f231e9a483c2418e970c264c544538d4326da46bc6e58f6b158e44149318c5f1d6a262458b914d16c2294434c8447166a2a2c3a0905112e63c6487791770c5e433c9298b0522e25082a52c7430e82090c91b5005a6ea3dc42b08fa10b11) (ReplayFast.packedGroup 6 0x35e63a48d791dcd46365e08c41254d4c0e4528735260641da7e6d3691f993a1e3a08e87231940be8d383f90b56456c817806f278546369608f30a8cf35849134fef9fde519a776c48f0a5a489c776938107f218548c684bb1a493ed6304949a9a93375c9af4e5189061a6c38c8e509cd335dc971549f960e1d045458dd71526527a66fc30919bd387e49588a50e6a387c73450f18e3a124c79e5415892a50525f8c52f09063cf271bc5450a7238da605c73d069a1d0c67191eb00da3aac6058bf11dad35068b88a9299f728f467d4e699cd23502844c3ad20d13e0612c8f80a92b3e94a4a4d8da02e4392777c7490e1236747774ddda6f637727e6cfc125c63f1c7e58a931f3e4d7c7e64bf797ee3632765c7411ca249f47654fcd9b52465c7e64cc7998e36a28bec94f12a245f4844812d21e1413e2e9904e9c73422471c907726d229146a48faf8e8e1d146d68b07162e3ebc54f8eb1293f3f049af949e9ad724ac69c4d67966a39d28bdd09122f6359a7d1cfa31ad541ee83d90549a5f13fc6975181a3023ed26eed1811bb92f8651e90a4a1e3089411387529d971a648508ecaa17342e42c890f0a037150480d549f9f8e465c6f6cb070e8a1d1c58b8dad1bd94fee6718eec9d3b0bcc74e53ab9bae3f049af8cd127554bfe93592fea3233b4c6d44d6b9da633727d7cfc3154e3f1c7d78d6a9a5b24ac6964d6b9f96465c6b54fcda4ae3f326f6d1471ad53f3e7e791471b5a2c52621cb0b188538be51e91aca7573f2c8cb8f9f24ae36a47e6cb2d1cea331a8a3d1471f99310e8a38b1e9f5f2ab45604fc395563f0a69ecd3d1f5d3e7e5af8f9e998f2d7c6634c3996c23e7a7d1cb611f453b4e5b08cc6a82b1f34a0a4bb197623b4a790cf210e812ede5db87429eb734b47ad4e3d9c7a1cea98dd31b0e85522ea458748a92f0a3ca4b4e8d8dca3a3261acc35187141a61fd9068987b30f439d4f159e2a1d1267fccff0e7d43366a190cc99b315ec66c4d439a72350a5f1cbe318861d2438e93ab0e6d2f8e62187490e3a1d0c8d3808117c6397c30c8e2f1bda1d042d5824319c2464412d93fb293e1a9c34351919886469c5f1919111762f847aa898b14a21d2430c871d1bda38bc2d58ce10e86397c3a0824327ee1c143a2927d236a2a2c6108f4d16be2b1c5838737125634b451e932d17e64f7c8618187221e44dca0e8bdb27e625cc96a905312fa3a7478d899317d20ba486f945b1cfa30548a98d2101323904844900f127e229c9d48b151a523e4c8d68f6b22e251725f1cbe317c2310c3a18ec90e8e46443a2826f01021d2438e91a7233639eca0891409d931d0c3a08be3010206e4a1c4be397c61cdc3a3874301022f8462187490e3a46443a291a71d921d048cd85a11aea4c8c6f3913322fe3e3a6f3c6e70e8e03dc0af874301021d146f3935d27fe173c2e694311c32361c7b0906707aa390a7c7c7470e921c748d3919b264639ec9db4ec997c23b243a188bb125634b45f189b518861d2439b852b1b12424c59a898b17c21d1c8c887451b5a2c5c0408f4d0e3a2d7c5638b07234e28f47c7919b0b4235d4633932321ee229c9218d4313262f1c52290d5127e479c29c84bd28021abc45d8c21125634b44da926d265a4bb451e91ad14a248f46ee87010df639ec59a873713161d1c07b8dad02be1d0c5638d5f1fea32b40298f7f1b42386c9c2924112e63ed4792869b209e424454a8cf70b2a454462292529feb1d1c0af874301023fd46f3935d022e50fa7c7c8bb184224ac69689b524da4cb49768a3d235a061c39b9093166a120c38e8a8b1b963e3c921936b25364bac87b893f223e49f48d28e1101324b7a6afc747010200c40128d5f1956385c08a8f0e9b43262c4b98da09feb061c7fa50d5917630844958d2d24da4cb49768a3d235a294491e87372486262c7a688a71a86264c5e38a451bba1d1c6d6815f0e86020456390d51f6a3c9454a806d04b24ffc2e385d12862528c8ce9007017a3cea5f1cbe1188646443a291a720b61d045f187470e86020489992a522fe096c01b9195276e09d49f64be3a34e310c82d8a8b17e628f44da87430e921d048c8874517c622ec610892b1a5a517c75492ed235a372c38e8737223a24fc8358be10a56362427982430e8e03dc6d68b1702be3d345af8ac7160e3a0c21d90dd114e48cc59a826f06061d0c04087410486492412990f90e8a061c1798d011d060d8c1778d7b22964fd4864912101462ffc8b18f4aa1bb1d24849871d25d643dc86e523392e622ec6108d2d28be3aa49768a3d14a22a2c3a090cd24663dac52293e114b22a4c8b68bbf26c12f866218be10e9252a439b4be18e7a3d543a18081234e310c39e905b0e822f848d38c430e7a416c8c8874512e61d0c3a0824327062cd43a38dad162e1d245af8b0715162fcc51e88bb184234aca3a89b525da46b46e58a510e82262439e871d158e1cdc4958be3223a4db449f8f6b148a41ac6a34f559886469c3a1905b0e82090c8c887490c321c746f68e2f0b5633843a287411eaa1d0c9ef8187234a2f6ca0e90531e3a3c6c174914b23ea516a5f1c8bb125634b44b9897c98871cdc621911b090645a494550c38d4e4694999857b1bd5310e3a18c432186469c8c88be3147a1cdc495944125d251cc9a48a5111763084696945f12e64ef43a189b525da)))) (q (q (ReplayFast.packedGroup 6 0x1b9c8ef929b23ee1a3c7448e5120ba44bc34b8d8f2366425a7dec3dd0a5a4acc7de50a594a2262c54487411f5e25cc85251b39ab646cc2e085c523b545be39a852d0e820f747b18eeb22de4a028dec7430e6a3e8c3a3873d06961d040d8825b237a0c2c07b815f23e600dca31928b0e763c2439d928b0e6e46f439e8747061600dc7128fa328c647cc0af935904b606c439a8da50e8a09c474f8f03026a41147f38ed71b9e364c122926a9e071d1c39a8fa30362096c39e91bd01ee1cdc18580371c4a1d04945873b1b4a1d141388e9f0696057c7818e9b1aa232cc3a08e8507ba1cdc297916121423dbc9578cdb1b993dbe7b78e3d052a356c5fb516199661d041ee87370a5e33f48b08d5b21364ad479b8cdb1a0e4abc5e782931edd3c267848f7d0e8a09c4818915d1d3e04d415c8ed71b262f5409591b89b4b1d041ee87370a5e1bcc22384e2a5171d0439b91bd0e7a1d1c18580371c4a3e8ca3191f302be4d6412d87350a5e45a41b0873b25161cd43a083dd1f460d848b487370e7a47cc3a3830b036214bc6d292c71cde0c8409a8e6d280e3a7c7f392710e8939be7d187370e6a36943a3873d01ee0c2c0d8834b1cde3bf4037915f1b061cdc34c918f1df238ac25b8da29b071d141388e9f1b064edc14a8293245a08a45e7528b9efa1d141388e9f22ba04d494594071fce49c28aec7471f460c2c39e82711d3e0ae407b834b206245740af80371e12518c0d88f031dfa3a6c6008d4b179a46e48044f7d87ba1cdc2978e6ca4e349ac93851bd8e7a3e8c8de87450e8e3df4a33813521d9519e7d18747237a1d141388f7d28ce1c749b154679efa1cec39c81b128ce1cd28dec7350e6e14bc3a0873b07ba39b27bec7370e7211dc12d81b11f461d1c39e834b0e6a45a41b283611b4a3df47d1836922d21ce439a87370a5e1d0434c91bd1cba356c39d83dd231e3bb42cf8cec9efb1d1439d82711efa4b1c7ff83fb19b64fbc99e8f31268a4bda798c7350e821cec1ee87370a5e46646a687350e821cec1ee8fa30e6e11dc2978f3122c21a6c34b91b31be53ffe7ff8738a58f1cd43a083dd0e6e11dc29785a1258e4a5c3738e3519b64fbc8fb87010df64cf48e2904f22c133b62aa8ceca1db1d0c8d08ce8a8cf096ca334c1d914a52546c692ed147a2f129a2c74704e20d2c9a28c1ca6171d048cc8d4d23893ffe39a92270e754c0e4c5899326061cf27d1cfa30e7541f6528907c9f471cd47d18fff261643b43a493e30e82168494b8c66a1db1d0c3a4873526164a5c9858fff21da1cfc3a487350a5a123ca038d0f21b143b611f8fa30e7e50cc3a281871ffe1d2439a852d2616123ca0390ed19fe1cf49f1874705da0ba416f912d06ce0d8c29c8f3d252e0fe4a04927d1d3a0adc15c873728aa432c710825b24ed33fe3a4930b19fe1cd2985c7370e923ffc9f187350e7e3e8c985873f0e6e1d247ff93e30e6a3bbc87b8dee9ddf3bbc7d1873f1ffe1cdc3a181b114a22b1c1768b35127e2294495948d1f4a35aca2f8d3d0e924f8ca0486e7147a2a2c4b9897d277a3ecc812873d131638344c98e2f1b9626d46c58bc717c22a4c9d5530b8e82168498590f71bdd40967ff8eef05da4b743a493e30e7e1cdc51e88a51f4a1ce449f8d6b28be34f439a87471f461d0c11f90250e8a061ca048d691f723a344b993bd1f6625f4296914b1afe3d7c24181b118d2395c36f91d30d5a4ddc93e86e717b62a2c5288ac7166a24ac6d68b07162e503482d905709fa140445d8fdd22324f649038e2f247a4e5c7e68f8d20fd3bbe39f8fff0e6a14b439b8483280e50e2812c73f28663e8aa2ac7490e3a50cc3a291a50d5e502436f86e1091e3b0c2a2945503b212bc2599025233e4902a2ac74928123b0ca2894551d193ffe7d1873f0e921c7439a87371ffe1cdc39a873f0a5a1d2438e848324123e027ffc7410b424c2c87b8dee9f033e043a1505b847e3e8c39f94330e8a061c24187490e3a1cd4296905b1ffe0fec87b8eef24fa10ec7828f5909ea51a27ffc7490e3a3ffc8ad8c9f09ee473c8cf8cf11c3641a2678c74922b633c4777518da31a4cda8c0ca3d114a29148c08a591cd22f826bbc8a5125634e47d2932d25da28f491e873726d235dc6c550238e6e1d1422387350a660bd4811900318ed3d0652893371e8233ea852ca3d214a2a4a63bcc771b2141f683e8cfaa8c314cca3051618e820f7467e92bd1ab9504ea098f3697ef47145e74ee5914a3e94696932ca6071cdc7689302a31f1cdc299918ea207440c5494bd58e8e03dc01b93b717aa3b927d1c7430e6a3e8c3a4873b0e7e1c745fb874722c233fc3a451618e7a1d24876806d04b214b42478351255e458466d8ce327fa528c60891bf194e37f4a1b502d873240b2707ce0f1b8a41ea5fbc74917ee1c7439f4bf78e761d047d187490e6a1cfc9638cdb0e8650e496e81b922792fd639e80ef17ea2fdc77f546189960e6ca304fa38e7e1ce48d3873a9bbb29446ee518f890e463a68acd150e91406e2fd901aa0832efc8204cb988a61c3c32f86a70c12428a70fce1f197245ea820cead219933aea468f5a983b1d1c12d8135026e3fc47f380330156029c60e813b19d641040628e16a75750cc3a28b070e8e2c5c6d693aa9ceb30e473a8fa3276246425e5c033179550363a4871d281a36e424984951e21) (q (ReplayFast.packedGroup 6 0x4d669ac873b241e39429acd20f18b23e8c3a387390e86503c0dd93590e7e4b9439a946f0e6a1cec8c787370e7e1d0c7d1920f18b2503c0db852d0e8e0d2485b8ce905123c0489d8e2307a242c29acc73d26b24d2c7f752e5a6b61cea5dad3591fdd4d6e39f8c591f461cd439b918f1bde0fe4a02935a9f034d9c7c081bb2696022c7f7520f8e863e8c8b4873518b2483c8ee873d0e8e08fc5da8fa306d2316411f91690e6a483c357873b0e7e123c97292dd2832489a5dac745285245549a59418a41f1d0c9078fa322d21cd462c873f0e6e1d1c5f88743280a08fc5da874519d650a49a5941899d71cdc39d87351e5e22ec49f873f1f4645a462c84830e721d0c296940706c20d94a028bb5125633ac452948d26363e946b5945f0e8a4fc469e89b525da3ec47178a51166a08fc5638eb513124db46ee8d110e6a1cec4da88a51f4a24fc6b5945f1f4645a462c8737280a2ed49f892ed0e7e120c2969407263634f47d88e2f1e5e22ec4958ceb26da3774528937b13122cd45638eb512e634bc452948d14a21cd451e8be123023ebc6858a949a232a2c6888f211ed645f4a4f917124a625cc848520f8e8e1cf47d191690e6a316439f873709061cec296823f241e1d14a14934b28323cf2907c3690e7e120c8b4920f1d2e184c98a4d0b9a162efc81b5319a63235525dac73f17e22ed474b502da05a1cd2956c7410de64ab2728c7350e7e14f4815931099d722946758734a79f1cd48d391dd0e71462e39f92b70a5a462c6188c33279d316639d8c591ca2469c39f4e519f461d1c39a87411ca21cdc95f874504e20d2462c8e010e7614cc8979169114a3e944b98d2b1d6a0f74544874306d20d8412c8cdf17ba468459a873f136a477445d9139090630f49048ac7127e4fec6b593bd12fa3ea497693f914a238bc6e5892b291a48947b58faf152645c4929917b131232745eb8ff125ed4fe69fc8ea12181366e39d83dd0bde366a62cc7351ca23e8c897916923ba1ce2897c73b1ca244bc9a9c7350e7e14b48d3902b26a61ce2897d12f0e6a1d043a38c590e72406c39b92bf0e8a339c711948a99cf1cfc2d1859f19ce1cec29983dd26e646648308d4d1c3643ec9c58c9f1a45406e3a387350e82394439b92bf0e8a25cc62c8739114a3e9449f8d6b12fa34ac9de8eb1225e1cec75a8a891f461d0c495948d0e7e26d4797901b090630f47d492ed117628f48d68dcb244a2f145228e75166a06e477190a917de43b2771c7430e6a1d04728873b0a660f743a381b91dc636cc7118d091ec64714819850309fa174c1cd8c5520f139d658b87470e8a36b45838ac71f823f1c7e5827112e61cec73a8b2d26c643b492b9129026a465c528898922064d7a912c8a50e6a48948209076977f2efc7564c598e7e394439a848f0e7614b4815936e98ab315462c501b8e36406a897c73b1ca244bc39f87350a5a1c748d3902b267e1ce2897c7411ca23e8c39f91398e6a1cec38491390a5a1c7495b912f21ee189497c4e518e7e1cec4528e51234e525449e8d8d21761ce424787350e7a3e8c3a38a890e8225cc4be8e6d22d248ac936904528fe0c944da88bb1f6238bc9818743158e372c7b58369166a334c39b906d214949b63a18fa30e7a39447369169234e1ce43a387410e6a0da4669874504e22b1c7288a9f15121d1c39e87351f4639b48b4922b114a469ca4a8fa5136a49b449e8d8d25da38bc6e5873906d225cc247932912fa22ec9818c1d1f862cd41a591eb0e822c1c7e38ded0e6a14b47d18747218a0c748ef914b1e2a0a9c8914ded8e6e37b485291971c1e39c2669c3dd0a5a334c933857926c939b67d187471cda04d43a1914325a539b63a191a70e723e8c3a3834b23d6065c736828925a539b639a902b0e8e4abc9b14e519ca21cea986d0fb2619394639a874107ba14b47288e6d0e6d39463a38fa31ca24d6439e9029026a46f43a190df158e22947d289731a5626d44c58a890e8a09c439b848320b2472c8b48369166a24ac69c90e524da25f4a3f89931c5e372c94d8a89237a1cf47d189b5114a3e943a387411ca21cd42968743125634e493689731a564394a3f8e2f1b96262c4be899320621bbc378933111760da459a94071be645a43a28271158e29441a591f70a8a28f46bb8cf71f5e2a4c9718a59148a4ee4a008e011c8140c639a852d0e863e8c814933111760da459a873d22d20c6c1b083650e8e394407b834b0e8a09c48188ac7114a3e944b989b50e820f740af91bd14a22a247b18eeb24d2452c78a82bb1c2e0af49a3892b177234b469890cd1eb63b949368e0d178e28f47dd8ddd26f638e294dc93f291a2f1c7b590a4a3973e8c39e90290e8e04d48768744a0b3120c39a874107ba14b419285a10e3a1b9c8f6905923964a6c6d99019193e386c6848263228a42646ca50299ca240a43a34e518e821cf47d187470e6a1cec29683dd1ca24ebc09a87371cda43b43a253af8e721cec72893af27021cd481592aea7031d1492e873ca75f1d04959873b0e721cd49d78e511f461d1c9c0828705124b4a9c0ce5126c61d1a9d7c71d275e4e02728d1bd0e722294a4a893d0e762a244528fa51f461cd43a08743136a49b46c692ed1c5e372c1b48b3522d22b1c357848f07ba1cdc4958ed1291a300c7b58e510e6e4acc8c786991dd9394685285a1252e) (ReplayFast.packedGroup 6 0x336c6f58fed0e8a1cdc24192e7233e308c21d8baf975e333c39e815f04b201b41a6904319e63bfc1908ff11ee248649584fed8e7e1cd41fc8d791fda3ef262bcc5b0e7e4ec439a8def0e6d316e8158c5b0e7e40e439e874318ae4d2c6214c578e7a35e439f920f0e82397c92e4c5198a2315a62dd02b0e7e35e43a290390e6a14b49878c9f0e824acc90785690d4e1cd41ee87430a5a315c62d81b722ca4d0c1318caf25a1316e3a086f322dd315e95d8d091b664b742c38c5718b63dca621c73d0e824b5c6748c4322dd40e681c857b0e6a1ce439f90890e6d40e639f87391af2483c3a090391a9a18746128736a07335e439f920f0e72123c353873d0e821cd41ee87430a5a40e41fc8cdb1bd637243a29495276237cca2c94511d123b0ca4d8ce317f2115c61a8c550e82356c8a587391b921d1466d873507f20fdc9078cc5091e1a9c1ee92a904b250640368e19267a4714a518f5d1e7242f437786f109be325c1388df91bb632042e88d32a92b40ac81c4c558e72483c353874307523d7462a825926793726907873525663f5c87d50398e7240e4943c73f091e1cd42969262a28b186c74450398e7e1ce46bc873d0e821cd41ee852d207235e439f920f0e82397c39a83dd0e8614b496e8db3244e42fc3388ed525764514989928704fe09f46745039a07237243a2873f1af21d049078e5f0e8652543a0808b011a4614983916f036e3032a4ac2591d1537263a08735241e4acc7eb93429fc34d7c7f08dc8a26b3a949b8d37119492ed639e8bb51b5542e685c8f70a073483c2b49038a6871d0437983dd0a5a35346528de31f0a4d0c65451458e82483c39a87451ff21bcc8a24ddb8ad2376c70d4d798e7e469c39c848f241e1cd43a18d790e7e469c39c848f241e1aa439a852d226a52549d8945922ce186c87d8f3ca92b1d0ca4a81b1226a1cfc8d38739091e483c35487351ca24bf46e3873d255e0d349ed808d1fe2391439b4d798e921c7430c8c23255e0fec66d94390e8235e439b5495a26a1cfc8d38739241e1aa439a9495276251648b3861b21f64552a4ad4950e6a1cfc8d38739226a44f43a1848f241e1aa4728873d069a503c9a58e450e6d525639a873f234e1ce489a920f0d5252549d8945922ce186c87d9226a92b1cd43a083dd15121cfc8d38739226a44f452889b50e8622947d2949528be34f490786a9153e14b472892fd0e7a4cb49768fb104b23a2c045808d1d561c6c38c93cf24ba46147f8934b260e31bc7b191111e923bac58a90bf264e3b5495d9265160e47a47038c41213a28f49b453cf8e7e469c90787390d52123c89a8745294e1cda755c73525fa455289ac73f226a1cd42968eab27624f3c39e91131fe6336c8d38739091e37cc0ed8d029fe71cd48d38739091e14b49314eab8e6a4b743a191a70e72123c2968e5125fa3aac39e92af011a4f6c7f98c0b1dc1313639a874107ba483c7eb90fb189a4ab289ad2dd0e861cfc8d38739091e1cd489a823f281e5064a2251358e6a1cfc8d38739091e15e49079135262a18746128736a26b1cd43a083dd15121d0c39f91a70e72096451e8a5125ba26d44528fa5292a517c69e920f153e14b47288db325fa3aac39e932d217e3b74957930f011a44d49768ed525761c6c38c867b0ce2302c7d891e91fe64c1c775911118de498458a8e0718823bd42f3909d247618e45839368a3771d1422d86a90e1e46ec9c390a2a91b24fc452892b291a387a8a3d197228d47364c591cd231a4a7aa01cf41280641f2723d2c91a82299c6208e469e1b3c346eb4f3584fa3cd27fcc7450c123fe27e0cfc124224a628a3d257228e3e7a85ec7411aba356c85e4c4384fa4c1a6e4d1971b92310c7e78c391ace36a26a0ca511a813e7e7cf8fc3198d359e7698fc31ace36b458a9074a89f1d0c0d8944ea53f28f494f4bb1947a2ec26ebcf6b1bae3f1c7e58c3919ba3b4c7e19257232e352451e8c6c9baf375c8a65369a47a4da482a8cd11f9630e466e8ed31f86495c56391969acf2cbc6b34fc3965a359a61ccb3518713e7e59a8f9ea5334a647e14fc1a5323f026a1cd431d514b369668ea8a53f4a7c9ab4bb1a53e2a52942d2850e69408e811873a981714f46054bf197e21cfa878d0f10e7d2ebe5d78bb09f633ec47174fa9a5da3ea47174fa38e86096c8db520fa41e1cec7d187372056424a7d1cfa3241e316439d93d50e761cd47d1920f0e861cfc2968c59047e0d941b091dd064a0c7c191831d22d21d1c39c815f01ee4d6c3a281871dfa4d6c3a2873b0e6a3e8c90793ef0e861cfc2968c59047e47748b48747231638ec6bf873717e2362487b84f3234a33d47af4efd9dfa1cdc24194a92126501c87b91a5249e35f497f8e20a6b73e8c39d916926b54fbe39d920f1f4631649ea873b0e72469c39f53d5a7aa1cd43a1823f04b21cfc957913d25ba4fba8eecfa322d21cd439e91dd0e76483c39e8fa327aa0c8c18e916918b21d1c39a873926b21d0c1b08365047e1cfc8c58f2f0a5a40bc3a281871e421cdc2418bf11cb2501c87b91a51d96493c6be92ff84564bfa817c73b1f4645a439a920f26b21ce439e873f0a5a1d1c192902f0e12184474985a919c24c547c391eca6b31ce439d91a70e7d437e3a190df281d483e62c920f0e8e4d6485b8744a6b31d0c9ac873d241e31647d18f810e8d))) (q (ReplayFast.packedGroup 6 0x388c1ee8ed5251e3bac95d8d990bce48ec6408c8528ad35e639f8d79234e1cea6bcc73b0e72489e39a874327a20da497e9226a7a31cec39a873f27a21d2438e920f1af2505430c87050e86397c3a0823f28661d148f881871e5214b49048c2304063d1a9e8c7431af21cfc907873527a237bc79783fb07f2336c7608deb0d4e1cdc24190ab1c364b9ca1d94a7276247bc3a2940f1d16061c13191bb28461ce46d5921d054a36fa797c7351bde3cbc45d8d79241e1c3c75a874327a226d4563873f114a3e94988853d0a6e150439c8c9f1ad6517c39b8bf1090642ac84993b10e32503c5db8fa319924b740dd91650e8a2c1c83482630bee1a9c2b4833b1d164a840458ed72676497c8c28973131251d45f39487291e3d9ca468fa91a4e3c5492991ef054a1a3451e8b150c363c34a328a8a9993483c9e887351bde3e8c3538d790e7e14f439c8c9f281e45942fb92dd0a8214dc387852d0c12332465c8dc30d1a51f43aa86ed1982365c72685bf19b249d431a9289194937be39f93d10e6a37bc66d83f9241e0fec6f586a71b464ec439b8d0f23a537be6d187370e7e1cd49d88dee9b47368c8e393d09b47368c39e874327a235e439f920f0e6a1a9c2b4940f25ba06ec9a591930e7a1d0c9e8940f269606ec96e920f1af215a43538da30e6a1cfc2968bb50e3a1c1476090f1185e3674a494bb5976a1604131934d25ae437a8c9c7450676464c39b91d30e3a2ed499d858101164cd26d1c7390e6e368c39f93b1241e1cd4a2c861d0c3643ec9dd54598e7e4ec4907873528b230942bc90fb250d368e9e8873f0e721cdc6d187450e7a1d0c39a940f25ba4d2c89e925c9b47483c35487430c12368ca4c924ca7a31cd439f874127a237cc95b8c31186612541fd938b262a327c39b902d20d2342496e8db2a69b1d0c0458e8aa56f35e490787350e7e1d049e892b70e6e42ac9a68deb25ce4ec4815534d8e7e35e49e88df30e6a1d0495b920f1bd64c4429b8541193e4d3439b8bf12156461c9d887191a9a3954684944e9cab35e4907856721561cfc24187350e824adc1ee8ed50d4e386c72a8e871922323c2c6534d8e6a1d049a6920f1af215a439f93d11be64c4464f85410a6e4adc6f5852d24c6124c28c8e1b1d76366a931c73f1af24f446f987350e824d34684920f0ad21a9c9888c9f0a8214dc95b8deb0a5a498c6d992dd0b0e4b6464a8d9aa69b1cd43a083dd0e7e14b495d8ed5241e35e42b486a727a237cc9888c9f0a8214dc95b8deb269a124c28c8d4d1c36490475d8c9125824a0a9a6c7350e820f7439f852d241e35e42b486a727a237cc9888c9f0a8214dc95b8deb1e7a1c649a692dd22ca161c96c85f723a94d3639f8d7927a237cc39a9311241e1d041ee870f256e37ac29b8541193e1a9c2b48ed50a5a4aec79e8719269a498c75282590e853a9639f8d7927a2483c3538ea50e8a1cd43a092b71bd61c3c1ee852d04e23c0471193131ec647043eb84ef2476322485151d5992a47529a6c741269a36f47a98d4d248235743778c989d4b1cd43a092b7241e3a9470d91349be71ce4247853d0e6a14b46f98e50a7a34f4439f8c5b27621cfc39a83fb0a5a125479e4c5b8e7e1d0462d873d1af2483c72f92b90e8606c479a9272a5734f4439a918f0e894f463a18c5b0e7a1cfc39a93d125720fdc66d9445006e3412a22c73f241e187439c8c250e6d4ae639f93d1092632bc95c874318b606c439e8d790e821cd41ee852d288a1cdc5fc87d71b664efc13e930726152fe639f8d790e7a316c95c93d10e6a1d0c24994450a5a1cdc9078bf903621d041ee930d04fa4a146d9930707363f6a986c73f1af21cf462d92b927a21cd43a18493288a483c3a081b11cbe49ca9e8c74318b61cf439f873527a20fdc66d930d006e3412986c73f261a32b4907861b186e4ec439c848f1d114f463a0873f0e86316c9868cad19624f44907873f261a32b430d8c3727621ce42478e88a7a300dc12d81b10e7a1cd496b93d121d23b5c210933d1da932b69d8873521f64eec39b530d9af21d0495c874318b606c439e873f241e397c9868cb124e54c3639f873521f61cfc6bc87411a9a4ae43a18c5b0e6a14b4652930d261e32b45e591850e821cf498387350e820f7462d91c51af12f2e12d808d17954ae639f87410e6a1d1495c874322b21cfc3a0874518b6096c0d88d790e6a353481c942b0e6a1d1439c87410de61d0c62d81b107ba32c42aa8e1325ae4f2aa15d0fb194a1cd46bc87450e821bcc90786090e7e14b47c2942aa0731cfc9d8920f0c121cd4a2c903919b64cf46265039a762489a8acc7350e8a1d0439f92b90e8235e439f87351a9a456439a87450e821bcc62d83dd0e861554709944ea2b343ec65287351af21d143a08d4d0de6316c1ee9159238b513c2e491c498b7316c2bd873f0e6a0fec81c852d0e6e41a464f930e98b740e4907873d1af21cfc3a087430e6a14b462d859f0b4635346708deb18a20fdc66d8ccf0e8a42e49d88c230e6e467c21d8baea17340ac6284ccf8e7e35e43a08c5b1a9a4ae439a4c518e6e1cfc6bc874118b61cd42d1859f19c25114296930f2072327c39e815f07ba483c353856918a23cf438c871b1a9a37ac8cf843b199e172c036834d0b0642e477f4c5b8e7a40e4907873f0e821d0c39a852d18b64ec462b83f707f2) (q (ReplayFast.packedGroup 6 0x32c49da52278e7a489c64f91c7234e50143a093d10e861cdc140873507ba0da429681b920d24c1c8cc8d4d22dd3e167c28ca4a38f483c67e93d10e8606e41b491c70e8a1a9c13b87351b5650143a091a70ad21cdc74794050e6a14b48d3920f27a2471c3a28cfd0d4e36ac2b492270b0237449e882770e821d0c1b493069ba34f44a02874306d206e48d385cb22dd3a3e39e90352156386c2c0906904c6461c6588e8f276a3742913c6810d0a3cf28e3d4050e821bcc39a83dd0a5a1cdc22384e2a80b50149e8530fa60e45ba64fc7350e7e14b464f930e99fb1cfc67e91c7244e4f4439c942727a2435c8e35427a84e1d0267ed3e327a206cc339867d0d021a0c67e8c3b27c61d0c12b91b698771d0c39f825b0e3630ec66d8dcc9877469c61d873f241e30fc3a0873727a2425439c91c70e6a14cc1eb8d71250a06cc3a1825b220e3b7c8c7874504ee3bdc8a590bd1a1236ca77bd1a70e82176439a83d70e6e14cc9078ef719de434492884cd09923294a0991252582341c212941aa31f469c9078735231e4dc267ed3d10d061a0433e86730e6a1cdc29993e3241e33f49e89405238d33f63a083dd0e7e425439c8cfd257a378c6b88ca91ff24a1484690fb26de1cf43a0873727a21cfc84a87390e6a14cc8e38277234e4af467e83dd0366356c8a590bd1a1236ca6adc7410e6e4f4484a87390e6a14cc8d392bd19fa356c1ee81b31dee49449839412a50b4f440d991a70e6a35341cc9284a20f11dc3a087350a66469c9e8920f05ea0bcc88387450732111c7eb8d4d1cfe4ad476f8ca49bc71cdc23b87410e6a14cc8d393d1241e0bd4179910719fa4af43a2839919523f5c3798d4d1bc5471e8d3920f0e6a471c90791a70e92397c39f51c78e82471c8c193e30e7e14b4a0a920897c71d0c123873f17c61ce49c1873d246e4f8c88e8736a7071d0c12393830362491a9c1d3830e7e2f8c39c92590e86091c9a48d731d024f8c91b4e818e7e150c2478e811f120ffc8a253498e86091c9a493e31a894d269a493bb0e6d4d263a1824726924f8c6a253498e8649649a48749248a407c657873f17c61ce42478c230c3643ec453873f17c624f49e692dd27061ce49338b0724b21aa424793a50e862f1c9a48749269622ec6ef92031e9a29445638bf3147a26d439b892b1da244749d18c691a86300c4c592ed1f7633e483f8bc1239a3f047e38db715662ad42f385eb23fd36de49e8ddf1256350c9768a3d19f21cdc528907f239a262c39c8ed1160e1d143a4834d1b6e25cc5448c2928063f82922c743048e49129a4c73f17c61ce42478743048e1c7430c8c23248949663a180810e86496439f8be3136a4e0c9a487490e6e52a445d871d0e7244748e18a3d127a24ac69d8ed1290236349768cf917e646b43a38bc71a2a1d146d68f4d0a5636242a28ce313162c1c58b848f0e86091c5638a510d5e41fc9228259222a4b747618daf274a31a494b91ef0d3638dc4538fe91f2a47345448e47229a451a92cc1b124b14d269a493e322354d269a4873f17c61ce42a1848f265d4d269c1873f17c61ce49a48a51127a22ec6ef9203162e1d1c5638743178e2fcc51e89b50e6e24ac768936b259a4bb48d6923d1b524f8c1b08365223a262c8e1907f1df64b749a5901f24ce1d145838dad24de50a44b98a8921223dac9648fc11f8e3f2c61c8cdd1da63f0c92b919726be3ac4a244efb8e86091c922526f8e7e14ac5f18739069649bc6c44da98e86091c6a253838e86091c9c151ff9c6e47fa66eccdd27c636a25e3c741049a2f1c9f18d44978f1cfc5f18739178e1ac43a08efb091e1d0c9c987491b624fac99992dd254d4cce99993a51db649529f5c73f17c61ce49f58fb49b631d0477d873f17c61ce4126874524ce4b7492253938e861cfc5f18739091e186461193929df71d041269382978f2f1c9f18efa978f1d1c3a08bc70e9236c4a14874326964a9a6d8c73f17c61ce46d88741049a1d1493392dd276536c65e38749280a1d025e3c7430e8e1d04126873f17c61ce45e38db11882123c357939325ba3b0c34593a524ce189431391ef1f12020439b8fe980da09641a88fe9223a338c5fa93fd26314e4e1269244a54f1d0412693b2988309340dc9244978f1cfc3a0824d17c61ce43a2848f0c223b0c92251479f8e4d7c8a351c393161cf449e87371256470c9b58bc6978322ec7a68f94a387480c49e87390e6e24ac768936b23853eee7dd91ad1782310495393929de71d248d3920f0c323bca95ac74107ba336c87d92b52559469e39b873b0e7e469c39c8d790e921cd4299920f0c32478438e83fb282e3b743a05403947a500a614c98b0e7a30a47a08bb0a5934b248b98d409dbb4f4439a873f0a5a1d0c76e81b919b650e26bcd3d10e860da40dc8d79051e0a449774d798e7635e4809873f234e1ce439a852d0e864f4486b942d03720da412b8d61289e3424643929526de1cf404693db1a9d321e39a87410e760f7436286cf190e1cfa809d0130e7e469c39d4ddf9bbe405a809cd790e6e404c39a873b0a661ce43a193d106d21a0c33e873f25fa4d4c9b782dd05e61cf43a28f652045404e80993d0a6a735e439d87350a5a1d0c9e8836925fa483c39c86b103724d4c340867d0e7a0d345d9949724b609646d98ce926fa47ac6518bd30e8242fc8888c05261e) (ReplayFast.packedGroup 3 0x39d8be328721d0477991a719b64f443a181b918f550e68d393d10e8606e466d9438a34f1cfc8d3920f26de1d2472f936727c61cd4296936f241e469ca0a8f3ca6cf1d043a193d103724d9a9b7c73727a24dbc39e92b304ee469ca028741244e1ce439a914f241e35c46a6874306d206e498752b3a41e489c39c8d710e6a453c24794050e82469c3a28699256651847c28ff8a6df489c39c87350a5a123c9b75227a7a21cd42969227241e33f435393d10e86471c39b94050e820da40dc91a70ad21cd481a90ab1c36463c3a290a9193e16048348263230e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004009000000400000000000000000000008420000410100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004009000000400000000000000000000008420000410100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004009000000400000000000000000000008420000410100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 58, 77, 82, 87, 178, 204, 207, 218, 235] 0x80004009000000400000000000000000000008420000410100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
