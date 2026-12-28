import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfe1e43b867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x120810)) (leaf 0x3a05c0a914c29044028))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x5a09406805)) (.fork (leaf 0x16a25449885) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf35df258)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14a25446885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18220420831) (leaf 0xdd5b3364)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb0559232)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10760740c)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1fa2043e85d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd4da2246)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xfbdf03de)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13a24446885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xe7dc838e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xbbd702de)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xd219424829) (leaf 0x11161b268)) (leaf 0x400708dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 0 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x125643484))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x122814)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22644b895) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1922a444885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe1dbc24e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb6d662ca)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x10be10266)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1021fc3c861) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd95ab248)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d232454889)) (.fork (leaf 0x1422744a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1025fd260)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x73)) (.fork (leaf 0x12223c46889) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d5254)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11e88c)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 1 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x121812)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x12223c0880f)) (.fork (leaf 0x13a25442815) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf55e33c4)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x110a1f)) (.fork (leaf 0x12e23c44887) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdfdb824c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x11a884)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x109e0c264)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc768d1)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x124898)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1021fc3c877)) (.fork (leaf 0x1b62744d81b) (leaf 0x15787e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfe5f525e)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5b036)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe57523a)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11462126a)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 19 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1e23b45686d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1b22e44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3ec778df)) (.fork (leaf 0x110189) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe55c3250)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb956b2d4)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x10de14426)) (leaf 0x1c237c6c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x14624c42883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdb5af35c)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1722dc5a8b3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x10915d) (leaf 0x105603404)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf0dda256)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xc4581300)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11b62f26e)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f63b4758e3)) (.fork (leaf 0xf21dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xca58d240)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf45e13c0)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3105209411821441004) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb255d2b8)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x108e0a264)) (leaf 0x10e1d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe3c4778af)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd5da4246)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762744d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfcdf23e2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x42004)) (.fork (leaf 0x19a27446885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xbd5732e4)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11361f26a)) (leaf 0x400708de1b836068060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645488))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1922a44c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe3dc024e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xb7d68236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10ce12422)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021f430841) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12581a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1822e450899)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1a626c4a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12b8a6)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc357f2fc)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13783e)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021e43b859) (leaf 0x13a844))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xcdd94242)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3205c0a813)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12d8aa)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15226444887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xe0dba24c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xb4d622c2)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10ae0e264)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd85a9248)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x15a29446885)) (.fork (leaf 0x1422744d88d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1005f925e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xc3)) (.fork (leaf 0x10f18d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xecdd2254)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc057923a)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11562326a)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 1 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(forced h 32 1 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x123896)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x19231c24847)) (.fork (leaf 0x1b22e44c819) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf216424819) (leaf 0xfadee3da)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1962ac4788b) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x11c888)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10f617268)) (leaf 0x1c2364688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x11a22442883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xdc5b1360)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1e23a4688c9)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x106605408)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10a20c02803)) (.fork (leaf 0x13a2644a893) (leaf 0x14b866))) (.fork (.fork (leaf 0xa213424811) (leaf 0xf1ddc256)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc6d8630a)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1388c0)) (leaf 0x1d239c648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 21 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1e23a454869)) (.fork (leaf 0xfe1e43b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10a133) (leaf 0xc958b240)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf3de03be)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x18a2944a885) (leaf 0x13f84e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12689c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xb155b2b4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1328b4)) (leaf 0x1c23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd55a3246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c237c3085f)) (.fork (leaf 0x1762744d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xfc5f13e0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x19a2744888d) (leaf 0x1458da))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1298a2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xbc5712e0)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13583a)) (leaf 0x400708de1b836050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [47, 48, 111, 112] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd0599244)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14226410819)) (.fork (leaf 0x13225c44819) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf85e925a)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15226448889) (leaf 0x142854))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe2dbe24e)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11b886)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10c611420)) (leaf 0x1c237c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021fc30841) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd9dac248)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1422744c895)) (.fork (leaf 0x13a2544681d) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1035ff260)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x7c078)) (.fork (leaf 0x340580a012223044010) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xc257d23c)) (leaf 0x1d22e4548a7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x11862926c)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 5 2 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1d638c658ab)) (.fork (leaf 0xf21dc3a869) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xccd92242)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf5de43c6)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1161fb)) (.fork (leaf 0x18e25c47887) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe05b924c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xb4561234)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd7da8248)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19231444885)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xff5f725e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x60040)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14785e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12a8a4)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbf57723a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x114e2226a)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1fa2043e87b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1021fc2083f)) (.fork (leaf 0x1722844c819) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc216424819) (leaf 0xfa5ed25c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15623c4688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe5dc4386)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xba56d2d8)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x10e615428)) (leaf 0x1c237c68861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x14621441803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdbdb035e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc5f8b7)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x105e04406)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1201c02803)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf15db256)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc5d84306)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11c63126e)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 6 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1da3ac718ab)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xcb58f240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2744a885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf4de23c2)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x10d1fb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xb355f2bc)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x10960b264)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd65a5246)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf21d434865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12f8ae)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x5602c)) (.fork (leaf 0x19a2b446885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11d80a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x113e2026a)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3c47686d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x620b414825)) (.fork (leaf 0x1b22644a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf95eb25a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x128820)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb85692d0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10d613424)) (leaf 0x1c237c6c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14621c42883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdadae24a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1722d4548a5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x104e02262)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1a62cc4a893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf05d9256)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc3d802fe)) (leaf 0x1d22e4548a5)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x11a62d26e)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 12 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 18 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021e43a859) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xced96242)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x420740c815)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf75e725a)) (leaf 0x1a232463849)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15224444885) (leaf 0x13be704de))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12781e)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xb5d642c6)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x133836)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3e879) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x16a2944a885)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1015fb260)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x6604c)) (.fork (leaf 0x11718d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc157b2f4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13683c)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 1 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd45a1246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc21742884d)) (.fork (leaf 0x13e2744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfb5ef3dc)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe75c738c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xbb56f238)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x110619268)) (leaf 0x1c236450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x12a23442883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdcdb2362)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x119802)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x106e0640a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x9211404805)) (.fork (leaf 0x13a25449885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf25dd3b8)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1660dc19813) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x11e635270)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 89] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1e23a464869)) (.fork (leaf 0xfe1e43b857) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x108133) (leaf 0x120890)) (leaf 0x3a0580a914c29044028))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x9a11406805)) (.fork (leaf 0x13a2644a885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf3de0258)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3ec7587b)) (.fork (leaf 0x18a29446885) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18220420821) (leaf 0x12681c)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x132834)) (leaf 0x1c236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1e23bc738af)) (.fork (leaf 0xfa1d43685d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd4da2342)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b634c2d853)) (.fork (leaf 0x13a26c4988b) (leaf 0x15587a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xfc5f125c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a2744888d) (leaf 0x14585a))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x129822)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xbc571238)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x111e1c268)) (leaf 0x400708de1b834050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 125 [127, 117, 61] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 27 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3c4768e5)) (.fork (leaf 0xfe1f43d85b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x122894)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13225c0c817)) (.fork (leaf 0x1422644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf7de83ce)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15222442809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe25bd24e)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11b806)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xea19431825) (leaf 0x10c611266)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021fc3c841) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xd95ab354)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x102dfe260)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xf3)) (.fork (leaf 0x1a22444788d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc1d7c23c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x117e2826c)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021e43b875) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x121892)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf5de4258)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141fb)) (.fork (leaf 0x14e25c47887) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdfdb836e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb3d60234)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23bc748d1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd75a7248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x15229444885)) (.fork (leaf 0x17626c4581b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfedf625e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5d03a)) (.fork (leaf 0x15a2744680d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12a824)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbed7623a)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114621440)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xd2d9e244)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x14226444819) (leaf 0x153876))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x13623c4688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe5dc4250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb9d6c2d6)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10e615266)) (leaf 0x1c237c688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x12621441803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1822fc5c8b7)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x10c15d) (leaf 0x105e04262)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a626c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf0dda3b2)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc4d82302)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x11be3026e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 18 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 30 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf21dc33837) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xcad8e240)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x11e22c0780b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf4de2258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3105209411021441004) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xdedb636a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xb2d5e2ba)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a412)) (leaf 0x1151d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3c47786f)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd5da4346)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d638c35863)) (.fork (leaf 0x1b62744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12f82e)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x4e01c)) (.fork (leaf 0x13a2344280d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xbdd742e6)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11361f43c)) (leaf 0x400708de1b8360680a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 3 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd1d9c244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c628c31823)) (.fork (leaf 0x1b22844c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf8dea3d2)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce12423807) (leaf 0xe45c124e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb8569236)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10d613266)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021e430841) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12589a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c236450899)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1318b2)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1a625449883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xefdd8256)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc3d8023c)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1378be)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 26 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 18 2 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 5 5 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xce595242)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a624c29813)) (.fork (leaf 0x16e25c49817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf6de625a)) (leaf 0x1d2344648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1922a444887) (leaf 0x13be70280))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe0dba372)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xb55632c4)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x10ae0e41a)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd85a9350)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x19a31446885)) (.fork (leaf 0x1422744d81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1308b0)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x64048)) (.fork (leaf 0x11318d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xecdd23a2)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc0d7a2f2)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x115623444)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 11 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(filled h 35 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd3da0246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x19a32c2684b)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xfb5ef25c)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x13a23445885) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xe75c7250)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbad6e238)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x10fe18268)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x12a22442883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xdcdb224a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e23b4688cd)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x106e06262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3205404805)) (.fork (leaf 0x16a2644a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc758730c)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x11de34270)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x10b133) (leaf 0xc9d8c240)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb21240c809)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf45e1258)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3105209411822042804) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xde5b524c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb1d5c2b6)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x108609264)) (leaf 0x3b03e06c8d61a83204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd55a3344)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca38c32863)) (.fork (leaf 0x13a26c4981b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfcdf225c)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15a27446885) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe8dca252)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xbcd722e2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1358ba)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 25 2 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd0d9a244)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22644b819) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1922a448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae12423807) (leaf 0xe35bf24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xb7567236)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10ce12266)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1021f43c841) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd9dac356)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1722d44c895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x7f07e)) (.fork (leaf 0x1a625c4a893) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b826)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc2d7e23c)) (leaf 0x1722a453829)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x118e2a26c)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 11 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 92, 20] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fa3c4768eb)) (.fork (leaf 0xf21dc3a859) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xcd593242)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12d82a)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1181fb)) (.fork (leaf 0x15222443885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca12422805) (leaf 0xe05b9370)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb45612c0)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10a60d418)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd7da834e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x13a25446885)) (.fork (leaf 0x1422744d895) (leaf 0x158900))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xffdf825e)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x43)) (.fork (leaf 0x10e18d) (leaf 0x1478de))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xec5d1254)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbfd7823a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x114e22442)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 1 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 11 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(forced h 32 0 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x123816)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xa213424845)) (.fork (leaf 0x1b226444819) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xfadee25c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x19626c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x11c808)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x134838)) (leaf 0x1c237c50861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x14624c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xdc5b124a)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c2364688c9)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2a04c02803)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf15db3b4)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc6585308)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x138840)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xcbd90240)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf55e3258)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10ea1b)) (.fork (leaf 0x11e22443883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x11a804)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x10960b414)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23bc768e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1021f43c875)) (.fork (leaf 0x1762744d81b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfddf425e)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x5a034)) (.fork (leaf 0x15a2344280d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xeadce252)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11d88a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x113e2043e)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd259d244)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15229c14827)) (.fork (leaf 0x13225444819) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf95eb3d4)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x143856))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1288a0)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb8d6a2d2)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10de14266)) (leaf 0x1c237c6c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14622c42883) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1722dc548a7)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x105603262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1a626c4b893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf05d93b0)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc458123c)) (leaf 0x1722a452829)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11ae2e26e)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 20 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 5 6 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d434859) (leaf 0x125643274))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xcf597242)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1322540c815)) (.fork (leaf 0x1422644b895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf75e73cc)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15226444885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12789e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb65652c8)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1338b6)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1021fc3e841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd8daa352)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1722a44c889)) (.fork (leaf 0x1422744a88d) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x101dfc260)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x78070)) (.fork (leaf 0x11e22c4380f) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11e80c)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x116e2626c)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 1 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1fa2043e875) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd45a1340)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xfbdf025c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xe7dc8250)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xbbd70238)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x110e1a268)) (leaf 0x1c234450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x18a25442883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18210418821) (leaf 0xdd5b324a)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x119882)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x107607262)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11221404805)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12c828)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xc8589310)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x10a175) (leaf 0x11e635468)) (leaf 0x1d2394648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 31 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c54c8a9b15062a147848a2b149635cc53d8f0f94d2249c5354d739ae62982784ca85150628844908a229e173c1c7858a309e0f3c1c77e8a1a9e0f3c1c6bc8a0a9e0f3c0c78389fa9e1b3bfc7864f039dfe3c0c4f44eff9dfe3b4c4ea4eff9dfe3c1477d89bf138226dc4dc89a9132a263c47f89909e1b3c347818f071e163bf46bc8a811ae6298453f8a6b14d227a44fd8a0b143628c45258a2b145a28845118a19141227e44f389df13c204342ae88ca9ae73c2c77f8ed31e063c1c6bc8efd1c4e35cc7808a2f137e29244ea8a6313d229144fd8a2b1416286a785cf0b1dfa2872785cf0b1af22832785cf071e1627f2783cf031e0e27b2781cf031da6275a781ceff1e06271277fcf051dfe26aa782c9a31da22692780cf0114a13c367868efd1af23c2c7838ed31e0629945338a511c4e29246b98a2f143a28344fe89ed13ae270c780c9b7121226e26b9ca511442247c5114e2794a228dc4918a389e1b3c347838f0b1dfa35e47698eff149a293c51b8a391c4e275c4f689fd141a28745178a311442286c50589fb13d227546b989ab137e03444db4d73934635cc4d24e279e063bfc4e189c5137226ac71389a49e1b3c3477e8d791e163c1c7698f031dfe3bec5198a351442287450689fd13d627b44ef89d7138627144db89ad0036263c4ca4f079da63c1c4ec4ed3939a3b4c4e74f0d9dfa3c3450f4efd94223b745094f0d9af23c345074d7994023b545014f0d9e163c344ff4f0b9e163c1c4f789f113be27644e68d79139d3c367868f0b13e53c367868efd13b93c367868f0113953c367868f0513693c367868f0913413c366b38d6513193c2e77e8f0713b53bf67808efd13913c067828f0113653c167848f05133d3c266b28d6313153c1e77e8f03138d3bf67808efd13613c067828f0113393c166b18d6113113c0e77e8eff135d3bf67808efd13353c066b08d5f130d3bfe77e8efb13313bf66af8d5d13093bee6ae8d5b13053bde77b8d2a9df334a477bc8e11a4d3bb67768c169deb3bb460a4ef39dda304a778ceed18213bbe6078eed91ae3032775c0091296002a774c0091292002a773c009128e002a772c0051286001a771c0051282001a770c005127e001a76fc0091256002a76ec0051236001a76dc001122e000a76cc001122a000a76bc0011226000a76ac0011222000a769c0011216000a768c001120a000a767c8e311b223ca766c8e111ae23c2765c8d911c623ba764c8d711c223b2763c81500153b16409800a9d8720440054ec1901e002a75fc80d00153af6405800a9d7720240054eb9900e002a75bc7f100153ad63f7800a9d671fb40054eb18fd6002a757c7e900153ab63f3800a9d571f940054ea98fc6002a753c7e100153a963ee800a9d471f6c0054ea18fb2002a74fc00b0fae002274ec00b0faa002274dc00b0fa6002274cc00b0fa2002274bc00b0f9e002274ac00b0f9a0022749c793000d3a463c880069d1f1e3c0034e8d8f1a001a745c775000d3a263b980069d0f1dc40034e858ede001a741c76d000d3a063b580069cff1da40034e7d8eca001a73dc763000d39e63b080069cef1d7c0034e75800e1d740024e73800e1d6c0024e71800e1d640024e6f800e1d5c0024e6d800e1d540024e6b800e1d4c0024e698e76000a733c7390005399639b80029cc71cd40014e618c6e000a72fc59b001539762cc800a9cb7165c0054e598b2a002a72bc593001539562c8800a9ca7163c0054e518b1a002a727c58b001539362bb80029c9715d40014e4989ea001a723c4f3000d391627880069c8713bc0034e4189da001a71fc4eb000d38f627480069c77139c0034e3989c6000a71bc4e1000538d600184df000138ce25c80029c6312dc0014e2f896a000a716c4b3000538ae24a80029c53124c0014e278922000a712c48f0005388e1e880089c430f3c0044e1f879a002270ec3cb0011386e1e480089c330f1c0044e17878a002270ac3b50011384e1d980089c230ec40044e0f875e0022706c3ad0011382e1d580089c130ea40044e07874e0022702c3a50011380e1d180089c030e840044dff873e00226fec39d001137ee1cd80089bf30e640044df780120e5c0054df580120e540054df380120e4c0054df180120e440054def86a200126f6c34f000937ae1a680049bd30d2c0024de7869200126f2c3470009378e1a280049bc30d0c0024ddf868200126eec31f0009376e18e80049bb30c6c0024dd7863200126eac3170009374e18a80049ba30c4c0024dcf862200126e6c30f0009372e18680049b930c2c0024dc7800a0c240034dc5800a0c1c0034dc3800a0c140034dc1800a0c0c0034dbf800a0c040034dbd85de00026ddc2ed000136e617580009b6f076c0004db583b200026d9c149001136c60a380089b5f05140044dad828600226d5c141001136a609f80089b4f04f40044da5827600226d1c1250001368609180009b3f04840004d9d823e00026cdc08d0009366604580049b2f02240024d95810e00126c9c0850009364604180049b1f02040024d8d80fe00126c5c07d0009362603c80009b0f01dc0004d85800201d40014d8380be00026c0c05d000135fe02d80009afb01640004d7b80ae00026bcc055000135de02980009aeb00dc0004d73806a00026b8c033000135be01880009adb00bc0004d6b805a) (ReplayFast.packedGroup 6 0xb92859c8e704be10147d350b18efa1de476550af919615b44ab856aa15b23340e681d51b56386476650ab8e961f02854c1131195429e04f808f1d9142962d386430ce5428e468863b0dc21a3a850cfe301c9427e12f825104c2239c46988771189427647388770da6231284dc82b11bd426619c833f11b61d2c391509785f6216284ac2bd11b5424e2b688caa123119c142508f84ae0a3a846c83f10763b3a845c3f107e6199a844c22911a1421e29f854911d5421612b828aa107232c81c8ecb0a8a15b27ebc5c71fad4206726879d11d541fe25e84c311d541f646684d120f720e431450798de6235283bc5850b020a2283acf1b014619c2839c45f20e3095c144506f908a20f4767506982a241a2836c26704ae40ec835c63b11a541a60a981571192419e2868666a0cb233441786289fb323447ec868ea0c714342d88670a0c30cf446d505f844e234282ec0251191414e8298cb2a0a3414467e505ba0a632d282cd053196d415e8288cfea0ab232c2a6856aa0a732bc7718cb0a0a333e47748cfaa09f095c12f8f56a09b234412f8226a09740e4765863f0ce13fde3098ff6a083234412f9040a093097c468825f04ae099c469863b0d19405680a8cc6a08f40546645045a02a332a821c6d10da61b5446888e720831014113503f8da61bea81ec8df0e8a20a442b503b8d96234a81cc4ff0a263b2a81bc22f11a140d646686290c663afc7fb503387e2233a818c7510e9640be16188daa05b153c08288d2a05723542bd86f2a053233431486331d7e20dc76750278582236a812c32f06523b22811c32d064a3b22810c6db0df5407e31688cc9eaf234c468864f1ead40762eb817f11a1406e2bd86f2a03306b41ec81cea02f233c0f48f52a02b330c7728cc4a027127c808c5a30c0d403e2c486a50de540361fd900b90ce233a804c8df0fee215a7d6c61f1f59401e12f828ea00b235409b82849c37114470d8454a007237c2d985a12003216442b8ead1d723b3a7ffc8c90146057c0104ffd9072227a7fdc7a11d953fe646188e69fef18347674ff58c76234c12b8f469fe7233c31d866e9fe33c6c284850502263fbe03388c89fdb18ec3374feb91ce22fc74688c49fd3383c7664fe789921cc27f2c361113d3f8e02184a311913f8642c88de9d133a247efce3b1d953f767448eca9fb71e5c7654fb79e363edc10a86669fb33e947ebc5d51d9d3f5643a88c29fa709441358f4e9fa31e5c3e24fcf91be200c3a588569f9b12a42fe4fcb8b7616947674fc9807e3f1e05180e49f8b0fc41fd88a49f8716b42cf8ece9f8323340b381cc9f7f109c44388e69f7b23340e98fbb834a3ee60d68ecc9f6f055c2de88cc9f6b239c43988c51d7222927d9c8d310fa15543654fb180e223727d7c45711cd3eb631081a91f573b3c7d4cee91d993e9e22a88e69f4b23442e3863d0d1d3e8e3a5875111b60c9c1528f969f430f8c41888cc9f3f233c2d88f9d8a12199a7cdc8d502621bca7ccc6f311a93e5e16288da9f2b35646b44f219e42323a7c9cf2119193e467908c8a9f1f3c846444f1f9e3e2d627c6cf1f16ad3e2e78f8b549f133c7c5a94f879e3e2d427c2cf1f169d3c367868ae49e133c245674f839e122b327c0cf0915953dfe7848ac89efb3c245634ed79dae2aa27bdced7154d3de676b8aa49eef3b5c5514f759dae2a82785cf0b152d3dce7858a949e0f3c1c53c4f719e0e29da781cf0314853dbe7818a409e3b3c745134f6d9e3a289277ecefd142d3dae77e8a149af335e45034f699af2281277fceff13ed3c5e78b89e49ecf3c5c4f14ed39da6274a7b2ced313a13c1678289a89ec73c144d34efb9df6265a7b0cefb13293d7e6ad89809ebb238c4454f5b91b21c427acc8e107f93d5e47082009eab235c00b4f538436233a7a8c8c9004223d40114f4f8df623527a6c02b11913d2e31d8f451e9310144684f4791a610940d281ff04953d1631d86471e8708b44684f41919e3cfe2d486669e77233c12f825711a2234c31d866c9cc3398446f885f1046205c79d4f3d84a208b279dc5c50b9e3b3a79cc82d10bd3cde14488d49e6b030404e832b01d53cce3018f318b96176c7674f2f91b60a4c17b82bc9e5b236c3a3875111ba0a4c15e4f2b91be1d1c41788569e5321dc4504f27905620b446681511e4b078c0e64f23817a00f40784f21990a3b6c6434f1f96963b645a64d7396d207d45b54f0b9e0e29f47858d729e33030c06288d11d9214747708eca9e0f3c0c7838f189e173c1c7858a4a9e073c747818a289e0f3c0c7838a2c9e3b28845118f1b8142232c28880a711913c665238a5d14be389c5204f039e063bf450c4f039e0635e45044f039dfe3c0c4fc4eff9e2e3bfc4f34f1793be2784788cf111196132c26988c900de2332788c06b00e6232426788cc9e1b3c247868ad09e132b0c76f8ac49e1b3c347858f07157e2ab478a8f0914c229245258a371456033c5104f099dae3c3477f8f031af23c1c77e8abf1e2a2b045548f13152a29ec78489e713f23c445048a1914593c565578aad124a2942789caaf155a2a0c4948a849e233bfc7818d791dfa2abc5568a7b14fa29a45358a5d148e3c244f389f9141228645148a211446041c2ab88ca9e1329ac5348aaf155a277c4f081090ab2232a786ced71e1a2aaa76bca9d1dae2a7a786cf0d1e0e)) (q (ReplayFast.packedGroup 6 0x2374171890305d144f6466890103a144ee36986db11a607a44685139a0ee15b289bc37506f23b22833c5b120cd44d609b9133a22a408c898d1270182039a897c7a30f8544b607980fb1d9144ae417874710b544a60ba816d1d99449e86f80e51232439a892c8e50d2643344689123880a1082890c1e903f619c288fc26b0daa234a88ec79b0f85446e133826f11aa446636e88d0a22f01c40895115816e024407751139056227a888c0b501d1443e081902d1d9144363e18e7f0f81442e0a88f52a2131b4c37c51078492234a882c8cb022a247408b5103919212344aa8488a1db43b443888d0a203232c0348114a1ff23440fd822ca1fb206c76750fb8e8e1d4487cc2df11b943de70a8ecca177217c4bc885aa19b0cdc4724fb5919e1a7c79f50d9919e09dc14081e30d3e19b43338e530b6a16c42d485b3119243647da90cd2176239c846887910be21644bd88dd00da0f9487581cf1c4243dc46e88171d9e3ba4766829d05be10f445150f79b5606947a288d2a17742ec31d88d32186109445150bba176228c43f843311a542ee7da90baa1eb060c76650ef8ae2232a85dc4231baa234486ac8e5018202dc1f78ec89f433e841f090c110ad41ae83588d09f6b3ed4468863b11a6430c86a88e710e2423485d50d58c76234c861869f11ca232420184010862109421788a5219e20b44148ecf1fae23743fb85ff00da073c86a8ecd207a43bc46d84ad0042432604890e7814a3b22877c8c9008e008401383f511ee3b22861c8790866239a7dac8e51192103487684050816239c8468fb510b2217c861897b03fa237403683e5039e388443c897b11ba0f94473908d11ca231436d874b11b643bc4514fb591ce42343fb88011d9e236c77588831f6a231446986db03f6433c87390c911ba0f8487750c990321d1c42d50ef919201b414981cf21de0fb476650e788560fbc76450d9919e1a7c33385b10b6619b4729827721b2439c47290c9081a43b4202840b11ce423486187f71d9e3bac7da88d303f6092c0d28ecd07da436e43990cf902e2292861d08d1192216442f897b11ba01b41f290e521863b22864c8cf03c61a7c33688d10c76234c13b8641049607040df863f2192436487386670b6223242d98e5304fe433c473908d11a221c436d8feb118a1bfc20b887321b543ce76684091d91436e4688ecf1fae1fdc2ff868910b2217c291897b21be439478c50cf8c76234c13b8641049606b40d2869f0806100476690cf0db61bfc1fa8ec901f6160446550cf84ee18ec32088d3049606940d684011d9a07040df88c90502433a81ec297053a236c46e88012079433e20183f51c023b246f48ded1bca114c83790cf105243a617088dca19f433c872885a9f733ee412550e7a1b2233c34f86670b6616c42da866d1ca609dc87387f710023b3c46d88e521d223440fe90ed080a102c473908d1f6a234c12581bf21b53ed647386d31102231286dc8e71dd623240d28ecd052e436c1f682490da63ed2874c8cf0d3e199c2d888c90b6a19b413b90c90c7619046c68d9711a6092c0df90f1a1b623f47a650e7a1b2233c0f1869f0cce16c42d985b50cda394c13b90e7211a239c87888d1219218ec32088d301e6092c46581bf21d217fc33e85810dfd43c620288e4a1cf233c34f86670b6223242da866d10b2217c4bd88dd00da439c46881fd11ca101446890ed12f62374464806d0e96236c14990db213a431a877c8c91b5636c481b8d8b004543b620788e4a1b723246c68d970045436646781e30d3e199c2d888c90b6616a42da866d1ca609dc1408d83219a436442c885f12f6237403683e52186436c87388d1016e37526e6c11b1195436e4bd88dd00da0f9487290db1d91439646e90eb0e96236c14982df1bc20b9286dc97b11ba01b41f281cf11ce25ec46e90eb07ca01b434f874b11b60a4c16f82e51c46436c87288e4a1b70db446585810dfe1b6c86d80c111a1439646d90e5102e3b3c4518ee910ee234c0d290d71d99430e4bd88dd21d623246e590c2a1b30a040f190cd04ee079c0ef827f21b1433640090d311b60ce447250d9919e1a7c33686671ca616d42d485b30b62232486c8d8310b2217c4bd88dd00da0f94875874b11b60a4c16f82e51bc243347648dcd00820082866c8cf0d3e199c2d888c90cda439c6ea90cd1b26008a873c8cf0d3e199c2d985b12192439c87485fea1d71d3417d88daa1d323246c68d9700863d32873c8171fad375646890dd0c8e07ec46950d99b061a7c86c8dd521c62164872874b11b5439619388e4a1c7200446d832711c937566c190d31baa21626c1d08d20de3eba6ead0df0e8e1d443a5858911ba236c37f806d0526436c7d38faf1b7a0e146ea906f2062217c01c83e511d2073c6c182e4a1c31d2446e50df81ce23ec07550dd8456234286dc6db0da6234446981fb045543666ec8dd308aa116c84690d310be205c4168ecf11ca20a446e806d039e387c77490d51d9a435e4a68420a1ab36ac0d28f4b11a5434e40290d188422392867c74710b543364688d8f1b1608aa865c5a90c51432646786930cda18ec32090c78492234a862c82911bd3c9646681531e49430e46e829b05bd4196788806920ca2372860c74711b942fe0af8163119242f624f85fca1771b6c46250b991ba0bdc85bc29305bd42d646e82e1127a) (ReplayFast.packedGroup 6 0x4b860e988cca5bf0a1c46a52dd83aa233296dc1cd11994b6614688d4a5af0a2c46a52d5850a2352969c28911a94b4631988cca59f15ac46552cd8ace232a965c56f11954b2624688c8a58f045c46552c58cd2233a961c667119d4b0608c88caa57f0b8c46e52bd85ce237295dc11511954ae601488c8a56f008446452b590ba237a959ced509c94ac639188daa55f1c9446d52ad8e42236a8f8cec323e14aae46592a98b0215b27d6c1b31f594a9e0f7864f11a14a964698e571cb21b32951c6072026128c07252a182be073294fc8cd23fe07340d681a51bf63b3294ec0b9012603aa94dc73111b94a6605192978082039294ac74b10c13efe8618fbf11a54a4e46f91d910b2209c84652918ffe1fe4767528f9fc6128488a88c8a51b02dc0608ec8a3b3237c42b91d910b54a2e7708766a513094412f928791a621dc4735285a32207a4334513f9bbe379c89f5283908e2124475528191be1d2c4008856a3e33ac48f850ed8d2a3f5c3025237a46e43b293fc8cf0a0a1a8c7a0527d8c763752782cf05137949ee5ad8b5ca4f32d6c5af527796b62d8293acbb7177549ce5db8bbca4e32edc5dc526f97ba2f7a936cbdd17c146de8db8beca4d746dc5f751b5a36a32a2934cccd199d46ce8d98cf4a36346c468251afa35e34328d4d1a91a5d463e8c78d36a35746ac6a3526796b62d8a932cb5b16c9498e5db8bbea4c32edc5e0525f976e2f0a92ecbdd17c5496e5ee8be4a4b32f745f35257a36e2fc292ad1b717e5494e8da8caaa4a346d4656524f999a3342926cccd19a5492e8d98cf6a49346c46835247a35e343a922cb5b16cd490e8db8bf4a48346ac6a44f099e122b8291fd1a91a6148f68c78d38a4773c245714f0d9e1a2bf27e6c6a31f9948e630b860f1d9d37466ee8dd101d548de20388e4a46b01040289011119148ce1f383e91d9948c6788807100ce237446487010e613ec6466882d10523ec40e7522f919a20b44148fb1039948b6237846d11d548ae466807107c20732914c8d30182088c913d12d0491489646f81e324262332911cf1b0a1a039401f88c8a44304dc09c897723ca42c290fc5b10b52232446680671f8148762d888c89cff239c73f8e811185486e2e185a71d9d486640288dea42f128425688c9242b026c0724e4f8bfe393c2fe52139056215a908c8df051e4364144520f90ae237a720c8cf0cde3904333520da4123c9a905c4a5093223aa904cf1100e2159a903ceb11d9d4816857856b11923c448e652039e22131c8e688c8a40302a47644f3d9e7a23428ffc1d1119947f67248ecaa3f71f0c8fcc5670ad63a3c81c51f784a20a2a8fac829115147ce09480eb1b460a3a8f8ce571d9d47be41488dca3db3f5c34551eb8b6216a42da88c9119a019c0e751e99fae181a8f3c8630ccd47963cb87c2a3c7233c33890630b523f0446451e1919e42348e291df8c7a19c28eecec31d9d476e31e866aa3b31ff484651d791ce10944694f3f9e7e233a8eac8cd0b56131c77d51d3813a039285ec69d217947463a388dd00d247328e7cd931d9147363a390fb052623728e5c5450a9a3b2a8e4c14f039e36c401351c791ba01b485c51c58b66168484651c382be23228e0c15f119d46fe24588c8a37b098437388d0a37723447678fd70ca21a3a8dcc2c71ee70b344744f0b9192008447b80269ec33f3c46d4efb8c52233278ac8cd0c1a18c276bc5810b0a0a12769c74711bd3c5e07f8ec89e273f5c3474f019e022962786cf0d1e133c247898f031e3a3bf46bc8eff1e2e3b4c78289bd136e3b5c55d8aad1ede034c51b4f139e263c1c76b8abb1e2a2962789ced7157a3dec55d8f1315213c067808e271ede296a780cf011e0a26f47698f171dfe35e477e8f1d1c4e28f2782cf051df63d7c4bf897d1ec2263c47c89909daf3b5c7858f7114d629a47b98a83124e2a128dbd1b711a646e446a8beb04b22fa28dbd1b711ce2fac3718be8a3732fac88f8be8a36f2fac88d8be8a36b32947708ca6a36733c47738cf2a363340c46f88051a0146be6848eeb1a1546ae6a18d45235646b643f88d2a35735148618d42a35323948068d2ca31f34cc69a918f21db43b4473518fa31e23928d3c365114146960a68ecca34705e40b988e8a34330643818c1aa33f02ec05e88e8a33b16a42fe519b82be073a8ccc091014a44da8cbc68d11a14656322903aa327432c46651918c8207ec468518f9a66101c69a518d8ce2233a8c5cd531aa941a60a89069119d462647283370841461e12588d2a2df02748b7518591aa11ac142518382de05ac4745181855623a28bfc17102f63b32870c2ff21c145f61ee8ecca2f72b4c0b18ad4a2f311ac472517795ce175c57451758ba623aa89ec8cd227a074a8b9c8df100a45928b8c33522df0134072516d890e23228b5c2bf11fa3e5a8b4ced31e2d459e64b8c231f2230e463c8c4f18c9459642f88dea2a3232c0339150a2c72314473516198321c3460d515f985e30c415182af11d142ee85d88dea2bb07a47a9515b9ba643728acc8d303e603cc126515791a644b476481f30489455646590a9022e02bc89651538a2e14647655151815642a28a7c8c711cd453631081af11a5452e47388c112ea231a8a4c85b11bd451e39988dca28b095c12c91199182239a88fd11f2231450e1fd83f1114545063a587c0a27f))) (q (q (ReplayFast.packedGroup 6 0x3bc27b4cf691ddd46be8298eeea4e72e249395271971249c293dd27b16dd492693d8b74a0af2c0c58e526996062c8a822cad915d93df656c8af29eeb3dd47be4f699ed2411e823904524d2415c8d8d1b124923dfe7bf91aea3f744348fd4f7f9efe491c780923ea3ef47dc46a4f059e0a3bfa7b7cf051edd3c0e7828f02a3533c148d453639e0a4d8a7b4cf051ed1411e7829046a08b3c1482252699e0a49a282bcf0520ad46c678291b0a4933c1492451af9e0a46ba7bfcf051efd491e7829246a47f3c1491f51699e0a45a28c7cf05231d3c067828f00a6cb3c149b253798dda225a9bbc6ed0e254dd63d5878aa6e7213426d5371912213629b7c27106e54db61c58370a6d70e2c066536987d600629b3c88f11193c1e44786ea9e073c0c78351a99e0646a29b1cf0314e54d9678193649edf3dbc9b15169a2d229ba8c7d18f14dd3bfe77f8a6ea6cb45a453a53639dfe29d2780ceff1e0149069208d4ea4a749046a64ef79a3e3bda925d24b1a2d3db67b68d16a4a349449294f1d9e3a494a9b0d25119b94d7e78e8cdc9e4331bc7904f8598de3e129aecc6d1f094d6e6218c56a6b3310462b535798863162776ceed185949667768c2aa4cb4994615525fa4be496282dd05b24b1495e92f9256a6ab416c92b535397022e629a8cb7f17314d3e5c08b9a9ebf2dfc5cd4f1f965a3c7a7b2cb2f1e3d493e597924e9e1b3c3458a4f7b9e1a2c4a783cf071ef53dc67b88f7aa3533c1c8d45169a2d2295277fceff14a9463e77f918e9ecf35446aa4f63931e3d8a6bcc9911ec548f64c7923c9ed7264491e51b3a3663452929d25319bd3bf69298cdaa36b46d466c4eff9dfe28f2781ceff1e0545a677f9168a483350492051ab9a7e46aa77bcd251ded3be66918ef8a49733ac9254f6d99d2492a928cc9d24a13c7664d92509e43320c7904f8599023c827c9cc7f1f2549e663e8f929f2331ec7c8527798f23e427c7cc771f1d499e63a8f8e9ddb302c776526598123bb277acc071de949166028ef49de7300c77951b798023bca778cbff1de149ae5fe8ef09ddf2fec777525997b6496292bcbd924b1496e5eb925aa4ab2f5492d525d97a64972921cbd124b949b65e7926ca4df2f349364f699ed249ba829cbc924dd3da67b48bcaa4bf2ed492f505b9766497a930cbb124c141665d79260a4c72eb493150159756498a939cba924e549d65d39272a08f411c93a5271974649d27b4cf6924e1411e5d28f699ed22e1a822cb8b1ed33da45b652699ed22dc278fcb471e3d493e5a48f1e9f1b2d147c6524d96863e327c5cb411f15414659f8f8a9f132cf47c44f8796763e2282bd0571f0d49ee59b8f869ed33da493d505796723da67b48b1aa3632c7c7b4cf69160149265828f699ed22baa8d7caef1ed33da456b4f7f9ed22b6a7c1cab91f053e0655b8f80a48f491c7bf4f7d95663dfa7b4cf691ef9491e7b48ab49ef72a4c7bd51a995223dea7bcca8f1ef13dde5468f78a47f48fc7bb4f7595123dda7b4cf691ee948fe5458f699ed229b2780cf6914e13c0e7818f009edf3dbc7804f699ed2294a8c7ca571ed33da451d51699ed228fa782cf0522d13e566ab8f949ec725f47b1523d92fe3d8a77bcef724793be677c918e9def3bdc91f4ef99df246a2925d24b248d46ce8d991aea497492c92451b3a36646c2925d24b20ad46ce8d99050a49733bc92551b399da46ca928d2512499494e929924ea36b46d49345251a4a24112929d253208d46d68da9014a4a349446605253a4a632fa8dad1b5197949469289058a4a7494c82d51b5a36a414a928cca324a1494e6509252a36b327c8da5259a4b2490a92dd25b24a9497692e9256a4db49b4935526fa4de46da938cba124e13c7e78f92449f1b3e349324f8b9f16499a7c4cf8924ed3e1e7c39278a4f749ec59a8f849efb2ac47be4f75950e3dd277fceff1e393da67b48f6c9dff3bfc77e4f699ed23daa77fceff1af13da67b489f51ece26ec7b24f639ec63d7c4c951ada18646b29a6c78311b54d2e25484ad26933c6c07251fba3f6232a914c21f2451412e82588cea46b013491a534790ae237a909d21311bd40f681e88dea003400446f50038be2400a950d2a111994a3e254928ea4471414911522f905648ba90bc4a9242d42fe0a890bea0cb019c832510ba216233a833d067119d44ae89588dea0c7418c4675091a1222352842d08511a9403e80788d4a033406446653459e2213527f6cfed119d3cb63a58f2ca1af435c47253438df62352839d07311a9386e70d88e6a6833b941a9533f9db60bc299eceeb07a54cee12688d2a673091c46953378486234a99ac45111cd4cce36788d2a6631be446a4ed99db218e2997c63111994cb631788cca65718ac46653298c5a2332993c6fd11a94c9637b88d4a6471bd446a53218d8a234a98fc6c711a54c7636488d2a6370b9446e5319839e233298bc2bf11b54c5645f88e6a62715b44655311804e2322987c02311914c3634488d0a6171b3446953098cd6233a983c68711a14c1634888d0a6071a3c46853018d16234297fc66f119d4bf633688cea5f715a446552f99dca1e5297bcedf0b394bd676e84f69e3302e478c52f39dd21fca978cee30eed4bbe7718320a5db114c47352eb848a234a974c44f11cd4b9e22c88e6a5cb1c9c46d52e39dce1f7a76aced500f5) (ReplayFast.packedGroup 6 0x2c847c38b73171a49d4937926b184a30fc9ab8f9710aa180a7cbd46d19c202746498f9721621f043e4856329093e5e20e8cb911b6311c7cb93fb05b2307ca5ecc5b271d3e5e46d804b11a63d4c975841b029a06b40d58ecd281e46041798f96a977445c46e54b991be3f8ca4f85fd11b64714a5bc74b1fc152d694088daa96712847f188db29630ce407254af86b20da476454ad90f621cc8c154aba5462322a54d2a5240d529e41488dea94b522c44f54a38b66168476754a1902e208c76785a121d93b5617c8ed4a81f012ca07549f9fc6010490e85fca93b4a34077549b98ba0b4462d5081a51a03aaa27cee51d913a167428e871196152429f92f31d9e168ca278603092e420476c86a925ee11e423d92cca9333f8c799905ea8b749bc7bb92751f022e3456e8b7315e2516aa4bcdcb225952560de8f52a9273eb458c8b211f0e2dcc5c6927524de49ac9f28ef71a324f1ca48cedf2465523e468928d21ba1044764536da6da0dbaa3dc55128f552367988f429c0f42547038ecca917078c466882b11bd522643b88a2a90f0d54764536da6da0ffaa42c8c90f3e5144881847128ea3f6aa41cefd189e325c6329276a88323743a19440a903233403392a0a8ff3cc4775901ca87b50f44db538d9de2314463592791dde3134633938ca8fb16e4464547ba21e151ca3ccee31d9551de2bf88eaa8eb1c149455473809a4094072547180c60194474546f90ee2292a36ccd50f52335aa2ac65128a9385e70b92bca8d73c440e48efaa8d342bc4645465a8ca4b3aa33c8cb1e36028c96684c711915196311931ea8c7443c99c5461a21e431aa2fc81f106a3b3aa2ed1bd11cd510e9b18f771f022b74a21545b960e2c847c35167a7f62ccc4668063037e457c58b8c3d164a314c8288c6916ee49e45c88c9926c240547b6924319ca46dc8b38efca8b331741678c5aa8af31741648c5aa8ab11c497b54539e2201c497d545189fa143c765544f8b46395c30e861927fa180aa26c3812681512e46e94311b7224dc8745449919e03947a98fe302c6180a7e3d40d0bfe23247f18fc6a88f30ec6278c6b24f232649b08f6d19ca3bf464b927718ca319c62e8c5b18960b3c61a8ec918620ac46174fdd9d1e3f72a22ccd519ae0ddc1bd8ec8a8872bc47be8ae91eea19dc51c8f04a8831c0494d543fa15e4b3c4648f111e4950f67f189b89b73237495f90f9052250c26c0d0e921f236046dc88e8a87350e407c928ca8773b2494681ed21b950e646e80bd017650c447482f3257d50de43b88a2a86b1284301543383de07a481d52b389824acaa18c0bd017646e4946542f893a125c941542d9a3648cc68c542b87b23b32a14d22d25ed509e4668829105a237496d806d2412380628688c89aeb4a24451518391ce4e9612b88d2a8472334a0488d311b60544a118063121e4b840d681a1274a0674a1288e9230635d47009026a84b236c1799317212a0a847008fbca847233496d92dd20320f7c0d581a11d9a236c9d29181262e0b748135421813648749614f73a1be02ec05e88dd00da4f04020829305e644c47b990e8a83f03ac48380eea83b22ac453541b8146057c7a95419a7aa168c9f58f52a82f3924989541584a2234aa09d1cb11a63b2c0f48547218d50462a885471d95503e01e88e8a81b18144a985fea8172324020829300da3ffaa04c8d303e2501e0d29186a80b205c4118fd6a7ef14f49fb4e45a61a391498154039dee494aa00c1bd230d4f9646e8c7327f64f929ffc5410a9623aa9fec49711d54fee60c829518354fe658c81af162d4fde2a188eaa7eb0a4c03692b6a7e7234432893011c76390c98953f191be205c44f53ef919e18f42d092fea7db472c46981f51c92431c2a88ecaa7d7028c46453e99d1e3b2a8bac5cd22e94f9e2e685d3210d4f9660f92791876326462793e3a6c231947b693e1a4ee339464b8efca1ff3d1487f88d2a7bf09ac87f53dd919644b49604ff19fe2141446553db8da644ec469826b1e854f6679e90dd1ae2368447453d78c42187c76753d58b6a058c467516ba2d6236a9e9c7410f814f467ed87c4a79f011479753cd91ce446c99a4d8b9b16377476453cb84fe3e627f7c5050a123fbc46553c996d246445b553c79a3641bc68c53c595d205dc573518185424602870cc9321c232427edc79f1fb543d606480c71d91407680e90f4a787036c7a953c191ba01b485b5399a65e3c549cc53bf94d603f453453bd98620ab461753bb81ae4ee686e8e13206d42de85b88dca76f394c728930aa7434e848b24fdd9c863f729dac8c9237e256c96453b39fae17fa9d8ceb725614ebe46688210c264ca26d6cdad1fd14e0e7889382a75b07ac7a953ab881643429d4c8191d9d41ee266907aa74f377481b53a587820eec76653a39a36212c68c53a192f63f829cfc74511b94e768469148a347423488c5183a306468c766539b9da223a29ccc6131d9d4e5e0f1828ea72b05d476653939f5a4c2a9c8cc5d0e56316a9c7cc3f18764d746298c4f18d2319493c938da4ee326464b93611dfa33947b6538b881a43428ebc6d10db6475a9c4c19f1d994e1e788862526314e1636988d2a707189496d5381808a23229bfc095015a3b229bec33b11c94dee26288ea9dff16dc85e523f9892318a923cc4918bd3bbe60e8c329de3307461b5053a0a6)) (q (ReplayFast.packedGroup 6 0x5284a0685ff0b6a3abc4648fe3256e0a7c9725099a2ae40eaa6fc8e511aa04b446f94e3119e537c19b8339067e236c400874b1fc2237c46a909911ce118c96994dd04ae23444698695280a528475690a2a9bf538c46788e529be026c46485b1013e3c6c46a812d294e237403888df102e20b441192c3258a1a5446894dd25b24b4c0f381df08c653e43fb88011d9e236c321864b11a6431c087912d287210346ea54f991ce233c2d88817104604b4451887711a64644a4c92269e0730c41548c2ea93343b44688251081a0304a4c80e6a9bf235409680eb01ca35ac7f188d5025a529c46e807111be205c4168823119e537c96c92d303ce077c235846311ce522446994e711a202dc05d80c1295e047485480f711d2228ca7b8f031002236c1798db89e073f8c46f88cf29723f844b68f030c0553de3a8874b1b72236a781c851211a22c43e18e590ac24b12a73cfe311be1a54a7394c0a9bf235446f88171046537446894df0d2a50142d08f030bfd53d6321903aa133426445154f38d2a2342a78d4af225a4b1a7cbc63d1d9d428694494ad11a253b47eb88db0c0e0ce485054e3a9c63e5c433889ea9df4f7446954e3a9c6426c46654ed8d2a43b47eb94eb92c2181a8f4c69523d1538e47288d5025a3e5ca71833706720cfc46d94eb25a6118c20c88df11ce208c40b88010e961f247f088bb238a22c487688d11146197c3028f31295207a47a154eb91aa237c411881710021d2c7f094eb2512094413094dd0cbe1994a548604a9d7205c41188d10d2a43b4a508657238a3ab4473911b1fb1537694488a2a9c7239446a812d294e23741f28f97013a0394a7192d925a6079c0ef846311be239c411881729d2537443b9142a9d3237c32d94e78b4252e4781c7f71d9d537604e80e51fc603ac46e807129ca200446d94dd11a607a405b8f03218d53964698fff0c06234479881e908263d0aa71c86711aa04b404e80e51fc6529c46e88df102e208ca6f865b0b621684451940b1d9e4a2446d87f911a25386a0285fea9bf205c6ba94dd91a21a54a604f9791ca0fec7cb54db989e2bc46358b0724f22c8464c8f8726c22dcc7b68b8d19ca49d477e926f192e49ac93b8c1f18ce30d462554578a363c62781c8dd1e6a52bc1fc94389f2f3e5c466909b113d3e5e47288d5025a3e5c969841d11aa04b404e88e51f2e4b4c23188e711be03ac7819457114e4a0443988db298a4a64464545791aa239404e93d51ea636541fb812d25a64b6423188e711be529c84d8ea5102e3ec446e81bf1b5e50dc46994d903ea06b411e88d11d9a0474a028ee9295e3b3c06285a32816236c400874b1fc2228c45588b3260d3c0e46a812d11ca027407580e51ad63f8c65c8aff22f63c247bd8f9725a611ac96c81df03ce34f46a58f9508c63d9c9298d2111be239c9d18ef728da33845c2943d155a2fe4528889f1146529c84d8823105a205c43b88dd18e62ccc68888d3178e5024a6c80711ae64efc9fc88d1173a4d8c78f91771ffe3c0c9a88af910aa1fdc4008f8326aa2c3c6498ecf11b6311c56f8b2925324feca058af5249a4994a6b8b0b16f645a45928b951ef2414482c8f8116ee495456e8b91248a2bc480a8c27160e490c9ad8b21236e3e1c6118b73187e2e3462992751f0a49bca2b926b218e4ce408e8c1f1b2a06b41b4944707ee3b32a2bcda101ee23a48af82f3187232446278c6b24f232649b08f6d19ca3bf464b927728ae3192a6cc8d303d23cd486383f92259535e91e84751ec5535606192f49f2f23941fd8f96a9a744b496054d19ffe2342a67d3d50b5e23327cbcf97113d426645887c89fff180c4b785fca53b234c7a992eb1b4e06ec7d4cfa924713e5e46a8f9711ca529c46e88df10562334038882304ea027409688a325122344a02929d066e0cac19c833f11b620043a590ab1fc21f2445888e72236095c4698fff0c0642649ea8eaf1ea63ec49eb92a72666532c2ad92c09fff234c41588cd00e2208c04e8fe3094203bc4648fff02be506c14e8fb11b2a4a9c7d694af22ae4cca94ec8d1280a237441588cd00e2205c4168823013a03ac0728fe3253a180ca2493d51b2a3ec41fb8daf0462234c43b86e1254e3eb49999157295e37646ee90d125ce52567028e1f1d99455e854892702394a7646e8071013a20043fb90d311b63b3c6e883f907ee4a74469912d023a0d64a57915703e6525294ecedf013a374491b80e511a2237443b86e10c9a239c9838401253a3b34a578ec905964afc15a90e8a997249ca6554cda95e42a2a65d0a91b3252baa64d4af02394b066e6890d25813e5e47283fb1f2d531ea6094c58b4616dca61cecf211a1fdc8b254c18c0e17f43fe8fd69f2f237c7cb882b113d52fe62d93e4a90b44b49754f9791aa239409692d511be118c47393a31a4234f46a58f951ece494c77b846b170a0274a1e8aff155a2fe452888cd166645ec7848f7b1146227c9448ebb10ea21dca538823105a48bc4688b9d11a62f1c46e8c731a2252040a6816102c645dca02825504a635cc9df93f900e2232457c93631e3e47fca598b0f1e064d441188237035a06bc5948f8326aa04746e68ecd249a2b7c20e83591dd22dec57a80eb01ca3b3c5ca8b0b28aa41645928f1924aa414451c924516ee3c147768b911ef240547c0924315ba46dc5788c29160e) (q (ReplayFast.packedGroup 6 0x49bc939927b20ae41147ba8f012a7328dc0618a38a7b3236c79e90dd27b2385406882f3262d549647292d5083a54928cac8d311ce219473f91951fb5520e25d9282aa6f29447b79537146d469646d93fb1ae6311c59991a520a230f45bb8c53172231a480a9279248632648db936118463db461c948319c93e5e5838c1f164249ac7c3926f16e62e3493a5075a8b2543c764803d017e039a76ac04b1da954b662e893b18b5516ea2d926aa8ef1e9c2bc87c2a28b11bc23684711fb645143e18849108e15e4a3b552591ca5494806889ea34b4ef48af81ab2a4e4b741ec83df234954ce74f91d8aa5f3f6c3e1552591aa239496c92d508c6239c8de94e3119611ac46f94a71056208c416881711ba5494a97953304a22344a9691ff25b606940d694cf2a3623240518165119e3b3434a90751dd23e5aa8dd4cf100212847ff552da80a3c6c3a58801102e20b4411882b11ce01b446484a12a5a21dc43a945327c61a542d88600a7c723242508f111e36233c05493e325c206bc1fb8fbd1dd23b3c2d1945522da1c14a8853e3919212847888f1b299e070c104916d25d61c14a3d553391ce234c8069436aa5f235446f95251002529c46e882d10564b5423192d901ca3f8ca97825111a25014a9986950c0216c42da88c900da4b6aa99c8d511be4b6446592d508d6118ca9280eb01ca54bc12888d1280a2e74415882d294e2374a93825327f235ac6d1874b1a222ccc6398817104632e447393a32a1a3e547b38d21155a2fe46a588cf170a45ec6b98d3d24a63bdca99889910ee21d45e393e323fe4b6c95081a5035e06b4a67816111923b34a9a8ee92a363b3a9f1caff150650f48d48f83247645dc57c8b0f165249345bd8b9520b22b7c57a8b0b164a41445bb8b91202a496c9229243236e30a47bd8f1f26a6497c776946d19c2232c032806d2a1e2324a8e8c23187e4d5c9ae953528a654dc7bb8f8115ba2bc45838b211f0e2dcc5c6927524de49ac60f8c3b271e31546228c6922be49e461a8c9918a24f8aa9bca511ede4d8c51c8a69205a515aa9ac4fd0a1e5442a99c25111a203947f1880111ce46f4a9691ff04625122a96d531100201b446485a31ffd54c64738ecf211a54c2a97c8e711a64034a1b552591aa529c46e88df102e20b4411882b25b24b5423188e7237a2a0c46595251e3654a412888d12a5e1a54a9691e128724b6c8f194cf0c7a4b0c76788992a6321b48b1543991ce01b4a2988c920ce418c44c88651c9250e2a96c8d511be20ac59993f915fe50f48d48aad1f0648ec96c825111a245dc57c8b0f165249347bd8f1f2a5e4f245bd934f173a20b4a5388dd2a4e0954129952511b64fec6238c7325aa118c2358bf922f602a4049821515be4b6c9708af500ca08dc11d8b0b22be29a45e38b2526c64d548288f7724ca2ddc7c09359172e2b7482c8af124aa2c1c9228b21184e3e1ca968b7317264052a97c8d511be20ac59993f915fe50f48d48aad1f0648ec96c825111a245dc57c8b0f165249345ce8f7b1e3e5494a5388dd11b64fec623882d18e64b54231846b17f2233c5c2917b1ae602a4049935315be2dec57a8b9516164164592925f20a249945bb8b91202a496c9228c2726b654b410992daaa5b237c47393a31a423e547b38d4b11aa34f49298ef7105620b4a93825504a6236c9fd8c471a2251b4a868ce117f201948af952d187a2f1c62992431f0a46dc611952aaa5b239c8069436aa57311c46d8cb900ca457c61c8c4f18d649e464c93611eda339477e8c9724ee319462d94592a1e0b5c16d8ec9054e00f4817552991ce234c8069436aa4b2354a5388dd11b64fec62388df105a34444158b3318e6205c4118cb925aa118c47393a308d651b496c950d19c23484a1e91a9155a3e0c5fc80eb01ca368c7f18d6b0082012c464952504a60944a8788d1173a549c8af95290b6247a2a94d3f915fe48ec8bb8af9161e2ca49268f7b1e3e3e547b388e71a96233c5c2917b1ae64d4c56f8b7b15ea2e545859059164a497c828926516ee2e4480a925b248a309c9ad935d1a7a494c77b8c3d18a631a493c8c9926c23db46728efd192e49dc6328c4f1872308c8db9243178e4034a1b55278356018c8ff552591ce234c80694369cff239c2a291cb1fb639fca8fd11910a21f22a71c8e529c6547aa91cf2911cd548691e84731ec5547e466909b201a227aa89c8dd099a5102a71c8e529c6544aa8ecc190e12306aa8dd4552a221c14a8a55198ff61c1c9715517a62e24dc8135515a1624a2ca885513a01a227aa88cfdb21621f22a87cc5d18b60b4c16488e8aa170ee47665509809a52c2a71c8d5025a2394a7181e325b2237c9178151119e5424433950aaa1b324c3a88c90aa173c6c0f1922f02a2233c0ab8fb7258a53744b888d0aa13235409688df105a078c41594a711ba01c48ff922f02a2233c96c92d508c6239c4338151119e054c464815729ba522446888d3046e4b04834850d29bf25c496254e3a9c6537c467950910ce227aa83d50722315426466882b11bd541e7568ff8a9bf538c467886729bd54164679289295a2344a81c69521da463431e94fcaa031a548f050a1a51253cc85054dfa9be227aa7fc40d21b953f63fb87fd1d9d53ee5748f3115cd537ea7188cf10ce537aa1ccfdb223153e646d8801102e208c34a940529da) (ReplayFast.packedGroup 6 0x49d464b8b8d24ee2dcc6328f87189e2c8461c8b0722be510c6bf8a68a1433c6c4658497093a1d0484392fb215e12ec2bc88eaa92731cc46e93fb166646a45568f8324762be45878adf15ea2c2c595924d16f62e5482c9255248a309c61f8c5318d249e47bd8f6526a64d54932935b26ba54fc65c8d1110a2324ca498c991d9e4f1c83793611d5e3bdc6188c39189e319493b8c971dfa492c8508ce4a88b3eb435f94532631438646992f726663b6429f922ca92731cc46e93fb166646a45568f8324762be45878adf15ea2c2c595924d1ef63d949a9935524ca2dec5ca905924aa4914613935b26ba54fc65c8edf29ae48cc9b28d191eee3bdc7c08add15e22c1ca4990a199c20bdc89b838f25ce0d542018ec8a92723749fd8b33164e41445bb8b91202a490c8db8c23187e314c6348d1118e6459ca499318a1e7538c46588e511aa529c46e954111be205c41688231056239c8de91e911a243cc78d88df11ce233c34a91e111b60ce4806948920ce4b0c9f788c90b6a53f447d82932142425c1de9094a1e7239446a88df29c6549446d91e911ce4e8c7ca8f672a82311c6908d4b1a7a494c77b821911aa237c4158aff150650f446894a711ba502c04980a9105a0ce494c8b9d11ce46f4465827518e6205c41181df03ce2fe45288b85228621dc469825520ea4fec5e38b3323522ab47c1923b22ee2be4587917b15be2bd45858b2b249a234c6b98b7b172a416492a9245184e4fe4592905116ee2e4480a9243236e308c61f8c5318d249e47bd8f6526a64d54932935b26ba0fdc4738f1b1972344446f821321e64284a6b93651eee3e0456e8af1160e2c847c38b73171a49d4937926b183e30eca9e8c4f21c251146328c9926c249dc64b8efd2496339c8da8c9524ce31846258c35277a457c0318da2a143234c47388df1d9e4234774886d1fc24c546d187b32411368e98c9019034a3b32879d3fb166646a45568f8315be2bd458593f9164a41445bb8b91202a490c8db8c2324762be45878b2b249a3dec7b2935326aa49945bd8b9520b249549228c2726b6239c65c884f21a653f491b8edf29ae4c549b28f771f022b745788b0716423e1c5b98b8d24ea49bc9358c1f2a7a0bdc3d487b7071e48241aa901921e547a68068d74aa83239446d833911aa237c40b882301ca3f8c02088c92a82097c46891e91b46233a8f4c5b123d1368e47288d511be20b4a5388dd11b60fdc19c80e500822324a92954104be2344a02825711a6446c7f180eb04ea205c41181df03ce538c465900d07f2368c17b914310fa428430194490b464a9c6ca9137071e0d5476494571dc64c1ca289001267f1efc3dd90af259a472c9b7c4832515368e47288d52a4a236c19c827501ca3f8caa0825f11a2010446488df07f240345fc94a711ba4fec12b8bc5173a20ac5998aff29c62a0ca1e91a9155a3e0c91d917715f22c3c8bd8adf15ea2c2c595924d1ef63d945c2935326aa499441683f71a7a501446981df03ce03ac6d18d6b2a1e32e46238d1118e6205c4118d211f2a352c670950d228650dc43e918b24a64284301944927aa168c9538d951d9e4f1c5b58ee91dee2dec5ca905924aa4914613935b26ba54fc8b393191b5e413c76682071c3e06c4711936f281e0bcc95f931b06de0acc6ef933eaa7f335466b909f870e0e0c76450a191a2446c6b58da30672237486994fd246e1134200844b1dbe1934766930728ae46e499e81bf0362503c179933f05664c6aaa0c8db11ca0ce446a80e5008223247f180eb2a4a09d446f88171046239c8de9541119e16c485091e911a2094411290d30c0652a6a5492a5213e3ad4767554191b6239419c88d501ca010446488df104655042d890a122855506a7188e511b60ce4a9288d504ea529c46e954105ee239c8de80e50082232446f8817104654fc4689405228621dc0728fe311be550c1fc94e8aa87239c46f86030b463b3c846886d1fc21ed498a54e991a6232c42790d3246e374498a89450f6e0e3c8578355221e3b240f98f53037a4baaaa0c8e711ca236c19c88d501ca237c40b88232a8253a48509142aa83538c46588e511aa237c4158b3315fe2a0ca1e91a9155a3e0c91d8f7b22f62b7c57d8b0f1eca239c9d18f951ece236c19c80e52a4a077c0f380eb1b46529c46e8d6b2a1e32e49fd8c47105a34446398d2117f2352c5c2953f11a22e748bb8af51a7a2c2c9298b2b1dee49349a9914310ee21d44698bc727f235cc9aa8b2516f649948288b9516ee41645c89255202a49149218c27236e4d6c611953d183e49ac9379275171a2dcc7c38b21160e2bc456e8f811eee4d8ca9b8a6aaa7f4a248a153d9a8da54346708c3f18a63e14a9e944718ba4f6462d553d99c25434a9dd46d271d54ae99c80631b4254aa9ecc2d11d993c7e5fc88db27f62f1c5c288d3119e35cc57f943d23522ab47c1923b1ef64fe478f935122f62b7c57d8b0f165249345bd8b9524ae4994a0588d506724a6465c8c4703be079c69088df14a209440f492d32812461c863846b08c6106c20983f907ee06f40d581ad19c2239c7b38d3d202e3b34a86946d2746494c0498ee9277a3bdc767935929ae4d947bb8f8115ba2bdc5858b2520a22ddc5c8926124aa49146138c3d18a63e149ec917715e22c1c5908f8716e62e349319243236e308ca238c1f24d6))))) (q (q (q (ReplayFast.packedGroup 6 0x502c25088011ffe168c9e388171d9e4f5469e9405067232e441683f727f62e14688882b166631cc6908f9517f2352c670950d0e963f84800883f1d5e239c8c58c3108c6494c96990f31dee095c88d8265173a234c5e2905929264d5492a8b2124ca49147c38c2716f230f45c89357202a490c8db8c23187231547c294e70152024ca9f907518d249e464c93611eda339477e8c9724ee31946288c35183e49ac9379275171a2dcc84bcb69254e2daaa73c0eb1ea6450c953887d260e146c28e90b11d961c14394516791aa239446890f308c6459c47350f391aa47a4969516791a2550447288d5294e2374a0584a111be0fdc40088230e963f8484685a30c0651fc8b388d304a207a496984131e79459e43b9142aa83239446a88df10562ccca5388dd102e20b4411952503be079c69094e315063e545fc88db188e0ce4aa092d308d6118c4738f6722ce233c879869529ce039478d91e1212e234ca8185b10b4216d446494fd1d9e01b47f08ee91e5a0ef46d15503aa06233a84bc8cf0d2a239c40b882310ee1b7c31d9531267f16848c650f39706233c9d1833929f6344463988dd1a9623445cf90f3267e234c5e393f92792425c56a94551dee34f49295455a7f62bfca1e91a9155a3e0c91d8f7b15f22c3c7b2935126aa4994594924d16f62e5482c9255248a309c9ad8adf15ea2c2c592905116ee2e4480a9243236e308c61f8c531f0a51b4a868ce119722944a2d8a3701ce3dbc01e8f771f022b745788b0716423e1c5b98b8d24ea49bc9358c1f187654f4627950f18d649e464c93611eda339477e8c9724ee319c6258ef1235e49c493d9057208a3dd47828a6b020229a284bc8dd0b6216848e288c929fa425c86f80a500da0a4ca18931aa7c330d49b08c4b1eda319c9f0545b95fe50f48d48f8315be2bd45858b2520a22ddc5c89015248646dc611923b1ef62be45878f6526a24d549328b29249a2dec5ca905924aa4914613935b14a2030c05e80bb1472543c7b7945b2a794cfe8069436a1e72e7c4688b83119e4e8c19c8cb927f62bfca1e91a9155a3e0c91d8f7b15f22c3c7b28d1114a2352c07580e51e46030c05d80411472543c4648f6f0b623ddc56a8d3d1f022b7c879925315ba2bd44698bc71dee2bc458593f927922c1c5958b2526a22c84926905126aa3e1c5bd8b7724ca2dcc5ca8b91171a416480a927524aa490c9379245267d43ce8069436a67f309c93591b726b6309460f953ca2cf239446a88df2a824b4c23188e7294e237446d8339102e208ca7188cb2816459ca02933f11a643cc286869529ce16c487680e5109e53f4107863d230e19cc0d7889910ca51547ed914aaa6f4d8c5358a690aa254da879cbf911ca2354a718a8311be5494a5388dd18e65504969846b08c620b48b388e7274634847ca8f671a9634f49298ef721e62e7499f81e703be20ac411881722ee501446d93fb178e234c6b98b3315fe50f48d48aad1f0645ec56f8af516164fe4592905116ee2e145c89015248646dc6118c4724762bec5878b2b249a3dec7b28b7b269e4d549328b9720b249549228c2726b650241fb940b06724a6465c8d1114a20fe4a248093041a084c9ec9187183e06fc9358da324de3ba493a8ecf171a535c5b993651f0e3ddc5908f81160e2b745785449988e236c9fd8bc716662bfca1e91a9155a3e0c91d917b15be2bec5878af516162cac9268f7b1eca234c6b98b7b269e4d5493293f9164a41445bb8b9720b249549228c2726b62e145c89015248646dc6118c3f18a63e14a0483f728160ce494c946d2a1a338465c8d1114a203ac0728d6b289253f4a6b93651eee3e0456e8af1160e2c847c38b73171a49d4937926b183e54f49ec80b32a1d512646d940b29660ce4075940911a60fdc68894e528924f542d181f31d9e3ba47668da3035a54aa99fc8e710ee450a8b3d0f311a14286535854f14d151165b98b8c9e3f2ba4a3f8ae6a8b7516c60f50f391ca2354a7188df2a4a079c0ef94a711b65504969846321e6239c4168d1110562ccc63988dd102e208c5418f951a96403410c94371e3d43ce4738339105a03ac80683f9286e4a3446981e9230e431c0df8de52895550647288db188e2354a53952503be079ca718bf904ea550478d90f304ae097c13288d1288a233c34a900d1e75511610c8b852889524e58c8fad162d511646e93fb178a2e7446f882b16662bfc541943d23522ab47c1923b11a245dc57c8b0f22f62b7c57a8b0b165649347bd8f6526a64d54932940b1a7a02a4049953f067241d441683f725325014469911b11963c6c65c8c73102e208c6908f9514a2352c806820d0426450ca1b8b6923162dec9298b9520b249549228c2726b64d74a228b19164a41445bb8b91202a490c8db8c232926346c76c8ef72142215486994fd192648dc201844d08023b7c3268ec91d9a4c0c99982cb22ce153c670835526814286639809311ba02a483a93fb16662bfc541943d23522ab47c1923b22ee2be45878adf15ea2c2c595924d1ef63d949a9935524ca2dec5ca905924aa4914613935b26ba54fc78d8cb911be29447e38fe105f632448508fff22ce338489b838f06aa3b24771933f1195459e63988dd27f62ccc592905116ee2e4480a9243236e308c61f8c5318d249e464c93611a22459c9f28f6d263249ac672926f1dfa) (ReplayFast.packedGroup 6 0x205c411874b1fc247148468849108e51dca92833f0f921f0445d88b10f3e1e5c2bf88a3207221948ca951104a2192496984191cb6180c24d928327ee11dc97d8e2f25ed396e4688f310b92396c82f93f729a9549647288d511be208c468944911ce5494aa088010e963f848469167119e47147ca8f67173e538c5c1881729f620ac599882d294e077c0f38d2117f24d4c7f184a1094e126c9a580e71192030406191271dca4bd4469825129f239642f1918ca6a732e48b38b8311ca235446f882b16662bfca718a83287a46a45568f8324763dec411881729f62be45878f65119e2344a2488e72a4a5504400874b1fc2471456a8adf15ea2c2c595924d26a6423446593a31f2a3d9c5cf882d1a22529c63988dd03be079c6908bf914a2352c30191f10b92396472d8b1916d634f45928b7b24a641445ca8ef716ee4164a418b9124be234c5e390152932094492a9243248a46dc7768c29237e23247b590df26ca02f406180bb1eee543c51c8f811e022b747ba8af1208a2c1c93490571f0e492493d8b8d24e249cc93691af24d630946108c3f26ae54f46228041237146fe5e38cb90e9651dc8e28ad51a2231cc46e8aad2a3a143495991bf2506311425d945b21be440a8dfc8dd237e437c02080bd017646e689391b91ee546fe3a591bf22061c7c25d87c90f4e4a0aa41c801238a17f457f8a83287a46a45568f8324762be45878ad515be2bd45858b2b249a2dec5ca9059164a41445bb8b91202a496c7bd8f6526a6497c9228eed197251b43a5950d119633845289489214219749b18f771f022b745788b0716423e1c5b98b8d24ea49748db8c29290623247b590df017a030c05d950f14723da4823926d24d630946108c3f18764d5c62a935d2a7a31149fd938d2a5730c449c8c2ea907211c42488cb2566421c85792fb0af2520a959c57f256553e665c91c515aa4e8c4008d1118e623745568a831a96180c7f184a1094e126c9a58d3d01ca039c4649253017a030c05d80a5224e3bdca188ee525ea234c5e393f927923dcc622945b29cb306414f8c1a9ee7234c46e806d1ee60a4c6f2931b26720bcc0d588e8a5eb211c424874b11965224321908710ca4c4ca88857925ea11dc941516791ca237caa08801294e23748b394e5280a1a547e3940d06720cfc46480a300da1d2ca7c8fe0a9cb459c47288df2a822004468944911ce53948e2874b1fc1539647288d511a2539423591e925a543ce3a58fe0a9cb239446a88d12892239ca7188cb22ce237caa08801102e208c3a58fe129ca0cfc3e488bb11621e7c3cb88a32072197c8ca91210c0a094479892d308323d0aa72c8e511aa237c41188d12892239caa0880122ce205c9f585fd0cbe5374a1b94e525a5459e47288d511be550440094a711ba205c41688231056538c465916721e65014a95846b066e4b4c9f5860327aa36cc473825711a61d2c7f09075119201b46b59318a0eb208c40b833727d6200442890749b67237c40094050c064f544168823105646f46d988d32a86232403694d72835550e12b91bd11be2004a0288171046550a6d9c8df100221dc6d993b7046a50626d9c8df211a1d2c7f0552b91ca235446f90f3280a459c62295411002208c40b94fb294e31cc46e882d105654940ef81e729c62a0c465874b1fc254ac473846325a6095c13288d31b66180c9ea90751192028c036941b263236bc6b5832b067e0cc41fb84170f924ab491992e7053e0e241c18f51261e23a40088ec89ad72324a0d8daf04ae234c953806d01464f5488d90df01ca36541fb91431ad63eb4999887d209e151410190b126d24ac49568eaf053e3b3c9878e551af63d5283ac8cb0b463b3c75792b1255e1de43be84850906472c97d4db391ce3f8c25093eb11920cac19f8331014601b40af941b0f9203bc95b8f4d1b2a0a746d984171d9248cc1c192e6aa57235446f88010e963f845c28b3315fe50f48d48aad1f0648ec57c8b0f22f62b7c57a8b0b16564934a9b8f771f022b745788b07164e41445be8b951ef63d949a98d111a423e545fc8a511a964e8c8468edf201a0fe41fb943711a62f1c9fc8d7324ae2c845bb8f8717222dcc9308b8d24aa498c92292431dda46dc614935b2a56180c9ea85a32832395483a8d3d119207cc7b58b9d00da49d498c926f046208f493592d314d23094231841d22d23d9c65c8f7524a6411477b905727b249ec6109271235d54ae25093eb11921074036815f28364b4ca6bc231263143ce47288d1289243cc47353eb9fc612849f580e4a893235423194e784be4b4a879c8df2a8220043a58fe11046423447288d511a241d487994e711a6515612892d2a0eb50640f488d3201a50daa73d52511aa09d446888e511be5504400882321e6234c0f4841307ee506c7a188c928fe50d2879c8772285459e47288d511be20ac5998aff29c62a0ca1e91a9155a3e0c91d8823102e53ec57c8b0f22f62b7c57a8b0b165649347bd8f65170a4d4caa08801294e2374a9281df03ce232c19c940b0942459ca0295371ffe3ddc9ea85a31f023b3c56e8af1160e2c9c8288b7d172a43cc23582f729ce239c83a80a9012644dc1c7874b06aa3f84764906f08064b9a83ac2f7067203ac0728f5305760fe46ca90d1226e3744a43838ea9cf237c846886d1fc21c7497950f391aa237c41194a711ba)) (q (ReplayFast.packedGroup 6 0x235447294e32a82396c7ca88cb1506236c46f8d2126b246944698bc722be4b5c0ef882d1a22205c411882918e623745998339026a04a409b813928b6232402093112857233446e806d11a6233c806942b11a21a549f794fd1d9e43b477493d51b454c4646d88c90526233403683bd02ca4254813931926220bcc0d58d6f11d150ae465900d114621d446e829300da233ca158751239a4c6c6f08dcb26da3d62a15d40711a61f0c88688b120723f8486994fd08161684766928528ed481641488dd11920a4c0208817105a208c46591391e3640e407492b7221a533c42a8751240a43b498d8dcb28622342a2dc8d525ae077c5fc88db27f62f1c57f8a83287a46a45578f8324763deca7d8af9161e3d945c188cf11a64f249a893f9165249345bd8b9524ae499469093a32a1a0ce465c8c47119629446a590af0b62143469e8ad52a06494c56f88d1173e3bdc57a940728b641645858a3724aa2c947b7924520a23ddc6138b771f024d6c5c88add202a2bc49218b07236e2c846118f8716e62e3493a926f24d6307c9de90d7081a40341fa928528c1457e467882918e6237440b882d1046233446d83391972311c46a8137026a04a409c8bf908c609f47b394272a4e533c8af88c900da0104149913d02ca053c0d081ad1d9a50ac8c09026a2bf4fec5998aff287a46a45578f8324763deca7d8af9161e3d945c188cf27924d4446693f9165249345bd8b9524ae499456a8adf15ea2c2c592905116ee2e449309255248a309c9ad9527274651b4688950d19c229446a5850d1a7a4824a81925323fe23445cf8ef70342516c80a915f146e490c61e8f6f236e314c7bb8c231f0a3e0461c8add29b546968069436aa0b234436f931f8d2a18ec7ec529f90ca21dc41488dd105a208c4668339119604dc09c846304fa509c8f492cf215e4c4c78888c909fe19648ff804102ca053c7ed8fad0f864a7c98f51e98a8a47a48e58fdb27a22144a82535991ca235446694e32a82396c69088db11be20a446e8b33119604dc09c8aaf15063e545fc940b215e4d648d295371ae63d9c466940911a620a446e83f728160ce41fc95251d9a06b499c918728f6082c2879209203154de46681391196236c41488dd281642bc286920911a6233441488dd07ee20b419c83f9042e08446d190c7076e443c20490d09ae7236c41488dd27f62f1c57f943d23523e0c91d8817104653ec57c8b0f22f62b7c57a8b0b165649347bd8f6511a635cc5bd934f27f22c948288b77172e495c932940907ee4e8c4168d1118e6543419c8cb9188e352c5c28b9124c249549228c2726b634f49298ef72a6e3e5ea048fb927730edc9d551a590ee450a99ed33d1fc60b2c78c80e8a6b32354aa0813929c6232c09b88db11ca237c41488dd119a502c8578e5b1a4204d40948a831f2a2fe4231827d1ece4d648d28217284d46964148c7311ba205c41688231a962e148a18875188e236c9fd8bc716662bfca1e91a9155e3e0c91d94fb15f22c3c466917b15be2bd45858b2b249a3dec7b288d31ae62dec9a793f9164a41445bb8b9724ae49945c8926124aa4914613935b2a4e50241fb93a31a22543419c8cb907f2106c2098d3d24a63bdc8d288550ea24ee4a9bc8d1173a54dc80a8f7724863e048db8add18462bc47cb93bca773502446988db28160ce40f48fb9230e431c77481a1020a3b3c8c0928d0b464c5c9dc8fe31ffd469646688d32a4e50245e388db281651b46888cb9188e33843e1910d0f52514490492db23fe082c0d081ad218e457c7668105221e30f48c092ef18a64a3405f8f85173a543c8d2535990ee450aa82ce81229d396e46d88df1052237441688cd0672232c46a8137026a04a409c827304f246f472d88cf284e533ca8288c900da0104149913d02ca053c9ac88d3035a50ac76690d11c22409a9acd00d286d541646788171046232c857850d2a0a540c45188d110ca097c1288e7f11a5396e9d1946d16662bfc541943d23522abc7c1923b1ef6205c41194fb15f22c3c7b288db105223749fd882d1a2231cca8688cd067232e462388cb19c223547ca8bf91a9645ec56f8af516162cac9268e5b11a62f1c9fc8d7304a6095c1289527164a2dec7b388d1173a457c828934f1a7a54dc9aa8b7724a63ddc9328b971f024d6482c8add24aa2bc49228b07184e2c8461e8f8718a62dcc7c28b93202a490c8db8c231872313c635927919324d849fb8b85171a49d4937926b183e30d46258c6724ee325c77e8ce52496348477b53f7842e509a72dc877228554961db840121a14f86020929fa8563cb2a03c8d303ee501aa15c8cd076e0ef4a15929ea77b30fc6298f8528da338461d953b189e317462d8c6b05a249e47668c99277a4f828f4c7c1221a47a2718c8cb18ba543c76888eb097638c496551e99cf2472a9d2c8cf2072412c73c92c2a97f10042268ecd19aa388ca5f50039fb61f22a54d28904a252a2a9dcce12a75550647295412006403444f5003919a20ac46f548786ba521a7dcc8d307ee07a47dc5477835a461aaa0c8e52a82403444f5167852a4b8aaa0c8e511be208c40b95411002459c4679477280a53b434a85ff0e96237c46a8fe120064714473846328924b4c85193a4a8ef239446a88d128ee11ac8f492d2a8ef239446a88d12892239ca7188cb22ce233c46f95411002) (q (ReplayFast.packedGroup 6 0x584a0292f71f554a8646a8137027209cc95088df0e9620b4a8d88c9201a4e92950c8d504e604dc09c88df105a546c95088c8aa37232c3a587c10efa20a446e910d0f8620b446690af1d1e472ca2888d32412094496d951b11a14e9646788a31aea234434a88cf11961f043e1910d23f63a349d28f111f814a86950943d1e2223743a187c10f864a1696692cf1c7a3a3c85854f3919e419c6ba94f2a87b233403692a09cb7239472d943d201a227a842c8cb098e1434966543d9056237a72dc8e51cb6403444f53f7a4663eba72dc8cd11ca236c19c94e311962354aa08137026a04a409c88df1052208c416881711ba396c473846327ee50f44698257210a077c94288c900da01041499311239220a446e82930082233403688cb119e239c40b882d10460ce480688a32a4a38746d18415080a533c79688d12a061f0c8868e8d207150f647288d511ce118ca71954111be233409b81350272232ca1e92d703be233c47384631052237440b882d1046233419c900d114621f48bd88c900da010414992050d5e1ae4a9291c91c3a48dc20294f31fb1387647390d31f5e435c70e51c9919247244664e1da4663b347f08e1d0ea24c6a8bdc8cf119616c428690af24771ae4962543d919e04e4139825f284e2344a6786950c76403497f53f791ca235472d94e32a82236c46f882911ba23344658139281642bc9fb88cd11ce234c12b9409105223741fb940b08c620b419c83f92a4a3b340d69339230e51ec105850f2412368a9fbc8cd11aa239472d88e708c64fdc96b81df1a422fe446d94e32a82237c41488dd27f62ccc57f8a83287a46a409c8aaf1f0648ec40b882329f62be4587917b15be2bd45858b2b249a425c5bd83f729262c948288b77172e3dec7b2934f119642849b18f771f022b745788b0716423e1c5b98b9324c2497c9328137281642bc29f854d0a8a15247ca918b18e620b419c8c4719c204d40948d4b07f2450c36186af0d7e1ae45e29255248a309c9ad8ddf280a34f4a9292531cc62e7480a9243236e308c61f8c531f0a5434a5e923708064c0c9838f191dbe53f4767939b10a21d043a78ed925e638ac475539b9dbe239c46688cb0f8644347f094511cd241bc42192cd24124bb42609319071223ac0d3939a9e332334a058ecd1e32215442794fd0bea17b43e1910d1db24bdc9599451245a48243d293191c3e4bb278cc8cd28163c6442887410e9e4ff476c85a311d63b3c71592f29e332334a0588e70f8644347f0945124664824976931907120e0c0d88ec91e32503c04980e8a97b239c46690d31f4e3ebc6de94bd1dbe41bc7f08ed90e821d3c4758ed128e223a40d39318aa1b2e745e28d2111ba502c47393fb1a22543465c8ce111960534a6781bd042e084ca168ecd27fa2e1477b87c3221a2e34a289275259a49bc260926b183e30ec6278c6b1c6248dc98394bf109e53f487087a51cce335462e93e4a97f533ca5f933d1ffd38c647390d3297e3eba731cc4717f2236c9fd8b3315fe2a0ca1e91a9155e3e0c91d94fb15f22c3c466917b15be2bd45858b2b249a2dec592905116ee2e5c7bd8f65269e4d8c7bb8f8115ba2bc45838b211f0e2dcc5c9926124be499492a9245184e4d6c46a88e708c64b5c0ef8d2107ee502c688950d067232e452890b3080a434c7d7940d1b7a1a5433c867b170a28e45c68f0524c63dd49219045236e415c611927b24e649bc9358c1f297e52f476f81eb1d9e4f1c8378f5325e63bdc7f08ed91e36024c731874f1c6254fc9c754bd919a48cc7668fe11db2387c3a0874f11d64c647689470a97f0534a67923327fa3f826efc8d50272232c09b88db10522374a0590af22861b0c5e283f907ee239c2318f9523164fec4168d1118e6543419c8cb9188e338409a8bf91a9623445cf90b3080a40547d79243236e308c61f8c531f0a50ec66b87c310a21d4468d8d3d2a4a494c77b8e8518b631a49f2926b24de49d45c68b850a1a084490490dd257e377c9464e8591a23874a188ecd03d64372a1dc8d1070e0e0ca1d53f797f2236c47294e32a82237c41488dd27f62ccc57f8a83287a46a446a8139155e3e0c91d8817104653ec57c8b0f119a45ec56f8af516162cac926909716f60fdca498b2520a22ddc5cb8f7b1eca4d3c46590a126c63ddc7c08add15e22c1c5908f8716e62e4c930925f24ca04dca0590af1cb6239c2318f95231620b463983391972311c09a81291a9609cc12f826304ae23445ce8bc5280a4fdc80a92551a7a54945c29243248a494c5c691b7184e49d4611935b24de49ac60f8d211d0a14fc2a6854922861afca5f4e85919642bc2a68d112a1a233467092db25c2482478d94511ea644346d7885110aa1d043a7942d1d9a3a1477b8e2319ae52f2a5fc3f9188e30fc62988db11ba4fec60f8c3b189e31ac6398f8511ce446c46683f728163444a868339197233840a694cf042650b47668ef727fa1f0c8869451241247fc71181b11c3e52fc62d92e7271e0e24a9f940f222223a29fec85110aa1d043a78ed927fa3ffa72dc8e529c6550446d88df1052237440b882d1046233419c88cb11aa04dc09a812902722a0c7ca8e5b1a424d648d288d3178e457c96b81df28b63d9c94288c900824c44a15528591a6233c46685b10a1a5494904950311a2101480690d7250a50046d1545b919a) (ReplayFast.packedGroup 6 0x3f8495887a70f5215f42c3908d116222ec99080ab041a23247a185a31e654c860388f53202e42a46e681ed03de234c1ac94af1f5a4c842a992830e324a349774f3d91be20a446e8071201a3cf446894050d3a42fca0685ff26d7232405594f29e7b027446f882911ba01c44118817105640344168f3d217e53cc7278ecf1dd2239423183fb07ee239c6d1943711a53cf646f8823102e403434e895f0d46239423183fb0826239c79e943711a535c6a678f33259153ce255849f2a4f232494fc293256d4eb60a693ac9e7b07a480b8f3d299e3ccaa6ed0e9126e4afaa40d44b283d4036a1c828111ca119c1fd8e5b235a228aa1cd439201a520446f4d958b121f02a40c82d25aa0a3c41588232726520446486a5093e36529f1d09d11a5403646f939311be20ac472900d27c546f6a468606a7c7239446f846311ce119c23588cd287248bc0af88c9093e533c40b93e3237a5374a6088d0a37b46f496c88a30b1222d42fe942390aa1f0aa6ed4dd25b2162437f53e391ca119ca1c86a50d3a4b64468928911454e4e4159392a87350e441588de9ba323946e8832b21a150e6a1c88cd02a248bc46f5393919a05449174e0b9c163d0aa4ec6050bfa3f5c7f1949d11a150e6a1c882b11bd365640b922f299e3652a1cc8e5287202749c993e3051e237c4168823102e48bca4094cf119252cc6cad4c10c0e514c46853e391ca027413d88df105a208c40b922f2902533c46494b32982181c79892c8a7272394a1c86ef0d3223449c9828f2512450a9c9c8d1119a09ec23188df11ce20b44148823245e23740b0807123fe4e4c209914307f24b2486e91ad10ee48a29c9c1e903de234c43b9392a593104c1058f42a8a7517440b94a8a8bb446ca2e51039f5a4ccaa1cd2d511ca119c72d91ad07f6228a956c4a1255939fe14a88daa22f0db488b514588163d0aa1fc64525f9509e39e87a30f91461626385b91df5509674390489cb7396ca1288e4aa170efca8554a7919a0f640d691fea84b403444f54e38f8622c48a44e5ba136235472d948b29c6232c47288cd284a529c09c81372a6a461446788df0e9620b4a1387c1221a47eca1f81570efa15747478ecb1c924034962518591aa529c09c8137284a538ca9a8e5b11be1d2c79387c11e224a12a53c8d51cb6522ca7188cb11ca529c96c92d5230a237423188df228a239c8de88cf1cfe0944a1c88d0a32b233c0ab94df20d150e64678817104623341f2948b0d2a50e496d8f2520d2232444c90630c7a54c2a1cc8cf0d2a208c473806d119214348f094389cff208c47388d310ee50dc73f919520764464321908ca28b235472d948b11ca4b6496a8463119a237c4119425230a538c46594a711ba0f94793943d1e2223248a2850d2206514a723c3bf07723ef273fc8e710ee50dc4328e7ea207232428688e7237a1d2c25085b1220645b472387051fb654443e48e930a9a0cfc88c88d3259242328a2c8e529c6396ca1288d52916529c96a846325b2461446688dd07ca522c0a892e1287a237c79388e7102e208c3a588cb228a0944118823b11a2450c8858fd710ea3c6c9f19452a28b239c469887722854b26464874b27d6168c8b692c90e0a4512a12c8cd11aa396ca4594e31196239446d83c3009a0ce4a128139026e04a409a8d9525ae118c46f8829105a2374a1f9423119e509c0a5815302aa2324286920923fe4a7c4699527035a068476691e9a302545a94fc46311ce4a7ca1b54239052237447388db009a2334a458f272846502c9048877286e143c8f44d959b2a233c46a88cb02722334a4588df284e054c464900d29e5365646588d5025204e419c804d07862334a458151033a237c414882d1e4e509c46e943f25c24824a058dab1e3603a47a98d95044635c48a1823111a23a4c7ab9451040a3b8c28e936b0195509647288db1cb62354a4594e3294e4b6496a8463284a233c47391bd11be205c41188cd11ba0f94a848f1b2916232ca94825111a21a548f0943923c64b6c31e8fb725432264a98542591aa522c96a846311b65424a94821911b6013446a948b078623344678151033a0ce4a5392d901ce237412a825311be35c41f2942528e23c9a72dce5b25424a0271dce3b1cfa4f427d5c8cd034a053496e55358f8625dc3e252a1aa8220ac46f54eba9d61812a0ad41511a138f69668e3d259d550672d94e311aa550409b813911ca4a8446f874b0f821f0c8869535119e47ec7888fab1192479413e900d1196233c4518e8d216240e489c8e4924434b144b692fca3cb235446f88cb119e04dc416874b02724b5c7e0846311ce479491090392626392480692c49f57232c467850d0b6242bc74790b11c924034962553591aa550409b8e5b0272538c47288cd2542237c3a587c11052237488687c3105a208c400953504fa3f847d588c902be01b498c951b274a1df48a193ed1d1a420ca0453a5a83636bc9f6551b9162450a7d5c27d026e04e4465874b0f821df488687c3100212848578e8f2396504c4688fff1f56168c8464faba8124fb647383f907ee48cc7d792ed08060e0c3cd8ec91dba42c2a9ac8d52a8204dc72d813929c6232c47288cd2542237c3a587c10efa20a446e910d102e20b441192d7287a118c46488e723ca4884a9a90af2412472ca0993ed1c8e47fc96d88d3281223440d781ad299e)))) (q (q (ReplayFast.packedGroup 6 0x383c7d74e679196160496650e1919642a46e6836b225952fe7f180e69c6313fc2c093d0a3cb4d8c7b791e521e937ae6f38deb21653b465358a692142443c46951e594d640b453451b399c646cc68e4f819f0247929fec12d02724b3a916d28d21b94ace7f180e49c570a7c46452f3978e1aec5e2539ba936543c78cc17d1d993db658c8615162d494664c92511dfa3db2a86d50d18614c1e1fc8ec8a97b141c765550d8e2e30ba731d12903d63d0a9fdc8cf0b7214349a7897125855396a7293fb1191377e04c8ec89edb33947b652df8b024b7a90ac03f24294d3e46785b90a1a4b1284bc78321a13f662c087c0a7932da45b593c90c8e234a902c6150376234a8bdc64325fd4776468930512ea4c02a83d50723ba446270ed01d15cd4c46450889f295a218ca54539f87c24e7c46f53ed84a20a3a9d2c8d30c763ecaa8dc8e50646100c868508fa11e239a89cc363215143aea4683f1113d3e0e3a888de9ecb1b4436988d1080a239a8bec3d722f9411e28188caaa3b23440f58f531b4a3d0a70fc06d119136ae6d58e1ea0ab4154465945125994ef6020928d01e144c602091309cfb3c6c911850501ca3f8c2fe4dafa5ba36bc96d500da01a39f49de553ba01a39f4a9d538f9cfa40349c75447a01a39f4a2354cfa99e547482351b1aa3a533c8d84f7fa99e54747bf4f7b9ef63d92927cf7b249d3c16a8e8f049edf54747b75169aa3a45a28c7d51d231d3c06a8e8f009efb533c7be51a9a3523e0a9b1d51d26c53c768068f1ca4a34034928524b9cfa492a822d4cf20893db673e8f6ca36739f48d9535fa01a4d7a77ed00d1df946d680691b4a3cb533c56e536ba99e2b7a784cf0915f547be1b191ef26d543ce9e088da9b5f38646d78ecc9f2f4bfc35a932e9b5336a495c54a9a8ba3f5ca5488d0a6d70d9444f5063919e1a5431d9062a2a3232c89692c111ba20e4a8950ab905620b496d548d87f62392951cfdb1d9622147fc52ad91b61c0495650e39fc600fc2ff4f57a8ba428c982903b1d16472a9b4c5050d2e4bf27aac8cb23964c4a6bdc8cd00da3c927a8c74711bd3956308860b11d5404e034836d21513fa6a2e86fe9c3f387c7f451c387e2233a941c50d0b6219caaa0cf1109a24b6a750d51311913dc614c870311b54e260d19388a48f052c0aa8ecc9f1f499c7c7952d248d369e6d38ecc9e1f21f44504f0da6263f743e252a783ea4a9c4694f7b9e123dec57f8f0d15ce24bc57451a9aa3a46a45428a831e1e3dc2a96cc712a5a31ca806ccb9201a236c9be8cbaa01b32e43c18cba9cfb237c689882d1a213c2678494cf95a6533c56a551d9372547446d84ad136d54764dc8051136d3c3657c8f0c9ee34d8c7b853fba7f6547446d5493a7f2524c4695439a11a3f826c0c6d30dfd373e05e80bb251a373c6c054d991be20aca6c8ebb287223340f18e7d11a2237c416900d218a237403891ad11365014750880129fa239446d8edf07ee550494191c32026181c46494cf0b42395405582931f623d4c7a8930f1af6366c7aa936904063d5c11e8da3023a52bc871840921a555064669541013a502c19c86990b464a8a750d439119a078c73e88d111be5364a02889b235a01c475088e52a82027434c948d281a17fc7e388c91fc642ac195915101de3d346c994aea91b533c0af948d1ffd53668a188e49cfb237c4159439119a079c0ef8e7d11be20b480694d9109e200442a88e511b60fe441491ad25122374969807126d63e5c199833b1b293e5e40088db11ca434c7cb9237080a42729b5c8dd1e6a0274a0f9481016e52baa6cd439119a078c73e8ebb11be20b480688e507ee20a441191ad25122374969807129b24a0c8e1936b217e393c7d88ecf1dd23ad47588da311a621dc84e84051f5e3ccc70f81eb1d99536646f882911ba01c48068e7d25124b4c41183f707f250e40f181e703be3aec4168f35013a536487991e5295e3f8c0f680b70bfe3ccc20b80eaa1e72374a4090a911b642ac2ff8e4f1d9e3ac487954d9813a3cd446e807125a646b434c869f275a536443b88e7080a3ebc9198fe121d63a1495f94af237b07b48de4e859d0a50c4707905ea3cb03bc06080b7295e431446e4e7da2862392855cfe329660394a058337067e236c2c090aaa1eb28dc87a8a389f6f3a9c76751e3898e4b1aa94cfd720254bbe60c829918353cce7eb8f32a6d718142ff940d299e4daa913d22711a54a0e352869d1e6e4a24468536b919201a49b54f33a8fe3d0a8dec0b721b952ae0db88d2a91b52cc46452c9a25a4ce2990c6d10dfd470e038849f23864daa750c82b119a20a446e8071280a1a742ff90bf26d712a49b588da9ae30b2c874536b893e4daa806d43929164034a1c88df04ea35c4750880111ca236c233846b2136118c20988e7102e53f499092c901560834464849f0b46404ca60948ca59320a446e88cd102e4b24a02901328154b26038841307f64b24a7994ab042216848de54ab91a2405ca1b88d2a5931074a6792c902be3cc4a55532190aa14e429a87c09e7b364486e4d7191be35c479e882b119935c623388e49e7b403446f8823102e3cf446d84a91ae217fc7278ecf1d621d2c7f04d71a01a3cf446d84a92872237c41188171052237441582750d3a1a8c47288d108d6118c209841d07f20fdc6b888e71f621e043a587c90f82) (ReplayFast.packedGroup 6 0x232c857902d081a560a811d3d911bd519e23588e4ab5b56b423588e4ab5b024c05495ad1d923b8c04e88cb0146232478d87bb0f7e519c466902311a64b347aa8f110992237446f874b11b64f9c468900b25160a5487d94371aea228c47391ad226e3d6287dc3e106c243ea9f3c7bf013a232ca338f1b2046234c96680a31192132446e88df0e8212ec71c90af119a024cad680a91d9204dc9f395ab22ea4b546eb83611dfe503434e88e51cb646b48a150238f7e027478d92cd012656b40548ec920462344128922d081a2392811c7bf013a232ca3380a31192132446e88df0e8212ec71c88cd012656b481180a91d921ed409b95ab22ea4b4c96a907128ba375c1b095af10a654f486955af91ce1efca3388cd026e56ac05188c92b5e46b44398e5b2ade127c34e94e09dff21548058fe4a2eb1a64a6286d90db645d4473940d2432546aad5c1372b4e078c147945d298b1a6437f4dd78152024cad69023026e1d441c7913711ce3b246eb8dd90f7e519c46680a31192078c86988e5217a531434e95ab07e246b4ad754c5a81a171ca02916510764234a628eff297e17f285ec6db0d321bfa6f3c8cb11a609440f490c7221e42baad6d5ad07e22392ad6c8df0f7e02744659467119a56b478d81370e961d443a388db11ba0cd41aa838f1bce239485e902524124afa85ec3fb113d55beab78e5b298a42f2ad7c7b52296214445055ad88d62392aa2c4c92a8a2332ad5c3f11cb54f663a588da9c2f385c87c53d5a7aa4f6446655a9913e3aec45155878b621404ac355a791aa078c80255a5986a49dc6288c64a8ab515446a50618f064182a58cf1b0a5e52c26c5c0e51b16039aad1c8e5067255caad0c417044a03aaabbd577119535f646e90f921d20bcc6be559f87e22392acecdab1f5d4e069c09526ab371d1c3e0559991a2094496c4ec39d863b04985559791a651ec975559591a240dc49990889d8b3b149995593866a4a62ac8c8d11e8644a480e8604a61f3d3447e930eab1f413c09b8f98ab1b461c8638dab1d16116aac5c35711b95626a1e88dc9d1737a46ec8e8aa797413c9e555878c8a19caac2c26b2236234437388e6ab07234494690dc9f3b3e744675581866e4852abfc03f01c955f60968f9aaaf7143401f88c89c033c44038806d119638047335579903a22a2705cdab1c153c660c08f18a08f3c44038904725994a1e20281e9250d3a8601f804d1d4155de26892cc9d433a8446d55758af61bfaab9c8e507864342ab8c04d01d1537641588a4a807239c7b393a32805386646e8e191c4653729bdc4bf26f54e7e812939eaadf4f9446a4dc39b8e370c7f194e8aadb402c961556b88ce41e2ab4c06d11b9559e0f18f98aacb3eec96e5563a67638848635561a30e37bc99d555f988e54ac622555d9002236aaadd40511a155668d688a09b9337244695557a41e3a9e7539148a8ff51fc303555590ea22828aac8cb22aa52bc1b4809729a5554e3d98fe0aaa3413c378954fa8ba4b4a6e4c8770da640eaaa6cde528ae55346e480e49bbf02c46ef554da8ae53a2aa5c8d502724f92aa4c8410e7e3f82aa3d47b04a24ceaa73c45f29cd53cea7988daa73f4e7c907554587c22372a74c0ef1ba63a2a812c82d11bd445688a9024a8af00fc7f185fc9d0b3a1446854f78e8e53da7dcd4091f713c267848b10a6d73c2458751a9a3524daaa21c1fb03d24b129ecc5c1119205a42de88cea09f04c4465858302722352718c5131c614a8e95188e6a9e353c44654da39b462332a62d4c511bd36ce6d988de9ed3119c7b4551daa3a233a8cac15123294f6e36d93daa7334e64466539da73a237a6b9cd7311cd46fe8df88caa907520c465547d813a51f2838d07111a950662319006a027404c4655369a6d2233a9d6d3ad119d4fae25493eaa76f426c9405467813a519aa4fc04d293d52ce24f94b2a30b46144665525aa4a2392a0dd41b119d4f7e33f93de9f6320ac7d852c1a582232a9c3d3d5270d4e0e9ea9382a7434e8446f54d7a322461aaa1c8d304ae10948c34d6ba752483a83acda51c123b329d4c825275136ce3a391d9104a206484694fd27414e36414889e9ed3118c46f88e710523ca2a9bcc4b189a54dc6234f73866e23928dcc6d3260954f691b9314a49320a4450531fa63e23426b9c2691ae535f66be88e8a6cb4d9446a4ffb8f363fea9b2c69f1f3146fe2868eed89924b32a4cc15311914686a7291a111b9520e2bd8505259937f678d809d1ccd42b68568dfd25b553e6805843b235a229297ac8cb0afa4b32805d48d20154d4e46a86d1266153568da8ce69c5f0cdc4725361a35a228aa48d49120dd4c16473911b1f4d3f7e5b492a716d5534ea6988ca9ba703946e980eea45b23440f4922ca6074c0c7ef9304a8fb233c78d809b28fa4b0a6b9c4051f5d54de622952b1ddd536e473837f04da3e9a79ecd991e793d662088fa6a6db3c440388efa9adf20e4450532b9e22019c995542b81ea3c5a7c9cf9324a2325c7c8d2771f2254b4630507b82b205740a8907b1191516e0ac81690c09457e8a99304a34b3bec4988634a6b33964767511191a621dc9854f9d8b723e72973c8c902b201a4022829301564ada9e7d3cf11b53f9e46e87011fcd4cf646f874b241d3a2e6c88ec89d673abc7599162a6074c0c7459304a7cb078c96a4e0f9c26)) (q (ReplayFast.packedGroup 6 0x361e17a82fd11d151c6466806d1f8146a68d49211955e413c55652ef919e16a47f65445aa16233c9e48b8316423e2c5bb8b91202a490c8db8c23271e307c935926f20ae49d47c49444a2c3458497788c8a6d3233c31d93689d0b472476650279dc6472a9fad3f5119145ae82793d0a303236c14983b7230245ac81382f3007223a275fc1ab034246047dd51f19fae47c475f92b49f73233c28292c2a77b207c8af532b9d0e3b2a811c50911923fbc811932aa2bf21ec450531191a25174988918322bd477e46785a123bd52c609983651fe13e7609983631fe145c666a8ffb19ad569e2aa88d2a047183446650d996624fe4590552b987e314c62a8c452a5630e28d9cefd236a33948d94fe988063e9a7f2d4050bfd4dde9bb84dca30721f443a91829ee70f7c7dd4fcd900216a47e6551990c6170ca8c4f3f91be1d149e7c829241d4fde9fb88e69c571c247154f619f063f62a52c5bf1df5394677d8e512651542e6498f831921398e1df88d11cc6542a993c8d5080a3d94468869b264d560e4729583119e529434a88d10d3e11ac80581371ec222a494492d29ec3560c46794a50d2a234434f846b1ec21ed409b92d328ba4a2488c885111bd529680594a51ec2239cac188cf026e4f3c46685a925fe237c3a5882b11b622a49978f3f10e63974a7e53cf91be4f3ca5295830e961d1c46e8f730e96236c19a874711ba3d844739583119e1ed43df81370fee1ff442a885311ca11ac8699237229e4c54439945d1d9e4b4c2d08e010db64b0c44f8fe511a23c6c7f883e107de3fa40ef81e729013dce46d8335119e04dca4f8f2f119216c47b992c2a79f52947b095830f6a1efc09b921911ca11ac9e788db076e0ef446f874711ba3fa4467949f026e237c79f90d925a651748118f732585408e46688df11ce4f542d891c51192459488c806d204a21dc6d188d2a1b3233ca4f81371e7e233470090d91e363dcc9ea895d2a4d3fa696a8fe9051d3cfe4678f3f0b52527c7b953cf8e96237aa52d4a5279e408aa52d4a511b61d2c46f54a5ab06233c09b94a50f7e0cd402695a7119a3cfc8b888c91e5a237aad3c1e3026e569c147945d0dfd529623588e4a79f0f0c47251719e3614248b84f23a46e43427b9cf1b0bfa3dcc79150e79bb23b22791c52f01c9536e1e190229ec3237c23295831ec2536c79188e5026e1d2c3a388db11ba568c805840521ce23427b0d4db1e46239419b84652b0604dc0f1948b11be23347b0874b0ea21d1c86888db11ba402c0268e7d279e529446483ef1f3a362aa6dd4db11bd439e87388d304ae0a3a873c8cf0c763fcc97e93d50b6216a478d88c9119a01049fa54db826e119447283370ea21d1c46e8e7d0e96236c7919583119e536c46884052016434ca4f90e70bfa52c496150e791a2101412f88cf0b62439c4648dbf01824ef46ea8f1b25f9536e09b846511ca0cdc3a388dd0e96236c7919583119e1efca6d900b21a63ee474293d50b6216a446488cd00da549c78d8f3b2421536e09b846511ca0cdc3a8874711ba39f43a588db2a4a3c8cac188cf0806536c90c83bd293e439c2fe86051d0a52c4a0288632a0645cc8c68eeb1d8247c476688a11fea4cba873d3d50b6216a446488cd052601b4a938f0b21cd3a16467949f0bfa52c496154db826e119447283370ea21d1c46e8e7d0e96236c7919583119e1eec3df900b1f72425479782911192362c2d88509093e181c29d868126113ee64678fe30082527c46488550b62181c8058ff311a6227c97f90730cfa1bfa791d583119e239409b86950d3e51244685583ab06239285ec7151d9d560eac19466a00f3f0c9cc4e7d86aa0dd41c755ad8d323ffca0685b70b623f5c819900b2b51519e80583f1113d560e46f83f1026e560ca3395ad0f7e1d2c3a388551056236c46e88cd281639f4a599007280a17fc34c869d1cb646b48a150078e96236c09b95ad28ce560c19b900b07e220ac466874711ba502c3df8e7d200e42f41db841503ce077c3a883f707f24094468825f1e46450c8d68fb9286e42cc7d794db071a0df47429471257d42f6a598855217a234420290d0a17b50142ff90d10d321a7496984491cb539f6a459007a5aa0a3c803945d298a2342ac1c8e52b06450a7b0c3c31ec1560e473887711ca0fc4ac14de787aa3b32ac1c8d32186560ca3388e51bce0cdc47395ad0f7e04dc439900b113e431446e8e7d25a61bfc85e86a511a203ac07281e9017a02ec6c390c7230e35fc6da83f911d24a3474582f51bca0e3a73ed583113e522c3da8de711ce09dc1288e5b1cfa4bc498a885111bd4bc6468886d25e2208c46f52f191a21a74a548ecf0bfe1814729852523b939f642a88deab07519c6f3813725aa0a3cac188d304a223443df94c4ab0723941f888e710ee0fec4514de7a8ce04dca2e828f28ba23944739467026e379cac1900b07e24b4c36988d32286430c8c381bd119a444c46f5583a2764b4a6f3d45d11ce519c09b8de711a61b4c9694de7826e1efc3dd95ad28ce239c4728de71192517419b87b525a61b6c369913b0dde402c1f883f9228623447a9889f218621d445794d9218e232cac193130a0a40e4331959301d639f446d80c30e364bc2ac1c8d1221e40b420695829bcf517496986db0da644ec80583f107f2450c46888d3113e430ca6c90c71bce) (q (ReplayFast.packedGroup 6 0x57640968f1b0a1614144b3953d11ba5724aec88df04ae234c12f88d10c76517496093a5262250149814ebdaa7a23741b495c92bb2517428584fb1d7a234c43b94890cb240ec7d994789d7b54f446e836909f6142c7ed95d92b92259c12880fd225a3b8c765955510ea4be44518ebd0cb2218ca5491dd0a3e148471d55dba09e162496a5311a6222282a3cd47928555766ae488d5223e259c7a7532b91464cac3e254d7a9ae234a89cc1332271433e43d90ceabab3fec85955c9ab925754aec953d11ba233478d8505025a445aaecd5c92baa233446f95d92bb6118c47395dd204a54f446e8f9d0a12232403489670a1613ec78d95ab0e96215446d91d122d6365c2fe93d50cc243c445194af10ea51e26cbc52d0a524f428b5d53d11ba3e7428488c900d2259c282850b09f63c6c6e6916b04fa14b490f85fcabbb402c44f516ba2d63732aedd5c9025a3c6c4b395c92baa2334a9e88dd1f3a142446488df2bb2576c46d80690a0a142c27d90a925825774812882329b2205c80588a3235a365caef93d50b4247ac87894fd1d9e52bc2ff8fe50bb63b8c765887d274e08f446955dfabae4bfa6cbc8c9052601a478d852d0a52011c9e887c52572239c7fd8d971f4e100ca5755dda016227aaedc781025a4b4c2c49140abb354f446e88cd1f3a142446488df00d2142c27d8f1b02a64e0446d874b2bb2118cad588e6abb323340f1812d051d5756ae48509119254f446e80690a0a3c6caea836d025a42a2aebc5fd0c0e3964a7e4fe991ce10947f455d591be20ac805889eaba721d44514de99bd23cf476454b1a9b652c2ae7d5cf11a9500ea0188deaba316246c055cf8b1241e2ae1cc7311ba37dca4d942d2b85573692e9350a01b403446a55cba07e2352ae4c8d512ce16247cc553daa7a237a81acff7206956fe46695bf265d571e3c290d0ab8b49acadb8c3b2b814b2620084031f764b22ae1d2511ded35e64648f6b1af2003c00988e8ab833bc462895371f2731ac7908f92ab7f258c9684ee79dce3b32aded2672b6935be43a8d6eab77490c9a8d1b72add533e58c93d7162d40362c48f989d0f3e1cadc51efa36e49acab791eea2f716848bd544590ee228a72bcde91bde4c12811c40521a1457e9378ff1a4d656da8f7d5b724a141ae944825720d54efe9df8a689d6b49bc9368bc524e24fe48d3d05724f54c3e98788c8a96348649075175919a46742d487fd0fee4e629f4cfd70c1154f62828f1b2a7a4fa4099917506ca52c485488cd1e2220bc8655175a7d245d48d388e704ae234c12f88d10c7654f4414945d0266259c282850b09f63c6c7878ecb2606454c77190491d6a47bc8548ff11e22432a8f7c8d30a0a3c6c1af91ef22be19844318ecf2046395c6e6942b2665469e41491a71e52234a8d3d3e92a7a20a409991750a0a3c6c12891a721523fc478890caa34f2344a2e89670a1613ec8f791a70cb2460c765915328894fa68ba88d5223e259c7a7506d84be2344747906c9f0348dc8694fef84be23447659153284954f6a9e8f111fde233441790cba1962332a9ec74722ea259c282850b09f63c6ca9e88e722363e0412b825f11a6234431d93e9209e14ac28f8dcd232e1f247438ecb0aaa41b6746906ca7d31d1c28584fb04be2344ad787c3221a4fa48364f8191aa1624998544590de465a8d0d1a1288954de8d09536a42348447c0550baa164032a9dd50b2a75511ea859446a7934f2490894cea36348448d84f7fa4223dfa7bad2111ee949668d092589ddf46847774f1daa163c72778d1a11de14d7ea85935ea4cb4684932527ba79249ea927d24f27924d427afd3c9249e3d7aadcd3c916e556de8d08c1eab6b542c64a4f099e122ca28d4d1a915ed56ce7848b2aab634f245bb54e1a7922deaab7d1a118453ede8d08c269d8f542c64b4e51aa16326280fd1a915e93d6680583f125fd500e6909402aa7b1d1cad54f7b989e30d46358f7aab4f402c1f892eea77f29ac9df95a6a6573a3499550f19192365c8784ea79d4e484a8bac7470a1223242828f1b22ea54f47ac813306ca52c48098829215223347889065228e407c72885bb1d8e3cac7db912a9eb33d642c487470a1613ecad7900b105222a2a9ec8292016227aad7c7c3221a3bfe7468ecaa2eb45d47ac4dd79eca3eec46951758b124d927accf5911aa45d423588e4a2eb1d1c28584fb2b56239c23188e4ab573f6ca97852b0f913d6646a812d25a556967fd8fa6a2030db4880538f91ce1b7c4378ff8a403024c9005251aa1630fc61d8c5518d249e47909251271e325caaf95a4a1f723340a88fbca7cf10147a152f1a09e1624a7492c0a2c307a4a72c8cf013a3d4a708ce112a2d3fae7f58ecaa6d7447c99150fd904e43f29d3d3a71e854aee04e88d303d23d0c86e922d2452378c07d92ba9c3b38745745155a09e162479a91549ef7312c7c9d50b1f253f7e466807123fd3c5e2c086fe9f1f23540f192d8a47f48fc7c74f9398ce3e4a7b1c82b114140d6466903512c64cba789cf1311a13c067808f051ec629ac5348ed11b2e3c5c4655517aa2e236a927cf09249e3f7c4698f7b1eda2cca7efcf09249e3dec9fc8b309e1346a47848af51fbe23449b593c515fd3f7e8d48f0922ee2bd29e4d3c91fbe233a8d0d1a111b653948b088dca49f2ca49275109a21223526dad3d51b45) (ReplayFast.packedGroup 6 0x4ba29dec605281a17fc9ea88c91fc601a4a9351758b424bfc0728e592469374e6e988deac1721f4451529f80824a7a6e9c8e71ba6235423188e49ba7234c6e9960b22ea352c8308aff178a239c5288f1b277a1a6434f88e51a7a23445cf88cf170a118c23089512a72493c5fb8d2119c237b489c9355242249949d691a9161656cc80385ed0fee20043fe85e5299e236c6238ae920162c9457895f11f1a2c1c46e94e11642502c5ca8f8b20b256c492a8b91248a40547db924326b646dcab78c3f18a639ec8279325223e46f478f94471f8a2ccc43d86ab0d5a18d4af194fc9cf7234c80595f111ba01c478d88cf275a2944a9c913924222fdc0758f35016e52bc8758f1f2bde42a2803c8d1119e2fdc5cf9007209e049c992911f237a39ec805889e9cf73c6c9d68ce11a423e548c58d4b1a7a494c47290611cf62bfc4738edd978a2e14927935524ca29444699539227248448d48b0b2b6620ac599924d29c22e5482c9255248a3edc40b882329f62bc45838b2720a256c45c89015248646dcab78c3f26ae20a463988dd119e0fe41fb8f1f1dba50b4a498c451dee2c847c395b9171a49d4937926b2b6e570c9288c5d18b6516416982c9251a410c0748f19281d401e78d88d1119e2944469953922724844472906101d63cd405b90eb1e3623449d68ce11a422fdc5cf8d3d11ca2bfc473882911ba01c4a57811d215257bc88f90070e96311c78f50079e36234446793ad11ce3f841fc83f7228637a491991ad25d14ef678d957d277a239423189511e9e3e6488f86d10ac2402caf888dd00e23cf2903d20f1fc2393c2ff8eb91046481a9dec8cd105623942318f990f724ef490790090ffa401a8bac8e708ba2392b05c8e72c161174472560b91ce582c46a846311c9582e6e988d31e362394b0588cd10564a0446d83391bda55f40728fe322ea579a6f6c8cd0d3e579e41590eb119d582e6e988d311ca239c23084632c163d3c36888d12bce55f478d900b083a37b48bd80e527e2433ca7e53f19fc617f4a4f85ff0b66236c940874b102e481c7f055e7aafa3c6c6f688ceac17239c47289510d321a7c46788d308c6374c230960b209e4c9488f91bd15fe29444689539227248445fb8b9f1e364eb469e8ce11a42402caf887c10e96311c8758f1f919e0fdc8d48b0b2b662f145c2924f26aa49944698d4b1056208c59994931e3e49345928af129c241445838b952b6241645c89255202a49149218fb7236e4d6cab78c3f18a6511a8ded1bd11a1582e34f88cf0d32234478d8deda01610741fc94672be2420481288dd06b201c408e90a91bda582c7ec4dd391ce374c22e88e49ba7234c78d8dd3209e04b4097812b11aa4d947cd9325119e23942f785f90bee1a642f388d120160fe41fb95f12bce4fc444f882b119a05447a992a703da23740389025104648bc7d8818b03ba3eb4821943101824a34a578ee5289653dc87488db1fc238ac85892af1c7e3abc97b8eceabcf1a6446795e7119a537441594b4abcf57c446e88d1119e3c6c0388151083610747a981ed0f821d2c46d804d2ae2030410f94af033a0774a7b9025113d374e78d8dd320c22394a8488db01ca4a040cc8195245d374e46988e71e362394231950908c2235446d88011e7e4a043a588dd1056208c40b8fd91fc223340388dd3119e1a7caf38eaf1d9e402c8bd4f3d91a24b048548f3d295e0da41ac960f86564202af3c8db25623f8c25094992bc1374e41588cd00e24e4c0cc92c12152374caf380eeac1b1dec9e8560b9f064afab04cf4f12d24c926cac7471b29581e3c09140a1ef23340389517203243dab02c8291f62237411e92c0abeb43ac46754dd919a20acaf894dd11ba57d497356038fea3f82a69cf3529a5511e46783f707f23e545c286d32316494ca2395b724d649bc93a8b8d2b723e1c5908b1929261ab44118fc4a88f31cc7c2942d1dee2374a9f9446ac033ddc90855ff8e964a54afeceaf25cb4b944aa92b0abf7516492855f58d5a57d289ccf6f227157e62b292d12bde1ab4451529da35a4a72afbce231d9957d69948481265d57ce14194d9113d57c6414889eaa27237441c9512abdf15849925447ab86511c76655ed9bb6545aaf5cb211d0e2e32a3bc42928ed578646d92b12bc24b929efc8cd1052237403888171046529c917939327aa055492392ff1dd23b3c31e88d12252102c9ef55e9919a0ee41df9565a48e5592af3cd91295d579678d93d512ba4fd2af1c47d25ed57864aa8e2b256d365e854836906b237348809080a8e71d2c9608dcd11ba20a491855dd9fb65772a0fd41f016e51ca8b5c0eb083243728e8c1b71d9956ae2b094789f3b20e445055dd91ce446498a887510de3b2a71dc8e507de44b2a3cc4ff0a263ece7ed95349fdf239c2188d72a74b44ec8c892fea2030cac198912c9d7b55fc01f833129d13b76a9f8edd22e141167ba9044a34f469c8d75045a35e41148d3d1a724e144e67bb8f79150a54f68508f04a06b40d44665277a4ee3b1aaeccf752089572647295c92bb21424282953d11ba3c6c464812d20255726aec812d0a121414a9e95d92b92239c78d88dd119201a489c90a91d7a4b02988c0451e595726aec95c904be234412b8f1b0a0a54f446e8509119201a489c945d12ce142c27d93112026440482793a51d963fbc3bd87c4a623)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cf67a7957d1ef6447c79e52f191ca253c46794452016463caf9809d11be51e447283f9082657c446e807122124bc44738f9b04d21a6491680fb06b244129d3cb1903662c5a914c1e9223e1b4c913918724524e9c7098fbaa21357cc8c7900b119e07a420983f922121604a1b88a3235a4c9436d9229a23e4f6c91490dca213233ca2283f9083a104ca3c9161013a57cc8059109209e378c8404f7b8da23d3a8b0d161119d3c0e46d8c471e063dea94ec3f9119d57e63689608a88b57cc80751b3971a2c1c8d953318ef61dfc76554c7902e53f2a23c7fd0b6e17f2a3fd3d502be42fc46487fd093e51fa79fc8df10023cfa9cac8cf11a607a41348f43272a0fdc2179128aa572e14927935524ca30fc9ab88db188a54aca235395919e234ca0481e9230e3d0c1fb81ad272957ce8c7900b119e57cc23388e4a803234ca0088cea31f235409688cf11ca119ca6c900b113d50060f49401202d56e6629952b188d3e267c495b8a3fb16047cc54cba9964b029dbc747276e45228d1cfdb23453f767ee8e8f23fa4c027eac8751141454e473851722a63f6c7ea4e51a54e08747895279a4f23942763d2451f6d36be96d83dd1b5d3e4e6258f92aa435484464549ba936494291fc7810afa450272fc8b112d61f229dac8c9119a4ed42668e5eab6b365cada514591a244a48a28ecc9f23319c7c8923f1d8d4cb6055815922b9397e72f932c9c4f576482b5169a2d2389c8c75239919a4cbc9cc9238a9ff0304a7f552d919201a49c05479a01651e446688e508ce426c44f5159a2b23b22790c77d28e93e167c28f212a5a31a2afdc8dd18e657ea91cd239230d365e46f874b0ff6483aa3cd47911ca43ac6cb54c3a65e237c4668f150c26530aa69c8b50f8546ce5908e86ab6b237c84690baa4cf3bc4a9b8c5118ce31847c892671d8f3b1cada91b2a76f22ec3e14d97919a23548c9900b1f6941e646a85890d4241e2a3cc8cd1056237a810c8d50d264082b01c8df0e96580a994c8cd26522564997550792e64c929e3d1011b9957b690c95eca85b50b476f93c6abdf16042638572abff57fc46d5193a32657bc472846720165724467889f025a5362952d30b254a541a94cd113119957be8c988d50d4a16247cc4dd3a7aa181a8c9c8e5232604b42338dd32bde396c8d688a11146536432e88ceabdf04b434f95ee9ba723948c984671ba6396c8d6900b1145374e472919308d604b46e9929928f257be46794d921d551e62b08f1b0a1a51e471895ef11914a66472919311be0a04233812d1ba64a6478d8d9711a24edc46692bb01ca534c026819511b648bc94054d39e3604b447288df257603947f194d3119e578ca6c88db008223248059107298d4aee19c910128e6236aa69c8df2972200446d93df29a64ef29dbcd9711a223948c988df08ce04b46e98f1b276e426c46d9509067203947f18041119216aca6094d390e622826cbd29911ca464c233812d11be3c6c4728d972016227a8c9d1931ba6235446886db0d323d3a822cf052089441e4398817114d464e8c988e51ba64a64805894f0826107488394d2a21307a446a91090d324c94ac286d3257544260f488d522124cc4ac286db257748b4ab081c32575441e82788cf07f207a446a957d264a1a64ac286d327b6437491491ad1145534e46783f903d23c6c80b88d51e6a420489694d31bc61584a1b9143235a441c88f93249bc73cd489681e927ba37346f181c3288a4baaa69c8cf07f23cd48968f1b202e380c9ea81e9119a534c2b295f91df64b4445188352539534ea698ffd11b9464e8c9904f26c9464e46a869f1ba6464c46886db1e9d464e46a869f1ba6464c36d8f4ea3273c6c47291932c1e019c46485b111aa56b46e992990d3e402c46f8d972b963d3c7e993a522d60304870922707de227a870d1ad086a2292b07cf1b11ca56b494c90a91b9a03ec0798dbf1b963b226dfcdbf2c1d464e47295ad11aa1a7c8058dd325323c6c46685a91e9e3f4c36d93a522d603048c9882b11bd464e8c98f1121c2227aad6c56126c9365e414882b11ba23340388d96abdf418446d804101c94a664698dd310ee10fc80588a29cf736cc46e54cf919e23440f4826921ba3d0c8de83f9245210c4a4753bd8ffa53f47eb9234a7bf205ca0293df2779374e4738dd311ca118c22e8951299e235473d88cf2532413c7cd93250d32447c46881e921ba0fe4060928d225a10c486386b122854a6646788d511ca3c6c94c85612bde3e6488f897311a207a479a83f9228644b48d686b1218d4a6647288cf11be4bc44689299221657d40a89604a5331a6447288df2bc6236c19c929901ca23247f195ad201643acad4940527bf48d4a7e52f1919e402c1fc95f129a62372af1c8df10021d2c79f947311ba44040388d9727d6234434c92069cf7239c472845d1cf6402c44f4e7b91ce239423188df26ca158446a869f2afa374c22e94cf1e36205c41488dd1c02365c96090a911a203cc8809405295e39ec46d9509277a4864a7e92352bd939ee47388e511be117441488dd08c64d942b088d50d3e55f478d8dd3299e380485483692582440407d8d9711a23d3c73d900b2bc64bc40cc93deabc7200490b8fe49cf7237c8059112a99f237c466882b2016227aaf6d5ed01d9401e7dd8ecd085e461a9dec829280a4ef446e4ded9d16) (ReplayFast.packedGroup 6 0x237c46a8f37113d44ae80588cf11be4d342c488d51e6e227aafac3331b29552eaa5934d119e237cafa8f371f3157d6afa88e49e6f522c9c9554b91be200446d88e5269a233c827954b067216248b7554ba09e4d3446788df1002236c3fe85fb0be6234c8c788d525aa552c8388f37291655440c888e72256237497391d5013a3d4c11992c0a257233446f88cf0e8e44ac6d99533283a3c6c05593b4a83b233c7a9900b283a39429a6c8e5269a237c46788d325224bc46e988d1299e4fb4473900b07ee0fe4701882910562374466807122aa48a49924dd391be234c94888cf013a4bc46e98e03105220ac46e88cd255a04b4a83547fa09e160495d80e49c07402c44f4dd3a522402c46988df25e21a649a6889f245e50146e95291919e027446988df231e233c9a6929111a247dc35290171c06402c1fc947f25314a4634e934d231e4a44806812d051d4de69bc84dca5234a449a6918f2bb6447ca6253b3a9fa4eca948d34d231e235409692d4a69b233c04e88e5119e234c9a688d103d23d4c70188df07f24a449b5882b119a06f4ab188d311be20ac46688cf10522374038915504a2447c992536ba016227aab1d5632ac248b2948d34d11a2234c46a918f025a5152a3fc8d311a207a42c4947f252209449b5534d919e027447288df119e234c9a692f10d3257cc41494051056205c46e88cd00e24d0c9e592ad9fc652cc072940b26fa0cdc46d92ad22814d0ea6085ff27aa2004a7e88db0b464a7aaf9d00b113d4bc646788d51cb604b486194d92016229a9a6c69d269a4032964d2c911a54d369a6900b119e09fca6c889ea69b23548c7934d025a3cda9a6c8cf11aa09cca6c90eaa2b72344472840d22b64342808c18525214fb68c7812d27d94a4646895631e85369e01d80e4aa0f235482795072af9558e469840d081644b4ab18da726754ab62c0904f0d320ce488088db2582373446e80670e86232491892ad2966207441992911fae40429bed37d269951161fb88cea6bf560c3e554979b9a525c85453079d9254fcafd529fa53e2322a72c8cf29ca07b4983522991a24d8491454cf91a21014a6754d5986a3194625927718c23bf4ade94d526bd463e8c7944525e22344af9869926861b6c473845d11c958162c09604a88b511446f88cf28f2027476e815124962394a84841d11b603949408199245d492e97888d1231e1a64abe4f1d9e3a492a9afd35f24953c267848f8cab6756cc7c6524d9e124932adbd5b3249946a68d48b0c9efb46a4585501fa03e2c2a7bacf751ef9414e82995b69deb3bd47db4ef39de655ba7c6cf8d29c1493692694e09f173e2cad85051a0a256c27bccf7924213d5e7ab88d29be737ccae15473a8e6232ab02d605119545562c09154a1e31bfc9695207a40e237a803d00711a5514e41194529ef73dec46a515da2ba233a811d02311c945ee8bd88ce9c1737c470555498fea5522a73d4e711a94a163d79284ac13582446a5519904654626c6cd8d21e1370e6c68dc2a22f445c4654edda31e57cc97888d10d323dec46988cf288a0274a3c88e51dba4f7c8fe95e2a7bf4bc48c788df11a21a6480588cf288a027476e88e511b60ce407293df113d3b768c792f111a21a64abe52f1a5e2253c47252f191ca4bc48c795f30b024c9476e910927093b76805889f11ca237c4679445013a3b749229393083a06640725245abe62fdc8c788df25e216047cc8699173e2e1480588a3264a51e4467944511ca239c4a894cf0d622f148898b330d5a2c64784924d29c22e5482c9255248a3edc44f88232b5253ec80f953914a244e49088af1161a2c9482895b11722405492191b72ade57c446e911f237a3b7479a94af232634f46a58f952316494c038809d275a2bfc583953914a244e4908846119c2409446783f9083a378ca9580e501d6012c6c2944a9dbb51e446788e5231e57cc46f92f10b023e6434c88e712a2533c230900b114646b444f90252be223740389325025604440858edd253a4e4c0c581dd208650c4a7b928d26820e0c3e14eddabe62fdc5c2918f2016237c97891131666227c41195a929f6407ca228a512a723dbc0858a691e0a3de49088af1161a56cc92694e1172a16047cc8699173e4164451932528f2233c47288e712a2533c3588bc524aa49147db86ad16322c9482895b11722405492191b72ade049c8c9911f237a34f46a58f952316494caf8809d275a2bfc583952b978a11846708d2111ba352c467841d2a563b74a0554cfa99e234a978c8e5129e4bc446988e511be57cc8c7900b2be223747bb904f1e7a1b4c9924f77a8f201c44679445013a42a41ac8369083a420279ec8cf288a4bc446988e511ce25448c794792be6027446f900b2be223740388f3d0d32413c992911f237a04ac9d683f7083a106c1fc8f7715fe17e4ab888db0e964a047f093932466062c82180c1251a52bc8828def1bd955c64679445013a51e40a88f5311ce237403893ad11be0134ab880c1251a087ca57819d220a07746f78e8b28964ba49198f389eef239c467944525e2234c4728951231e51e4af9809d11be402caf888dd00e23cf434c904f264a447c8de841d024e2fdc5cf8f952316352c69e925308c233846908a512a723dbc5428f7724224eb48c98de32816227c76ecf1f1dba3c846234de39a42236c6228f1f2501)) (q (ReplayFast.packedGroup 6 0x4ccc98e863b10ee5652710d00b1c415656aca88e69c4323344728e21231e55fc19b93f70e9648c4854557f9c42078c80780e52afe1d2c0cb88c91ba23f1446886931ef6234c71d8fe7246242a271dd3d71c76227a7e2d00f01ca065ca7c90d11ba24cf43fa87fb2afe23243a580eb2176408cad0840b0442239c41d939d2436489c7e2923121513f1680792231f8a4b12913d00f0c86234c91394d707ea3eea7e2c3f707f23f14a424e21925a07740f281e3204a20a47d888dd037e4f5c6bf8e2121524fdc19b8da701d636846c388e9257e36ec1c753f78e963f62710d00f06da0d641b494e9032e06246e894af225a36446cc88d3208652247a788e70d2656529ebd2c127ae1d2c7ec554d9b9a55348544df7a322234aabcc7472af23b048a451d38f361e5c7d3960984d2239a731d067222d43d6a4f80e4a97720a49179069297557e631d92fca31f111c44f544180ce23247889440aa531a74a9493b29f8b21dc7e2534d900217f27ded3d51f79458634c8f7aa61f1784981548591a6102c2068fbb29093afe9c688dc9f2b078ca0c5403a8063e528c5d18b1f293d9e7b38f949bff233496d92dd1bfe3afa9ebc36300e20472773cee727ad366e6cd930ea01f233c80783f111c93cde46f882b25013e867d088dea8df4a7c46e52418b0242a26eec87b115137666ec8ddd260946ae8d59240aa6f4c543d99148a2bf457c983cc47187e314c7c28c3b2a7e4c1a778cef12a6d403e467900f243251bc79b88e529b6237c8b09393031e3ec47f0819729164d348c78415083e57e487a8e63223e4c94b0491d29cc70efc7318df71c424fdaafcc6d12bf24c948e9d04f23a5403e8b08f37119e403c9c988dea01f403c46688cf1e6e05448b088e5253a522c9a6946f231e4d4c82793cb264a25cc7b288d121a24df4717809d28de4d3436988e71eca233c8c78f5303da1f148a1909f235a46e29a9d00f119a4d344678f3702a2458446f8fb1104623941fb8fad037e20a446e929d291651bc8c790f511ce4d4c04e95091ba23d4c46d9143254e09043a591ad20221b447b2911f260a462484b943b0f91404680894cb26654d4e467934d28de23948b08f372916403c46690f511ce0fdc0a888df1f624a748c7858926a6582499388d1223e4344ae38e2f25e2025c106915b1e863b248948dab085a3eba978c8e71e6e4a744678151231e3d4c8a187c503da46b484f9304a1eb21dc8a1500fa2c220ac46f5161919e519c47253538d364d4aaffc8db0fea57fa983cf03260d51be46a812d11ca235446794d928cd3cde472934d1e6e51bc46f9161119e403c87a881710522374978922f00e2409441588d11fbe5114411900d2236463c1fc820b228646b479a904f264a447cace8f42a237233c43b9142a01b233c806934ca1eb43ac467500f919a237c41590eb119d45864679161025a53628b0d467119d403620288e710ee450a978cf3711a2233ca3788df25e24d3480595f111ba40348b0900f013a4eb41fc8a5121ea54e45fb8823102e01c45cf8aff231e228c43b91ad11ce10146908f35209e04bc9928ce10d5e446c35891b91a7a29ac8de943b1e0a54d47bc8c471e3d3cd679b88d1269a21dc4738405235a233ca3788df201e02748c78f3529ca404488d91b9237a37a4a6454e591a2233c79a809d258242a46f294af21024a34a728dc303da0ce49ea959511b63cc44008602a2c309fca6c500da8ce233a978d00b22262332a37c8cf11aa51bc09694d8a1eb4d8c7b78a6b14d203fc87a546f91aa3cdc468934d025a5124473900b28dd4e9e57f8b2124d24e9c70e95d89c33237470c83d923fd3cde9a688cf1e6e1a6436886ff1e9e413ca6c94669e6f233c46a8f37025a536279bd467119d4d3647288cf269a237c79b939325e2403446988d122c2233c46988d1265a23240f493d502a2056c466907b1df62374788915522164c94ac29328a217233c0ad815111a6234499688c903d20944994500da5e21a648064f3791ca4bc49a688df11a63cdc468916111a2234c46793d502a22334415907b28d623748aa910b223e0944992510b919e056c0a888d311a24cb446481e926513cde9788699201940462c09324a5e32394467934d25e2027480852f191a6403434e92f0aa970bdc1c7500da69a237c46788d3201a2344aa5882b119a05448b0554ba016227a994c8d329f24ca48c381b703764512808c8d111a62354128918f119e47dc0f4915d07ee0fe4808500da69a237c46788d3201a0274978954b10563cdc466815122163e648279604aa97239446988cf269a403404e92f12a96237c8c791d51f321bfcabe95852a120a3c46d874b244947569a688cf201a0274aa588df209e542446d874b241d403680691d511ca233c8c7934d26fa1e0446d83f907ee55cc4b588df11a64b9c466912b2646561436d88e72a4a100c9648fbb08624562895c8cf269a463c46988df23aa4df4472878111b655cc1e183f725ce23340a881e32256237403892dd1f76384c026819ca257237c80595f0a5cf402c889500d919e237c9a688d51e6e402c44f51d5a016475480688cf269a23340a892e72a96239489588df11a6463c79b81e32962423c46e807125b63eac90783df0e96236c026833921ee0672847c7471b2a21843e588a7026622c484751d5a226237a973d34d119e) (ReplayFast.packedGroup 6 0x3dce03892dd1ee64b6a810d02111c93f4e78881cb1df5408680785a92042403c7e988d10d26422c8c9846308ce239c88986db10c62194a46918d0c7a18fcaee5021a01e3f4c468908b2042239c22e9113291a55827e9d08b10563f4c896846308ce548a896cfd3225a422c8c9882b207e3d3c473845d1142444c355948d23193f4e8458fd308ce402c8894fd3a01e44b44698fd32116464c89090a728f220ac83c8f991f361604918955901d6461c06081c5292d44b634f900ea14f429c845882b225a118c2338f2911cd44b6853809d2116464c415912d0da6239c22e900b114a1aac962512da01e1a7c7a750a7a14e44b44685559886a5562853c09d2ac1577684695dcaac3422c80791930d2655b2896d08b225a239c22e900b222544b6896908b04f6558485386db2a6d5586845846704f6234c8c9882b201e043c45091ad218e1a7c8905537a116118c04e91931056403c349947d231a1bfc43186850c7a4234a9b512d91a6422c8c9882b201e4084896911f214e110408788a1235a431c34f9120a14f234c48e908b232651e4415900f214e1a7c890512da01e1a7c7a750a7a14e53fea7f88d0a14f026c464809f11a6429c8969561234a07148f1508ba01e1a7cabe900b201e422ca3e94b10b5251cc0728fe3233a4d3446d882b22dd422e80785a9201620acae4908b113d52c6a39900b1056403ca58921528fa2324a8485b911b6544c9b68fcd2152455c91195ee9f9b0db488954b1a8e6402c415900f29623f342dc88c911523f2c46d93111d4e45227e5c82b201e1d2c85d8ea79d4e3b047e54fcda01e20acae4900b21d64b0aa39d00b201e51cc2d4833726fa3f3419c947d11b653a49fb880111924194aa64fcda8e6403c7e6833911b551ce805900f28e6573c19b833920c251f446d93f70b52236c415900f1bca2324a8c95132bfe4e6488b9112ab9f51cc805882b201e57243c295cf0b12574437f932111ce447c7b288d11f2a581c9ea85bb0b4a16e4464803f29f2236c19983271b2a2374149952d00d23c2c9bf94af1bd6395c95e8f61258d53e6a7c9080ac0f19cc353932ea8e7402c41588d328e64df4b03833706620ce4195947d2202236c3a593f727ba373496091511e22237475091131df64a6c077835b27aa1c0c7648d9320b9581e2c483370672581c46d4de5a0ca026c6e690a91bca3af2a39c8d310560cdc198833920c20cac880947311b548c6415833911b61e0c19b833106564404a39d3f728e61d2c047809b246253c4a8988c8a103360c85d4dcfa01e1a7c6e78f1b013a026c84088c89b9f403c34f8dcf22ea4864a4f93bd20c203928bad00f22ea3c6c04e809b242e23228bacdcf277a418447288cd22ea490473188c900823cb2731d00b1cc549064728dcf22ea4904805916e9b9f403c46d874b1b9e026c464809d1e36485e34f85b12ad9373e46d880111b6483c80788231b9e1a7c9de9061242e481a6e7cdcf201e234434988e5277a4184072949d2016233441488dd00e243446e880eb1ef6234ca4b9223232a48bc2c095669ef7403c4688693246e20a446e8f650c763dec8cb81e3017252bca5d4dcfa77a4184072949d21a248dc466882911ba01c46e89025009203ac8079023016e239ca57811d22ae373c4698dc90c86423484e4dcf919a237403880fb1b9e07740d08fdea77b403c9de8f1b013a026c464869f0b6255b2840c5b12ad94ef69de908111ca35fc19c88cd29de48648058e6311924cf60208f2c9cc7403c34f8747113e43ac73188dca9df23946bf900f0d3e0ce4a4f80e4a77b35fc80791751e36027404d88c90b621a7cab65081a01e1a7c8408f1b013a026c46485b12ad942064728d7f21024904805916f867245bc464804101c945be90c900f0d3e45bc46892190672374407293bd231e22a444f90eb10f60fbc83394eea2df45bc80785b10d3e0ce4a5990d1080a239c45490eb10e6577a920d081241d45be19c900f2a1245bc90a8f1b1192402c34f85b125854206807869f22ea3c6c04e809b119216c4ab6517591ca0ce4466900f1052237434f8071102e43d4a7e900b22ea5364840936506b24902840c33907f2039484093bd11a143d687a900e9aff236c4008d7f267a236a6bfc8db0e9635fc04e809b119257f480588171e36236c90d900ea5cb4b9446d55fd8d3e403a90dd2c324361fd4afe8fe0a17b42f476554e98d3e16c4250934ca93b065c0c9922ea7af200480790251052205c41194051fca528446e94ed281a3f8c77493d523d6232495b829d1f7535fe46688db1afe23949eb880126794f5e46d8801201e1a7c41488171046237403893d7293a42a49fb83370e96485c903549d91b62004807874b06b20da4a4e94e90b423f8c76793b10bfd35fe8058d7f119a50ac0389440a85750ac6bf8e2111ca403c46690a927ee0cdc3a5958101d6039491188c92a323f9c91593d502a205540a5819320d246549628dd12312449446894f9246e239cad0840b04423b3491394a7211a4f8a915d22b113d50ae805918f1aff3884472900f119a40949178829104605540a5815311ba23240388fdf27ae35fca1590a927ee143419b8da701d603946d081932312402c8ca88d12b42102c11091452712388c6c392bea85705548078de506d253a40c981871ba252bc896942b1b22366446990431f5a))) (q (q (ReplayFast.packedGroup 6 0x236a8fececd1c123d0c36d94c4a03755e446586a5203552ae30a94aaa17b4c944b98f98ab7330fcadc53e7a7ce2342896c8e72afa1a6489688cb217a47f42c08f172bea4a1446d8dcf27e620ac805889e9b9f0ce436888d3223e232c34c94fd2016434ca92938d1b9e4fbc1fb840311ba0fe4a058fbb28c642ba9f9c8e7225a47f49f988cb217a1a64a8c8581250a236c19c8fe31c6e4b3478d80e504fe4a548128829280a2374302940d2ac14a56805889e9c6f44b447388cb217a47f434c95190b023c5c36893f32bea4a1446d8fe31c6e4a5471a84970ba618149ea9367113e228485393731eba39d47368e932b5e4c4c3a38f1b27ea23729b9c8db0672224c44a937326ea4d143a3959b221a39e43c35367a25a232c34c8f170da220a446e934527ea135c78d93672556402c4518dcf1d263d7294ad5191c6e44b447388cb217a47f434c93f32bea4a1446d8fe3252a20a4a0288dd0c0a50349ea84af27ea12c478d93711fb24d1294ad00b113d4a1646586991e2e1b6436b85812a322004250953522821e0c253849b11924a14788929520fe39a44758fd9269609fc9409025280a3f0283fc74b10023f827e0cfc129d54a56415929520fd57d6466882b2016227a94ace6925294fce46586991e2e1b6436b85812a32127c25484a50932232446d804727e61e14afa93d311ba23ac7ec85052382233c466882b21d53f667338e2d255547064648f1b0a0a47049fa53f3aa3212a446d849f1192232c34c957d27e63f641db83bd201636d27eed025105620a446688dd2b8f3eec03693189b6b1a6478b86d111a64e3444f911311ba4094a0288cd00da36d43024fd9893e232425488db008e232c2c086991e5a3f6488687c30a5a1dfcae392ab246e10148058fdd280a227a9f9c49f119212a446d80471196160490c94fd0bd2402c8698f2d114648dc2028fd9221a1f0c9f9877f1dfd47f6a8c833723fa55d490c900b1e5e3afaac4d025105620a4ac455758d3244b446591fd2aea1b444699519066e3f1c25488db093e232402386d90dae46648759025105620a446688dd208e3cbc80c829307ee0edc7425199893e232424c93d502be516c4669587280a41fc3a0920e9f8f232ca8c86992aea1b6436b857b119e1414a41931323be479c7168ecf241621043a08fe0a3fb546419b88e7225a232c85e957d0d323f8cac780e51e3647f47e388cf23be479c8768953119246640528e7d1f06160478b95d7223e234c7f0906f279a4bb42188d8a9cfb1a64ac788e71e2e560c9a38fe1105241bc46e93cd1cfa362a7e3c3372b1e3f1ca0290eaa3fb0cdc7f186992b1e039478d896129fa402c86988db23be0fe49c68d8b11ba0bdc73e50bd8d3216047cc51e7919e16cc8f3557d8d3255f485e88e708c647f285ec6990db63c5aabed57d11954ecea2385a327655466a8c869925ca40cc805938d11ba227c97288cf217a23344119405276617fc2d188012816236a972c5a10b664eca85ec59f0b5a4ecaa8cc6992981411e03688c90af6411aa84c8e710ee450a8c7d00b231d561e4158efaa14b1b4c2c086fe9e9718ec468825f1e9543d688f86db0da6501c46855ed81be43429c5c8e506564e2a6cbc8df104e365a9ebd01d21fd52be19b88e4abe33f8c29980e49b9b127c02388c89cf70f8473d51db8b42476aaebc6d129893fae473863d0c7e42347f552bba016567c961547fab3e4bf2797c49f0952232446d80471e5d582e59095d91611375e2058dd6a42b402cacf8fb4a73f20049cf4ddd83f2431aabcd57d11bd474690291d0a25b55f446f521fa7aa16c494f53939e360274961548986da522294bc339252d373e8d691d7114550868078f1b013a5082853d1ad23ae2282a91cf651f5d389e93a9273173e49ec8bb8e26a0430cdc472533f8c864cfaabed00f0d3e55f2b01c83f2c0555f6abe88e520422334a9190a71b9e559c9c990eaaa47408446690a71b9e559c805952323264b0c9ea922f243e119c44f521fa01e429c9b255239b9e408446690a7201e4d94a9186fe9b9f429c80793651b9e53648754dcfa01e429c9b2900b1b9e464c14084672586487c812889e9b9f403c81088cd2016373cae48f9f25fa4b0c464912d1ca64f542d980670136236c94f88dd10521d1cabc90091d9d429e4729021119a16242c090a711a6377490a88c92c16464c805900f0b624b0c0a8809d21d648bc0cc947ea42b485404d92ba9bbb582c8c9900b201e377446485b1258619cc04e94b32bae205c8754ddda042233485388d32c1616242c0900b00ce026c6ee90a91b9a4aecaf8889f01f603cc46e94af1b7e23449eb88db008257b487a50a7a14e23926eec4412151429e853960b0b12402c6ee88c9201e464c85285b12b0e4b0c04e894f2a1254626eed0a72c16162420e9214a14f2394b0591932016403c85388c90b624b0c339809d2966575c40b8ddca14f162404d90a701ca3f8c02088db0e96200490350a7883a582e2c490211b9d546686788db0e965464b0590a71d9e42f43fa92e4a14f1454790560bac1642c285ec8a32b5221f485e518d8c7a169c8c64f73919a01c4a5392471ee557d69be95f49e9f053c0b28ecca07f4f540a8918caa47447c9cb51a391ce190c32291a2a25b1d2ca465561a8e22322a46c8010952481a7b9cf731199422e2f991c522c9) (ReplayFast.packedGroup 6 0x40e4a0b92c4a803232c3a184d123f547961ab8ec8a84744347aa523b919e232c28690af259a4e0c91d5143910a40ea6fec8cb0e8e424c88687c30f2e40e2a62d3db11c94f3e46f8747279d48163be9140a6f71a7c46793db11c9551eaa388d29bcf0f6c6f3502989fe488c28981372a5d5506a4c95409f8700fc0a9819ca9331344264949911994ebe9d788cd1f8640d681a8e992051469e4698bc727f2469a9b0d00b08764d82ae2d1af24da5712822c8dd05ee41129ffc8cb27fe4deaa5ec4f9297953ce25494f2a95752ac9025397a72e232aa3bd47711a5411646e836127813b467b796011efa2c948288b91202a490c9a88af1160e2c847438b8d24ea49bc7f88c3b249a2e5482c92551d8e493c92b9265187e4d5cadc8f851e0657047689044a72f472c96752eda0de4bb285ac6d30dfd57de8e495f7216950f66d88f4ca8eb51d48e54eb5a4de3ad45e3953d2bb13bb677688caa7b7237cabc88cb0b0243ac41588cd07e255e49ed900b271a50f49cb86ff0d4a294434f94c51bfa09fc14082771a420fc446588dd21d6205c41194fb10562ccc8128b8511a22bfc54183f907ee402c8a191ad28464794857931311923c6ca0d919b2802405c9539102a3cb46b44688d4b23ca50dc46981e929fe51828f2d1ad173e23448f296011efa56dc5ca905929262c948288b91202a496c5788b0716423a1c5c6927524ba3bd4927925f24b254e469e88e7231642cc202942d24a650ec8de8ef7226e3384a9a87c511b6311c9be952526b6373c85086c31e0a2f14aec926f20ae3bcc93d930724e2414aa11c3f11046205c46883f907ee402c9ea815f0426082c4649401296650dc47390b3080a50ec8de8f33226e508c3014dfda72e0fc4abc88cb287a53145cf86ff0d3e2e1457f8a8307f223443528a5123ca58047be93db20164e34875882b166656dc5ca905907ee208ca498b2520a22e4480a925b102e53ec5788b0716423a1c5c6927524ba3bd4927925f24b254e4ac48dfd1192082c0a69143215e35d48d694ff1e02576482b8eb524f63bcc9388c3f26ae4a1c6709461286e239c23193e728315186a3088d2a7cf46b469e88d11a9610149f391bd21ba54fc06a958d224650dc3618e0923162f1476692531a42414c6f9528788d604dc1474dfda72e0fc4a6288d127b6402c812882b2b1242ac97088c91e2237f423581371aea0a3a6fed39707e255e446586ff0d3e531446893db07ee402c7338dfd228638f46ba850f202e3d4c9d691ad2b5e234c943874b286e236ca84833908c6448ca4a8faea87b4e5ca62939707e21bfc46890eb20164f6ca45869f287a11ac09b8d75051d50f61f890eb1056402c9c688dd27b6522c4668151204a50f44648f271e2255e44658e671bfa450c71e850f22ba3d4cad788d3250e1d2c46d950908c6568a9cbd0eb272e46b48a15397a72e1b4c46986db11a244ec9ed94d308d620ac466911f07ee43d48c38dd7035a47f419b90d0a72f4e5c9ed94d308d60fc440b911f07f2239c89688d1080a450c8d690b3237a44da9cbd3db29a611ac41588cd223e04dc9cb54d387e220ac4668823102e40949ed86ef223e402c9c688dd2af2232c1fb9143235a534c473846328121b4489688d31af63c9cab3815111923c449048e4721f638f42878ee91c1e56bc767819d10aa168c02793e8a8134f6ca6988e708c60fc4abc9143235a20ac4669025223e402c9c688dd07f20fdc468840521663ebca0488d30d5e42bc96788c91e22466c6d5904d27ce37640f68ec9213e43943e1540991a21ac40f491872812382c80354d387e2450c8d6882b119a208c40b93db0dde447c805938d11ba0fdc36d913b0da643d4a6988b511a2234c8c3874b0f8a3eec0d68dd711b64df477491fd1e863b3c80e8e15246a545a9edc3f120164f6c88988dea7b723349ed88e71f5255e446593252276447c36d86d311a60fe48a191ad218e4d94a7f941b221e51a2a69d4d322854f6e7d48bf707e255e44658a831a960fe41fb900b27b6104c2308d3d19c2237c690938d2226227c8a195a911ba23345998823292650b4a7d924d1ebe42f457f957d264a4d9480f88d1173e447c45b8b8520362c948c58b9514a241449299059237a47945c88ef724be580480a926515e2496c5838ec716423a1c5c6927524ba4d4461f935725d21d2c46d930728163fc4857926f0d5e2f1a974d1bd116e23448d688dd119633843e1910d1d1a50ec974951d215e514435794131e422f1c8af551d91be2324a0580a311b6547440092331fc142f61f8900b2af24f6c23088df222623349c688dd2286106c20e84131f520fe41fb932526ca447c45b90bd1f3223442fc93950d5e458495590af1e362324a8e803f24663cb47f053dba7b60fc4abc9285228646b47d483f907ee402c992911f116e4c1446f938d2226237446690bd11a250eca9a87c511b64df4a92940b215e1abc6e7c8d3280e07a480353db9f52101485e88d0a50b3ea485e8fa907f20fdc4688405250a2344992911f22761b4c9ed90dd11a65634218928ca50b4a1488f88d1080a0fe48de91371f4e46b48a15285a64a3ea6abc858111955296a5288cca3372334036919aabeb12a4727537ba6f64b3a8b0d1ad2af2232c2c088e7264a458488f86af25d242bca1d940b2be9548e88f9522a40b48147d455f5aa6a)) (q (ReplayFast.packedGroup 6 0x3b06a8c8ec129463ba47ee900b113d3f769ea95190b62232446f88291fba23741fb806d23214fde9fb81e311ca4dec13f82812b1a44b4a8c88df10024df42d888c90b4216cc4688977291a3f8490394bf238a41bc7f180c11fde449a9fbd58d1b36078c9ea88e526f609fcac6912d2a3216c446485a111be077c0f3827729fa528c9ed93f7201644dc8c8d00b271a237446d95190b622324abc88cb26f6487c78d80a526c2228c97e91910d7a53fca3092a8a7ef2344abc88cb11be4dec79f93f711ba01b4810874b240d408646e8ee911be3f8c2549135204237041aa94bf0e9650c480490251fba40f48745519a7b6233a896c8df225a17c4a8c8d9ba01656a2896d5791196237c760912d0db63c5a760c8df102e459476088a0a73b55e44658339066e4fdc46d558d91ca470c13f828104ee563487888db273a239c9bd900b088a4f6c2d888c907da16a421293d5067254946cd8d8d9f764c626c0cf472a4a401a878c8df10021d2c907558d91be470c40b93d50b62528c4648ee907da3f729ced39d2386237c9ea85b10b4223241f6958d24a63ba47ee558d91be471422285b10b5216843a588db27aa4dec8b294fd10e6402c8fa958ca73b4e748e1558d9f0623241f683ef11ba4f04036829308720d5c98c8da32b1a46f48788d811f461b6c76488d11b1a37729cec5b11192237c8e285a90b4216cc9ea937b273a3f8440087f711b64ea446e806d2b1a43c436d88d1067250b26cdc8cf1e22019c0df9483252e3c6c97e92fb0d76535a6c7cd8f1b353c0675c920e9d533f8c0cc85fca147097c12b93e6aa9f232404d9526a22334eca01518ba016462a8aed37d0f8d4f9eabc88d5025a2344807869527ce403c46888d30c76457480592fea2bb2394abc88d529b243aaa69d3d90f91531e46f85a11fc2531c8a453e791ca403c2d085b327aa2344469863b27ce534c23188df22ba239c8888fb123b1534e469900f27ce55e447285b1119225b446894d325a6553c46f915d1d5a3f8440085df11b6428c7548ef49d5b2344469863b1d863ab2754d00f22ba237c2d085b312da234c8008ea91e01534e09693e6a2773a5474d94faa02f30ec80b554f8da2553aad1c1e32121457646f874b0e8e236c8ae88dd119a403c2d888c90082403c2d888c900e24f5404d9526a2bb16a4807549586da4302a84c74b11b547a609491e8a117422c46f5603ac06237aa0cd419119d4efe73693be9be746b44514e09a0160fc4451558d8b0255e4465553f8b52403a959c52d26fa3c6c95952a9aaf24aa44654f5d91aa517437450c391a6430c7ae4f5b91ba232414f8f5aa3df3dbc8f751e981c647a2986c067261951462a69450a91b523446f53a5a98a4e92972d2e529814ece9d994c09c3338644664daf9b5e2332a38c82b28e1548e3699522ab0f561c46651dba3b6233a891d12311c95066a6295f8a31b463446755abab56403a6dfd37d0f0d57c682795f09fa740947e94dc59b8a36faaa4d54911bd47ae8f5900e9ccf55e473353e7aaf223529dfce71277d4446469846311ce1b7c88888770c4254c2780d00f2b92234431d900b25f93aa6807865b1d521994a51959f219d3aa67558ea921453ab62d994a31d5a4c7a911c1372445414ea2e86d325ad3b9e0d98ee69f1f3e3c7275307807a02f40734e53a586394c97e54afa95e03929dfd3bf28ea232a713c5b11c4d373e2d490ecab931414ae4513780da4e3446e51bd876e0ef47dd5471a04a20a4a3888dc9f73233c7dc92c32b9357244655253902e208c767542d91ca233423383ed07c24ee46d1560ba02a498c5cf8b8d22ee582c7435103a2061f028c5d59f2611397e8a48e5f29c53bd604d9296a2071dfca97552991aa4b54afd92d8a3d3236c09a80e123d1389e34e849f0c0d46ce7ba91b31c4d44be3a0912ea88f127c34e94472a5154f645e8fe0a75b23741f093c09e07180c4af8604a7734ee4472550b87ee233a99fc8cf0a0a4cfaafac8012be93b9e0d48ee69d8b3b1481d530d9e224e5a953d3611cb53c4e28688ce9c6355e471888ca9c8b0db48424dff919613449665317a7b6233a7e8d58b2895454e8839545898e5512883cf11098e4b6aafdc8df2bf6402c49a88e704f609d413c945d11ca253c6ba943711a6095488393611cb5441e4a7900b220e208c44f510788d6232c4a7923f11b615f480588e7286e234c883841b083a1a748a9886d1d9e3f5c7e88f830e8e237499e88c90a06127c2d18fb90c0e013498b9095052a45b478884c71daa23340a88dfe9fa31f043e1877f0a4e3f6c32891dca2a7239c4659107247e236c2be91530f8a1f04acd8fd10f3e3e0c46e94bd1c8a4a2c14a90951fae3c4c6e680dd009a010430388c927aa16c47a992a7119d3916473857d27a23f5c722515391ce441c3bf91531fae4c32afdc8d1201610fc6ba4f85ab723e1462388db119e31cc46e8ce1187657eca858f0324024eb2a4dc8dd18e6526a8d8ca512a7246c2a3aca6b282229a2a28d45128e94bae46981e925d55316a62869f119d3dbe7b7960115e22c1c590926927f25764a9e88d2abd7490c92e8bc524ea4fe4af54f93987a30d46298f92a3df407c7b7960115e22c1c59395b3172a41647c58b91202a496c7638e87171a49d492e8eb523dd405e6288c4f2abe30d2a0bc8cf119654d43cb8fdb0f3e) (q (ReplayFast.packedGroup 6 0x463c807553f9f1654fc466500f825a2334807946b1df61a5495d947d0aca42a2848d00b1ca622a2851cf8b119a403c2d4900b0d46470c4728e5321d53e2e7c590a32122394cabc88d503c6237c94088db11ca402c0968ef5113e119c6c195e1251252b447388d1288e397c4648f830e8e52549d64ef5aaf223540968f8b235a424472981e311be4a0446d88e52016403c72d8ef508ce360c4649289295a16c4468869527664e4ca594f8ba016394c45450a39ca6402c454957911aa394c8519583268d428e807957911aa04cc46f88e508d64b4c94488d10d2a428c47388732016394ca7e90eb27dd55b6ae486a32ad94246abc88d5025a55e48058e5311ca424444f50d9a0a243647c555ddabba239a729d00f1ca61a8c805957911aa23949f384671cb646b445153e7a0164f9cabc88d511be20ac46688e5201e394c91786a3025a3abc944945d2892239ca2a88d329b225b4ac081df03ce20a446e80711046464c8129489258a468c3218ee124a65204b0188daa45f55e446a812d25a9394e729882b11bd394e805957911aa23349f388e52326403c09694d928924b0c72988df11ce4f549298829245e3ec446e81bf2c06236ca10921ea327464c41588dea32755e446a93e7201e04b48c98f1b119a23949f2944928aa4b4c46f88e711a651749449453218a23740388dc51fc64a5c32e86532912426294bd00f2b92181c32a92969b8b3c6c80795c91b8a03940778339066e02dc46d95ab29994f9eabc88d5025a4f9cabc94d911a94f9eabc88d527ce522c8c9812d25a5522e472957911aa04b49f388d1201e3abc96c947908c6237ca4590c511ce208c40b950311ba4f544b691df0b6253f48f08071297241fcaa788daa7cf237c80793e72af2235447290a311ce23444158829102e233446e80711fbe3c6c8c995c9025a4f9434a92e51fc6039419c93c7066e56ac46d4fdf9056233441488dd00e2205c411957911aa428ca2e93e711a24094807812d1fbe1a5495091df27aa47ac2d894fd2a6208e44648fe51136396c04d94f29fbf20a446e882b119a403c9f3957911aa23944689025291635ecad18fdf1ee6232411c8ee91cb6494c34b918ca543205c411869523be4a849615503aaf22354a6c881710463abc96c91932a055606abc88d5025a237ca6c88171046403c78d958111a21a548ef93931132512c96c9503a916540aa25d45d214654c2ac0c09b119255e446a812d11be536440b882910464094ac093e525a6512ca5488db100250d2ac0d57911aa04b4a6c900f08ce402c8098df31cb5512e19c957911aa04b4a2488e711ba01c446f93e525a64b54a2a94a904b6079c469900b013e3c6c46e900f20264b14a448643289653f4a5f8602a0271a8c8e14ff38d2a3fca94bd00f2af2235409685b11192026c94b88db11be4d8472d901328fe56ac19b958101ca2004a5c4f0d8f8a3a247864fdda6f61bfaa41c8d504ae117c96b4d9ba0a23e2c5998f6d16413b069fd88c8a0575314815958d2af23b044678fb927aa366c8559483113e11149c14d9b9d82233cabc8f1129053b069ed88e4a87f50fc46753f791a618ec36f903aaa332c248bb95d89e9349f431d8f48a783191491050338e861f02a91c70b1f7f21a49454d83825a3aba910d221119d57169be939c9eff49349b196011e0a3dd48d48b2520a22e5c7bf8b0916423a1c5c9926124aa3b1c7af925724ca415c93d8b8f24c6490c9a88c3f26ae56e48d995c527933dfc82b927b24e24f248bb8b9ea91f078413192d69b5b1d1c81492cca0bf417c6d690dca8335064757ceaf051d473e81892b91bb6473aa0cd28911514fae46a81e325ad4ede827958f276d51fe805947ea93f239420290d524f9578685192d2a73b421ca8487c0a10f11ac94381371d5f56349695317a0163aa2ac6c8df2b1a09fc9bd93171d5e239484388c8a62f237c98b937d273a239298bc8e504fe4decac693169d5f55e446588e520164f6c8335549a37a4ce2843c8012016236c9ed912ca40f4f6cab64df78c8e37daae3cf4f2b8d4f5e9eb88d0a6b317f43038eab26b14c5e80593db1d53470c9618f1b1d520392896d2c31f723c6c94b51c3919e5724961550986725422ac6d58d119a470c47250f1a6fa4e728e1c5a927b6233aac6c28104ee09fc0f1958d11ca234c9bd91c321e2237c46d8f3f11ba44b49ea9317241e3f84903881712a63f8c24d84a7119201b484394a32a923abc78d92b32bc1421e9ed88ceaa93237cabc88cb29465524421908725514c5e3a588dea1e34dec896833921e23c6c98b80e5293e4f6c46750f1aaf24dec75886f12626402c35788a2a62f572498b51c391be470c9be939ca3874dec469912d11be470c46d874b21e252347f09207104622744a993eb26963f8c46488cf22f64bf4a0c80e5238a191c4688091014a239ca4784050846360a8e1d37b11a655e446588df27aa470c4a988c9008e3efc414889d11ba4fd478d8f1725521aa41f892fc9f7f4dec89688df22ca3ac480588a910f63efca918845294640ca758d5791e2e232a8e1d37b11a644b49038e4f0bfe470c7c188df0b6216cc4648eb1204a20a422393c09d63234c8b28eb11d9e21ec80588a8a25b237c3fb900b27b6233c8bd94a324a621ec454558d83c6237c13b937b2b1a239489695190b424fdc7608d9b29f9) (ReplayFast.packedGroup 6 0x3e4482792deab473e4484883f1119e0fb480591d708ce078c80295a31ea24fac827924702a637c4a4182511f76239c4688df50f824df481481d725c23c4446e8dad11bd40a68488f9123ae568c82781e31be2520c4738467200a491c6fa87c126fa4fac12888d11ea20fb47dd815307e2233c81283e111ba40a496e92cb253639dca978e490d2a422c8c54df1a48e00fc46f8df129b6384a6f8cf9107e2233c469924702a6402c8eb846703c640149f5945d2b46413c6f884ff0a2654bc473825f11a218eca4783e11af64b8430a930b26663a4c987548f9f22424446983f1119e37c41f7851323ae119c9f595a3209e078c80284ff2a5e239ca478f1b248e054c8a9803f026a3d446ce88dd22fa55048fd530f9f2223441f888cf0a261a549878f58a2fb42447c888dd204a110c21b917d287a4b3c9cb91472536153c7718f7120ba4adc6bb8015001a3b2447482d5289937c684883f1119e491c0a99153007e402c8eb81e31ea2568c82792cd1e2237c446e95412aee4b748be8daf215a36c49108fc31e9a18ec20a80cf211137c684891d72b46413c1f888cf259a491c805846703c64fac1f08d7b2706189c96286430c76234412f91d911cd491e7c8909107e2233c8eb846703c64014ad18f51209e2324286908522a6052c923917d1be2234c96691bf1e2247fc71192bf28461f043be88db088e386295fcf83088e4afa6f8cf911192475cad1904f07e2233c286900b08ce078c9f582511be223428a9cf912122475cad1904f07e2233c28681e322a64b326fac03f29b6384c46f543d9e2250f496e4f519f22475c23381e32b46413c8058f5111920fc4467850d1bea234c9f5825111a237c68488f91259a46548a95085a12242126facf9107e2233c7a888c90a1a402c1dc8df51be2475c23395a303c657b49ea9195258a23446fb91290816422406a90d0abdb3e441f88df51be257b4894906311a157b67c883f10772067483188d1081657b27a8c3f1119e0ee46fa8df103c63d44469917f1eae23448948fc29eaf1a5431d947ea2ff3e441f888cf1ea2234c0a983b91bea37c477491d708ce4faca2e81e30a2655ec0ce917f2252234434a863b26063d647ab888929453d467c883f1119e0ee48eb95a3209e119c0f1948311ce3d4428984ff2af6401446f952f1c2754247964f51a3ae119c9f5825111a20fc4467900b2b46413c34a8f5103c60f849cf4f5183c60ee446e8f511c263f0a7a8d1d72b46413c23390d126fa0cdc7a852dd9f223c4426892dca5c33e440eb92e100da3b026bdc3e11af548ee7c8909103c6441c8ca923b28293d467a887c0a1ff475c96b4df99f22233441784d11df547e684891f91f2151be7c88f1109a251ba7c4ce871f122ccc7b69056a2272354802921588d62392986d30d119e4f6c472535fa6be1f12986d00b261a233490a911311bd4c367c8902b11bd48567c895c90af64d948eb921511995506aa08f90a3973e44469850d1192144c81c91cb261a221496d931d03663d3a9cfd091259a4e0c96151d79f22475c9bd85810dfd475e8eb88e4a10f11a409b8eaea3af475c9ed88cea3af23948eb88d111be421ca2e939f24324dec8058df9082a3d646fb90ff2b22063477594770c0a3ccc35588231151475e233908728ba4e7c9bd91d70da21b6c4738df9082a3d647d78df71e8e3814803539da1224e72843d0910de25174843939f243256349ea85b10b5216842d9938311924b6c03688dd11be4e8484688e708be55749cec74723f5421e9cf92191f414e7e472939f11bd4eae99e87c2a73f3e44848939f27564dec8438f1728ba119c9ce90272b1a43447b2900b27b60fb41f788d320ce233c4648513276e239c36d88d10816375c89e85a9274a51dcaa38f4f1bfa55a40eb53b791a60fb420084251f7644f4a6b85a91eb14e7e8488f9108ce4dec8438f1728ba3abc9ce90272b1a40941ee83d707c24e7c46e88db21a2402c3a393b71eca4f6c21b906711ce234c46788c92a4a3eec8fd8f4f230e3c442688daea75742447c8937b1e2e5174233939d204e4eac473920721a2402c8498f6508064f6c1f784372442233c6fb9460a40f3e449d588e726f63c5c233939d2b1a43447b28401240e234a9d5c467273a43447c8939d08ce4dec78b86db11a24eac85288d32b1a102c903d00b27b60fb49038fb51f794eae9d590eca10f409c472908726f6517437f5317910a4c72aaec1371d5d4e7681388df11ca4dec37f937d28ba4e72813c5811f2148068488f911e36480481392faa0973e447398e752095568ead188d4a63f42445414f91a122232a777cef11dde3e42a56d37d01d14a2602080e8a8cf239419c93b89f4b09447574f15919a169478a4fbf9fb61c3c7df50eda1da39ea7cfc6a31f3d3e0678d95c901d543b676f917c9d3f3a7c74c88d121da3e047d251679f061d1c429909522ce23727cfd00b1f3d3fd67fa8ecca08b23741f09044aa7f402c2358eaf28ba0cdc46f953f11a6560c90787fd21a648dc4549467251252b498f88ce9d635314758553f913e11ac757945d21220fc4a9f9529298a424478b88caaa7f233c2358eaf04ae239c12888d1066e237c84888cb0d2a419c464953f225a557498b553f91be4714ac19148a1234244a9f957921463e2ca3c900b235a396c46a812d25a64a2446892d51ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x43c446a4ff591ca11742ef85e90bd6486446f880120160fc41f688db119e0ce489195251eb2577c4688eeb1fe9447e473921911ca3aac2ef900b07e23d0446791211eb2232472c88df100243f446d91d906724cf27cbd04f1f49516e2ff945b29e53f7666b8cd5070651b44734f8988ca5572934d2691f1144ce01f9132a95f2334a57882b11bd55ae46785b922424b0a83ed2d10d6643baa57d00b11ca43c444f558fa61a563ca57529b91ba3c9c41c929aab2f234c0d684292b2d400e1f7928ca5130ce494452f5a2422322878d145298a43c48eb8f98a1e343c480592f4a1e34f6c46785a911994bd69ed88cf298a233497a88df261a43c441588c920064bfc83e92c31c823bec99788dd1e3648ec96e88a92ad63e647ee91ad1f2e447c4698eaf210e47cca6b81352b5e06d40dc874b11b6460499e83bd23a14bd646688cf224246142dc889d2585400ea629182a0d737dca6b94611f764b14466865523a24cba8c1d145230544b643e88a2a30756347cc4d7391ce10946b9514391a64a9c8a150eb88ce23926efcddf29e53e4622f825f1d5d5066805941911a220ac7c88eaf11ca43ac8c154dfa9be4b0a8c1d3fb1192233c41588a9230616a434a92ff225a4b0c720906b11b648ec85888e70e96400a875c8e5105643aaa0cd00b10563e44a0c560dab3239ccb064f9191ca119c44f5067a0ce3e42848d09125e94c7e98f8f7ea7934c7c9e44f0da1223c32a8cd31f2a3137fe8488dfea3674c7c8d95545aa8a3e4299fd33f1f21480e9018f90ac174c7cb055223a4463e428d8d31f23615046a088f90a82f4244a0b4eeda1223bb29ffd09127fd4c4e8489312a72f42449cb51ef9f224c7c8f75461a8c23e4275acf91263e3ad27b7cf91263e3dba7aad0911ea93b467c8931f1da151d6a3a8f90a8a351447c85401a12250029d3d31f274d576698f95d89eeb4c7c7ba5601a63e580291fd23f1f214da69b48f90aaef4244abb557baaf63e42acbd5971f2146fe84891bea69f4d3c7c853fba7f63e4282ad09120a9418e8318f90a05742447aa52cda1224b32941d2831f2142868508f90a8cb4244a324e3da12238f2a3dd47b1f2146168c28f90a827504c7c8527fa4fe3e428fdd09123f548269048f909daf3b5c7c8510fa21e3e42857d091215d55968338f90a0ef41dc7c85093a122424a841d091210541f683e8f90a05b40b47c85039a0723e42906c4c51f214b168489312aab315047c852fba1224bea78bc57f1f213c9e2688f90a48f13247c854a7898e3e42a4cc5071f2148ee2898f90a07f15e47c855998afa3e428a2c5811f214b762af8f90abbb15ec7c8518d92ca3e42afdc4ff1f21412e27c8f90a5b3140c7c851218a1a3e428cac5471f2154a62a48f909c1314fc7c850ab8aae3e42953c54d1f213c4e2a28f90a1df424487752cfa1224b3aad1d091259952f67c8850709f25834a5e5287a50e568c7c8815302a23c4c46455a3ab46078c805889f254e42ac46f52a7ab464a1c95388c9201644dc46f52a79f22143428188cf27b64a9a943d28711be568c0f18e091cce3c44855900b113d38268488e0903c654a2943d0911c124a1c46988df03c64f540a981511192233c8ca886510c6448496c945d04ae412c9bd95fb25a9412e825918d2bb94b6696c8eaf26f6118c825918d11ce1b6caee51219f220544467814b02aa4f54704928711a6078c468825125b24dec2c08e6722424b748a251959f2205449ea81e3258646549bd95989c1342447c8928711a6568c0f1904f259a4b74704903f02a605540a8814b1192233c6fb900b113e228c8ca90252476451281fd0912b46413c0f192cd1e22237c855900b113d382684881e32b464a1c469904f259a3c4446f8e0904a2234481f90ab2016227a81fc151207e1a5446752dd9f223c440d692dd02a60544a4c88c9119e237484294a6a5bb3c440eb92dd248d3826848904f259a3c4446f8e09119e3c9c8754e09a122568c0f188df209e4b347888e0925ae3c5caac815127aa402c9625559a15655643518e5a9e2f42440f195a3209e4b3478888df207e42ac805889e9c133e44704937b1e2d3826848904f259a3c4494388d311be078ca2e8e09241a409441590ab23fe05540a581ad2aca3ba4929902b207e4dec7c890912b4637c482792cd1e22237c94388d303c64834855945d1c1205540a59025105647fc0d695651dd2494c815903f1e4a232426081af27064c4c72592d708c6239c89795e91cb608fc8a286e50cea50a2af4d0911f2237c482792cd1e22237c94388d303c648348558155204a20ac8ff81ad2aca57a40d081ab1052237491f91e8a05737dc31e9144a41b568c805889e9c13424482792cd1e22237c4678f2721d54a1e7c89091250e233c46f81e31c12239c2318ed7259a3c4479390ea9c134a1c46788771c114a1e8058f9111be568c0f1889f271a50dc46e88e708c64a1c76b920ca50f078cad188a3286e239c2319221212241ac35c92df262537c680595a303c637c44688d75250d37c66f888d3201640ac467863b244140ae7c8900b2b46465419b813711be078c889902b1f92227c4649025220e399a6f8c46b03c637c4468900527b638026f8c1371f4938067c888cf2016568c8ca846b11be078c802938d113e237470090aaa48f0f6446e4f51a6f64bf435c88a2a5bf) (ReplayFast.packedGroup 6 0x3ac2896d12d11a64c3446a93590d3a2344861921504a255729acc8df26b2409444f5359a1864d64466912d11a64c3446a9215200a078c09b945511a24b4c12b88e721b6511c46488e5271a237489b80a32336373411892e52835470e46a928711c944de9ac88cd226e470c9ea912d11a64e3446e88cf21864c64ad494a325ca3ba425483371f76236c1de8f2e9b9b127c25488c911b6057c6e693f4a6af4d5c9ad955f187944b689690c3261a50dc889512da25a39fc9ed88e4a86f430ca1b88e72b1a1184472558dab1a2392a24c25f2ab956368c1958d2892501434e8df31cb55016a2488df113e50148129359119a460c0f1912d2b1a50dc473938d11ba433c8618df31cb6511c4649137233653cc04c951b0bfe0cdc2548f2f11b60ef414983b71b9a57daa8dc8dd24322004a8d88db290e471aa79d4471192057c46e94f328b64b9490c88011ea6546c46d91c71b1e521aa24d1832b1a50dc47390c311a204dca24512da25a35d46f98e5a9aeb4da4468912d11aa233c35195c9218648544518d7526f6413c969512da28a237c47288cf298a5594464917b225a433ca7e9365216a239cac78fe30082515c87188db0b66528c7988eb70e963d2c95892fd0ef240e2ac7d4c52186563c78d8f50a6f74b1435c92fca187430c46a94c5228a3e62861d0c32b1a4dec986914511ca4f6c467956511924e7c469912d286e3d4478d923b2bf64b7c81c539fa1864dec47293db26b22334ab288c9119e4514ac6889f204a228c9cf913d247657ec0d295af11be4e343a591372a1223749f088da9ea33d4495450c391ca37cc8618e5b2096574ca5e504ba18637cc72d904b29325664833913f0a621a743e295d511a144fe473913f26b223348618f1b1be6396cae492d91192057c7a9904b2932228cacc95af1f060fe49439067113e4094ad488df218a208c91f913710aa237446d90b728b6363c14994051e624c6c46890411bc2439c859513fa18637cc46795c91cb54b7e46792df225a419cad48df31146227cad7913f0f8a3c349958ffb216623447f9863b1d4a47b289fd12d119e56a444f937d21623a0c74088db008203a489f88d11fe618ec7528fd7260144fe7c19067113e40946f99359119a44fc85952dfa6b22334833889f204a37cc451869511a235d485992df0f4256bca9a87c51f06236c9be804101d244fe46f938d226e473489f8dcb2519430e6f990c31c9e233c3518e5a9c9f430c72788e726b223348338df31cb6566499c869d0f8a23446ba90b3080a47dc3d0902b1dc250ea861ce4f11ce4d64466928720ce227c8128df31146430c72d8e672b323c449628e2d26721f043e2872d1c72393473288df104648fc4288855217e0fdc96d931903be41c47d686af1cc2482c475853b1c5217fa838c8cd11ba236c1fb88e711a641c47dd91bd035647a299cd599258a4df43bd87810efe40ac46d941111a6549412b933907ee3eea861ce4f11ce4d64ad48df31146227c467956525fa3cec6fb8e5b218656643bd877f258a40aca0890c6a187396c7339599258a1f048628e930d7238b471c90c326f24d12727d359119a419c44f95a91be6228cae988771cb6399cacc92c51c5a47dc72788cf2386559497e91e72946431472488df2c06440c99893d10e9e4a2c9a293771eb5393e7339599258a38b443b88cd250e393c9988e491c8647741fb877b2b324b143bf94111cce234c81288cd0a6e3eec975938711a2530446f51dd8f02236c9be93b911a24774a0288de9c9f3c44acc887711a6233494390250f821f1439687a7116222d43d188dd11be215485f83f72632368c0d78ee924a6393c9058e619cc23b628fbc8d30d3a1a8c46888cf1aea51540f491f7230e06f49e15067ab5237cc451889f26b22334472846311ce574c43b88d320ce396cacc94bd258a482434e86a311a2233ca858d7503d2431c8c39195205a3eec99893d108163b84916520991ca237c9ac88cd08c6239c6f9889f2b52228c43b90671cb648fc9c688dd2ba652f4acc92092b464b145fc882329f6352c69e9403250e2bfc59994c707ee5624464849f203e1f0429d88551e1a4dbc2fe501f9192311c5e3901f2b6e3d7c46993f9164a41445cb925724ca51b4670877b0efe4cc4a3a8e492a424d8c94191692c022e147ba95d923662e4493792612c163fc492a92431d8e4d449ad95b918763e14ae08b9d234d562646f923f11b6233446e83f72b32118c473887711a6208c812958902be466c13a827d1b4646f477492531f4644343e187c1220622b445a877f282646ea7d1c8dd0526057c8128f83239a21547d1931b1f1e37846ef54c791be48fc46d95d3297a4d6446695992b46228c43b88d3113e409446791c32aca4e1c8e288c9237a531c20e933ca0cf118c473928711be4094ac6937b27b645148338283119e4e7c4648e3128e24accaef54bdab3252f2733ce672122396a9acc89f1056237a7acc8df1056227a73fcdf31cb538ae7158e7ea72f3c9c9cb53af919a3c9c9d7518391aa53148c14ff59e4e4b3a88fd11f2016227c41588de9d5723548a28f98a23f447c3fe88dea23f239488f8eab0bd6177c2f48ff5295e23541f883ed119e3d649ac8eeb1cb2234412f840527ad3966a5783f1119e3d6472c8df711aa569c341868111a64124212945f24713fd6472911f1fea)) (q (ReplayFast.packedGroup 6 0x3b1c9ab90eb28aa04d4094907725ae3384472955b1cea39b48b88ee520064a2446d8c450e8650046ff88cd16660f840ef806d27f24c7c8d9960b24de4974a978ff11de6239c6b99017080a10947c991d307da42cc61787c71b7a38349be8d791b46007407454019eb2239477290032512236c3a18aff27fa234ca5790eb28aa04d4094907725ae2f1c6708d6f17f24efc52895391cea39b48b891212802233459981df27f24c7c6bc952f11ce35cc2128dbd21654ff67ac90eb2ab623947728d6f248e232480192a7295e4b4c83b93fd27b61cbc78d92892502236a6b7c8e507e2233a875d0eb1ade119c4724d6f91aa43c447250eba016430a7accf59119e451c1f888e49eb357247ac959927b54c3675788d49eb3556c7ac88e7261a23548758d6f119a3c9c46f882f219543ae46f90eb10ea49226b7c8d31eb2239c6b788df271a56648ce538da61a23540f195c9271a568c8279454a71b436c9c686a311be3c4479388e5201655b489693d51dd20f841f68d8c9adf4c3496b4f59a61a23547ac900b2259556eaad8d6f272e466c473930d1eb3239422e8f592bba234c21295c91ce239b446a8fa5209e1a8c8499411218e07eca3f55ddab924a9c9ed95dd209e3abc46a4f5984be09a446a88d3254e57728cdd39711ce2394aad919b04be43c446a519ba336556c6b7959f17063d649df93632c022944a9c8f051eea46a4adb8b95249e4f1459390511722498492f9263178a495492c88d3248e4a9c9cb88e711ca117477290d5119a31c49c88e751cda45c46cf918303ce078c0ef91d71f123abc9fe88df15fe2fe4670904f025248343a38ec7262657ac9ab8f1b173e1a548bb95d91ede49a49218b8d26a249447f8926f24e646cc93d8b19162e46c48a6861b1ed635e49728e251db63f8c9ff80e90f3245726cfd3972ab6466c47288cd11ce117487f90f111a9498e9cb88e711ca556c22e826924c643c496b5263a336556c6b7959f17063d649df93632c022944a9c8f051eea46a4adb8b95249e4f1459390511722498492f88cd27f22c847438b8d24c6496c92c939711ce239422e8d7304d210142128fa71b7a31c49c88e751cda45c48c181e703c6077c8eb8f891d5e2bfc8d98bf919c2367c92e8ec726a24d5c9288ff124de49b45e393c9248e35e2af5d24f277e4d8cb008aff1efa56dc5ca925724ca3c147ba93c5164e366c5c8926124aa3b1c9ab8e751cda45c480a95eb26a247bc9288ae915ce44ec7f8818324de46cc58c8ee7162d3ba64728ee908164ee486988db0e8a57d46b553db9cda39c48155397aab64e5c46a88df11ca119c9ed8fa5209e04dc8ce53dba72e2354472955b11be35bc46993db1ce23b94736919d2056436c09b90d51f01491e9539246a72f556c87888e4a48f491c89092faa7b7235423395511f2e450c46986431b6535beaad959f119d5066acf88cea28b11a422f88e7233b39d473687472a5d451e80590c29d23402c896555ba016430aaeed5dd2ab5466e8cd8e91228e237a8d9caff23654f165838b0915fe4f14aec519ba3364674827914511aa506446f519ba336233c6b793db11c935be8cd88cf11aa35bc7938e711dca39b409b945511a64e5c90092fb249a554496a8eaf038e097c7a988e7110a50ca926cc7127222fe446a8d6f119e04dca2a8bc5170a493c7ac88d31eda49345ca925724ca4efc9b196012a7239c473a8e6d272e46345288f051eea46a459290511722498492a8ec726ae4d748b88ee52c1640d492185ab26a24ebc46495b92266564c6348aff11b6311493c91b32a1a49bc61c8ff1189e535281acc7127222fe446a8d6f119e04dca2a8bc5170a493c7ac88d31eda49345ca925724ca4efc9b196012a7239c473a8e6d272e46345288f051eea46a459290511722498492a8ec726ae4d747728f27240245c4b05924326a256e46349279206a544c46d941f2b262bfc8d9926f1fe2405c63292770f7e3bf478e8ce7236a56f46308ef1235e4f2491e847f253540d6638939117f223546b788cf026e51545e28b851eb2234c7b6924d172a4efc9b196012a7229447828f7523522c948288b9124c24954763960b24864d44adc8c6924f2493c92b926526ae4d747728e6d1e4e39d48b888c92266564c57f88db188a46cc9378ff1202e319493b8efd1e3a339c8da95bd18c2312c61a950d2069466e7938ee5259e4bec8278f1b2b924484464913321b603947f18f9d23363da44694f9d8b52531488f4f5996663c9c7ac8f9d228a4b3a7ced4c51d263e74a578eaa9eb32ccc7ac8f6911a6466e8cd8e9111be451e793882f0e8e451a8cdc8d51e4e4ff4a2a8d6f2832237a89bc46711c93da646a8f6904a223547b4945d04be239c8a186431b653da646a8e711cda4e5c8278eaf1ed223927acc8cf1666402c7ac83f111c935be23284691ade239aa12c3f111c941263a587c09d073a0c7409048a5fb39b473588cf20724bf2a57d1d7295d3a2691d906d1d12509481c519d9e4e4b3a88fc607223e46729c6c8e520160fc48965447960e2c9a86dc33711c94d6619b88e49d6320bc865555bab92424aa29d4532ab5485678d95c901c94d2646785a9258649fc9a44df3a0060cdc09b90dea18744b446a94c5228a3e627b7d01524c62e745c695391ede3a1a896d12d218637cc72d50c3a18604dc90a8eaf28ba) (q (ReplayFast.packedGroup 6 0x23249ea80412b3623741f0806d1f32502caf2931901b2033c22f825f11ca448c8de900b1e92234aacdc25f11be117c7c4904f2b364df49e7921922453d267a49220aabb237c40085a10b6625b412f845f1cda55743a590771fc2471483788e51ae6234c3e087792162402c81c959f287d557612f845f2ab939b6736924711ca531487888d51d2240fc46d88df1002119ca2488e70e9647147f04e6da48e2394a6290f111aa3a4481f88db11be20042d085b308ce39b473a874b1fc240048e2906f2546239ca9a825f080a3fec99a4e91a48e2394a6290f111aa3a44827903f11b6237c8e988d308ce554474688e72286190c940960324a53a4692391d311a64a9c81f88db11ca3a4446694c521e2235494384671dca39b47388e751eaa40ac85788c91be6400c7d9953511ce3fec8368405266a386c46f88012b8a472c86b8fe31ffe417a8e9d03f11b62394a6290f111aa119c1289455209e421c7d988e72a6a101421291d2ab8f571c466503f91ca0ce481f8e91119a53148a388dd07c2491c7368e7125ea47fc9ea85b1243e4c6446f88c91e3641147aa92c511a63a3c8de93aaa3ff491c8ff80411192448474951ff91ca0ce48ff8e9323972394a628ee51e36400c0744e939d264aeca6251ff9d26531492395c925753e669ea85b127e93a4e47294c521e2235423383391d22233492393b9207e451c46e83e11cda39c497a8e9325ae3c3c7cc91ff28ba234c47391cb1ea93a4e8a388dd248e3a44466903f25ea2394a6290f111aa119c19c93b912da1a8c1f08ee511be3a4c464829307da010488a900323923b3407482731ec651dc78d88d32016510a749c8e5298a43c446a92470d2a1a8c81f8ee51cda39c489090af1eaa3a4ca0895591d1e234c12890870f8a54d46df87891e0e55248a790d51e2d5526a6288e521e2235446982510672119c74888cd22461094aa4514f91ce3fe48a788491eb93c5ea6288e521e2235412892470d2a25b491b900b2886437281fc8e51d222334a6290f111aa4a1c23392471dca39b473a904f2aa23a34a2a88e72546566481f8f1711be234c7ed9237222a4a9c44291190672232481d93f725f24c744238849238a434c6fb8e3311d650bc30185d921aa4222815d5c92b3240aa7b1ce6d1ce203a40738f1b209e40aa97dc0bb0252039a7ccd4c51d22233422f825f21fd4bd6788806d25ea568aa62d00b21853a3646a846304be4c32748ce91209e3a3446a94c51f313a3646f8e8d1d22413c9238e6d1ce24becae48f54a5f73a3497d887d1ec54bee746887d1d2204dc736904f1ce23a349238f551e36239497d88c92136437c2028ee521aa4a2446d825f293e4a9c7368e75209e1d2ca97953522823fec84b8fa7084a51947e750df91ca3a34748904f248e3b947368e7111ce221446f90df026e3d547b192fb1e363ecc464911111b5437e7468e91209e491c7368e712b923d527d9ce6d1cea3eca748ce8d254e491c7728e9125f6232488a88db1d1a437c43e8f6311bd437e9238e8d254e3a4447292fb11923b9480190df06560cc4764928f219203bc01f8f9d11aa119ca2a93590ffe1fe47fb8e8d254e3e4475788e728ba4c5a9acd2471d1a4a9c74888e525f62324772900321be0cac1988ec9251e4324077803f0b523ffc30188e5248e3a349538e9125f62324772900321be0cac1988ec9251e4324077803f1f3a2354233935926fa39b473a8f911f4a3abc473945d110a3f6c9e8942722863fe498e903f1e2e37dc91b8e550bb2422297dd12125f53a3674688e49c2f40bc70b8e069d235724acc92c4a137119c84d5555905622a2746ce8d11be402c41588a89d1b234c9238ee51d263a34aaa8e9108ce3e948279085258a232478d95c91be6400c944953511b53a4687888d4aaab402c861509b88c6426caaa88e6a48f491c47252a39cda39c473a955120ee3e5c12f92a311a54beea5392faa48f233c80583f12185451e46f9147248e3a443a39419228a467488e88e704be566c9be874711ca10141f690d3266a483c9d0882529215066a0c88cf228e0fc44725419a48e451ca57904f29ce239ca0c8fa52aa2234c6d992a7110a53d2923d2472016430a923c8d521e22392888d00325113c3ea57825125ad506623388e4a5f74a9c97d4e919d22402c8614e919d22235487888e49d233a44a0c8f0f2222491c46982512ab9491e92388c91e1e444477288df226a577412f88e7110a402c8fa5135a26a010479f88daa22311a423584651a964442787cf0f21d63f5412888d521e223927eacf0f1faa235487888e4a22b010488a91309fab234c875825f11ce22147ea900b11513f5641488de9e1f3c3c41488de9e1f43ac7878fd52c12234a875d0eb2016430a875d0eb11aa43c447250eba1d655747ac90eb1ade239483b93eb2b3e4ff29f5d4af1ce23b949f588cd11be3c9c6ff874723f23c6cabd9003295a1f1a9fecb831eb24ff446994af21d6515409a812920ee4b5c5e38ce111ca2fe4a9c8a512ab639d47369171277e3b9457f8eed23523c6c8648dff2716233459983ed07c2077c769806d27f24c7ca978d731fd238146de8da3003e35e2776d0eb20ee35bc46491211dd946a657f94af17f24ff45e393bf26c658047ac8a512a723c147ba91a9278a2c9cad98f5f11a643645cb925724ca2e0c5c8926124aa) (ReplayFast.packedGroup 6 0x560cab2948d2a7e232446d882920894c2e75d930aa0275094805901326d22344768900b24fe233446795c90d4650fc7cf88c911ce4cfc22390b8a67f233c351933f1b6542e646f91c511ba01b485c88db100252da85cc445217247348814ed1a84a233c768900b284a404a756d45d2b7e3ab29fac74722053d167fa93371e8951ee46f8fb31b66236c46e9425119e4484464806d07c244dc986947b21fe3d24819900b0d2a3c6c83a80412bca0a4c9fa8f9925fe4ae40de863b1ada35f421c94d6a1db509446795fb1f66236c83a9121119201047cc9601226e39b4a33903921da421446e874722194216946806d06ae53dc8864edfa0ea236aa80d13725ae233c473926520165804a8094df0d2a385c9f78f832525540689b8f3711b6519c84392d3209e4b5c467907511be540446e96011dbe3e0c70b9443210a379c72292032b453916b0083571c8a4a3446490dd205a4cf2842c8cf226e4b5cb008f831c2e510c969904f1e6e236c83a88df2a022374842928d06ae3622842d0dd205a4cf484288c89b13233c89b92d72c023e0c70b922128864b4c6c4904f1e6e236c46f9501251a10ac415946b257a23249a794e70d6e501a95ecf8320ea2374149933d257a40b4a188db71e85385e79b88db20ea237ca8088dd1e364484464829300823e649468357105651aca938da91c2d3b7e473904f119e4a4c76f8ecd1d3a57ec91d952e9d3b10a474e8e99119e237ca2192210c8651dc4159238a5274a4c46f52ef9dc643340725501a84a233c2d491372a02234434a900b25fe37dc97793ef1e4e20e48d295431b66239a763cec721e20a12a24d4491d8d52bea578ec69d133a24763530da1e24c32ac1d5831d8d4bee97d8ec69d073a0c7635453a8a63b1a787cf0f1d8d515687894549fdb43c4a2a51c3a1e2470a896d12d1d8d502ea578ec6a0cf419c7634ed1a95e3b1a7cbcf971d8d3e267c48ec6a5af43c496b50ffa1fe3b1a9afd35f1d8d421e8438ec6a00b43c480252d5a1e24b52911d2231d8d414e8298ec6a0b341647684ff1a0b23fc270fd5831d8d468682c91a0aa87550c7635551aaa23b1aa2ed45d1d8d396e8788e5aa35f41648d74ed79dae3b1a83bd0771d8d41ce8789072a047094c76355bf84ae3b1a819c1e71d8d3d260ef8ec6a79f04d4763547b82523b1a79dcf3b1d8d3b8e09b8ec69c7b0944763557784ba3b1a7fac25f1d8d3cae22f8ec6a5a743c49695501aa0250944675501aa0248647955501a1e2515482785a91e4e54047fa9577210a38f446490f11d8e39b481c8ee32476515482782512c024994a3d93cf21a23d2481988db00823e6494682210856518412786c11f7656fa819d0b120654f3e9be90752066236aa80c1371d8d520e763913729064df483a90cd11b65404473825720ee450446f55019d8e520c866907511b64df489b9501119a078c76b914111bd540646f8ec7284a233ca41907511b62004866874b26fa44dc3e087c91f2e1e5c46895111fc2365ca805483a906066c763948303c6233446f913721a2402cb00942524ca233c2d493cf11ce095c21290231c3e502c83b88d10d2a3fb497f882b20d54f3e763913720165094a4181e3119a233c2d493cf1d8e43c4467813724465154a6f88d0a79f3b1ca4181e3119a509446788df1d6223742d48199279e17dc9128f830e964cf484a88c91c564484a53916ca44b3b1c2fc922529054f3e763913711be520c0f188cd201650949e788d11f2e233c2d481991e8255ac720923b11923f6c79687c2a79f233c837869527de4a4e94991d9103653f2a41cec721e2237c89b8f0f290623449e78d732016509434a8f41238623326b9d425119d4f3e89b93cf284a233a9e7d0f1279e239c96a904f2bf648ec8908fb31fb6232446d92d126221f0a881d599220541be3a588db25a2402ca12933d27f62322aaed55d1d8d4f3e87890049e93102c47251bd881a2392a05c40111c9387e20188e4a0933b1c23188e4a66f1014472502d882a2392a55c3b711c94b461e188e4a2f345e4763560187de2392932c3ed11c944de89b8ec6a0eb0ce4472506ba0d6234a8b3c74b22cd3efe8908fbe9f3f3e7c4674e5d9cba233aa37d4a728dd404e80988ceaa4748eca914dfb9bf641d28d5cd3d2355416e82c905b24c94d5682c935524c94d8e9b19600a4b7416492d55cda0b25732addd0592b75529691094df1ba93ac64668f271d614d3e4669121294e4d3ca5290ef25a237dc83e94ab205a4cda7d9cfb320914aee34a900b2bf24aec46993d50b62387c6d14f999e365724074553daa7a1f0a841d37d21b61f1a8d6d1ad1141513e91d851d0172513c8414e5d8b521a547f6511f8b52447a77dc8cd25a23bec72e90fcab372ba4acd8ae6a17323741b090b8a7b31aec98954479d8e11a4ac1836105ee0cd43e587a9071d414699e88c8a2ef56bc45454dfa9be233aa88d23b2bf65442a9fcec7026e2394a9f8ec69dab3b1c09a806503ce3b5282cd0f117f13b1e46a90f1a01643c290ecfe3009a010490e8606a1e3430c87888e4a09342c4824525ba4b63b1aadbcf7d2b6e2e5482c9261173e2e448bb905115e2511a99ed33d27b1566e2ec85d111d5473e14991ceaabb560c7f054a5a94e209ca5255f9abf2233aa73d4a70b5618d282ad4a720a952bea5794e72aba236c2d488cd0b62)))) (q (q (ReplayFast.packedGroup 6 0x49fc865930d279e413cae490631192371c21191ad24423c6c8768fa7213e3ebc074804111b642c49af4faf9fea108c7d38faf1b7a43fc7a4930d279e467c0308fa0a35b3fd499b930d209e57248d6927d259a3c447d0c4231fea43fc46f8f49261a4f3c8278fa12b1654f43e183831f4d562e3a3958b29ed49fe7368ff525a64cdc98693cf209e572483188c924fe237c86190ff2c023d24a058fa125fe4b0c93e9039210a4304886549fa78239b47fa937d2162236c861960120c62324020928d293e3e64910527fa66e4864868907511b6200446f52d39cda4b4c81c8f1b119a49fc78a95c920c6232496e90750082519c7cc80e511be413c8618eb121aa23741ab8fd31bce480c8864de7919a3c54ac34fd391920a4c7e98de71b52549a96ece6d25a64f04ae488db2162237c4668f1522824b74ac355118e965442969d337119a3c547fa94a525a6435486152d39fea4b4c7a2904f1cda4f0446d90b111be57248a04f45a4423d147fa9337119a3c54a529063119241d4a33912311be430c6fc88dd05260d5c969904f019e41f4788946f1b4a37ec6f38d70ab9357248059221217623447fa90d6ab93572478d906311924bbc02088db22f2200446f5179a2f257247718e1f219a488c83188c91e364bbc7f1804111b64b547ff91792892234296ad2d525a2461446f930d100251747fa95bf1d5a17fc46892b51fae47c498550d7a2f23b8c9865063a0c623447fa904921ae413c98650d791be418c468933720923fd4988912121ae4f447898e6b1dc2415498988cd21fe3d24819900b294a51448df88daa7a3402c8614f13a0c6234499b8ff52622448478990d520165292789d06311a23fd4795930d1dc6435c8908423258a3c4c9e895a50f89435e83188d11fea39b4988912126fa412499b900b294a435c86193c12c0242c494688db0846493c87f8f49206646fe94691212b4646fc78895451fa1493e988934e9b27364c92752619b264982756cead27893d167a293c4a84b5094a804e179c2e4f129a7d3c5284a4d3aa88d51127893ac675893c4a23f447c9e254a5a84a52949e24f999f324f12a27d44f2789537ea1294deaa0b54149e252fda84a4bf2a57d4af27893a2674493c4a367364c8d95215a42a4f12741ce832789502ea0593c4a69350949a455f9a84a57e29ced39d27893efe7df93c4a3f347e49e24ea9a84a3aa274fce9f2789548ea9193c4a4435094910549fa93e4f126e7cdcf2789488e91193c4a82f5094a0b52e5a5ca4f1275acd931d6941666c99058a3b750948ed54a3a9464f12af2d5e5278945eea12917aa9af535c9e25369a84a4da28d0d425234146fe8df93c4a7f750949fd5063a84a418aa76d4ed27895286a5093c4a7df50949f752719b2649c293ed27d278949fea12927ea38b47149e251fba3f64f12ab2d4252ac940e681c93c49bef37dc9e250bb8c764f12761c6432789365e2d093c4a62316c49e252d18b664f12907c865278956d643193c4a613509498452ffa84a4bfa7a0d4251e8148ee91d93c4abf757ec9e255c9ab924f12890d1212789530e6c98b8ca703364c5c84f158b524f12a41c63f2789432e35193c4a3cb1a549e2518592da4f12961d42525854b5632a93c4a35b194c9e254d3a6fa41d4a6951c3a38646b29e0d3c5284a57ec9e051ad919a237c41591ad226e402c86151ada0164f148d688e725aa23348c291e52186432ca418f1111a639744688ff525ae06440cd8f1527024a0446d4f1581b2448a8d6d3c52026461446488df235a520c4698f15298656d43fe88db241e4b4483a9310a5ab4b54a3f900b21854b569e292d511ce23348c288c925a63fd4adf88d31e2a365a72ed4251cb9365e46888df235a365c76190bb229245cc46d907526213b0e9e288d311a218eca2e88df1d863b3caab874b1dbe41ba6cbc8df1b2e1ff446d920f20ea41ba96ad3c5119a461446488df202600fc96a91ad2906234c78a94c32b6a236c3fe920f22ca402c9e285bb033641d48b354c3a78a3c5446f908d22ca17cca6151e5a78a23748e18eb111bd364ea128b82a78b50944675519aa324f144684ddb9bb6364c8f2505baaaa237a9aac7b311623f82927d24f26aa416c9308bc6a84b402ca1290c2a4c342849b192612b6e2e545998f6d1e1146b68d68e5aa873237ca7e9438a02751fc80590c29e1f44dc787547f91be509446795c90d4651fc805901311a6509493f88cd226e5234468945501ae38f446795c924ca5804acc84451bee37549dd9477206e46f47dd8ecd1b4a4c6499d8f11221e43baa46d425119e1a8cae4948d11ba51fc805901311a6520ca12927f119a233c35195c924ca560c89b8df70c7e54fc9fa88db11ce41d479d8d80a91b404c4699483284a233c35195c9201649fcac18445291a54fc46d90751c4e1a0c33e92bb2c1a1dfc7dc560d91ce18fc35195992c1a4f447f585371d2e4b9295dc8cd284a233c93291372a4a4aea713c8db20ea509480988d32906233c35195c92016476c93f88cd24ca44dc2228e27243a2324708806d2b8e368c77593d529fa3c0a7dcd00b284a233cae486a32b321a0429d85dd1f71384646d94ab1c224342a9fd599095220043c085ff0d0214eaa46d425119e1a8cae4947eab07402cac188cd284a49faac1d00b2026234ca4190871c7a234434e88df284a) (ReplayFast.packedGroup 6 0x448491d88c92a5e01043a391cd1f3223741b38357239d4e1e9079137270e236c89691e511a2519c7dd900b1d06483c71e922126c2535a9c3d20f11b641d49888d97270e23247dd80411b66384446e512da0164b0a984d00b2bf6520c984520f91a63a0e74188e710ee483a90ac8c9008248529e0c8e70fee20fcaae520fa0163a0c47388df241e4f047ed912d1cda234485d91e52296471497f512d9d06239c896920f27823f6c76591371ff23a04a828ed726bd541646f8e8311ce44b4a8288db28fe416c90793c11fb63b2c9c788d120ea3d248198ec31e364484464804101ca4bbc82790ec9d87237c74188e7241e4f047658ff910d6488476190531c3e494c8ec50539d06239c90793c11fb6237c82d8ecb271e23447fc90531d02547c45450539d06239c896913728ba414caa890d71e9240cc87690a09ff33a0c473920f27823f6c46f912d226e416c765938f11a23fe4a2e90532aa2435c7a4903321da428691086a92589509678a9424a0b7416c466520fa41e4284466955511bd428646f8e8323862bfc85093631efa541446d901314a248ec907922121762344a9c8f051eea54645938d9b270249845cf901524b63b0c70e8ee1188e3d9c47393a323ea44b4aaa88a918e62ccc40b882324a653f4a7d908d2bb249a4a6192752b9a3ad4adc8ff1202e31ac93c946d1b26516483a92651a424a34a498ef720ae46ac93d8ef924e255746709115209e4b1435492f31d6646bc6188eeea22b541446d91c3222a4c34a5f88c928a64c443015459a41e3a0c47391f511ba516489683571fba31cc8e18aff21424d8c7be950511b6404c528923b244242ec46895391e0a3dd4a8c8b271b364e049308b9f202a496c4548817104653ecaec9269298649d4ae695b92aaa2ccc75a8ff1202e31ac93c8c3b1d8642349d18e1d1ece364c83a92651a42524c77b9057235649ec77c927124ce4c4caa891190f6650e2933ce832476483c9108e1d2a0a236c47386a925e644648d787a924ce3384771954aa84b38f4a124d939d06239c46f950511b6404c9329075238642849b18aff1efa294491d922121762344a9c8f051eea54645938b9f1b364e046c99261202a496c9ab8ec31c3a311c9d390d1243245cc8e2908d27724a4c5998e87298649d4ae693d9209e3e5c76b9077260e2f147a490332aee36cc8ec926f11ba31cc7518ff12a1e4a2c3de953aa7b33a0c473923b24423b0c9498b332432541446d901324ca41d485d88d11c3a568c78893d91dc640147a490331cf636cc46e82f706c236e487c82b701cd4f6691d9221258a1acc58c93d9178a1f048d987c2a7733a0c8e1923b24423b0c473908d108e4714a8288db202641d470e90bb11a24ee4932946d21424d8c57f8f7d14a254e47828f752a322c9c5cf8d9b2702364c930901524b64d5c6fb8ee1188e3e0c3a787471c3e214446e8c7319c24b8c76a8e2b0e1e232402093ad25f640bc1ab928d222a03a482790c927b24b148de82a7178a3824a9486b32112566c58c939b2bb246828b9d2191d0638748b995512aa644628b9d2191d06239c91d922121764f64ad192c5178a3824a9486b30d522c6488c87a322e62ccc7f08e8311ce51b4a82901311a254e45cf8a511dc2470c57f874f1c3e566c82c51738c4e45ca82ccce120b1434646f950511b641d4741923b24423b0c70e88e721a248dc73592c51cde1aa48e291629cd7387491d88e72aa23fe48b187b30f5e42348ec8ea3251539bea8288db1d0648ec91090751c3a434491b88e711be49947618e6f27b24b145e286b30d522c647fc916310764234a7e8e6b16663efc8d987c12a463b8ca2388dca3674284a82901314a23a0c8e1923b244242ec46895391e0a4d8c8d9926f1fe22e7c57f8f7d1eea54645938d9b27024054add88e728da364c930925b26ae3b843d88e7719c24b8c82c882529353efe3d6933d1f7e2322735ce6b1d06239c949905520a1387690791372185541680595051dc6413c74188e727823ecc46f549ba9363872a82d00b2a0a39b474188e710ee430c4549511210e237ca2e96031002205c4118e832386528c86d93c125a2239c7678ec3244248ec9a58fdb0c0621dc95255119d06237c40093c111ce1d2c94096032a223c04a8a92211d463b0c76752d1aa0a402c86191371fd9541646891e52176541496895b525fd5416a8288df10021d2c78055059d06470c46888e72a0a21b4a5194ec9d07402c7414f019e023f82741ce83254e418c46495c920ce3fd446891e52bf242ec97f8e5d119a237caf291c31e364bf49e0936911ba4314a2e95bf1d123b14a6987c32be24b92862d06720ee43148bb53699d06418c46495c920ce3fd446891e52bf242ec97f93691cba233446f95e52186470c96893d51e3645ec0369601253e236c40092811fc240047568eb920ee4b947eb87c11fc64c049be8f63018a513a741d063119257248338ff511a24794afc90bb25fe397446688df2bca4b4497e90391d0641dc88655e58e961d1c46d88dd00825792741d03911a24794a2e95bf1d123a0c9818fd71d8a42ac3e250679e56419a7fad0c31fea4c3482795c911be49fc9be90752282236a93fcff511be49fc8c29337261a413cae4906311925804969928d293e52947cc80412282236a969d3c11cda3fd49699601266e43fc46f90d31e92)) (q (ReplayFast.packedGroup 5 0x3c449978f4123a2550c4735455a41e402cadf91c328aa23448f2911f1fc64d22adfc8cd1ce7483c73988e72b7e4124986904f20e64cdc73688df1f1240cc2128fa7295e58042228447258a4484afd923b207223247fd910d2a6a3e0c3a390f2a0e7483c741900b1ce6239c468903320e6413cadf9087084a3cac8f288df268e236c93290752a4a3eeca6b92ff262223743a391f524424bf4afd95aea5ff402c97f5347a01623449a395fb290648829a3d00b11a247949f7920f1ce6239cadf88df2066421c3a5880120e6413c7958425268e1f0c9028fe110463fec9765033a016430a739d00b2186483c73995bf084a41cc8279033230a4794468933725ae5804962d20f20163a0c9629443294a0304a305033a016483c7399073209e56fc843903311a24b0cafd93ef28f54b0e961926511be47149ea52c3a0164b0a819d00b1ce652bc96192d7a41e39cc839904f2b7e421c79592d711be40cc7a490ec9ce7499490788df226e470c739904f2aa23fb486d8d971b663b1a86dd20f2016470c89b8e73209e3fb446891e511be436c83a88db0e964714400930929a63f84a7593551fb622e42e38e6a9d8f483c89b8e73209e3fb48e188df2aa2365c763921929fa3c8c41d91631d7645243d993149d8f483c80588dd226e39cc8278fed11a247947638e9f26223aa274fd20f201644dc46f8e73209e3fb446891e51d8e47147544d9791a247946cb8e9e9ce739cc46d945d270e237c9ce88dd2aca234489b8ed51e9243b4ad15565a0163a0c9ce88dd11be39cc9ea88db28ba41d49c391e52aca4b0c97f92cf23f6232478d923b1bee4cf4020806d2c02549cacb94ab1e9d3d0680588c9052601048f28f4127de3c6c7cc9293257247346ed90309e93483c7a4902325ad4e7646f8e7311b651749c3939ca7ab365c9888db311b94c4690788db262223240208f1527aa41d489b83e100da38446d1545da8ba4c446cb88c91b664112a2ed20f2386421c71e88d123ca517489b88df2782387c83a8e9f24a64762739d20f11be470c4008e73210e4f049408e3d29422342739d38711be39cc7d951c5a38a20043a58fe09ce739cc8fc9534a70f237c9c390832aba402c90288010e963f848e29416a613483c7f688d11fc247948e29308aabb402c90788df1002421caae8e3d238a537c4685083a41e470c400874b2bf648ec7d98fdb2106421c771955d269638f48e294d0a70f236c83a93871dc6476c8909214a3b7483c80590871c7a23448f288df2782387c8ed925323b14e1e80593872bf64b147249220a70f402c46f9387204a0f8446e874729c647d29c3c8db20ea3c4446f93871e36) (q (ReplayFast.packedGroup 3 0x402c46f920f1d622372805d00b226e430a907d00b241e56fc46d90751e2a430c93294552386234471e9425266e3c3c89196012026034c15c8e172949404e90795bf1ce6402c46f88db202641d486194552386234471e9425266e3c6c212904f24ca3c5407490d3269e435278dd5bf20163c5478d80cf2949434e907900b1ce656fc46d901320ea237c86191c311a2509499b90d328ce3c540748fd321aa0d5cac392032425470e80595bf11b6237c83a90c324ca470c78a91e527f6537c88f8f1b1fc658047088fd31d063a6c74a87f71b9d3a0e8058e732b7e483c7418f1523ca4bfc6fb93ef27f6237c8618efb21fa) (ReplayFast.packedGroup 0 0x1ce63cdcadf4e739ce6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12100000210000000100102000000000000210000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12100000210000000100102000000000000210000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12100000210000000100102000000000000210000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 117, 169, 176, 188, 220, 225, 248, 253, 256] 0x12100000210000000100102000000000000210000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
